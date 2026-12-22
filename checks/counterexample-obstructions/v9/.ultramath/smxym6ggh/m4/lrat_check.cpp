// Exact LRAT proof checker for DIMACS CNF UNSAT certificates.
// Supports RUP hints and LRAT RAT groups [-id <rup hints>]*.
// Uses exact integer literals; no floating point.
//
// LRAT format (text):
//   <id> <lits...> 0 <hints...> 0
//   <id> d <clause ids...> 0        (first id ignored)
// Hints are positive clause IDs for RUP, or groups
//   -<id> <positive clause IDs...>
// proving the RAT resolvent on the first literal of the added clause.

#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <unordered_set>
#include <vector>

using namespace std;

struct Clause {
    vector<int> lits;
    bool active = false;
    bool used = false;
};

static int max_var = 0;

static void note_lits(const vector<int>& lits) {
    for (int lit : lits) {
        int v = abs(lit);
        if (v > max_var) max_var = v;
    }
}

static vector<int> dedup_lits(const vector<int>& lits) {
    vector<int> out;
    out.reserve(lits.size());
    for (int lit : lits) {
        bool seen = false;
        for (int old : out) {
            if (old == lit) { seen = true; break; }
        }
        if (!seen) out.push_back(lit);
    }
    return out;
}

static bool read_cnf(const string& path, vector<Clause>& db, int& nvars, int& nclauses) {
    ifstream in(path);
    if (!in) {
        cerr << "ERROR cannot open CNF " << path << "\n";
        return false;
    }
    nvars = 0;
    nclauses = 0;
    bool got_header = false;
    string line;
    vector<int> cur;
    int clause_count = 0;
    while (getline(in, line)) {
        if (line.empty()) continue;
        size_t p = line.find_first_not_of(" \t\r\n");
        if (p == string::npos) continue;
        if (line[p] == 'c') continue;
        if (line[p] == 'p') {
            istringstream iss(line.substr(p));
            string pp, fmt;
            iss >> pp >> fmt >> nvars >> nclauses;
            if (!iss || pp != "p" || fmt != "cnf") {
                cerr << "ERROR bad DIMACS header: " << line << "\n";
                return false;
            }
            note_lits({nvars});
            got_header = true;
            continue;
        }
        istringstream iss(line);
        int x;
        while (iss >> x) {
            if (x == 0) {
                ++clause_count;
                if ((int)db.size() <= clause_count) db.resize(clause_count + 1);
                db[clause_count].lits = dedup_lits(cur);
                db[clause_count].active = true;
                db[clause_count].used = true;
                note_lits(cur);
                cur.clear();
            } else {
                cur.push_back(x);
            }
        }
    }
    if (!got_header) {
        cerr << "ERROR missing DIMACS header\n";
        return false;
    }
    if (!cur.empty()) {
        cerr << "ERROR unterminated DIMACS clause\n";
        return false;
    }
    if (clause_count != nclauses) {
        cerr << "ERROR clause count mismatch: header " << nclauses
             << " parsed " << clause_count << "\n";
        return false;
    }
    return true;
}

struct Assignment {
    vector<int8_t> val;  // 0 unassigned, +1 true, -1 false
    vector<int> trail;

    void ensure(int v) {
        if ((int)val.size() <= v) val.resize(v + 1, 0);
    }
    void clear() {
        for (int v : trail) val[v] = 0;
        trail.clear();
    }
    // Returns false if assigning causes immediate inconsistency.
    bool assign_lit(int lit, bool& conflict) {
        int v = abs(lit);
        ensure(v);
        int8_t want = (lit > 0) ? 1 : -1;
        if (val[v] == 0) {
            val[v] = want;
            trail.push_back(v);
            return true;
        }
        if (val[v] == want) return true;
        conflict = true;
        return false;
    }
    int lit_value(int lit) const {
        int v = abs(lit);
        if (v >= (int)val.size() || val[v] == 0) return 0;
        int s = (lit > 0) ? 1 : -1;
        return val[v] * s;  // +1 true, -1 false
    }
};

// Check RUP for `clause` using hints h[lo..hi).
// Returns true iff unit propagation on clauses referenced by hints derives conflict.
static bool check_rup(const vector<int>& clause, const vector<int>& hints,
                      int lo, int hi, const vector<Clause>& db,
                      Assignment& asg, string& why) {
    asg.clear();
    bool conflict = false;
    // Negate clause.
    for (int lit : clause) {
        asg.assign_lit(-lit, conflict);
        if (conflict) return true;  // tautological clause: negation inconsistent
    }
    for (int k = lo; k < hi; ++k) {
        int id = hints[k];
        if (id <= 0) {
            why = "unexpected negative hint inside RUP chain";
            return false;
        }
        if (id >= (int)db.size() || !db[id].active) {
            why = "hint refers to missing/inactive clause " + to_string(id);
            return false;
        }
        const vector<int>& d = db[id].lits;
        int unassigned = 0;
        int unit = 0;
        bool sat = false;
        for (int lit : d) {
            int lv = asg.lit_value(lit);
            if (lv > 0) { sat = true; break; }
            if (lv == 0) { ++unassigned; unit = lit; }
        }
        if (sat) {
            why = "satisfied clause in hint chain id=" + to_string(id);
            return false;
        }
        if (unassigned == 0) {
            return true;  // conflict clause
        }
        if (unassigned != 1) {
            why = "non-unit clause in hint chain id=" + to_string(id) +
                  " unassigned=" + to_string(unassigned);
            return false;
        }
        bool c2 = false;
        asg.assign_lit(unit, c2);
        if (c2) return true;  // cannot really happen if unassigned was unique
    }
    why = "hint chain ended without conflict";
    return false;
}

struct ProofStats {
    uint64_t additions = 0;
    uint64_t deletions = 0;
    uint64_t rup_steps = 0;
    uint64_t rat_steps = 0;
    uint64_t resolution_groups = 0;
    uint64_t deleted_ids = 0;
    uint64_t max_id = 0;
};

int main(int argc, char** argv) {
    if (argc != 3) {
        cerr << "usage: lrat_check <cnf> <lrat-proof>\n";
        return 2;
    }
    vector<Clause> db;
    int nvars = 0, nclauses = 0;
    if (!read_cnf(argv[1], db, nvars, nclauses)) return 2;

    ifstream in(argv[2]);
    if (!in) {
        cerr << "ERROR cannot open LRAT proof " << argv[2] << "\n";
        return 2;
    }

    Assignment asg;
    ProofStats st;
    st.max_id = nclauses;
    string line;
    uint64_t lineno = 0;
    bool derived_empty = false;
    bool saw_empty_as_last_add = false;
    uint64_t additions_after_empty = 0;

    // Track active clauses containing -pivot for RAT completeness checks.
    // For moderate proofs, scanning db is acceptable; avoid extra index complexity.
    while (getline(in, line)) {
        ++lineno;
        size_t p = line.find_first_not_of(" \t\r\n");
        if (p == string::npos) continue;
        if (line[p] == 'c') continue;
        istringstream iss(line.substr(p));
        long long first = -1;
        if (!(iss >> first)) {
            cerr << "ERROR line " << lineno << ": cannot parse first token\n";
            return 1;
        }
        string tok;
        if (!(iss >> tok)) {
            cerr << "ERROR line " << lineno << ": missing token after id\n";
            return 1;
        }
        if (tok == "d") {
            if (first < 0) {
                cerr << "ERROR line " << lineno << ": negative deletion header id\n";
                return 1;
            }
            int id;
            bool got_zero = false;
            while (iss >> id) {
                if (id == 0) { got_zero = true; break; }
                if (id <= 0 || id >= (int)db.size() || !db[id].active) {
                    cerr << "ERROR line " << lineno << ": deleting inactive/missing clause id "
                         << id << "\n";
                    return 1;
                }
                db[id].active = false;
                ++st.deleted_ids;
            }
            if (!got_zero || !(iss >> ws).eof()) {
                cerr << "ERROR line " << lineno << ": malformed deletion line\n";
                return 1;
            }
            ++st.deletions;
            continue;
        }
        // Addition line: first is clause ID, tok was first literal (or "0").
        long long idll = first;
        if (idll <= 0 || idll > INT32_MAX) {
            cerr << "ERROR line " << lineno << ": bad clause id " << first << "\n";
            return 1;
        }
        int id = (int)idll;
        if (id < (int)db.size() && db[id].used) {
            cerr << "ERROR line " << lineno << ": reused clause id " << id << "\n";
            return 1;
        }
        if (id >= (int)db.size()) db.resize(id + 1);
        if (id > 0 && id < (int)db.size()) {
            // Ensure no accidental skipping overlap with input clauses.
            if (id <= nclauses) {
                cerr << "ERROR line " << lineno << ": proof id overlaps input clause id " << id << "\n";
                return 1;
            }
        }

        vector<int> lits;
        bool in_lits = true;
        bool got_lit_zero = false;
        if (tok != "0") {
            try {
                int x = stoi(tok);
                lits.push_back(x);
            } catch (...) {
                cerr << "ERROR line " << lineno << ": bad literal token " << tok << "\n";
                return 1;
            }
        } else {
            got_lit_zero = true;
            in_lits = false;
        }
        long long x;
        while (in_lits && (iss >> x)) {
            if (x == 0) { got_lit_zero = true; in_lits = false; break; }
            if (x > INT32_MAX || x < -INT32_MAX) {
                cerr << "ERROR line " << lineno << ": literal out of range\n";
                return 1;
            }
            lits.push_back((int)x);
        }
        if (!got_lit_zero) {
            cerr << "ERROR line " << lineno << ": missing 0 after clause literals\n";
            return 1;
        }
        vector<int> hints;
        bool got_hint_zero = false;
        while (iss >> x) {
            if (x == 0) { got_hint_zero = true; break; }
            if (x > INT32_MAX || x < -INT32_MAX) {
                cerr << "ERROR line " << lineno << ": hint out of range\n";
                return 1;
            }
            hints.push_back((int)x);
        }
        if (!got_hint_zero || !(iss >> ws).eof()) {
            cerr << "ERROR line " << lineno << ": malformed hint list / trailing data\n";
            return 1;
        }
        note_lits(lits);

        bool has_neg = false;
        for (int h : hints) if (h < 0) { has_neg = true; break; }
        string why;
        if (!has_neg) {
            if (!check_rup(lits, hints, 0, (int)hints.size(), db, asg, why)) {
                cerr << "ERROR line " << lineno << " clause id " << id
                     << " RUP failed: " << why << "\n";
                return 1;
            }
            ++st.rup_steps;
        } else {
            // RAT step. First literal is pivot; every group starts with -<id>.
            if (lits.empty()) {
                cerr << "ERROR line " << lineno << ": empty clause cannot use RAT hints\n";
                return 1;
            }
            int pivot = lits[0];
            if (hints.empty() || hints[0] >= 0) {
                cerr << "ERROR line " << lineno << ": RAT hints must start with negative id\n";
                return 1;
            }
            // Parse groups.
            struct Group { int id; int lo, hi; };
            vector<Group> groups;
            size_t i = 0;
            while (i < hints.size()) {
                if (hints[i] >= 0) {
                    cerr << "ERROR line " << lineno << ": expected negative RAT group id\n";
                    return 1;
                }
                int negid = -hints[i];
                ++i;
                int lo = (int)i;
                while (i < hints.size() && hints[i] > 0) ++i;
                groups.push_back({negid, lo, (int)i});
                ++st.resolution_groups;
            }
            // Completeness: collect all active clauses containing -pivot.
            unordered_set<int> wanted;
            int negpivot = -pivot;
            for (int cid = 1; cid < (int)db.size(); ++cid) {
                if (!db[cid].active) continue;
                const auto& dl = db[cid].lits;
                if (find(dl.begin(), dl.end(), negpivot) != dl.end()) wanted.insert(cid);
            }
            unordered_set<int> given;
            for (const Group& g : groups) {
                if (g.id <= 0 || g.id >= (int)db.size() || !db[g.id].active) {
                    cerr << "ERROR line " << lineno << ": RAT group refers to missing/inactive clause "
                         << g.id << "\n";
                    return 1;
                }
                const auto& d = db[g.id].lits;
                if (find(d.begin(), d.end(), negpivot) == d.end()) {
                    cerr << "ERROR line " << lineno << ": RAT clause " << g.id
                         << " does not contain -pivot " << negpivot << "\n";
                    return 1;
                }
                if (!given.insert(g.id).second) {
                    cerr << "ERROR line " << lineno << ": duplicate RAT group clause " << g.id << "\n";
                    return 1;
                }
                // Build resolvent on pivot.
                vector<int> res;
                for (int lit : lits) if (lit != pivot) res.push_back(lit);
                for (int lit : d) if (lit != negpivot) res.push_back(lit);
                string why2;
                if (!check_rup(res, hints, g.lo, g.hi, db, asg, why2)) {
                    cerr << "ERROR line " << lineno << ": RAT resolvent with clause " << g.id
                         << " failed RUP: " << why2 << "\n";
                    return 1;
                }
            }
            if (given != wanted) {
                cerr << "ERROR line " << lineno << ": RAT groups do not cover all active clauses on -pivot="
                     << negpivot << " (wanted " << wanted.size() << ", given " << given.size() << ")\n";
                return 1;
            }
            ++st.rat_steps;
        }

        db[id].lits = dedup_lits(lits);
        db[id].active = true;
        db[id].used = true;
        if (id > (int)st.max_id) st.max_id = id;
        ++st.additions;
        if (lits.empty()) {
            derived_empty = true;
            saw_empty_as_last_add = true;
            additions_after_empty = 0;
        } else if (derived_empty) {
            ++additions_after_empty;
        }
    }

    if (!derived_empty) {
        cerr << "ERROR proof did not derive the empty clause\n";
        return 1;
    }
    if (!saw_empty_as_last_add || additions_after_empty != 0) {
        cerr << "ERROR empty clause is not the final addition (later additions: "
             << additions_after_empty << ")\n";
        return 1;
    }
    cout << "VERIFIED_UNSAT"
         << " nvars=" << max_var
         << " nclauses=" << nclauses
         << " additions=" << st.additions
         << " rup=" << st.rup_steps
         << " rat=" << st.rat_steps
         << " groups=" << st.resolution_groups
         << " deletions=" << st.deletions
         << " deleted_ids=" << st.deleted_ids
         << " max_id=" << st.max_id << "\n";
    return 0;
}
