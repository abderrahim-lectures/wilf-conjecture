// Exact multiset comparison of two row files (lines).
// Exit 0 iff the two files have identical multisets of lines.
#include <bits/stdc++.h>
using namespace std;
int main(int argc, char **argv) {
    if (argc != 3) { fprintf(stderr, "usage: compare_multiset A B\n"); return 2; }
    vector<string> a, b;
    string line;
    ifstream fa(argv[1]), fb(argv[2]);
    while (getline(fa, line)) if (!line.empty()) a.push_back(line);
    while (getline(fb, line)) if (!line.empty()) b.push_back(line);
    if (a.size() != b.size()) {
        printf("SIZE_DIFF %zu %zu\n", a.size(), b.size());
        return 1;
    }
    sort(a.begin(), a.end());
    sort(b.begin(), b.end());
    if (a != b) {
        size_t i = 0;
        while (i < a.size() && a[i] == b[i]) i++;
        printf("CONTENT_DIFF at sorted index %zu: [%s] vs [%s]\n", i,
               i < a.size() ? a[i].c_str() : "", i < b.size() ? b[i].c_str() : "");
        return 1;
    }
    // duplicate check
    bool dup = false;
    for (size_t i = 1; i < a.size(); i++) if (a[i] == a[i - 1]) { dup = true; break; }
    printf("EQUAL n=%zu duplicates=%s\n", a.size(), dup ? "yes" : "no");
    return 0;
}
