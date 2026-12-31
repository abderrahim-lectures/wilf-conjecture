#!/usr/bin/env bash
# Sync the OMM axiom path, rebuild the GitHub Pages site and push the wilf-conjecture repo.
# Called by the wilf-omm-scheduler after each new result or paper.
set -euo pipefail

REPO="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
RESEARCH_IDEAS="${RESEARCH_IDEAS:-/home/adrabi/dev/research-ideas}"
OMM_CONFIG_DIR="${OPENMATHOS_CONFIG_DIR:-/tmp/omos-wilf}"
AX_DIR="${AX_DIR:-/tmp/omm-ax}"

cd "$REPO"

# 1. Download the current axiom path from the OMM project when the helper is available.
if [ -x "$RESEARCH_IDEAS/tools/scripts/openmathos/omos.sh" ] && [ -f "$OMM_CONFIG_DIR/config.json" ]; then
  mkdir -p "$AX_DIR"
  OPENMATHOS_CONFIG_DIR="$OMM_CONFIG_DIR" bash "$RESEARCH_IDEAS/tools/scripts/openmathos/omos.sh" \
    get axiom-path/axiom-path.json "$AX_DIR/axiom-path.json" >/dev/null 2>&1 || true
  # A failed download can leave an error JSON; never merge an empty node list.
  python3 -I -c "import json,sys; d=json.load(open(sys.argv[1])); assert d.get('nodes')" "$AX_DIR/axiom-path.json" 2>/dev/null || rm -f "$AX_DIR/axiom-path.json"
fi

if [ -f "$AX_DIR/axiom-path.json" ]; then
  python3 -I - "$AX_DIR/axiom-path.json" "$REPO/axiom-path.json" <<'PY'
import json, sys

src = json.load(open(sys.argv[1]))
dest = sys.argv[2]
old = json.load(open(dest))
by = {n["id"]: n for n in src.get("nodes", [])}
# Publication convention: an exact-arithmetic certificate is recorded as proved
# (the public check requires a Lean name for the status "checked").
for n in src.get("nodes", []):
    if n.get("kind") in ("lemma", "proposition", "theorem", "corollary") and n.get("status") == "checked" and not n.get("lean"):
        n["status"] = "proved"
# Break the q=10 certificate cycles: the certificates are premises of the theorem.
for i in ("check_q10_base_certificates", "check_q10_p9_direct_certificates"):
    n = by.get(i)
    t = "thm_q10_corrected_general_profile_B10"
    if n and t in (n.get("depends_on") or []):
        n["depends_on"] = [x for x in n["depends_on"] if x != t]
# Break the obstruction citation cycles: the theorem depends on its lemmas,
# not the other way round.
for i in ("lem_m2_kdc_closure_q9", "lem_m2_region_allocation_bound_q9", "lem_m2_alloc_refined_cnf"):
    n = by.get(i)
    t = "thm_m2_q9_pq1_L_ge_52"
    if n and t in (n.get("depends_on") or []):
        n["depends_on"] = [x for x in n["depends_on"] if x != t]
out = {
    "project": src.get("project", "wilf-conjecture"),
    "title": old.get("title") or src.get("title") or "Wilf's conjecture: corrected Apery bounds, near-miss structure and sparse ranges",
    "repo_url": old.get("repo_url", "https://github.com/abderrahim-lectures/wilf-conjecture"),
    "lean_path_map": old.get("lean_path_map", {"lean/": "lean/"}),
    "nodes": src.get("nodes", []),
}
json.dump(out, open(dest, "w"), ensure_ascii=False, indent=1)
print("axiom-path: merged", len(out["nodes"]), "nodes")
PY
  python3 -I "$RESEARCH_IDEAS/tools/scripts/axiom-path.py" clean "$REPO/axiom-path.json" >/dev/null
  python3 -I "$RESEARCH_IDEAS/tools/scripts/axiom-path.py" check "$REPO/axiom-path.json" >/dev/null
  python3 -I "$RESEARCH_IDEAS/tools/scripts/axiom-path.py" build "$REPO/axiom-path.json" >/dev/null
  cp "$REPO/axiom-path.html" "$REPO/docs/axiom-path.html"
fi

# 2. Sync the PDFs to the Pages folder.
mkdir -p "$REPO/docs/pdf"
cp -f "$REPO"/pdf/*.pdf "$REPO/docs/pdf/"

# 3. Rebuild the homepage, Lean sources, proof pages and sitemap.
python3 -I "$REPO/tools/make_site.py"
python3 -I "$REPO/tools/check_source_pages.py"
python3 -I "$REPO/tools/build_paper_items.py"
PLAYWRIGHT_BROWSERS_PATH="${PLAYWRIGHT_BROWSERS_PATH:-/home/adrabi/.cache/ms-playwright}" \
  "${PLAYWRIGHT_PYTHON:-/home/adrabi/dev/research-ideas/tools/graph-env/.venv/bin/python}" \
  -I -B "$REPO/tools/test_site_browser.py" SiteBrowserTest.test_supporting_declaration_text_does_not_overlap_code

# 3b. Refresh the programme report; publish a new alphaXiv version when it changed.
bash "$REPO/tools/update_report.sh" --publish || echo "update_site: programme report update failed" >&2

# 4. Commit and push only when something changed.
cd "$REPO"
if [ -n "$(git status --porcelain)" ]; then
  git add README.md axiom-path.json axiom-path.html docs tools paper pdf DEVELOPMENT.md report
  git -c user.name='Abderrahim Adrabi' \
      -c user.email='184391033+abderrahim-lectures@users.noreply.github.com' \
      commit -m "wilf-conjecture: update GitHub Pages content, progress and axiom path"
  if ! git push origin main; then
    git fetch origin
    git merge --no-edit origin/main
    git push origin main
  fi
  echo "pushed $(git rev-parse --short HEAD)"
else
  echo "no changes to publish"
fi
