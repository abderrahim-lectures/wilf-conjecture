#!/usr/bin/env python3
"""Build the LaTeX program report for the Wilf's conjecture program.

Reads the same site data as the public page (tools/site_data.py and the paper
files) and writes report/wilf-conjecture-report.tex.  Run with --update to
bump the version when the content changed, compile the PDF and, with
--publish, upload a new version on alphaXiv.  Run through update_report.sh.
"""
from __future__ import annotations

import argparse
import json
import sys
from collections import Counter
from pathlib import Path

TOOLS = Path(__file__).resolve().parent
REPO = TOOLS.parent
sys.path.insert(0, str(TOOLS))

import report_tex as T  # noqa: E402
import report_publish as P  # noqa: E402
import site_data as D  # noqa: E402
from home_page import build_papers, load_axiom_stats  # noqa: E402

KEY = "wilf-conjecture"
REPORT_TITLE = "Wilf's conjecture: program report"
REPORT_SLUG = "wilf-conjecture-programme-report"
AUTHORS = ["Abderrahim Adrabi", "Brahim Fahid"]
SOURCE_URL = "https://github.com/abderrahim-lectures/wilf-conjecture"
REFS = {r["key"] for r in D.REFERENCES}


def _r(text: str) -> str:
    return T.render_mixed(T.strip_internal(text), REFS)


def _counts(papers: list[dict]) -> Counter:
    return Counter(D.FORMALIZATION_STATUS.get(p["slug"], ("not-started",))[0] for p in papers)


def _abstract(papers: list[dict], stats: dict) -> str:
    formal = _counts(papers)
    by = stats["by_status"]
    statuses = ", ".join(f"{k} {by[k]}" for k in
                         ("proved", "checked", "cited", "refuted", "open", "missing") if by.get(k))
    return (
        f"This report records the state of the program on Wilf's conjecture and its progress. "
        f"The program consists of {len(papers)} self-contained papers. "
        f"This version lists {len(D.SIMPLE_PROVED)} proved entries, {len(D.SIMPLE_REFUTED)} refuted "
        f"or corrected entries and {len(D.SIMPLE_OPEN)} still open entries in simple terms, "
        f"{len(D.CONJECTURES)} conjectures of other authors with their state, the progress at every "
        f"depth, the Lean formalization status ({formal['proved']} proved, {formal['done']} done, "
        f"{formal['partial']} partial, {formal['not-started']} not started), and "
        f"{len(D.REFERENCES)} references. "
        f"The axiom path has {stats['n_nodes']} nodes: {statuses}. "
        f"The program website {D.SITE_URL} holds the live version of this content."
    )


def _problem() -> str:
    rows = [[_r(a), _r(b)] for a, b in D.DEFS]
    defs = T.longtable([r"Symbol", r"Meaning"], rows,
                       r">{\raggedright\arraybackslash}p{3.6cm} "
                       r">{\raggedright\arraybackslash}p{11.4cm}")
    return "\n".join([
        r"\section{The problem and notation}",
        r"\noindent The conjecture, the symbols used throughout the series, and the formal core "
        r"of the program.",
        "",
        _r(D.IDEA),
        "",
        r"\subsection*{Notation}",
        r"{\small",
        defs,
        r"}",
        "",
        r"\subsection*{The formal core}",
        _r(D.FORMAL),
        "",
        r"\subsection*{Methods}",
        _r(D.METHODS),
    ])


def _papers(papers: list[dict]) -> str:
    rows = []
    for p in papers:
        _, label, detail = D.FORMALIZATION_STATUS.get(
            p["slug"], ("not-started", "not started", "no formalization status row yet"))
        pdf_url = D.SITE_URL + "pdf/" + p["pdf"]
        src_url = SOURCE_URL + "/blob/main/paper/" + p["slug"] + ".tex"
        rows.append(
            "\\textbf{" + _r(p["title"]) + "}. \\emph{" + _r(p["kicker"]) + "}. "
            + _r(p["simple"])
            + " \\href{" + pdf_url + "}{PDF}, \\href{" + src_url + "}{source}. "
            + "\\emph{Lean:} " + T.escape_text(label) + ".")
    formal = _counts(papers)
    summary = (f"Lean formalization status: {formal['proved']} proved, {formal['done']} done, "
               f"{formal['partial']} partial and {formal['not-started']} not started.")
    return "\n".join([
        r"\section{Papers}",
        r"\noindent The series papers in order, with a short summary, the PDF and source links, "
        r"and the Lean formalization status.",
        "",
        r"\noindent " + summary,
        "",
        T.items(rows, "enumerate"),
    ])


def _timeline(papers: list[dict]) -> str:
    rows = []
    for pno, date, title, text in D.TIMELINE:
        url = D.SITE_URL + "pdf/" + papers[pno - 1]["pdf"]
        rows.append("\\textbf{" + T.escape_text(date) + " --- " + _r(title) + ".} " + _r(text)
                    + " \\href{" + url + "}{PDF}.")
    return "\n".join([
        r"\section{Timeline of discoveries}",
        r"\noindent The series in the order the results were found. Each step states what was "
        r"proved, refuted or corrected, and links to the paper.",
        "",
        T.items(rows, "enumerate"),
    ])


def _results() -> str:
    return "\n".join([
        r"\section{Results in simple terms}",
        r"\noindent The short version of what the series proves, refutes and leaves open.",
        "",
        r"\subsection*{Proved (" + str(len(D.SIMPLE_PROVED)) + ")}",
        T.items([_r(t) for t in D.SIMPLE_PROVED]),
        "",
        r"\subsection*{Refuted or corrected (" + str(len(D.SIMPLE_REFUTED)) + ")}",
        T.items([_r(t) for t in D.SIMPLE_REFUTED]),
        "",
        r"\subsection*{Still open (" + str(len(D.SIMPLE_OPEN)) + ")}",
        T.items([_r(t) for t in D.SIMPLE_OPEN]),
    ])


def _conjectures() -> str:
    rows = []
    for stmt, who, state, ours in D.CONJECTURES:
        rows.append(_r(stmt) + " \\emph{State:} " + _r(state) + " (" + _r(who) + "). "
                    + "\\emph{What this series adds:} " + _r(ours))
    return "\n".join([
        r"\section{Conjectures of other authors and their state}",
        r"\noindent Problems stated in the literature, one bullet each: the conjecture, its "
        r"author, its present state, and what this series contributes.",
        "",
        T.items(rows),
    ])


def _progress(stats: dict) -> str:
    by = stats["by_status"]
    statuses = ", ".join(f"{k} {by[k]}" for k in
                         ("proved", "checked", "cited", "refuted", "open", "missing") if by.get(k))
    depth_rows = [[_r(a), _r(b), _r(c), _r(d)] for a, b, c, d in D.PROGRESS_ROWS]
    depth = T.longtable(
        ["Depth $q$", r"All-profile $W_0\ge\Phi_q(n)$", r"Corrected $W_0\ge B_q(n)$", "Notes"],
        depth_rows,
        r">{\raggedright\arraybackslash}p{1.3cm} "
        r">{\raggedright\arraybackslash}p{3.5cm} "
        r">{\raggedright\arraybackslash}p{3.0cm} "
        r">{\raggedright\arraybackslash}p{6.9cm}")
    range_rows = [[_r(a), _r(b), _r(c)] for a, b, c in D.RANGES]
    ranges = T.longtable(
        ["Condition", "Result", "Source"], range_rows,
        r">{\raggedright\arraybackslash}p{5.5cm} "
        r">{\raggedright\arraybackslash}p{3.4cm} "
        r">{\raggedright\arraybackslash}p{5.8cm}")
    return "\n".join([
        r"\section{Progress}",
        r"\noindent Where the bounds stand and how far the verification reaches.",
        "",
        f"The axiom path has {stats['n_nodes']} nodes and {stats['n_deps']} dependency edges; "
        f"it records {stats['n_cites']} citations. The node status is: {statuses}. "
        f"{stats['n_lean']} nodes carry a Lean reference.",
        "",
        r"\subsection*{Depth map}",
        r"{\small",
        depth,
        r"}",
        "",
        r"\subsection*{Verified ranges}",
        r"{\small",
        ranges,
        r"}",
        "",
        r"\subsection*{Log}",
        T.items([_r(t) for t in D.MILESTONES]),
    ])


def _lean(papers: list[dict], stats: dict) -> str:
    rows = []
    for i, p in enumerate(papers, 1):
        _, label, detail = D.FORMALIZATION_STATUS.get(
            p["slug"], ("not-started", "not started", "no formalization status row yet"))
        rows.append(["Paper " + str(i), T.escape_text(label), _r(detail)])
    table = T.longtable(["Paper", "Lean status", "Detail"], rows,
                        r">{\raggedright\arraybackslash}p{1.4cm} "
                        r">{\raggedright\arraybackslash}p{3.2cm} "
                        r">{\raggedright\arraybackslash}p{10.4cm}")
    return "\n".join([
        r"\section{Lean checks and computations}",
        r"\noindent The repository holds native Lean 4 checks with no Mathlib and the Lean 4 + "
        r"Mathlib files of the program.",
        "",
        f"The repository has {stats['n_lean_files']} Lean files under lean/, and "
        f"{stats['n_lean']} statements in the axiom path carry a Lean reference. "
        f"Every rational certificate and every finite search is checked in exact integer or "
        f"rational arithmetic.",
        "",
        r"\subsection*{Formalization status}",
        r"{\small",
        table,
        r"}",
    ])


def _references() -> str:
    entries = []
    for ref in D.REFERENCES:
        text = _r(ref["cite"])
        if ref.get("url"):
            text += " \\url{" + ref["url"] + "}"
        if ref.get("simple"):
            text += "\\\\ \\emph{" + _r(ref["simple"]) + "}"
        entries.append((ref["key"], text))
    return "\n".join([
        r"\section{References}",
        T.bibliography(entries),
    ])


def _cite() -> str:
    return "\n".join([
        r"\section{Cite this work}",
        r"\noindent Please cite the series entry; each paper also has its own bib entry in its "
        r"LaTeX source.",
        "",
        r"\begin{lstlisting}",
        D.BIBTEX.strip(),
        r"\end{lstlisting}",
        "",
        r"\noindent This report is version \reportversion, compiled \reportdate. "
        r"It mirrors the program page at \url{" + D.SITE_URL + r"}.",
    ])


def build_document() -> dict:
    papers = build_papers()
    stats = load_axiom_stats()
    affil = (
        "Abderrahim Adrabi: " + T.escape_text(D.ADRABI_AFFILIATION) + "\\\\\n"
        "Brahim Fahid: " + T.escape_text(D.FAHID_AFFILIATION))
    body = "\n\n".join([
        _problem(), _papers(papers), _timeline(papers), _results(), _conjectures(),
        _progress(stats), _lean(papers, stats), _references(), _cite(),
    ])
    abstract = _abstract(papers, stats)
    T.assert_us_english(abstract)
    T.assert_us_english(body)
    return {
        "title": REPORT_TITLE,
        "slug": REPORT_SLUG,
        "authors": AUTHORS,
        "author_tex": "Abderrahim Adrabi \\and Brahim Fahid",
        "affil_tex": affil,
        "abstract_tex": T.escape_text(abstract),
        "abstract_plain": abstract,
        "body_tex": body,
        "website": D.SITE_URL,
        "source": SOURCE_URL,
        "pdf_title": REPORT_TITLE,
        "pdf_author": "Abderrahim Adrabi, Brahim Fahid",
    }


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--update", action="store_true", help="write the report when changed and build it")
    ap.add_argument("--publish", action="store_true", help="publish a new alphaXiv version when needed")
    ap.add_argument("--force", action="store_true", help="write a new version even without a change")
    args = ap.parse_args()
    doc = build_document()
    if args.update:
        out = P.update(REPO, KEY, doc, publish=args.publish, force=args.force)
    else:
        out = {"programme": KEY, "content_sha256": P.content_hash(doc)}
    print(json.dumps(out))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
