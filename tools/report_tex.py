"""LaTeX rendering helpers for the programme report.

The site content strings use a small markup: **bold**, *emphasis*, `code`,
$math$, [[citekey]] citation tokens and <em>...</em> in reference strings.
render_mixed turns them into LaTeX; all other text is escaped.
"""
from __future__ import annotations

import re
import unicodedata

MATH_RE = re.compile(r"\$\$(.+?)\$\$|\$([^$]+?)\$", re.S)
CITE_RE = re.compile(r"\[\[([A-Za-z0-9_]+(?:,[A-Za-z0-9_]+)*)\]\]")
ACCENT_RE = re.compile(r"\\(['`^\"~=.]|[uvHckr])(?:\{([A-Za-z])\}|([A-Za-z]))")
# Break points inside a code span: after punctuation and inside camelCase words.
BREAK_RE = re.compile(r"([/._,:-])|(?<=[a-z0-9])(?=[A-Z])")


# American English: the report uses US spelling.  Each rule keeps a leading
# capital of the matched word.  The stems cover the -ise/-isation family.
_US_SPELLING_RAW = [
    (r"programme(s?)", r"program\1"),
    (r"analogue(s?)", r"analog\1"),
    (r"centre(d|s)?", r"center\1"),
    (r"labell(ed|ing)", r"label\1"),
    (r"neighbour(ing|hood|hoods)?", r"neighbor\1"),
    (r"behaviour(s|al)?", r"behavior\1"),
    (r"colour(s|ed|ing|ful|less)?", r"color\1"),
    (r"favour(s|ed|ing|ite|ites|able|ably)?", r"favor\1"),
    (r"honour(s|ed|ing|able)?", r"honor\1"),
    (r"labour(s|ed|ing)?", r"labor\1"),
    (r"rumour(s)?", r"rumor\1"),
    (r"humour(s)?", r"humor\1"),
    (r"flavour(s|ed|ing)?", r"flavor\1"),
    (r"armour(s|ed)?", r"armor\1"),
    (r"endeavour(s|ed|ing)?", r"endeavor\1"),
    (r"harbour(s|ed)?", r"harbor\1"),
    (r"tumour(s)?", r"tumor\1"),
    (r"vapour(s)?", r"vapor\1"),
    (r"odour(s)?", r"odor\1"),
    (r"vigour(s)?", r"vigor\1"),
    (r"demeanour(s)?", r"demeanor\1"),
    (r"splendour(s)?", r"splendor\1"),
    (r"valour", r"valor"),
    (r"fervour", r"fervor"),
    (r"defence(s)?", r"defense\1"),
    (r"offence(s)?", r"offense\1"),
    (r"pretence(s)?", r"pretense\1"),
    (r"licence(s)?", r"license\1"),
    (r"judgement(s)?", r"judgment\1"),
    (r"grey(er|est|ish)?", r"gray\1"),
    (r"whilst", r"while"),
    (r"amongst", r"among"),
    (r"towards", r"toward"),
    (r"fulfil(l)?(s|ed|ing|ment|ments)?", r"fulfill\2"),
    (r"enrol(l)?(s|ed|ing|ment|ments)?", r"enroll\2"),
    (r"skilful", r"skillful"),
    (r"wilful", r"willful"),
    (r"modell(ed|ing)", r"model\1"),
    (r"travel(l)ed", r"traveled"),
    (r"travel(l)ing", r"traveling"),
    (r"cancel(l)ed", r"canceled"),
    (r"cancel(l)ing", r"canceling"),
    (r"counsell(ed|ing)", r"counsel\1"),
    (r"signall(ed|ing)", r"signal\1"),
    (r"levell(ed|ing)", r"level\1"),
    (r"fuell(ed|ing)", r"fuel\1"),
    (r"analys(e|ed|ing|er|ers)", r"analyz\1"),
]
_US_STEMS = (
    "real", "organ", "recogn", "minim", "maxim", "optim", "summar", "formal",
    "normal", "emphas", "categor", "special", "util", "stabil", "initial",
    "standard", "priorit", "synchron", "diagonal", "orthogonal", "trivial",
    "polar", "factor", "parameter", "linear", "discret", "symmetr",
    "antisymmetr", "marginal", "central", "local", "global", "homogen",
    "canonical", "modular", "character", "general", "parametr", "apolog",
    "critic", "visual", "verbal", "axiomat", "digit",
)


def _compile_us_rules():
    rules = [(re.compile(r"\b" + pat + r"\b", re.I), repl) for pat, repl in _US_SPELLING_RAW]
    for stem in _US_STEMS:
        rules.append((re.compile(r"\b" + stem + r"is(e|es|ed|ing|ation|ations|able|ability|er|ers)\b", re.I),
                      stem + r"iz\1"))
    return rules


_US_RULES = _compile_us_rules()


def us_english(text: str) -> str:
    """Rewrite British spellings as American English, keeping a leading capital."""
    for pat, repl in _US_RULES:
        def substitute(m, repl=repl):
            word = m.group(0)
            word_new = m.expand(repl)
            if word.isupper() and len(word) > 1:
                word_new = word_new.upper()
            elif word[0].isupper():
                word_new = word_new[0].upper() + word_new[1:]
            return word_new
        text = pat.sub(substitute, text)
    return text


def strip_verbatim(tex: str) -> str:
    """Return the prose of a LaTeX document: code spans, URLs and listings removed."""
    out: list[str] = []
    i, n = 0, len(tex)
    while i < n:
        if tex.startswith("\\begin{lstlisting}", i):
            j = tex.find("\\end{lstlisting}", i)
            i = n if j < 0 else j + len("\\end{lstlisting}")
            continue
        cmd = next((c for c in ("\\texttt", "\\url", "\\href") if tex.startswith(c + "{", i)), None)
        if cmd is None:
            out.append(tex[i])
            i += 1
            continue
        i += len(cmd)
        for _ in range(2 if cmd == "\\href" else 1):
            if i < n and tex[i] == "{":
                depth = 0
                while i < n:
                    if tex[i] == "{":
                        depth += 1
                    elif tex[i] == "}":
                        depth -= 1
                        if depth == 0:
                            i += 1
                            break
                    i += 1
        out.append(" X ")
    return "".join(out)


def assert_us_english(tex: str) -> None:
    """Raise when the report prose still contains a British spelling."""
    prose = strip_verbatim(tex)
    if us_english(prose) == prose:
        return
    words = sorted({w for w in re.findall(r"[A-Za-z][A-Za-z-]*", prose) if us_english(w) != w})
    raise ValueError("British spelling in the report prose (use American English): "
                     + ", ".join(words[:12]))

_COMBINING = {
    "'": "\u0301", "`": "\u0300", "^": "\u0302", '"': "\u0308", "~": "\u0303",
    "=": "\u0304", ".": "\u0307", "u": "\u0306", "v": "\u030c", "H": "\u030b",
    "c": "\u0327", "k": "\u0328", "r": "\u030a",
}
_COMBINING_LATEX = {v: k for k, v in _COMBINING.items()}

SPECIAL = {
    "\\": r"\textbackslash{}",
    "&": r"\&",
    "%": r"\%",
    "#": r"\#",
    "_": r"\_",
    "{": r"\{",
    "}": r"\}",
    "^": r"\textasciicircum{}",
    "~": r"\textasciitilde{}",
}

# Symbols that reach the data outside math.  Everything else non-ASCII is an
# accented Latin letter and is composed below.
UNICODE = {
    "\u00a7": r"\S{}",
    "\u00b7": r"\ensuremath{\cdot}",
    "\u2013": "--",
    "\u2014": "---",
    "\u2018": "`",
    "\u2019": "'",
    "\u201c": "``",
    "\u201d": "''",
    "\u2026": r"\ldots{}",
    "\u2212": r"\ensuremath{-}",
    "\u00d7": r"\ensuremath{\times}",
    "\u00b1": r"\ensuremath{\pm}",
    "\u00b2": r"\ensuremath{{}^{2}}",
    "\u2192": r"\ensuremath{\to}",
    "\u2190": r"\ensuremath{\leftarrow}",
    "\u2194": r"\ensuremath{\leftrightarrow}",
    "\u21a6": r"\ensuremath{\mapsto}",
    "\u21d2": r"\ensuremath{\Rightarrow}",
    "\u21d0": r"\ensuremath{\Leftarrow}",
    "\u21d4": r"\ensuremath{\Leftrightarrow}",
    "\u2203": r"\ensuremath{\exists}",
    "\u2200": r"\ensuremath{\forall}",
    "\u2208": r"\ensuremath{\in}",
    "\u2209": r"\ensuremath{\notin}",
    "\u2216": r"\ensuremath{\setminus}",
    "\u2228": r"\ensuremath{\vee}",
    "\u2227": r"\ensuremath{\wedge}",
    "\u2229": r"\ensuremath{\cap}",
    "\u222a": r"\ensuremath{\cup}",
    "\u2286": r"\ensuremath{\subseteq}",
    "\u2287": r"\ensuremath{\supseteq}",
    "\u2260": r"\ensuremath{\ne}",
    "\u2264": r"\ensuremath{\le}",
    "\u2265": r"\ensuremath{\ge}",
    "\u2294": r"\ensuremath{\sqcup}",
    "\u2217": r"\ensuremath{\ast}",
    "\u25e6": r"\ensuremath{\circ}",
    "\u2660": r"\ensuremath{\spadesuit}",
    "\u2663": r"\ensuremath{\clubsuit}",
    "\u03a3": r"\ensuremath{\Sigma}",
    "\u03b1": r"\ensuremath{\alpha}",
    "\u03b2": r"\ensuremath{\beta}",
    "\u03b3": r"\ensuremath{\gamma}",
    "\u03c1": r"\ensuremath{\rho}",
    "\u03c3": r"\ensuremath{\sigma}",
    "\u03d5": r"\ensuremath{\phi}",
    "\u211d": r"\ensuremath{\mathbb{R}}",
    "\u1d62": r"\ensuremath{{}_{i}}",
    "\u1d9c": r"\ensuremath{{}^{c}}",
    "\u2080": r"\ensuremath{{}_{0}}",
    "\u2082": r"\ensuremath{{}_{2}}",
    "\u2083": r"\ensuremath{{}_{3}}",
    "\u2084": r"\ensuremath{{}_{4}}",
    "\u2085": r"\ensuremath{{}_{5}}",
    "\u2087": r"\ensuremath{{}_{7}}",
}


def latex_accents_to_unicode(text: str) -> str:
    """Turn LaTeX accent escapes in the data (Ap\\'ery) into accented letters."""
    def repl(m):
        base = m.group(2) or m.group(3)
        return unicodedata.normalize("NFC", base + _COMBINING[m.group(1)])

    return ACCENT_RE.sub(repl, text)


def char_latex(ch: str) -> str:
    """LaTeX for one character outside math."""
    if ch in SPECIAL:
        return SPECIAL[ch]
    if ord(ch) < 128:
        return ch
    if ch in UNICODE:
        return UNICODE[ch]
    decomp = unicodedata.normalize("NFD", ch)
    if len(decomp) == 2 and decomp[1] in _COMBINING_LATEX and ord(decomp[0]) < 128:
        return "\\%s{%s}" % (_COMBINING_LATEX[decomp[1]], decomp[0])
    raise ValueError(f"report_tex: no LaTeX mapping for {ch!r} (U+{ord(ch):04X})")


def strip_internal(text: str) -> str:
    """Drop internal identifiers (chat ids, workspace paths) from site text."""
    text = re.sub(r"\s*`chat-[0-9a-f]+`", "", text)
    text = re.sub(r"`bash results/scripts/[^`]+`", "the local Lean build", text)
    text = re.sub(r"`results/scripts/[^`]+`", "the local Lean build", text)
    text = re.sub(r"`ledger/[^`]+`", "the program ledger", text)
    text = text.replace("the project record", "the program records")
    return text


def escape_text(text: str, us: bool = True) -> str:
    """Escape plain text for LaTeX, including the unicode the data carries."""
    text = latex_accents_to_unicode(text)
    if us:
        text = us_english(text)
    return "".join(char_latex(c) for c in text)


def render_mixed(text: str, refs=None) -> str:
    """Render the site's markup as LaTeX.

    refs is the set of known citation keys; with refs given, a token whose
    key is unknown is shown as text instead of an unresolved \\cite.
    """
    atoms: list[str] = []

    def stash(latex: str) -> str:
        atoms.append(latex)
        return f"\x00{len(atoms) - 1}\x00"

    def math_repl(m):
        inner = m.group(1) if m.group(1) is not None else m.group(2)
        if m.group(1) is not None:
            return stash("\\[" + inner + "\\]")
        # Allow a line break after a comma in a long inline list.
        inner = re.sub(r"(?<!\\),", r",\\allowbreak{}", inner)
        return stash("\\(" + inner + "\\)")

    text = MATH_RE.sub(math_repl, text)

    def cite_repl(m):
        keys = m.group(1).split(",")
        if refs is not None and any(k not in refs for k in keys):
            return stash("[" + escape_text(m.group(1)) + "]")
        return stash("\\cite{" + ",".join(keys) + "}")

    text = CITE_RE.sub(cite_repl, text)
    text = text.replace("<em>", "\x01").replace("</em>", "\x02")

    out: list[str] = []
    plain: list[str] = []
    bold = code = False
    em_at = -1
    em_re = re.compile(r"\*([^*\n]+)\*(?!\*)")

    def flush():
        if plain:
            raw = "".join(plain)
            if code:
                marked = BREAK_RE.sub(lambda m: (m.group(1) or "") + "\x91", raw)
                chunk = "\\allowbreak{}".join(escape_text(p, us=False)
                                            for p in marked.split("\x91"))
            else:
                chunk = escape_text(raw)
            out.append(chunk)
            plain.clear()

    i = 0
    n = len(text)
    while i < n:
        ch = text[i]
        if code:
            if ch == "`":
                flush()
                out.append("}")
                code = False
                i += 1
                continue
            plain.append(ch)
            i += 1
            continue
        if ch == "`":
            flush()
            out.append("\\texttt{")
            code = True
            i += 1
            continue
        if ch == "\x00":
            j = text.index("\x00", i + 1)
            flush()
            out.append(atoms[int(text[i + 1:j])])
            i = j + 1
            continue
        if ch == "\x01":
            flush()
            out.append("\\emph{")
            i += 1
            continue
        if ch == "\x02":
            flush()
            out.append("}")
            i += 1
            continue
        if text.startswith("**", i):
            flush()
            if bold:
                out.append("}")
                bold = False
            else:
                out.append("\\textbf{")
                bold = True
            i += 2
            continue
        if ch == "*":
            if em_at == i:
                flush()
                out.append("}")
                em_at = -1
                i += 1
                continue
            m = em_re.match(text, i)
            if m:
                flush()
                out.append("\\emph{")
                em_at = m.end() - 1
                i += 1
                continue
        plain.append(ch)
        i += 1

    flush()
    if bold:
        out.append("}")
    if code:
        out.append("}")
    if em_at != -1:
        out.append("}")
    return "".join(out)


def longtable(headers, rows, colspec: str) -> str:
    """A booktabs longtable; every cell is LaTeX already."""
    lines = ["\\begin{longtable}{" + colspec + "}", "\\toprule",
             " & ".join(headers) + r" \\", "\\midrule", "\\endhead"]
    for row in rows:
        lines.append(" & ".join(row) + r" \\")
    lines += ["\\bottomrule", "\\end{longtable}"]
    return "\n".join(lines)


def items(entries, env: str = "itemize") -> str:
    body = "\n".join("\\item " + e for e in entries)
    return f"\\begin{{{env}}}\n{body}\n\\end{{{env}}}"


def bibliography(entries) -> str:
    """entries: (key, latex text) pairs in citation order."""
    lines = ["\\begin{thebibliography}{999}"]
    for key, text in entries:
        lines.append("\\bibitem{" + key + "} " + text)
    lines.append("\\end{thebibliography}")
    return "\n".join(lines)


PREAMBLE = r"""\documentclass[11pt,a4paper]{article}
\usepackage[utf8]{inputenc}
\usepackage[T1]{fontenc}
\usepackage{lmodern}
\usepackage[margin=2.2cm]{geometry}
\usepackage{amsmath,amssymb,amsthm}
\usepackage{booktabs,longtable,array}
\usepackage{enumitem}
\usepackage{listings}
\usepackage[hidelinks]{hyperref}
\usepackage{microtype}
\setlength{\parindent}{0pt}
\setlength{\parskip}{0.5em}
\setlength{\emergencystretch}{5em}
\tolerance=2000
\lstset{basicstyle=\ttfamily\small,breaklines=true,columns=fullflexible,frame=none}
\setlist[itemize]{leftmargin=1.4em,itemsep=0.35em}
\setlist[enumerate]{leftmargin=1.6em,itemsep=0.35em}
\newcommand{\PF}{\operatorname{PF}}
\newcommand{\vm}{\operatorname{vm}}
\newcommand{\reportversion}{__VERSION__}
\newcommand{\reportdate}{__DATE__}
\hypersetup{pdftitle={__PDFTITLE__},pdfauthor={__PDFAUTHOR__}}
"""


def document(title: str, author_tex: str, affil_tex: str, abstract_tex: str, body_tex: str,
             website: str, source: str, version: int, date: str,
             pdf_title: str, pdf_author: str) -> str:
    """Assemble the full report: preamble, title block, abstract, contents, body."""
    head = (PREAMBLE
            .replace("__VERSION__", str(version))
            .replace("__DATE__", date)
            .replace("__PDFTITLE__", pdf_title)
            .replace("__PDFAUTHOR__", pdf_author))
    return (
        "% Program report: generated by tools/make_report.py from tools/site_data.py\n"
        f"% Version: v{version} ({date}) - program report\n"
        + head
        + "\\title{" + title + "}\n"
        + "\\author{" + author_tex + "}\n"
        + "\\date{Programme report, version \\reportversion, compiled \\reportdate}\n"
        + "\\begin{document}\n\\maketitle\n"
        + "\\begin{center}\\small\n" + affil_tex + "\\\\\n"
        + "\\url{" + website + "}\\quad \\url{" + source + "}\n\\end{center}\n"
        + "\\begin{abstract}\n" + abstract_tex + "\n\\end{abstract}\n"
        + "\\tableofcontents\n\\bigskip\n"
        + body_tex
        + "\n\\end{document}\n"
    )
