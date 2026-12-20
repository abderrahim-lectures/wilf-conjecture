# Writing style — wilf-conjecture

Recorded 2026-12-20 after reading the abstracts of the papers in the project
scope. Method and template: `.claude/skills/math-paper-latex/references/writing-habit.md`
and `templates/WRITING-STYLE.md`. Owner: "read other papers abstracts and
develop a write habit for mathematics", "write with meaning not just short
facts and symbols", "add this as writing style for each project add it as md
file", "use at most b2/c1 plain english".

## Papers read

| Source (key, reference) | File | What its abstract/introduction does |
|---|---|---|
| EliahouFromentin2019 | Near-misses in Wilf's conjecture, Semigroup Forum 98, 285–298 (2019) | objects in words, then the question of Wilf in words, then "Here we construct ... and we show ..." |
| Eliahou2018 | Wilf's conjecture and Macaulay's theorem, JEMS 20 (2018) | semigroup notation fixed in one sentence; the conjecture stated, then the Macaulay method |
| DAnnaMoscariello2023 | Bounds for invariants of numerical semigroups and Wilf's conjecture, Math. Z. 304 (2023) | "Given ... Let n denote ... Wilf conjectured ... We provide bounds ... and use these bounds to prove ..." |
| Sammartano2012 | Numerical semigroups with large embedding dimension satisfy Wilf's conjecture | "We give an affirmative answer to Wilf's conjecture for ... where ν and m are respectively ..." |
| Bacher2026 | Families of Eliahou semigroups linked to Farey intervals | "We describe ... We compute ... and show ... We show ... This proves that ..." |
| Kaplan2012 | Counting numerical semigroups by genus ... | question first, then the exact count and the method |
| Delgado2020Survey | Conjecture of Wilf: a survey | the problem in words, then the connections between results |
| Eliahou2020 | A graph-theoretic approach to Wilf's conjecture | the graph model, then the matching bound |

## Habits observed (quoted)

- **Eliahou–Fromentin 2019**: "Let $S\subseteq\mathbb N$ be a numerical
  semigroup with multiplicity $m$, conductor $c$ and minimal generating set
  $P$. Let $L=S\cap[0,c)$ and $W(S)=|P||L|-c$. In 1978, Herbert Wilf asked
  whether $W(S)\ge0$ always holds, a question known as Wilf's conjecture and
  open since then. ... Here we construct infinite families of them ... and we
  show that the members of these families still satisfy Wilf's conjecture."
- **D'Anna–Moscariello 2023**: "Let $n$ denote the number of all representable
  non-negative integers less than $F$; Wilf conjectured that $F+1\le en$. We
  provide bounds for $g_1$ and for the type of the numerical semigroup $S$ in
  function of $e$ and $n$, and use these bounds to prove that $F+1\le qen$
  ... and $F+1\le en^2$."
- **Sammartano 2012**: "We give an affirmative answer to Wilf's conjecture for
  numerical semigroups satisfying $2\nu\ge m$, where $\nu$ and $m$ are
  respectively the embedding dimension and the multiplicity of a semigroup."
- **Bacher 2026**: "We describe new classes of numerical semigroups with a
  Farey interval as a crucial parameter. We compute their Eliahou number and
  show many cases in which it is negative ... This proves that Wilf's
  conjecture holds for conductor up to 200."

## Rules for this project

- **Abstract**: objects in words, the question of Wilf in words, Eliahou's
  $W_0$ and depth, "we prove the bound ...", the main formula, the cumulative
  algebra and Macaulay method in two sentences, the overlap bound and the
  enumeration, then the other results (families, examples, depth five). No
  `\ref`/`\eqref` to theorem numbers, no "First/Second/Third" lists, no
  sentence that is only a formula.
- **Level**: B2/C1 plain English; sentences at most 30 words; technical terms
  in `style/terms.txt`.
- **Meaning**: each sentence says what is claimed or why it follows from the
  previous one; connect with "To prove this", "The same inequality gives",
  "The same depth-four analysis yields", "Finally, we ask whether".
- **Introduction**: problem, known cases, $W_0$ and the two conjectures of
  Eliahou–Fromentin [12], what the paper proves in prose, proof idea, then the
  roadmap.
- **Proofs**: strategy sentence first; no "clearly" or "obviously".

## Checklist before a version bump

- [ ] Abstract follows the rules and names every main result in words.
- [ ] `tools/scripts/judge/abstract-sync.sh wilf-conjecture` passes.
- [ ] `check-english.py` passes on `paper/maths/wilf-conjecture/wilf-conjecture.tex`.
- [ ] `check-abstract-style.py` passes on the same file.
- [ ] `check-body-style.sh` does not raise its findings.
