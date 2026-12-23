# Theorem-to-report mapping

Source of the statements: `research/topheavy-beyond-7/D6/REPORT.md` §3.1–3.3
(Lemmas 1–3 of the K=9 nonforced `p4=0` reduction).  Formalisation:
`src/K9Reduction.lean`, namespace `TopHeavy.K9`.

Let `Δ : Finset ℕ` with `Δ.card = 9`, every `x ∈ Δ` satisfying `1 ≤ x < τ`,
`m = τ + ρ`, `T = 2τ + ρ`.  In Lean all sums are natural numbers; the
identifications with D6's integer sets are exact because every `x ∈ Δ` is
positive.

| D6 object / statement | Lean declaration |
|---|---|
| pair sums `D₂`, pair multiplicity, `D₂_low = D₂∩[1,τ)` | `D2`, `pairMult`, `D2low` |
| `α₂=|D₂_low\Δ|`, `|D₂_low∩Δ|`, `coll=45−|D₂|` | `alpha2`, `inDlow`, `coll` |
| `D₂_high = D₂∩[τ,T)`, `badHigh`, `U`, `g=α₂+U`, `loss=45−g` | `D2high`, `badHigh`, `Ucount`, `gcount`, `loss` |
| `LP` = number of pair multisets with sum `< τ` | `LP` |
| distinct triple sums `D₃`, `D₃_low`, `V=|D₃_low\(Δ∪D₂_low)|` | `D3`, `D3low`, `Vcount` |
| `W_aux` exact carry-corrected set count | `Waux` |
| exact pair-loss identity `loss=coll+inD_low+badHigh` | `loss_eq` |
| **Lemma 1**: `α₂ ≤ LP ≤ α₂+loss` | `lemma1` |
| **Lemma 2 (D3gen)**: for `V≥1`, `W_aux ≤ 165−C(m_up+2,3)−V+min(C(m_up+2,3),max(0,T−3b₀))`, `m_up=max(0,9−α₂−loss)`, `b₀=⌊2τ/3⌋+1` | `lemma2` (subtraction-free additive form `W_aux+C+V ≤ 165+min(C,(2τ+ρ)−3b₀)`; equivalent because `C+V≤165` under `V≥1`) |
| **Lemma 3** (range): `W_aux ≤ max(0,min(T−1,3τ−6)−max(τ,3e₁)+1)` | `lemma3_range` (under `τ−1∉Δ`; `Nat` truncated subtraction is exactly `max(0,·)`) |
| **Lemma 3** (`e₁` bounds): `e₁≥⌈τ/2⌉` if `A=0`, and `e₁≥max(1,10−A)` with `A=α₂+loss` | `lemma3_e1_bounds` |
| **Lemma 3** combined consequent with `e₁^min` | `lemma3` (under `τ−1∉Δ`) and `lemma3_full` (under the full D6 conductor condition `τ−1∉Δ∪D₂∪D₃`) |

All six main declarations are checked by `lean` with only the standard
axioms `[propext, Classical.choice, Quot.sound]` (`#print axioms` at the end
of `src/K9Reduction.lean`).
