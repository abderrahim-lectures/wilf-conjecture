# Farey exception progress: 12 profiles closed by orbit-indz duals (m2 artifacts, coordinator-verified)

**Provenance.** Member m2 of swarm `smxzs320m` (direction d2) generated
twelve exact cell-wise certificates for Farey-exception profiles but its
run ended before submitting a report. Its certificate files
(`certs/lp/*.json`), code copies (`typewindow.py`, `orbit_int.py`,
`h_farey.py`, `cert_orbit.py`) and input list (`data/remaining_after_m1.json`,
SHA `90a00044dfe8e875b23cf23c07d4f3b50a765785a226a3cec09210e207de819a`,
the 66-profile list of corrected-depth-6) were copied into this package;
the coordinator wrote the self-contained exact verifier `verify_m2.py`,
re-ran it, and recorded the result. No file in `paper/` or `ledger/` was
touched.

**Single reproduction command.**
```sh
python3 research/corrected-depth-7/farey_m2/verify_m2.py
```
Saved coordinator log: `research/corrected-depth-7/logs/coord_farey_m2_verify.log`.

## Result

**Twelve of the 66 remaining non-concentrated Farey exception profiles are
closed:** for every profile in the table below and every numerical semigroup
with that profile,
$$W_0(S)-\rho \ge H(q,n),$$
proved by exact rational dual certificates with full Farey-cell coverage and
exact lower bound $> H(q,n)-1$ on every cell (integrality of $W_0-\rho$).
Total exact cell records: **632**; global minimum exact LB
$-3996079743/623623 = -6407.845354\ldots$ at
$(q,n,p)=(9,8,(4,4,0^6))$, cell $(6/7,7/8)$ open (here
$H(9,8)=-6427$).

| q | n | profile p | H(q,n) | cells | worst exact LB |
|---:|---:|---|---:|---:|---:|
| 8 | 7 | `[3,4,0,0,0,0,0]` | -1709 | 36 | `-67160563/39600` |
| 8 | 7 | `[4,3,0,0,0,0,0]` | -1709 | 36 | `-1688` |
| 9 | 7 | `[5,2,0,0,0,0,0,0]` | -2996 | 44 | `-1162473042758048/389781644025` |
| 9 | 7 | `[6,1,0,0,0,0,0,0]` | -2996 | 44 | `-7996351836119/2697122252` |
| 9 | 8 | `[4,4,0,0,0,0,0,0]` | -6427 | 44 | `-3996079743/623623` |
| 9 | 8 | `[5,3,0,0,0,0,0,0]` | -6427 | 44 | `-6395` |
| 9 | 8 | `[6,2,0,0,0,0,0,0]` | -6427 | 44 | `-6387` |
| 9 | 8 | `[7,1,0,0,0,0,0,0]` | -6427 | 44 | `-6379` |
| 11 | 5 | `[1,3,1,0^7]` | -1075 | 64 | `-3272523834215869739/3260540968006350` |
| 11 | 5 | `[2,2,1,0^7]` | -1075 | 64 | `-84471070114242555422165188621/87980777718070189141470960` |
| 12 | 5 | `[3,1,1,0^8]` | -1367 | 84 | `-272520228049754942949939612728381/203103262369835782885960444800` |
| 12 | 5 | `[4,0,1,0^8]` | -1367 | 84 | `-116383339766428104851/87669771382280340` |

Closed counts by $(q,n)$: $(8,7):2$, $(9,7):2$, $(9,8):4$,
$(11,5):2$, $(12,5):2$.

The exact remaining open list after these closures has **54 profiles**
(`remaining_after_m2coord.json`, SHA-256
`9259bf053a508eb1eb7f8efdbca95520b1397403ed0a3849dedd9aec99d95bc4`):
by $(q,n)$:
q8: $(8,4):2,(8,5):2,(8,6):2,(8,7):2$;
q9: $(9,4):3,(9,5):4,(9,6):5,(9,7):4,(9,8):3$;
q10: $(10,4):3,(10,5):4$;
q11: $(11,4):3,(11,5):4$;
q12: $(12,3):2,(12,4):5,(12,5):6$.
Together with corrected-depth-6, 94 of the 148 exception profiles are now
resolved (35 earlier +41 m7 +6 m1 +12 here), or 59 of the 113 open after
corrected-depth-4; 54 remain open.

## Verification and model validity

`verify_m2.py` checks exactly (Python `int`/`fractions.Fraction` only):
membership of all 12 profiles in the 66-list; $H$ equals
`h_farey.H_cell(q,n)` exactly; complete unique coverage of the Farey cells
`typewindow.cells(q)` (36/44/64/84); for every cell record exact dual
feasibility $y\le0$, $A^Ty\le c$ on **all** coordinates of the model, exact
stored-LB equality, and $\mathrm{LB}>H(q,n)-1$; it emits the 54-profile
remaining list. Coordinator run: `12 profiles, 632 cell records, minLB
-3996079743/623623`, `PASSED`.

**Model validity (`orbit_int`).** The `typewindow.py` copy is verbatim from
the accepted corrected-depth-6 m7 package (SHA
`384ece09934123f193cf9571793546256239989b1cb882bde8e4d65f32b585ec`).
The orbit model is the exact symmetric slice of the accepted individual
active-multiset downward-closure relaxation `indz_lp` (corrected-depth-6
m7 certificates): if generators at the same level $u$ (there are $b_u$ of
them) are permuted, all `indz_lp` constraints are invariant (type offsets
permute; C1/C2 depend on the sum of generator offsets; downward closure
permutes indices; beta/Macaulay constraints depend only on size and level),
so averaging any feasible point over the product of symmetric groups
$\prod_u S_{b_u}$ gives a feasible point with all offsets at level $u$
equal to $X_u/b_u$ and all $z_{c,j}$ constant on each orbit $O$ of labeled
multisets. Setting $Y_{O,j}=|O|z_{O,j}$ maps these symmetric feasible
points exactly onto the constraint set of `orbit_int.build_orbit`
($Y_O\le|O|$; C1/C2 scaled by $|O|$ with $X_u/b_u$; downward closure
$Y_O-\sum (|O|/|O'|)Y_{O'}\le0$; $\beta\le\sum Y$; degree and Macaulay
rows on $\beta$; $X_u$ bounds). The objective depends only on $\beta$ and
is unchanged. Hence every dual certificate of `orbit_int` is a valid
lower bound for $W_0-\rho$. `verify_m2.py` re-checks every dual
inequality exactly without using m2's verifier function.
