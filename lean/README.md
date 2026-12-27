# Lean library for Wilf's conjecture

This directory holds the Lean 4 library `NumericalSemigroup` that formalizes the definitions and the finite and algebraic steps of the series. It builds with Lean v4.37.0, Mathlib v4.37.0 and TauCeti v4.37.0; the pins are in `lakefile.toml`, `lean-toolchain` and `lake-manifest.json`. The standalone native Lean checks (no Mathlib) are under `lean/native/`.

## Build

```
cd lean
lake exe cache get   # downloads the Mathlib oleans for v4.37.0
ulimit -s unlimited  # recommended for the large Depth5Formal.lean file
lake build
```

The default target `NumericalSemigroup` imports every module in `NumericalSemigroup.lean`, including the `MacaulayReal/` files. A fresh `lake build` compiles the library and the imported paper modules from source with Lean v4.37.0.

## Files

- `NumericalSemigroup.lean`: the root module; it imports the base library and the formalized paper modules that are part of the default target.
- `NumericalSemigroup/*.lean`: the base library, including the `MacaulayReal/` directory, `Kunz.lean` and `K9Reduction.lean` (the K = 9 non-forced reduction lemmas of Paper 15).
- `NumericalSemigroup/Kunz.lean`: Kunz coordinates built on TauCeti's `aperySet` and `IsNumericalSemigroup`: `aperyElem_eq`, `mem_iff_kunz_le` (reconstruction), `kunz_zero`, `one_le_kunz`, the two Kunz inequalities `kunz_add_le` and `kunz_add_carry`, and `kunz_injective`.
- Formalized paper modules, all under `NumericalSemigroup/`:
  - Paper 1 `wilf-depth4-concentrated`: `Depth4Concentrated.lean`.
  - Paper 2 `wilf-depth4-examples`: `EF43.lean`.
  - Paper 3 `wilf-depth5`: `Depth5Formal.lean`.
  - Paper 4 `wilf-n2`: `N2Paper4.lean`.
  - Paper 5 `wilf-general-profiles`: `Paper5*.lean`, `Q6*.lean`, `Q7*.lean`, `M3*.lean`, `M4*.lean`, and the auxiliary `GeneralProfile*.lean` modules. The generated arrays `Q7Block_000.lean` to `Q7Block_335.lean`, `Q7Assembly.lean`, `Q7Coverage.lean` and `Q7Checker.lean` sit at this directory's top level (`lean/`).
  - Paper 28 `wilf-cross-domain-obstructions`: `Paper28*.lean`.
  - Paper 29 `wilf-positioned-semigroups`: `Paper29*.lean`.
  - Paper 30 `wilf-monomial-apery`: `Paper30*.lean`.
  - Paper 31 `wilf-universal-genus`: `Paper30Census*.lean` dependencies and `Paper31*.lean`.
  - Paper 32 `wilf-etame-matching`: 39 root modules `Paper32*.lean`, namely `Paper32Audit`, `Paper32AuditDivset`, `Paper32AuditDivsetDefs`, `Paper32AuditMore`, `Paper32BipFlow`, `Paper32Bridge`, `Paper32BridgeVM`, `Paper32Capping`, `Paper32Core`, `Paper32Critical`, `Paper32Divset`, `Paper32DivsetData`, `Paper32DivsetEasy`, `Paper32EasyCore`, `Paper32FamiliesAux`, `Paper32FamiliesB`, `Paper32FamiliesBase`, `Paper32FamiliesCriteria`, `Paper32FamiliesE3`, `Paper32FamiliesMain`, `Paper32FamiliesPseudo`, `Paper32FamiliesQ2`, `Paper32FamiliesSmall`, `Paper32FamiliesSummary`, `Paper32FamiliesTwoGen`, `Paper32Graph`, `Paper32GraphBridge`, `Paper32GraphClass`, `Paper32GraphDefs`, `Paper32Kill`, `Paper32KunzRealize`, `Paper32Persistent`, `Paper32Residue`, `Paper32TypedLower`, `Paper32TypedWall`, `Paper32ValueCerts`, `Paper32ValueDefs`, `Paper32ValueWalls` and `Paper32ValueWallsFinal`.
  - Paper 33 `wilf-etame-rit-n3`: 52 root modules `Paper33*.lean`, namely `Paper33Base`, `Paper33BookSemigroup`, `Paper33Books`, `Paper33C3Equality`, `Paper33Corner`, `Paper33CornerTwoPage`, `Paper33Cylinders`, `Paper33CylindersA`, `Paper33CylindersB`, `Paper33CylindersC`, `Paper33CylindersD`, `Paper33CylindersE`, `Paper33CylindersFinal`, `Paper33Equality`, `Paper33FiniteClaims`, `Paper33FiniteClaims2`, `Paper33FiniteClaims3`, `Paper33FiniteDefs`, `Paper33FivePow`, `Paper33FourthCoreBox`, `Paper33FourthCoreDefs`, `Paper33FourthCoreFinal`, `Paper33FourthCoreMoments`, `Paper33FourthCorePell`, `Paper33FourthCoreSimplex`, `Paper33LB2`, `Paper33LB2Dilation`, `Paper33LB2Theorem`, `Paper33MarginExact`, `Paper33MinimalAndWindow`, `Paper33PFam`, `Paper33PFamMatching`, `Paper33Reduction`, `Paper33SimplexMinkowski`, `Paper33SimplexRitm`, `Paper33SimplexRitmFinal`, `Paper33SimplexVolume`, `Paper33TwoD`, `Paper33TwoDArith`, `Paper33TwoDBase`, `Paper33TwoDCor`, `Paper33TwoDDilation`, `Paper33TwoDL2`, `Paper33TwoDMatching`, `Paper33TwoDMatchingPrep`, `Paper33TwoDRowMatch`, `Paper33TwoDStrong`, `Paper33Wild`, `Paper33WildFamily`, `Paper33WildFamilyFinal`, `Paper33WitnessClaims` and `Paper33Yd`.
  - Paper 6 `wilf-corrected-concentrated-bound`: 32 root modules, 28 `Paper6*.lean` (`Paper6Audit`, `Paper6Bacher`, `Paper6BacherWitnesses`, `Paper6Constraints`, `Paper6ConstraintsRem`, `Paper6ConstraintsRS`, `Paper6ConstraintsRSG`, `Paper6ConstraintsS1`, `Paper6ConstraintsSC`, `Paper6Corrected`, `Paper6Depth8`, `Paper6Labels`, `Paper6Q8BigM`, `Paper6Q8BigM2`, `Paper6Q8BigM3`, `Paper6Q8Bridge`, `Paper6Q8CellBridge`, `Paper6Q8Cells`, `Paper6Q8Coverage`, `Paper6Q8Feasible`, `Paper6Q8Final`, `Paper6Q8LP`, `Paper6Q8Model`, `Paper6Q8Reduction`, `Paper6Q8Strata`, `Paper6Q8Types`, `Paper6StrongFail`, `Paper6StrongFail14`) and four `Bacher*` helpers (`BacherCore`, `BacherCount`, `BacherLevels`, `BacherSemigroup`).
  - Paper 7 `wilf-near-miss-truncation`: `Paper7Core.lean`, `Paper7Identities.lean`, `Paper7Truncation.lean` and `Paper7GapJ.lean`.
  - Paper 8 `wilf-corrected-general-profiles`: 20 root modules `Paper8*.lean`, namely `Paper8Band`, `Paper8Depth9`, `Paper8Equality`, `Paper8Free`, `Paper8FreeCor`, `Paper8Generated`, `Paper8Q12Data`, `Paper8Q12Dq`, `Paper8Q12DqChunks`, `Paper8Q12L`, `Paper8Q12Lookup`, `Paper8Q12Rho3074`, `Paper8Q12Small`, `Paper8Q20Rho278`, `Paper8Q9Bridge`, `Paper8Q9LP`, `Paper8Q9Semantic`, `Paper8Recalled`, `Paper8Sharp` and `Paper8Witnesses`.
  - Paper 9 `wilf-topheavy-sparse`: 26 root modules `Paper9*.lean`, namely `Paper9BlockConstruction`, `Paper9BlockInvariants`, `Paper9BlockLayers`, `Paper9BlockMoments`, `Paper9Bottleneck`, `Paper9Capacity`, `Paper9Core`, `Paper9Criterion`, `Paper9Deficit`, `Paper9Depth4`, `Paper9Depth4Bridge`, `Paper9Inequality`, `Paper9LevelPair`, `Paper9LevelPair2`, `Paper9Mixed`, `Paper9ProfileBottleneck`, `Paper9Profiles`, `Paper9Sparse`, `Paper9SparseBridge`, `Paper9SparseCert`, `Paper9SparseConsequence`, `Paper9TwoBlockFamily`, `Paper9TwoBlockPositivity`, `Paper9Window`, `Paper9Witness` and `Paper9WitnessData`.
  - Standalone `NSFormal` API (Formalization III): `NumericalSemigroup/NSFormal/{Core,Basic,Levels,Identities,AperyKunz,Duality,Gap,SpecialCases}.lean`; `SpecialCases.lean` carries 18 public theorems on the standalone API.
- `CheckAxioms.lean`, `CheckAxiomsFull.lean`, `CheckGeneralQ4.lean`: axiom checks for named theorems.
- Lean certificate files cited in `axiom-path.json` under `research/` and `.ultramath/` are kept at the cited paths in the repository root. These standalone files are an archive, not part of the `lake build`. The Lean band-table files cited by Paper 11 are in this archive, not in the library.

Paper 32 `wilf-etame-matching` is formalized completely: the 39 root modules above compile with the OMM system Lean 4.37.0, with 3,734 declarations (3,017 theorems) covering all 47 paper labels (35 own theorem/proposition/corollary and 12 supporting lemmas). The one reproduction command in the OMM formalization project is `bash research/formalization-paper32/verify.sh`.

Paper 33 `wilf-etame-rit-n3` (v4) is formalized completely: the 52 root modules above compile with the OMM system Lean 4.37.0, with 4,884 declarations (4,173 theorems) covering all 61 paper labels (49 own theorem/proposition/corollary and 12 supporting lemmas). 23 own labels and the lemmas are unconditional, 25 own labels are conditional only on explicit finite-bridge hypotheses checked by exact Python scripts, and `prop:reduction` is conditional on the recalled `TwoVarRITOnP3`. The one reproduction command in the OMM formalization project is `bash research/formalization-paper33/verify.sh`.

Paper 6 `wilf-corrected-concentrated-bound` (v3) is formalized completely: the 32 root modules above compile with the OMM system Lean 4.37.0, with 1,959 declarations covering all 12 paper labels (2 theorems, 2 propositions and 8 lemmas). Ten labels are unconditional (`lem:concentrated`, `lem:gap`, `thm:corrected`, `lem:ckpm`, `lem:s1`, `lem:rs`, `lem:rsg`, `lem:sc`, `prop:ordinaryfail` and `prop:strongfail`, which includes the structural `(14,4)` strong-failure witness in `Paper6StrongFail14`). Two labels are conditional only on the explicit finite-bridge predicate `Paper6Q8.Q8LPCertificate`, which the exact rational verifier `verify_q8lp.py` checks (`lem:q8lp` and `thm:depth8`). The one reproduction command in the OMM formalization project is `bash research/formalization-paper6/verify.sh`.

Paper 7 `wilf-near-miss-truncation` (v2) has declarations for all 15 paper labels in four root modules. Eleven own labels and three recalled results are unconditional. The `thm:topheavy` declaration takes the cited depth-three bound `RecQ3W0Nonneg` as an explicit hypothesis. The modules contain 215 constants. The OMM reproduction command is `bash research/formalization-paper7/verify.sh`.

Paper 8 `wilf-corrected-general-profiles` (v2) is formalized completely: the 20 root modules above compile with the OMM system Lean 4.37.0, with 1,094 declarations covering all 27 paper labels (12 own results and 15 recalled wrappers). Twenty-one labels are unconditional with the recorded range qualifications, and six retain explicit certificate or recalled inputs. Both exact q=9 checkers pass 150,656 cases. The OMM reproduction command is `bash research/formalization-paper8/verify.sh`.

Paper 9 `wilf-topheavy-sparse` (v2) is formalized completely: the 26 root modules above compile with the OMM system Lean 4.37.0, with 2,208 declarations and 95 explicit axiom targets covering all 33 paper labels (23 own results and 10 recalled wrappers) plus the compact witness `ex:witness`. Twenty-one own labels are unconditional. `thm:sparse` and `cor:sparseconsequence` take the explicit finite predicate `SparseFiniteCheck` checked by `verify_sparse9.py`, and `thm:mixed`/`cor:mixedinv` and `thm:twoblock`/`cor:twoblockinv` take the explicit raw finite-set hypotheses `MixedInput` and `TwoBlockInput`. The OMM reproduction command is `bash research/formalization-paper9/verify.sh`.

The paper modules listed above are root files: each is compiled directly by its formalization verifier in the OMM project (`bash research/formalization-paper<N>/verify.sh`), and only `Depth4Concentrated`, `Depth5Formal` and `N2Paper4` are imported by `NumericalSemigroup.lean`. This keeps the default `lake build` bounded while every module of every completed formalization is published.

## Reading the proofs

The axiom checks report only `propext`, `Classical.choice` and `Quot.sound`; no declaration depends on `sorryAx`.

The library was written for Lean v4.35.0 and has been ported forward to v4.37.0. The port changes: carriers are written `{n | ...}` because `Set` is a structure from Mathlib v4.36.0; the case name of `Nat.strong_induction_on` is `ind`; `Finsupp.finset_sum_apply` becomes `Finset.sum_apply'`; in `ValueBand.lean` the condition of `Finsupp.single_apply` is written in the Mathlib v4.37.0 argument order; `high_rho_H_pos` has a heartbeat budget; and one set argument in `MvPolynomialMacaulay.lean` is explicit.
