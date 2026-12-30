"""Lean source paths, recorded paper entry modules and shared parsing rules."""
import re
from pathlib import Path

SITE_URL = "https://abderrahim-lectures.github.io/wilf-conjecture/"
REPOSITORY_URL = "https://github.com/abderrahim-lectures/wilf-conjecture"
WILF_IDEA = (
    "Wilf's conjecture asks whether every numerical semigroup satisfies "
    "W(S)=e(S)|L(S)|-c(S)>=0."
)
SOURCE_ROOTS = ("lean", "checks", "research", ".ultramath")
EXCLUDED_DIRS = {".git", ".lake"}
EXPECTED_MODULE_COUNT = 1451
EXPECTED_PAPER_COUNT = 33
EXPECTED_ITEM_COUNT = 1827
EXPECTED_NODE_COUNT = 1802
EXPECTED_LEAN_NODE_COUNT = 1543

REAL_LABEL_PREFIXES = {"thm", "lem", "prop", "cor", "def", "ex", "rem", "rec", "conj"}
RESULT_KINDS = {
    "theorem", "lemma", "proposition", "corollary", "definition",
    "example", "remark", "conjecture",
}
LABEL_RE = re.compile(
    r"(?<![A-Za-z0-9_])(?:thm|lem|prop|cor|def|ex|rem|rec|conj):[A-Za-z0-9_-]+"
)
KIND_START_RE = re.compile(
    r"^(?:Theorem|Lemma|Proposition|Corollary|Definition|Example|Remark|Conjecture)(?:\s|$)",
    re.I,
)
DECL_RE = re.compile(
    r"^\s*(?:@\[.*\]\s+)?(?:(?:private|protected|noncomputable|unsafe|partial|local|scoped)\s+)*"
    r"(?P<kind>theorem|lemma|def|abbrev|instance|example|structure|inductive|class|opaque|axiom|constant)\b"
    r"(?:\s+\([^)]*\))?\s*(?P<name>«[^»]+»|[\w'!?.]+)?"
)
IMPORT_RE = re.compile(r"^\s*import\s+([A-Za-z0-9_.]+)\s*(?:--.*)?$")
EXTERNAL_IMPORTS = ("Mathlib", "TauCeti", "Init", "Lean", "Std", "Batteries")

# Entry-module records from lean/README.md and the curated formalization-status
# mapping record. Exact lists use repo-relative paths and recorded globs.
PAPER_ENTRY_RECORDS = {
    "wilf-depth4-concentrated": {
        "exact": ["lean/NumericalSemigroup/Depth4Concentrated.lean"],
        "source": "lean/README.md",
    },
    "wilf-depth4-examples": {
        "exact": ["lean/NumericalSemigroup/EF43.lean"],
        "source": "lean/README.md",
    },
    "wilf-depth5": {
        "exact": ["lean/NumericalSemigroup/Depth5Formal.lean"],
        "source": "lean/README.md",
    },
    "wilf-n2": {
        "exact": ["lean/NumericalSemigroup/N2Paper4.lean"],
        "source": "lean/README.md",
    },
    "wilf-general-profiles": {
        "patterns": [
            "lean/NumericalSemigroup/Paper5*.lean",
            "lean/NumericalSemigroup/Q6*.lean",
            "lean/NumericalSemigroup/Q7*.lean",
            "lean/NumericalSemigroup/M3*.lean",
            "lean/NumericalSemigroup/M4*.lean",
            "lean/NumericalSemigroup/GeneralProfile*.lean",
            "lean/Q7Block_*.lean",
            "lean/Q7Assembly.lean",
            "lean/Q7Coverage.lean",
            "lean/Q7Checker.lean",
        ],
        "source": "lean/README.md",
    },
    "wilf-cross-domain-obstructions": {
        "patterns": [
            "lean/NumericalSemigroup/Paper28*.lean",
            "lean/Paper28Support/**/*.lean",
        ],
        "source": "lean/README.md, formalization-status.md",
    },
    "wilf-positioned-semigroups": {
        "exact": [
            f"lean/NumericalSemigroup/{name}.lean"
            for name in (
                "Paper29Core", "Paper29Positioned", "Paper29Ap", "Paper29Affine",
                "Paper29Families", "Paper29Finite", "Paper29Windows",
                "Paper29Statements", "Paper29TauCeti",
            )
        ],
        "source": "formalization-status.md",
    },
    "wilf-monomial-apery": {
        "patterns": ["lean/NumericalSemigroup/Paper30*.lean"],
        "source": "lean/README.md, formalization-status.md",
    },
    "wilf-universal-genus": {
        "exact": [
            f"lean/NumericalSemigroup/{name}.lean"
            for name in (
                "Paper31Core", "Paper31Bound", "Paper31Counterexample",
                "Paper31Census", "Paper31Families", "Paper31Frontier",
                "Paper31Measurements", "Paper31LP",
            )
        ],
        "source": "formalization-status.md",
    },
    "wilf-etame-matching": {
        "exact": [
            f"lean/NumericalSemigroup/{name}.lean"
            for name in (
                "Paper32Audit", "Paper32AuditDivset", "Paper32AuditDivsetDefs",
                "Paper32AuditMore", "Paper32BipFlow", "Paper32Bridge",
                "Paper32BridgeVM", "Paper32Capping", "Paper32Core",
                "Paper32Critical", "Paper32Divset", "Paper32DivsetData",
                "Paper32DivsetEasy", "Paper32EasyCore", "Paper32FamiliesAux",
                "Paper32FamiliesB", "Paper32FamiliesBase",
                "Paper32FamiliesCriteria", "Paper32FamiliesE3",
                "Paper32FamiliesMain", "Paper32FamiliesPseudo",
                "Paper32FamiliesQ2", "Paper32FamiliesSmall",
                "Paper32FamiliesSummary", "Paper32FamiliesTwoGen",
                "Paper32Graph", "Paper32GraphBridge", "Paper32GraphClass",
                "Paper32GraphDefs", "Paper32Kill", "Paper32KunzRealize",
                "Paper32Persistent", "Paper32Residue", "Paper32TypedLower",
                "Paper32TypedWall", "Paper32ValueCerts", "Paper32ValueDefs",
                "Paper32ValueWalls", "Paper32ValueWallsFinal",
            )
        ],
        "source": "lean/README.md",
    },
    "wilf-etame-rit-n3": {
        "exact": [
            f"lean/NumericalSemigroup/{name}.lean"
            for name in (
                "Paper33Base", "Paper33BookSemigroup", "Paper33Books",
                "Paper33C3Equality", "Paper33Corner", "Paper33CornerTwoPage",
                "Paper33Cylinders", "Paper33CylindersA", "Paper33CylindersB",
                "Paper33CylindersC", "Paper33CylindersD", "Paper33CylindersE",
                "Paper33CylindersFinal", "Paper33Equality",
                "Paper33FiniteClaims", "Paper33FiniteClaims2",
                "Paper33FiniteClaims3", "Paper33FiniteDefs", "Paper33FivePow",
                "Paper33FourthCoreBox", "Paper33FourthCoreDefs",
                "Paper33FourthCoreFinal", "Paper33FourthCoreMoments",
                "Paper33FourthCorePell", "Paper33FourthCoreSimplex",
                "Paper33LB2", "Paper33LB2Dilation", "Paper33LB2Theorem",
                "Paper33MarginExact", "Paper33MinimalAndWindow", "Paper33PFam",
                "Paper33PFamMatching", "Paper33Reduction",
                "Paper33SimplexMinkowski", "Paper33SimplexRitm",
                "Paper33SimplexRitmFinal", "Paper33SimplexVolume",
                "Paper33TwoD", "Paper33TwoDArith", "Paper33TwoDBase",
                "Paper33TwoDCor", "Paper33TwoDDilation", "Paper33TwoDL2",
                "Paper33TwoDMatching", "Paper33TwoDMatchingPrep",
                "Paper33TwoDRowMatch", "Paper33TwoDStrong", "Paper33Wild",
                "Paper33WildFamily", "Paper33WildFamilyFinal",
                "Paper33WitnessClaims", "Paper33Yd",
            )
        ],
        "source": "lean/README.md",
    },
    "wilf-corrected-concentrated-bound": {
        "exact": [
            f"lean/NumericalSemigroup/{name}.lean"
            for name in (
                "Paper6Audit", "Paper6Bacher", "Paper6BacherWitnesses",
                "Paper6Constraints", "Paper6ConstraintsRem",
                "Paper6ConstraintsRS", "Paper6ConstraintsRSG",
                "Paper6ConstraintsS1", "Paper6ConstraintsSC", "Paper6Corrected",
                "Paper6Depth8", "Paper6Labels", "Paper6Q8BigM",
                "Paper6Q8BigM2", "Paper6Q8BigM3", "Paper6Q8Bridge",
                "Paper6Q8CellBridge", "Paper6Q8Cells", "Paper6Q8Coverage",
                "Paper6Q8Feasible", "Paper6Q8Final", "Paper6Q8LP",
                "Paper6Q8Model", "Paper6Q8Reduction", "Paper6Q8Strata",
                "Paper6Q8Types", "Paper6StrongFail", "Paper6StrongFail14",
                "BacherCore", "BacherCount", "BacherLevels", "BacherSemigroup",
            )
        ],
        "source": "lean/README.md",
    },
    "wilf-near-miss-truncation": {
        "exact": [
            f"lean/NumericalSemigroup/{name}.lean"
            for name in (
                "Paper7Core", "Paper7Identities", "Paper7Truncation",
                "Paper7GapJ",
            )
        ],
        "source": "lean/README.md",
    },
    "wilf-corrected-general-profiles": {
        "exact": [
            f"lean/NumericalSemigroup/{name}.lean"
            for name in (
                "Paper8Band", "Paper8Depth9", "Paper8Equality", "Paper8Free",
                "Paper8FreeCor", "Paper8Generated", "Paper8Q12Data",
                "Paper8Q12Dq", "Paper8Q12DqChunks", "Paper8Q12L",
                "Paper8Q12Lookup", "Paper8Q12Rho3074", "Paper8Q12Small",
                "Paper8Q20Rho278", "Paper8Q9Bridge", "Paper8Q9LP",
                "Paper8Q9Semantic", "Paper8Recalled", "Paper8Sharp",
                "Paper8Witnesses",
            )
        ],
        "source": "lean/README.md",
    },
    "wilf-topheavy-sparse": {
        "exact": [
            f"lean/NumericalSemigroup/{name}.lean"
            for name in (
                "Paper9BlockConstruction", "Paper9BlockInvariants",
                "Paper9BlockLayers", "Paper9BlockMoments", "Paper9Bottleneck",
                "Paper9Capacity", "Paper9Core", "Paper9Criterion",
                "Paper9Deficit", "Paper9Depth4", "Paper9Depth4Bridge",
                "Paper9Inequality", "Paper9LevelPair", "Paper9LevelPair2",
                "Paper9Mixed", "Paper9ProfileBottleneck", "Paper9Profiles",
                "Paper9Sparse", "Paper9SparseBridge", "Paper9SparseCert",
                "Paper9SparseConsequence", "Paper9TwoBlockFamily",
                "Paper9TwoBlockPositivity", "Paper9Window", "Paper9Witness",
                "Paper9WitnessData",
            )
        ],
        "source": "lean/README.md",
    },
    "wilf-depth4-regionb": {
        "exact": [
            f"lean/NumericalSemigroup/{name}.lean"
            for name in (
                "Paper10Apersummand", "Paper10Boxes", "Paper10Bridge",
                "Paper10CleanAssembly", "Paper10CleanBridge",
                "Paper10CleanInv", "Paper10CleanInvariants", "Paper10CleanK2",
                "Paper10CleanRegion", "Paper10CleanSharp",
                "Paper10CleanSharpCore", "Paper10CleanStrata", "Paper10Core",
                "Paper10Identities", "Paper10IntervalGap",
                "Paper10IntervalGapCore", "Paper10IntervalGapZero",
                "Paper10K3", "Paper10K4", "Paper10K4WitnessData",
                "Paper10K4Witnesses", "Paper10K5Arithmetic", "Paper10K5Clean",
                "Paper10K5Data_m108_15_33", "Paper10K5Data_m116_15_34",
                "Paper10K5Data_m144_15_35", "Paper10K5Data_m89_15_31",
                "Paper10K5Data_m98_14_30", "Paper10K5Data_m98_15_32",
                "Paper10K5Region", "Paper10K5Sem_m108_15_33",
                "Paper10K5Sem_m116_15_34", "Paper10K5Sem_m144_15_35",
                "Paper10K5Sem_m89_15_31", "Paper10K5Sem_m98_14_30",
                "Paper10K5Sem_m98_15_32", "Paper10K5WitnessCommon",
                "Paper10K5Witnesses", "Paper10N3Assembly", "Paper10N3Complete",
                "Paper10Naive", "Paper10NaiveAssembly",
                "Paper10NaiveWitnessData", "Paper10Profile120",
                "Paper10Profile120Core", "Paper10Profile120Witnesses",
                "Paper10Profile210", "Paper10Q2", "Paper10RegionB",
                "Paper10Theorems",
            )
        ],
        "source": "lean/README.md",
    },
    "wilf-strict-band-sparse": {
        "exact": [
            f"lean/NumericalSemigroup/{name}.lean"
            for name in (
                "Paper11Arithmetic", "Paper11BandMin", "Paper11BandMinStrict",
                "Paper11Boolean", "Paper11Concentrated", "Paper11Core",
                "Paper11FullMac", "Paper11FullMacAssembly",
                "Paper11FullMacBounds", "Paper11FullMacLayerCake",
                "Paper11LP", "Paper11LPCore", "Paper11LPResidualReduced",
                "Paper11LPSemantic", "Paper11Remarks", "Paper11Residual",
                "Paper11ResidualReduced", "Paper11Restriction", "Paper11Sparse2",
                "Paper11Strict", "Paper11TopLayer",
            )
        ],
        "source": "lean/README.md",
    },
    "wilf-sparse-q40": {
        "exact": [
            f"lean/NumericalSemigroup/{name}.lean"
            for name in (
                "Paper13Case1", "Paper13Case2", "Paper13Core", "Paper13DP",
                "Paper13Families", "Paper13Finite", "Paper13Residue", "Paper13Sparse",
            )
        ],
        "source": "lean/README.md",
    },
    "wilf-general-q4": {
        "exact": [
            f"lean/NumericalSemigroup/{name}.lean"
            for name in (
                "Paper14Concentrated", "Paper14Core", "Paper14Hilbert",
                "Paper14Macaulay", "Paper14PaperRoute",
            )
        ],
        "source": "lean/README.md",
    },
    "wilf-topheavy-boundary": {
        "exact": [
            f"lean/NumericalSemigroup/{name}.lean"
            for name in (
                "Paper15", "Paper15Additive", "Paper15AdditiveBounds", "Paper15AdditiveExclude", "Paper15AdditiveSemantics", "Paper15Admissibility",
                "Paper15Capacity", "Paper15ClassificationBridges", "Paper15ConcentratedAll", "Paper15ConcentratedLemmas", "Paper15Conditions", "Paper15Const3",
                "Paper15Const3Construction", "Paper15Core", "Paper15Direct", "Paper15Finite", "Paper15Formal", "Paper15Freezing",
                "Paper15Frontier", "Paper15Frontier710", "Paper15FrontierCapacity", "Paper15FrontierTheorems", "Paper15GeneralKReduction", "Paper15Golomb",
                "Paper15K4NoNearMiss", "Paper15K4OffsetCounterexample", "Paper15K4Witness", "Paper15K4WitnessData", "Paper15K7Translation", "Paper15K9Reduction",
                "Paper15LP", "Paper15LPArithmetic", "Paper15LPBridges", "Paper15LPFamily", "Paper15LPFamilyFeasible", "Paper15LPFeasible",
                "Paper15LPSemantic", "Paper15Level3Capacity", "Paper15Nonreal", "Paper15Obstruction", "Paper15Perfect", "Paper15PerfectBasis",
                "Paper15Recalled", "Paper15Rows", "Paper15Saturation", "Paper15Search", "Paper15SharpCap", "Paper15SigmaLP",
                "Paper15Signatures", "Paper15TopLevel", "Paper15Translation", "Paper15TruncChain", "Paper15TypeCapacity", "Paper15TypeIBridge",
                "Paper15TypeICombinatorics", "Paper15TypeICore", "Paper15TypeIGreedy", "Paper15TypeITripleBound", "Paper15TypeIWindow", "Paper15Uniform",
                "Paper15WallBridges", "Paper15WallsAudit", "Paper15WeakConstruction", "Paper15Wneg", "Paper15WnegHigh",
            )
        ],
        "source": "lean/README.md",
    },
    "wilf-homology-resolutions": {
        "exact": [
            f"lean/NumericalSemigroup/{name}.lean"
            for name in (
                "Paper17CMExtra", "Paper17CMFamily", "Paper17Cone", "Paper17Core", "Paper17D8",
                "Paper17Dup", "Paper17EF", "Paper17Hilbert", "Paper17Identities", "Paper17M1",
                "Paper17M8", "Paper17Q2", "Paper17Remaining", "Paper17TangentCone", "Paper17Tgee",
                "Paper17TwoGen",
            )
        ],
        "source": "lean/README.md",
    },
    "wilf-apery-realisability": {
        "exact": [
            f"lean/NumericalSemigroup/{name}.lean"
            for name in (
                "Paper18AperyConstruct", "Paper18CarryCore", "Paper18Cells51", "Paper18Collision", "Paper18Combinatorics",
                "Paper18Core", "Paper18FamilyInjectivity", "Paper18Farey", "Paper18Identities", "Paper18Kneser",
                "Paper18Open", "Paper18Q6", "Paper18Q6Witnesses", "Paper18Screens", "Paper18Signature",
                "Paper18Small", "Paper18StrongOffsets", "Paper18Sumset", "Paper18Support12Finite", "Paper18SupportN3",
                "Paper18Topfill", "Paper18TypeII", "Paper18Wrappers", "Paper18Wrappers2",
            )
        ],
        "source": "lean/README.md",
    },
    "wilf-graph-type": {
        "exact": [
            f"lean/NumericalSemigroup/{name}.lean"
            for name in (
                "Paper19Basic", "Paper19Core", "Paper19Errata", "Paper19GraphStructure", "Paper19Open1",
                "Paper19Open2", "Paper19Ordered", "Paper19OrderedBase", "Paper19PFBound", "Paper19Sec9Concrete",
                "Paper19Section2", "Paper19Section4", "Paper19Section45M3", "Paper19Section6M2", "Paper19Slack",
                "Paper19StrictType", "Paper19Sumset", "Paper19SumsetLabels", "Paper19TopRun", "Paper19TreeDynamics",
                "Paper19TypeBound",
            )
        ],
        "source": "lean/README.md",
    },
    "wilf-completion-frontier": {
        "exact": [
            f"lean/NumericalSemigroup/{name}.lean"
            for name in (
                "Paper20Core", "Paper20Dominance", "Paper20Errata", "Paper20Mid", "Paper20Nonreal",
                "Paper20PQ1", "Paper20Recalled", "Paper20Statements",
            )
        ],
        "source": "lean/README.md",
    },
    "wilf-counterexample-obstructions": {
        "exact": [
            f"lean/NumericalSemigroup/{name}.lean"
            for name in (
                "Paper21AE2G", "Paper21Carry", "Paper21Concentrated", "Paper21Core",
                "Paper21Duality", "Paper21KLE", "Paper21LSG", "Paper21M2Algebra",
                "Paper21M2Partner", "Paper21PQ1", "Paper21Recalled", "Paper21Sparse",
            )
        ],
        "source": "lean/README.md",
    },
    "wilf-apery-incidence-algebra": {
        "exact": [
            f"lean/NumericalSemigroup/{name}.lean"
            for name in (
                "Paper16Bridge", "Paper16ChainComplex", "Paper16Core", "Paper16DepthTwoDict", "Paper16DepthTwoGeneral", "Paper16DepthTwoLabels",
                "Paper16Factorization", "Paper16FamilyLabels", "Paper16FamilyLabels2", "Paper16General", "Paper16GraphBounds", "Paper16GraphLabels",
                "Paper16GraphSimple", "Paper16Hall", "Paper16HeightLabel", "Paper16HeightTwo", "Paper16HeightTwoGeneral", "Paper16Labels",
                "Paper16LinearBoundDepthTwo", "Paper16M1Adjoined", "Paper16M1FinitePoset", "Paper16M2AperyHilbert", "Paper16M2AperyMatrix", "Paper16M2AperyMobius",
                "Paper16M2AperyPoset", "Paper16M2IncidenceOrderIso", "Paper16M3EliahouGraph", "Paper16M3IndexCounting", "Paper16M3SchurPair", "Paper16M3TypeOne",
                "Paper16M4AperyPoset", "Paper16M4Chain", "Paper16M4DepthTwoCore", "Paper16M4DepthTwoMobius", "Paper16M4DepthTwoNS", "Paper16M4DepthTwoW0",
                "Paper16M4Family", "Paper16M4FamilyCount", "Paper16M4Witnesses", "Paper16M5AperyMoments", "Paper16M5Convexity", "Paper16M5Counterexamples",
                "Paper16M5Gaps", "Paper16M5MomentExpansion", "Paper16M5Moments", "Paper16M5MuBound", "Paper16M5VerticesBase", "Paper16M6ConstantTerm",
                "Paper16M6Depth3", "Paper16M6N2", "Paper16M6Nonmonotone", "Paper16M6Q3Counterexample", "Paper16M6Unitary", "Paper16M7CycleRankRefuted",
                "Paper16M7Grow", "Paper16M7MobiusSequence", "Paper16M7Realisability", "Paper16M7Unbounded", "Paper16M8Finite", "Paper16Marashdeh",
                "Paper16Maximal", "Paper16Minimal", "Paper16MobiusCore", "Paper16MomentLabels", "Paper16MuBoundLabel", "Paper16Poset",
                "Paper16QEquiv", "Paper16QuadraticRank", "Paper16RealPosetTables", "Paper16RealPosets", "Paper16Recalled", "Paper16Sec6",
                "Paper16SmallExtras", "Paper16Structure", "Paper16TwoGen", "Paper16TwoGenRank", "Paper16TwoGenRankGeneral", "Paper16Vertices",
                "Paper16W2FaceGradedVertices",
            )
        ],
        "source": "lean/README.md",
    },
    "wilf-depth10-threshold": {
        "exact": [
            f"lean/NumericalSemigroup/{name}.lean"
            for name in (
                "Paper12AllQ", "Paper12BoolAsympEstimate", "Paper12BoolAsymptotics", "Paper12BoolBoundary",
                "Paper12BoolBridge", "Paper12BoolClass", "Paper12BoolClassA", "Paper12BoolData",
                "Paper12BoolMaxM", "Paper12BoolMaxW", "Paper12BoolPackage", "Paper12BoolSmallN",
                "Paper12BoolSmallN4", "Paper12BoolSmallNUncond", "Paper12BoolT", "Paper12BoolTable",
                "Paper12BoolTableData", "Paper12BoolTableFinal", "Paper12BoolThreshold", "Paper12Boolean",
                "Paper12Boundary", "Paper12BoundaryGapB", "Paper12BoundaryII", "Paper12Cap",
                "Paper12Chain", "Paper12Core", "Paper12Deep", "Paper12DeepSound",
                "Paper12Depth1012", "Paper12Depth1315", "Paper12Farey", "Paper12HighLevel",
                "Paper12Margin", "Paper12MarginLiteral", "Paper12Profile", "Paper12Recalled",
                "Paper12Rhobound", "Paper12RhoboundCombined", "Paper12RhoboundII", "Paper12SupportCore",
                "Paper12SupportFarey", "Paper12SupportMinima", "Paper12SupportRecycledWitnesses",
                "Paper12SupportWitnesses", "Paper12ThresholdCompact", "Paper12ThresholdData", "Paper12TopLayer",
                "Paper12TypeWindow", "Paper12Window",
            )
        ],
        "source": "lean/README.md",
    },
}


def published_lean_files(repo):
    """Return sorted repo-relative lean paths in the published source set."""
    root = Path(repo)
    files = []
    for top in SOURCE_ROOTS:
        base = root / top
        if not base.exists():
            continue
        for path in base.rglob("*.lean"):
            parts = set(path.relative_to(root).parts)
            if parts & EXCLUDED_DIRS:
                continue
            files.append(path.relative_to(root).as_posix())
    return sorted(files)


def recorded_entries(repo, slug):
    """Expand one paper's recorded entry modules, or None when no record exists."""
    record = PAPER_ENTRY_RECORDS.get(slug)
    if record is None:
        return None
    root = Path(repo)
    entries = set(record.get("exact", []))
    for pattern in record.get("patterns", []):
        entries.update(path.relative_to(root).as_posix() for path in root.glob(pattern))
    return sorted(entries)


def paper_display_name(slug):
    return slug.replace("-", " ").title()
