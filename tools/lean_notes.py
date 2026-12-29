"""Plain-language readings of Lean source lines, without inferred proof claims."""
import re

DECLARATION = re.compile(
    r"^(?:@\[.*\]\s+)?(?:(?:private|protected|noncomputable|unsafe|partial|local|scoped)\s+)*"
    r"(?:theorem|lemma|def|abbrev|instance|example|structure|inductive|class|opaque|axiom|constant)\b"
)
READINGS = (
    ("by_contra", "Start a proof by contradiction."),
    ("by_cases", "Split on whether this proposition holds."),
    ("constructor", "Break the goal into its inductive parts."),
    ("fconstructor", "Apply a constructor and leave its fields as goals."),
    ("econstructor", "Apply a constructor and leave its fields as goals."),
    ("rcases", "Extract the data and hypotheses named here."),
    ("obtain", "Extract the data and hypotheses named here."),
    ("induction", "Split the proof into cases by induction."),
    ("cases", "Split the proof into cases."),
    ("rintro", "Introduce hypotheses and destructure their data."),
    ("intro", "Introduce hypotheses into the proof context."),
    ("intros", "Introduce hypotheses into the proof context."),
    ("specialize", "Specialize a hypothesis to these arguments."),
    ("suffices", "Replace the goal with a sufficient intermediate statement."),
    ("replace", "Replace a hypothesis with a new derivation."),
    ("clear", "Remove hypotheses from the proof context."),
    ("repeat", "Repeat the following tactic while it succeeds."),
    ("first", "Try the displayed tactics in order."),
    ("any_goals", "Apply the following tactic to every goal where it succeeds."),
    ("generalize", "Generalize a term in the goal."),
    ("revert", "Move hypotheses back into the goal."),
    ("rename_i", "Rename inaccessible hypotheses."),
    ("exact_mod_cast", "Close with a term after normalizing coercions."),
    ("exact", "Finish the current goal with this term."),
    ("apply", "Apply a lemma to the current goal."),
    ("refine", "Give a proof term and leave the remaining goals."),
    ("convert", "Convert the goal using the given term."),
    ("congr", "Reduce equality to congruence subgoals."),
    ("conv_lhs", "Focus a conversion on the left-hand side."),
    ("conv_rhs", "Focus a conversion on the right-hand side."),
    ("split_ifs", "Split on the conditions in if expressions."),
    ("change", "Restate the goal in the displayed form."),
    ("show", "Restate the goal in the displayed form."),
    ("simp_rw", "Rewrite sequentially with the named lemmas."),
    ("simp_all", "Simplify the goal and local hypotheses."),
    ("simp", "Simplify with the named lemmas."),
    ("rwa", "Rewrite with the named lemmas, then close with an assumption."),
    ("rw", "Rewrite with the named lemmas."),
    ("unfold", "Unfold the named definitions."),
    ("dsimp", "Simplify by definitional reduction."),
    ("norm_cast", "Normalize coercions."),
    ("norm_num", "Evaluate the numerical expression."),
    ("fin_cases", "Split into the finite cases of this value."),
    ("classical", "Allow classical reasoning in this proof."),
    ("subst", "Substitute an equality and remove the variable."),
    ("haveI", "Add an intermediate fact to the typeclass context."),
    ("letI", "Add a local definition to the typeclass context."),
    ("all_goals", "Apply the following tactic to every remaining goal."),
    ("case", "Select a named case."),
    ("push_cast", "Push coercions through the expression."),
    ("ring_nf", "Normalize expressions by ring arithmetic."),
    ("gcongr", "Reduce the goal by congruence and monotonicity."),
    ("match", "Split according to the displayed pattern match."),
    ("with_unfolding_all", "Run the following tactic with definitions unfolded."),
    ("field_simp", "Clear denominators in the field expression."),
    ("linear_combination", "Finish an equality by the displayed linear combination of hypotheses."),
    ("nlinarith", "Finish by nonlinear arithmetic."),
    ("linarith", "Finish by linear arithmetic."),
    ("omega", "Finish by linear arithmetic."),
    ("ring", "Finish by ring arithmetic."),
    ("abel", "Finish by additive-group arithmetic."),
    ("native_decide", "Finish by native computation."),
    ("decide", "Finish by computation."),
    ("aesop", "Search for a proof using the enabled rules."),
    ("tauto", "Finish by propositional reasoning."),
    ("simpa", "Simplify, then close with an assumption or given term."),
    ("assumption", "Close with a matching hypothesis."),
    ("contradiction", "Close from contradictory hypotheses."),
    ("push_neg", "Push negations inward."),
    ("funext", "Prove function equality by introducing an argument."),
    ("apply_fun", "Apply a function to both sides of an equality."),
    ("nth_rewrite", "Rewrite the selected occurrence."),
    ("injection", "Extract component equalities from an injective constructor equality."),
    ("interval_cases", "Split a variable into its interval cases."),
    ("positivity", "Prove positivity from the expression's structure."),
    ("zify", "Move arithmetic into the integers."),
    ("qify", "Move arithmetic into the rationals."),
    ("ext", "Prove equality by extensionality."),
    ("use", "Provide a witness for an existential goal."),
    ("have", "State an intermediate fact for the proof."),
    ("let", "Introduce a local definition."),
    ("set", "Introduce a local definition."),
    ("calc", "Start a chain of equalities or inequalities."),
    ("next", "Move to the next goal."),
    ("swap", "Swap the order of the goals."),
    ("by", "Begin the proof script."),
    ("rfl", "Finish by definitional equality."),
)


def reading_for_line(line):
    """Read one code line literally; declaration notes carry the deeper explanation."""
    text = line.strip()
    if not text:
        return ""
    if text.startswith("·"):
        text = text[1:].strip()
        prefix = "Work on the next subgoal. "
        if not text:
            return prefix.rstrip()
    else:
        prefix = ""
    if DECLARATION.match(text):
        return ""
    if text.startswith("import "):
        return prefix + "Import " + text[len("import "):] + "."
    if text.startswith("namespace "):
        return prefix + "Open namespace " + text[len("namespace "):] + "."
    if text.startswith("noncomputable section"):
        return prefix + "Begin a section that permits noncomputable definitions."
    if text.startswith("section"):
        return prefix + "Begin a new section."
    if text.startswith("end"):
        return prefix + "Close the current section or namespace."
    if text.startswith("open "):
        return prefix + "Make names from these namespaces available."
    if text.startswith("local notation"):
        return prefix + "Introduce notation in this local scope."
    if text.startswith("scoped notation"):
        return prefix + "Introduce notation in the named scope."
    if text.startswith("notation"):
        return prefix + "Introduce notation for a Lean expression."
    if text.startswith("universe"):
        return prefix + "Declare universe variables."
    if text.startswith("variable"):
        return prefix + "Declare the variables used in this scope."
    if text.startswith("set_option"):
        return prefix + "Set a Lean option."
    if text.startswith("@"):
        return prefix + "Set attributes for the next declaration."
    if text.startswith("#"):
        return prefix + "Run a Lean command or check."
    if text.startswith("deriving"):
        return prefix + "Derive the named instances."
    for start, reading in READINGS:
        if text == start or text.startswith(start + " "):
            return prefix + reading
    return prefix + "This line continues the current declaration or proof."
