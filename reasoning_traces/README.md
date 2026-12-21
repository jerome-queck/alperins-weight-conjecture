# Research record

[Proof decisions and sources](research-record.md) · [Human and AI roles](model-roles.md) · [Repeat the checks](../lean/README.md) · [Public revisions](../history.md)

Jerome Queck chose the problem and maintains this independent project. AI agents adapted an existing proof strategy, wrote the Lean proofs and prepared the manuscripts. The [earlier record](https://github.com/jerome-queck/alperins-weight-conjecture/tree/9888ffc4ac12a76c979466854d73fa9798ea3373/reasoning_traces) preserves the original timeline, assignments and verification results.

## What still needs human review?

1. Compare [the definitions](../lean/AWC/CharacterStatement.lean) with the intended mathematical statement. Trace the assignment of a normalizer block both through [induction](../lean/Block/NormalizerBlock.lean) and through [OpenAI’s central characters](../lean/CompareOpenAI.lean).
2. Compare [the papers](../CONTENTS.md) with the Lean declarations. The checker verifies the formal terms. It cannot check the exposition, historical attribution or whether the chosen definitions capture the intended conjecture.

## Checks on the 20 December proof

| Scope | Observed result |
| --- | --- |
| [Reader exports](../lean/README.md#run-the-checks) | Lean and Nanoda accepted 80 results, then 81 with the OpenAI comparison. Lean4Lean checked the latter export independently. |
| [Character statement](../lean/Challenge.lean) | On Linux, `lake comparator` built the solution from source and accepted it. |
| [OpenAI definitions](../lean/CompareOpenAI.lean) | A separate comparator run on prepared exports accepted the count. With the same solution it rejected adding one to the weight count and omitting division by the character degree in the block test. |

## Checking unused imports

[Replay.lean](Replay.lean) adapts [LeanChecker](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/LeanChecker.lean#L41-L44). Starting from an empty kernel, it rechecked `AWC` and its imports in the [tagged edition](https://github.com/jerome-queck/alperins-weight-conjecture/tree/v2026.12.20). All 640,664 safe, total declarations across 8,710 modules matched, including 440,773 theorem bodies. This check takes the compiled modules as input. Run the [axiom checks and comparison](../lean/README.md) separately.

The slow step was the [empty sum in a winding number proof](https://github.com/TauCetiProject/TauCeti/blob/8da081f38942c3b2b4930ac863f772106d6ef9d8/TauCeti/Analysis/Contour/Cycle/Winding.lean#L180-L187). Comparing two sums can trigger a comparison of their summands even when the index set is empty. The script lets the sums reduce first. It assigns the [kernel hint](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/Lean/Declaration.lean#L21-L50) `.opaque` to `Finset.sum`, `Multiset.sum`, `Multiset.foldr` and `List.foldr` in memory. All four remain unfoldable. The script checks the original types and bodies after replay.

## Disclosure

The [AGMAI recommendations](https://agmai.org/general-sep29/) address AI labs. We used them as a guide for releasing readable proofs, source files, [statement mappings](../formalization.yaml) and a [comparator challenge](../lean/Challenge.lean). The [Leiden Declaration](https://leidendeclaration.ai/) and the [LMS AI policy](https://www.lms.ac.uk/publications/policies/AI) informed the attribution and methodology sections.

This is a retrospective account. Complete interaction logs, total compute and cost are unavailable. Independent human sign-off and a [durable archival deposit](https://www.lms.ac.uk/publications/policies/dataaccesspolicy) remain open. No journal review or institutional endorsement is claimed.
