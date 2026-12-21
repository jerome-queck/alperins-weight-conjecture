# Research record

[Proof decisions and sources](research-record.md) · [Human and AI roles](model-roles.md) · [Repeat the checks](../lean/README.md) · [Public revisions](../history.md)

Jerome Queck chose the problem and maintains this independent project. AI agents adapted an existing proof strategy, wrote the Lean proofs and prepared the manuscripts. The [earlier record](https://github.com/jerome-queck/alperins-weight-conjecture/tree/9888ffc4ac12a76c979466854d73fa9798ea3373/reasoning_traces) preserves the original timeline, assignments and verification results.

## What still needs human review?

1. Compare [the definitions](../lean/AWC/CharacterStatement.lean) with the intended mathematical statement. Trace the assignment of a normalizer block both through [induction](../lean/Block/NormalizerBlock.lean) and through [OpenAI’s central characters](../lean/CompareOpenAI.lean).
2. Compare [the papers](../CONTENTS.md) with the Lean declarations. The checker verifies the formal terms. It cannot check the exposition, historical attribution or whether the chosen definitions capture the intended conjecture.

## Disclosure

The [AGMAI recommendations](https://agmai.org/general-sep29/) address AI labs. We used them as a guide for releasing readable proofs, source files, [statement mappings](../formalization.yaml) and a [comparator challenge](../lean/Challenge.lean). The [Leiden Declaration](https://leidendeclaration.ai/) and the [LMS AI policy](https://www.lms.ac.uk/publications/policies/AI) informed the attribution and methodology sections.

This is a retrospective account. Complete interaction logs, total compute and cost are unavailable. Independent human sign-off and a [durable archival deposit](https://www.lms.ac.uk/publications/policies/dataaccesspolicy) remain open. No journal review or institutional endorsement is claimed.
