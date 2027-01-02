# Who did what?

Jerome Queck selected the problem, initiated the work, requested the revision and maintains the project. His name identifies the human contact for the papers and code. The arguments, formalization, checking scripts, literature searches, bibliographies and manuscript drafts were produced by AI agents in Codex.

## Original request, 12 December 2026

> Prove or disprove alperin's weight conjecture. Do whatever it takes until a proof or disproof is gotten in lean. Use whatever means, dwonload whatever to be your developement environment and make all the decisiosn to get the proof or disproof complete.

The primary session recorded `gpt-6.3-astra`. It wrote the proofs and papers. The [original assignments and findings](https://github.com/jerome-queck/alperins-weight-conjecture/blob/9888ffc4ac12a76c979466854d73fa9798ea3373/reasoning_traces/model-roles.md) list 37 distinct review agents requested as `gpt-6.2-sol`. Their tasks included checking the mathematics, build, examples, credit and presentation. Rechecks by the same agent count once.

The recorded window was 12 December 08:53 to 13 December 19:02 UTC, about 34 hours. This measures elapsed time including reviews. The [historical timeline](https://github.com/jerome-queck/alperins-weight-conjecture/blob/9888ffc4ac12a76c979466854d73fa9798ea3373/reasoning_traces/research-record.md) distinguishes proof milestones from releases.

## Revision, 20 December 2026

The brief was to simplify the proof, verify its meaning, check current literature and credit, and make the public edition reproducible and easier to read. Queck requested neutral treatment of related work, including any formalizations available only in part.

GPT-6 in Codex revised the mathematical arguments and formal statements, wrote the new code and examples, and revised the papers and documentation. Separate AI reviews examined the definitions, opportunities to shorten the proof and the scope of related work. Reviewers requested as `gpt-6.2-sol` also compared the verification instructions with the build, audit and publication code. [Proof decisions](research-record.md) identifies what changed.

On 21 December, GPT-6 in Codex investigated the memory use of the full import check, adapted LeanChecker, prepared a second question using OpenAI’s definitions and recorded the [additional checks](README.md#checks-on-the-20-december-proof).

## Cyclic extension and later updates

On 25 December 2026, Codex developed the [cyclic equivariance and Conjecture 7.3 proofs](../mrr73/README.md), verification script, and [replay record](../mrr73/REPLAY.md) at Jerome Queck’s direction.

On 31 December 2026, a documentation update clarified the scope of the numerical theorem, the cyclic extension, and the remaining [inductive blockwise condition](../ROADMAP.md) in `README.md`, `CONTENTS.md`, `ROADMAP.md`, and `history.md`.

On 2 January 2027, an AI agent in Antigravity synchronized [formalization.yaml](../formalization.yaml), [history.md](../history.md), and this record with the published `lean/` and `mrr73/` proofs. No verified Lean source, paper, or website file changed.

## Limits of the record

This project concerns one selected conjecture, with repeated revisions to the same development. The number of independent attempts, token usage, hardware time and charges cannot be reconstructed. Model names record configuration or task requests. There is no independent record of provider execution or model weights. The [verification procedure](../lean/README.md) requires no model access.
