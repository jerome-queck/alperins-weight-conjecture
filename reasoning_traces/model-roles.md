# Model roles and task prompts

The initial research request on 12 December 2026 was

> Prove or disprove alperin's weight conjecture. Do whatever it takes until a proof or disproof is gotten in lean. Use whatever means, dwonload whatever to be your developement environment and make all the decisiosn to get the proof or disproof complete.

The primary Codex session was configured for `gpt-6.3-astra` with persistent effort. It began at 08:53:06 UTC. The primary model developed the global and blockwise proofs and wrote the Lean declarations, the checking code and the manuscripts. No delegated reviewer wrote the proofs.

## Review assignments

This edition records **one primary session and 20 distinct review agents**, with two model identifiers in total. The reviewers were requested as `gpt-6.2-sol`. Rechecks by an existing reviewer count once in the agent total. These are recorded configurations and dispatch requests. They do not independently attest the provider’s execution or identify particular model weights.

The table uses UTC on 13 December 2026. Times are approximate dispatch and return times. A dash means that the work was still in progress when the record was compiled. The task names identify assignments in this record. The following briefs preserve the substance of the prompts and omit machine paths and operational boilerplate. The research request above is verbatim.

| Reviewer | Effort | Start | Return | Assignment |
| --- | --- | --- | --- | --- |
| `snapshot_review` | low | 12:37:07 | 12:38:02 | Source hygiene |
| `statement_review` | medium | 12:38:56 | 12:41:53 | Mathematical statement |
| `literature_review` | medium | 12:39:06 | 12:44:29 | Literature and credit |
| `driver_clarity` | low | 13:03:09 | 13:04:09 | Checker wording |
| `paper_review` | medium | 13:17:16 | 13:19:50 | Main manuscript |
| `build_reader` | low | 13:25:28 | 13:26:22 | Build instructions |
| `claims_reader` | low | 13:25:35 | 13:26:28 | Statement audit |
| `controls_reader` | low | 13:25:43 | 13:26:22 | Negative controls |
| `release_reader` | low | 13:26:46 | 13:27:41 | Release procedure |
| `receipt_reader` | low | 13:26:53 | 13:28:01 | Verification records |
| `covers_reader` | medium | 13:38:48 | 13:43 | Companion §§1–5 |
| `genus_reader` | medium | 13:39:00 | 13:43 | Companion §§7–10 |
| `constants_reader` | medium | 13:39:10 | 13:43 | Companion §6 |
| `release_verifier` | medium | 13:46:35 | 14:05:21 | Reproducibility |
| `block_statement` | medium | 15:32:16 | 15:33:55 | Block assignment |
| `block_dependency` | medium | 15:32:28 | 15:35:31 | Blockwise proof dependencies |
| `modular_reader` | medium | 16:13:15 | 16:15:27 | Blockwise modular argument |
| `ordinary_reader` | medium | 16:13:25 | 16:15:23 | Ordinary blocks and example |
| `weighted_reader` | medium | 16:34:01 | 16:36:02 | Weighted elliptic covers |
| `geometry_reader` | medium | 16:34:09 | 16:36:31 | Specialization and genus |

## Review prompts and findings

### Source hygiene

> Inspect the first Lean snapshot for misleading comments, mathematical documentation, licensing notices and accidental research notes. Preserve useful mathematical API documentation.

Clarified two descriptions and removed incidental narration.

### Mathematical statement

> Try to falsify the identification of the three numerical targets with the standard conjecture. Check definitions, universe and field parameters, finiteness and simultaneous conjugacy against a published statement.

Checked the quotient, finite types and hypotheses at 577f6c3. No mismatch found.

### Literature and credit

> Check Alperin’s bibliography, Robinson’s formulation and the earlier blockwise preprint. Identify what is asserted or formalized and provide page references. Flag priority and credit risks.

Located Robinson p. 1064 and the earlier Theorems 1.1 and 3.1. No priority inference.

### Checker wording

> Inspect the verification commands, the Lean protocol and the proof exporter. Identify descriptions or messages that overstate the guarantees and report correctness issues.

Clarified evidence limits and the distinction between completed and interrupted verification.

### Main manuscript

> Check the main paper against the formal proof and the cited count. Look for missing hypotheses, quantifier or sign errors. Independently check the example and the ordinary character calculation.

Checked an earlier seven-page draft against b9a82a5. The double-cover explanation was expanded.

### Build instructions

> Identify the entry point for building, compare instructions to implementation and supply a reproducible check for dependency drift.

Clarified dependency and manifest checks.

### Statement audit

> Compare the statement audit to the actual declarations. Identify what its count covers and propose a direct test.

Distinguished selected declarations from the whole library.

### Negative controls

> Compare the documented missing-proof tests with their implementation and specify the expected rejection and recovery signals.

Clarified the positive audit after negative tests.

### Release procedure

> Check how a release is reproduced, how source revisions are selected and how to detect drift.

Clarified selection of the reviewed revision for historical checks.

### Verification records

> Check how verification records are read, which identities they check and what has to be compared separately.

Distinguished matching file digests from independent evidence of authorship.

### Companion §§1–5

> Check the geometric group, descent, topology, two-sheeted count and passage to a finite extension. Compare the arguments to Lean.

Found a missing restriction on the slit domains at infinity. Rechecked the repair and the analytic correction.

### Companion §§7–10

> Check specialization, genus inequalities, independence, constants, connectedness and the final contradiction. Compare to the corresponding Lean statements.

Identified the separability gap and moving source links. Rechecked the repair and pinned references.

### Companion §6

> Check torsion, periodic marks, the choice of field, period bounds and the lift of the constants against Lean.

Requested more detail on value groups and lifting a cyclic extension. Both arguments were expanded.

### Reproducibility

> Run the build, audits and a missing-proof control in a separate checkout. Check the accepted source and failure cases. Report results separately for live and synthetic tests.

The build, 13 public declarations and a missing-proof control passed. Full replays were outside this review.

### Block assignment

> Compare the exact Lean statement to the central-character definition of block induction, including primitivity, projectivity, the conjugation quotient, finiteness and the remaining ordinary-character comparison.

The modular statement, finiteness and block assignment passed review. The global ordinary-character count alone does not imply the ordinary blockwise comparison.

### Blockwise proof dependencies

> Inspect the blockwise reduction, the arithmetic divisibility theorem, the proof dependency closure and the export targets. Look for extra hypotheses, unsupported shortcuts or missing dependencies.

The reviewer identified a Lake configuration that could miss the new modules on a fresh checkout. The corrected configuration and the mathematical dependency chain passed source review.

### Blockwise modular argument

> Check the statement and Sections 1–7 against the proof and the source theorem. Inspect ranks, subgroup cancellation, the weighted trace and induction for missing hypotheses.

The algebra and induction passed review. The text now specifies the inertia conditions, exact field of constants and semilinear symmetry in the descent argument.

### Ordinary blocks and example

> Check Sections 1, 3, 8 and 9 on defect-zero matching, Brauer induction, the example in the symmetric group on three letters and the stated verification status.

The correspondence and example passed review. Clarified which results the export includes. The reviewer compared 458 proof, configuration and checker files with the published revision.

### Weighted elliptic covers

> Compare sphere saturation, local choices, descent, the common subgroup bound and central coefficients with the Lean definitions and the other papers.

Passed. Clarified that the formal invariant is needed on the fibers of the weight function on surjections.

### Specialization and genus

> Check the proof over valued fields and the genus and connectedness arguments against the Lean modules. Flag missing hypotheses and references.

Passed with exposition notes. The 70 cited modules for Sections 6–9 match the public sources. Added the nodal recurrence and the exact-constant version of the genus formula.

## Follow-up prompts

- **13:49:28–13:50** · `covers_reader` · Recheck the half-plane construction, expanded analytic correction and deck-action conventions in §3. Passed at the revised companion PDF.
- **13:49:38–13:50** · `genus_reader` · Recheck §§6.4 and 8.4 and confirm the links to the proof revision in §10. Passed at the revised companion PDF.
- **15:49:35–15:50:39** · `block_statement` · Verify the ordinary character correspondence, reduction ring, inflation and block assignment against the central-character formulation of Brauer induction. Passed. Reductions may permute the labels of ordinary characters, so each statement fixes a reduction.

The reviewers used the same model family. Their conclusions are checks by other model sessions. Human mathematical review remains welcome.
