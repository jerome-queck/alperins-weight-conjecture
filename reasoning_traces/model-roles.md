# Model roles and task prompts

The initial research request on 12 December 2026 was

> Prove or disprove alperin's weight conjecture. Do whatever it takes until a proof or disproof is gotten in lean. Use whatever means, dwonload whatever to be your developement environment and make all the decisiosn to get the proof or disproof complete.

The primary Codex session was configured for `gpt-6.3-astra` with persistent effort. It began at 08:53:06 UTC. The primary model developed the global and blockwise proofs and wrote the Lean declarations, the checking code and the manuscripts. No delegated reviewer wrote the proofs.

## Review assignments

The [subsequent checks](#subsequent-checks) bring the total to one primary session and 37 distinct reviewers through 19:02 UTC on 13 December 2026.

At the first reporting cutoff, 17:30 UTC on 13 December, the project had used **one primary session and 22 distinct review agents**, with two model identifiers in total. The reviewers were requested as `gpt-6.2-sol`. Rechecks by an existing reviewer count once in the agent total. These are recorded configurations and dispatch requests. They do not independently attest the provider’s execution or identify particular model weights.

The table uses UTC on 13 December 2026. Times are approximate dispatch and return times. A dash marks a return time that was unavailable at the original cutoff. The task names identify assignments in this record. The following briefs preserve the substance of the prompts and omit machine paths and operational boilerplate. The research request above is verbatim.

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
| `edition_reader` | low | 16:49:04 | 16:49:56 | Reader edition comparison |
| `restriction_verifier` | medium | 17:11:26 | 17:14:23 | Compatibility of Bergman restriction |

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

### Reader edition comparison

> Check the list of publication files, local import discovery, comparison with Git and the verification instructions for mistaken inclusions or missed differences.

The reviewer identified a possible import inside a comment. The driver now uses Lean's own parser to read module headers. A nested-comment test and ten negative controls passed.

### Compatibility of Bergman restriction

> Independently build the revised analytic proof, test a missing proof, check the axiom reports and try importing the upstream cochain module alongside the adapted one.

The first version collided with upstream declaration names. Separate namespaces fixed both import orders. Lean also verifies that the restriction map and its induced action on cochains agree with the original construction.

## Follow-up prompts

- **13:49:28–13:50** · `covers_reader` · Recheck the half-plane construction, expanded analytic correction and deck-action conventions in §3. Passed at the revised companion PDF.
- **13:49:38–13:50** · `genus_reader` · Recheck §§6.4 and 8.4 and confirm the links to the proof revision in §10. Passed at the revised companion PDF.
- **15:49:35–15:50:39** · `block_statement` · Verify the ordinary character correspondence, reduction ring, inflation and block assignment against the central-character formulation of Brauer induction. Passed. Reductions may permute the labels of ordinary characters, so each statement fixes a reduction.
- **17:25:30–17:28:17** · `restriction_verifier` · Check the two import orders, the equalities of the two maps, the support for the global theorem and recovery after removing a proof. Passed. For other results of the original module, import that module directly.
- **17:28:03–17:28:41** · `build_reader` · Check the build instructions and identify which modules are built for comparison. The guide now distinguishes the upstream comparison from the public library.
- **17:28:17–17:28:53** · `claims_reader` · Compare the declaration audit and the two map comparisons with the documented checks. The guide now lists each audit separately.
- **17:28:24–17:29:00** · `controls_reader` · Review the checks that intentionally omit a proof and the expected diagnostic. The list includes the new restriction check.
- **17:28:47–17:29:24** · `release_reader` · Check the order of verification steps, including source checks and replay, against the release instructions.
- **17:29:00–17:29:47** · `edition_reader` · Recheck the import parser and the comparison of editions. An earlier 477-file snapshot was still used as the reference for a 479-file edition. The comparison now specifies matching revisions.
- **17:29:12–17:29:34** · `receipt_reader` · Check whether the instructions detect a changed log and an incomplete run. The documented test distinguishes both failures from a successful run.

The reviewers used the same model family. Their conclusions are checks by other model sessions. Human mathematical review remains welcome.

## Subsequent checks

Fifteen more reviewers joined after 17:30 UTC on 13 December 2026. The assignments below include follow-up checks by earlier reviewers. Times are approximate, in UTC.

| Reviewer | Time | Effort | Assignment and finding |
| --- | --- | --- | --- |
| `restriction_verifier` | 17:38–17:39 | medium | Recheck the global proof export and evidence after the restriction change. A modified log was detected. |
| `blockwise_verifier` | 17:51–17:54 | medium | Read the modular and ordinary statements. Confirm that the test quantifies over every central element and every representative. Compare the reader files. |
| `build_map_check` | 18:00 | low | Trace the build. The block-count tests run after compiling the library. |
| `release_map_check` | 18:00–18:01 | low | Identify which source changes affect the proof export. The extra tests leave it unchanged. |
| `receipt_map_check` | 18:00 | low | Separate file identity from revision identity when checking saved results. |
| `edition_map_check` | 18:00–18:01 | low | Inspect file selection. The 479-file edition contained the library but omitted the later tests. |
| `controls_map_check` | 18:00–18:01 | low | Check the proof-removal tests. Add a case for the complex specialization. |
| `statements_map_check` | 18:01 | low | Reconcile the report counts. Distinguish comparison of covers from divisibility of generating tuples. |
| `blockwise_verifier` | 18:03–18:05 | medium | Rehash the blockwise export and test recovery after changing the proof bytes. The altered export was rejected. |
| `radical_verifier` | 18:12–18:16 | medium | Check radical support for every representative, positivity, finiteness and the choice of a single reduction. Check removal and restoration of proofs. |
| `class_build_reader` | 18:25–18:26 | low | Distinguish building the library from checking the new character identities. |
| `class_claim_reader` | 18:25–18:26 | low | Check the order of division and reduction, the fixed simple module and the final orbit quantifier. |
| `class_control_reader` | 18:26 | low | Trace the added proof-removal case for the character-sum identity. |
| `class_release_reader` | 18:26–18:27 | low | Determine which checks use the additional files and which use the exported terms. |
| `class_edition_reader` | 18:26–18:27 | low | Review the comparison of the published file set and the checked source bytes. |
| `class_receipt_reader` | 18:27 | low | Trace the checks on saved evidence after the extra declaration tests. |
| `radical_verifier` | 18:29–18:32 | medium | Independently check the proof digest and logs. Changing a log or the proof failed. Restoration passed. |
| `character_verifier` | 18:41–18:45 | medium | Check the normalized character sum on every representative, the choice of one simple module, proof removal and the published files. The count passed. The import rule needed clarification about the Lean prelude. |
| `character_verifier` | 18:46–18:47 | medium | Check the corrected description of the prelude and compare the reader files again. Both checks passed. |
| `character_verifier` | 19:00–19:02 | medium | Check the proof digest, exported declarations and verification logs. Altering a log or the proof caused rejection. Restoring the original files recovered the pass. |

The two groups of six low-effort assignments above were source reviews. The primary session ran the corresponding tests. Repeated assignments to the same reviewer count once.
