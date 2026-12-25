# Checking the proof

The [cyclic extension](../mrr73/README.md#reproduction) has a separate build and [replay](../mrr73/REPLAY.md). The commands below check the numerical release.

[Claim](Challenge.lean) · [Definitions](AWC/CharacterStatement.lean) · [Proof](CharacterSums.lean) · [Paper map](../CONTENTS.md)

## Read the claim

For each prime and algebraically closed field of that characteristic, `AWC.blockwise_alperin_weight_character_sum` proves existence of a reduction of the algebraic integers in $\mathbb C$. For **every** such reduction, every finite group and every block, the two counts agree and are positive. Positivity matters because Lean’s `Nat.card` returns zero on infinite types.

The specification imports one project file, which uses Mathlib. The proof identifies the functions on regular elements with [Brauer characters](Block/BrauerFunctions.lean) and the class-sum test with [induction of normalizer blocks](Block/NormalizerBlock.lean). [Audit.lean](Audit.lean) also states the simultaneous conjugation version.

## Run the checks

Install [Elan](https://github.com/leanprover/elan), Git and Python 3. Allow space for the dependencies and over 1 GB per retained proof export. From this directory run

```sh
ulimit -s 64000
lake exe cache get
lake build AWC
for file in Audit Counting BlockCounts CharacterSums
do
  lake env lean --trust=0 "$file.lean" || exit 1
done
work=$(mktemp -d)
python3 -B check.py --keep "$work/reader" || exit 1
lake env leanchecker --from-export "$work/reader/proof.jsonl"
```

| File | Reports | Coverage |
| --- | ---: | --- |
| [Audit](Audit.lean) | 62 | Main counts, equivalent statements and proof steps |
| [Counting](Counting.lean) | 3 | Cover comparison and tuple divisibility |
| [BlockCounts](BlockCounts.lean) | 9 | Finiteness, positivity, radical subgroups and normalizer bounds |
| [CharacterSums](CharacterSums.lean) | 6 | Integrality, class tests and the character statement |

The 80 reports may use only `propext`, `Classical.choice` and `Quot.sound`. [check.py](check.py) exports the proofs and their dependencies. Nanoda must reject the export with `propext` disallowed, then accept it with all three axioms allowed. The last command replays the same file in an empty Lean kernel.

To check unused imports too, run this optional command after `lake build AWC`. Use the [script](../reasoning_traces/Replay.lean) from `main` with the 20 December proof.

```sh
LEAN_NUM_THREADS=1 lake env lean --run ../reasoning_traces/Replay.lean
```

On Lean 4.37.1 the stock `leanchecker --fresh` run reached 25 GiB. The [replay record](../reasoning_traces/README.md#checking-unused-imports) explains the four unfolding priorities changed in memory. Keep the export and axiom checks above.

## Compare with OpenAI’s definitions

```sh
work=$(mktemp -d)
python3 -B check.py --openai --keep "$work/comparison" || exit 1
lake env leanchecker --from-export "$work/comparison/proof.jsonl"
```

This adds one theorem to the export. [CompareOpenAI.lean](CompareOpenAI.lean) proves `0 < l B ∧ l B = Nat.card (W p B)` using OpenAI’s [block, simple module and weight definitions](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/RepresentationTheory/AlperinWeights/Brauer.lean). It matches the quotient relations, the character degree test and the assignment to a block, then uses OpenAI’s choice of reduction.

The script verifies the SHA-256 of the upstream file before compiling it unchanged against this project’s dependencies. To supply the same bytes locally, use `--openai /path/to/Brauer.lean`. The ordinary build needs no OpenAI source.

## Check the standalone statement

Use a **separate clean checkout** on Linux with `bubblewrap` installed. From its `lean` directory, as an unprivileged user, before creating `.lake`, run

```sh
ulimit -s 64000
lake comparator
```

[comparator.json](comparator.json) selects the theorem. The sole `sorry` is the missing proof in the isolated [challenge](Challenge.lean). No proof imports it. The comparator checks the statement against the solution and checks the allowed axioms and proof. Its trust assumptions include the specification, its imports and the build configuration. Read `lake help comparator` for details.

## Compare both statements on Linux

From the reader’s `lean` directory on `main`, use the same Linux setup. This [script](../reasoning_traces/compare.py) creates a new project. It reads the proof sources and downloads the pinned `Brauer.lean`. To use a local copy, append `--brauer /path/to/Brauer.lean` to the Python command.

```sh
ulimit -s 64000
work=$(mktemp -d "$HOME/awc.XXXXXXXX") || exit 1
python3 -B ../reasoning_traces/compare.py "$work/lean" || exit 1
(cd "$work/lean" && LEAN_NUM_THREADS=3 lake comparator --paranoid --json)
```

Check for `"sandboxed": true`, `"judgement": "accepted"` and six successful kernel reports. The two questions each have a placeholder. The second question imports only OpenAI’s file. Both proofs come from [CompareOpenAI](CompareOpenAI.lean) and its imports. The script checks the [input digest](../reasoning_traces/README.md#checks-on-the-20-december-proof) and copies no compiled files.

## Dependencies

[Lean 4.37.1](lean-toolchain), [Mathlib](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf) and [TauCeti](https://github.com/TauCetiProject/TauCeti/tree/8da081f38942c3b2b4930ac863f772106d6ef9d8) are pinned by the toolchain and [manifest](lake-manifest.json). [BoundedCocycles](AWC/BoundedCocycles.lean) adapts TauCeti’s [chart cochains](https://github.com/TauCetiProject/TauCeti/blob/8da081f38942c3b2b4930ac863f772106d6ef9d8/TauCeti/Analysis/Complex/RiemannSurface/Cohomology/Bergman/Cochains.lean) using the supremum norm. See the [TauCeti license](licenses/TauCeti-LICENSE).

For small independent calculations, install GAP with [CTblLib](https://www.math.rwth-aachen.de/~Thomas.Breuer/ctbllib/) and run `gap -q -r -A --quitonbreak ../examples.g`. These examples are outside the proof.
