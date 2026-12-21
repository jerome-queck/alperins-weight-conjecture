# Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
"""Prepare both questions for 'lake comparator --paranoid' in a new directory."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
from urllib.request import urlopen

REVISION = "25d68c071b4859f800ddbe07a3d51f37830104d2"
BRAUER = "OAI/RepresentationTheory/AlperinWeights/Brauer.lean"
HEADER = b"-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.\n"
QUESTION = """import OAI.RepresentationTheory.AlperinWeights.Brauer

open OAI.BlockwiseAW

theorem AWC.openai_blockwise (p : ℕ) [Fact p.Prime] (F H : Type)
    [Field F] [IsAlgClosed F] [CharP F p] [Group H] [Finite H]
    (b : Block F H) : 0 < l b ∧ l b = Nat.card (W p b) := by
  sorry
""".encode()


def questions(root, brauer_hash):
    paths = [*root.glob("*.lean"), *root.glob("AWC/*.lean"), *root.glob("Block/*.lean")]
    paths.extend(root / name for name in ("lean-toolchain", "lakefile.toml", "lake-manifest.json",
                                          "licenses/TauCeti-LICENSE", "comparator.json"))
    files = {p.relative_to(root).as_posix(): p.read_bytes() for p in paths}
    config = json.loads(files["comparator.json"])
    config.update(challenge_module="BothQuestions", solution_module="CompareOpenAI")
    config["theorem_names"].append("AWC.openai_blockwise")
    files["comparator.json"] = (json.dumps(config, indent=2) + "\n").encode()
    files["BothQuestions.lean"] = HEADER + b"import Challenge\nimport OpenAIChallenge\n"
    files["OpenAIChallenge.lean"] = HEADER + QUESTION
    for name in ("OAI", "OpenAIChallenge", "BothQuestions", "CompareOpenAI"):
        files["lakefile.toml"] += f'\n[[lean_lib]]\nname = "{name}"\n'.encode()

    # Pin the entire comparison, including both questions, the solution and the upstream definitions.
    hashes = {name: sha256(data).hexdigest() for name, data in files.items()}
    hashes[BRAUER] = brauer_hash
    manifest = "".join(f"{hashes[k]}  lean/{k}\n" for k in sorted(hashes))
    digest = sha256(manifest.encode()).hexdigest()
    if digest != "6d12e2a473f00bda3486c6ba01f77229241860096bc7b275e86d971120e0e881":
        raise ValueError("Expected the 20 December Lean sources and the pinned Brauer.lean")
    return files, digest


def prepare(root, upstream, output):
    files, digest = questions(root, sha256(upstream).hexdigest())
    files[BRAUER] = upstream
    output.mkdir()
    for name, data in files.items():
        dest = output / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(data)
    return digest


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="Directory that does not yet exist")
    parser.add_argument("--brauer", type=Path, help="Use the pinned file from disk")
    args = parser.parse_args()
    if args.brauer:
        source = args.brauer.read_bytes()
    else:
        with urlopen(f"https://raw.githubusercontent.com/openai/math/{REVISION}/lean/{BRAUER}", timeout=60) as r:
            source = r.read()
    print("Comparison manifest SHA-256", prepare(Path(__file__).resolve().parents[1] / "lean", source, args.output))
