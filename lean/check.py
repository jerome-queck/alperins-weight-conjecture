#!/usr/bin/env python3
"""Export the global and blockwise weight theorems and replay the export with Nanoda."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
THEOREMS = {
    "AWC.Block.Character.assigned_iff_induces",
    "AWC.Block.simple_unique_block",
    "AWC.Block.weight_unique_block",
    "AWC.Block.Character.ordinary_unique_block",
    "AWC.blockwise_alperin_weight_induction",
    "AWC.Block.Character.reduction_exists",
    "AWC.Block.Character.matches_exists",
    "AWC.Block.Character.Matches.defect",
    "AWC.Block.Character.matches_iff",
    "AWC.Block.Character.assigned_conjugate",
    "AWC.blockwise_alperin_weight_characters",
    "AWC.blockwise_alperin_weight_complex",
    "AWC.Block.weightSelected_iff_restriction",
    "AWC.Block.weightSelected_iff_brauer",
    "AWC.Block.Marked.criterion",
    "AWC.central_idempotent_weight_card",
    "AWC.blockwise_alperin_weight",
    "AWC.blockwise_alperin_weight_bijection",
    "AWC.alperin_weight",
    "AWC.alperin_weight_card",
    "AWC.alperin_weight_bijection",
    "AWC.alperin_weight_sum",
    "AWC.alperin_weight_pairs",
    "AWC.alperin_weight_pair_bijection",
    "AWC.alperin_weight_regular",
    "AWC.Ordinary.count",
    "AWC.alperin_weight_character_sum",
    "AWC.alperin_weight_characters",
    "AWC.alperin_weight_character_bijection",
    "AWC.alperin_weight_ordinary",
    "AWC.alperin_weight_complex",
}


def inspect_export(path):
    """Check that the export contains each requested theorem and only allowed axioms."""
    names = {0: ""}
    found, axioms = set(), set()
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for line in stream:
            digest.update(line)
            if line.startswith(b'{"in":'):
                entry = json.loads(line)
                part = entry.get("str") or entry["num"]
                prefix = names[part["pre"]]
                suffix = str(part["str"] if "str" in part else part["i"])
                names[entry["in"]] = prefix + "." + suffix if prefix else suffix
            elif line.startswith(b'{"thm":'):
                theorem = json.loads(line)["thm"]
                name = names[theorem["name"]]
                if name in THEOREMS and "value" in theorem:
                    found.add(name)
            elif line.startswith(b'{"axiom":'):
                axioms.add(names[json.loads(line)["axiom"]["name"]])
    if found != THEOREMS:
        raise ValueError(f"Missing theorems: {sorted(THEOREMS - found)}")
    if axioms != AXIOMS:
        raise ValueError(f"Unexpected axiom set: {sorted(axioms)}")
    print(f"{len(found)} theorems. Axioms: {sorted(axioms)}", flush=True)
    print(f"Export SHA-256: {digest.hexdigest()}", flush=True)


def replay(directory, checker):
    proof = directory / "proof.jsonl"
    with proof.open("xb") as output:
        subprocess.run(
            ["lake", "env", "leanexport", "AWC.Results", "--", *sorted(THEOREMS)],
            stdout=output, check=True,
        )
    inspect_export(proof)
    config = directory / "nanoda.json"

    def run(allowed):
        config.write_text(json.dumps({
            "use_stdin": False,
            "export_file_path": str(proof),
            "permitted_axioms": sorted(allowed),
            "unpermitted_axiom_hard_error": True,
            "num_threads": 4,
            "nat_extension": True,
            "string_extension": True,
        }))
        return subprocess.run(
            [checker, config], text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT
        )

    control = run(AXIOMS - {"propext"})
    if control.returncode != 1 or 'unpermitted axiom "propext"' not in control.stdout:
        raise RuntimeError("Expected Nanoda to reject propext. " + control.stdout)
    print("Control passed. Nanoda rejected the export when propext was disallowed.", flush=True)
    result = run(AXIOMS)
    if result.returncode:
        raise RuntimeError(f"Nanoda exited with {result.returncode}. {result.stdout}")
    print("Nanoda accepted the export.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--keep", type=Path, help="Save the export in a new directory")
    args = parser.parse_args()
    directory = args.keep.resolve() if args.keep else None
    os.chdir(Path(__file__).resolve().parent)
    os.environ["LEAN_ABORT_ON_PANIC"] = "1"
    os.environ["RUST_MIN_STACK"] = "67108864"
    prefix = subprocess.check_output(["lean", "--print-prefix"], text=True).strip()
    checker = Path(prefix) / "bin" / "nanoda_bin"
    if not checker.is_file():
        raise FileNotFoundError(checker)
    subprocess.run(["lake", "build", "AWC.Results"], check=True)
    subprocess.run(["lake", "env", "lean", "--trust=0", "Audit.lean"], check=True)
    if directory:
        directory.mkdir()
        replay(directory, checker)
    else:
        with tempfile.TemporaryDirectory() as name:
            replay(Path(name), checker)


if __name__ == "__main__":
    main()
