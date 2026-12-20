#!/usr/bin/env python3
"""Export all reader theorems and their dependencies for independent replay with Nanoda."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile
from urllib.request import urlopen

AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
MODULES = ("AWC.Results", "Counting", "BlockCounts", "CharacterSums")
THEOREMS = {
    "AWC.Block.Character.Matches.defect",
    "AWC.Block.Character.assigned_conjugate",
    "AWC.Block.Character.assigned_iff_induces",
    "AWC.Block.Character.brauer_count_pos",
    "AWC.Block.Character.brauer_injective",
    "AWC.Block.Character.choose_bijective",
    "AWC.Block.Character.dualSum_action",
    "AWC.Block.Character.dualSum_pow_ne",
    "AWC.Block.Character.induces_iff_brauer",
    "AWC.Block.Character.induces_iff_normalizer",
    "AWC.Block.Character.liftRoots_spec",
    "AWC.Block.Character.matches_exists",
    "AWC.Block.Character.matches_iff",
    "AWC.Block.Character.mem_IBr_iff",
    "AWC.Block.Character.normalizer_unique_block",
    "AWC.Block.Character.ordinary_unique_block",
    "AWC.Block.Character.radical_normalizer",
    "AWC.Block.Character.reduction_exists",
    "AWC.Block.Marked.criterion",
    "AWC.Block.Tuples.card_orbits",
    "AWC.Block.Tuples.coeff_total",
    "AWC.Block.Tuples.eval_dvd",
    "AWC.Block.Tuples.exact_image",
    "AWC.Block.Tuples.moment_eq",
    "AWC.Block.Tuples.polynomial_dvd",
    "AWC.Block.Tuples.restricted",
    "AWC.Block.Tuples.stabilizer_eq_center",
    "AWC.Block.Tuples.total_cut",
    "AWC.Block.abelian_defect",
    "AWC.Block.isBlock_iff",
    "AWC.Block.normalizer_bound",
    "AWC.Block.simple_unique_block",
    "AWC.Block.weightSelected_iff_brauer",
    "AWC.Block.weightSelected_iff_restriction",
    "AWC.Block.weight_unique_block",
    "AWC.Ordinary.count",
    "AWC.alperin_weight",
    "AWC.alperin_weight_bijection",
    "AWC.alperin_weight_card",
    "AWC.alperin_weight_character_bijection",
    "AWC.alperin_weight_character_sum",
    "AWC.alperin_weight_characters",
    "AWC.alperin_weight_complex",
    "AWC.alperin_weight_ordinary",
    "AWC.alperin_weight_pair_bijection",
    "AWC.alperin_weight_pairs",
    "AWC.alperin_weight_regular",
    "AWC.alperin_weight_sum",
    "AWC.blockwise_alperin_weight",
    "AWC.blockwise_alperin_weight_bijection",
    "AWC.blockwise_alperin_weight_brauer",
    "AWC.blockwise_alperin_weight_brauer_complex",
    "AWC.blockwise_alperin_weight_character_sum",
    "AWC.blockwise_alperin_weight_characters",
    "AWC.blockwise_alperin_weight_complex",
    "AWC.blockwise_alperin_weight_induction",
    "AWC.blockwise_alperin_weight_normalizer",
    "AWC.blockwise_of_uniform_tuples",
    "AWC.central_idempotent_weight_card",
    "AWC.cover_comparison",
    "AWC.criterion_of_uniform_tuples",
    "AWC.induction_of_uniform_tuples",
    "AWC.generating_tuple_divisibility",
    "AWC.generating_tuple_divisibility_at",
    "AWC.radical_iff",
    "AWC.sylow_normalizer_bound",
    "AWC.uniform_tuple_divisibility",
    "AWC.uniform_tuple_divisibility_at",
    "AWC.weighted_generating_tuple_divisibility",
    "BlockCounts.complex_reduction",
    "BlockCounts.correspondent",
    "BlockCounts.modular_positive",
    "BlockCounts.modular_radical",
    "BlockCounts.ordinary_positive",
    "BlockCounts.ordinary_radical",
    "CharacterSums.class_test",
    "CharacterSums.inBlock_iff",
    "CharacterSums.local_count",
    "CharacterSums.ordinary_block_count",
    "CharacterSums.ratio_integral",
}

OPENAI_TARGET = "AWC.openai_blockwise"
OPENAI_REVISION = "25d68c071b4859f800ddbe07a3d51f37830104d2"
OPENAI_SHA256 = "9e067b0b7595e9a2a257d4336306ce8e2157048980904db3504d884f2e2cc013"

def compile_comparison(root, source):
    """Compile the unchanged upstream definitions in an isolated module directory."""
    name = "OAI/RepresentationTheory/AlperinWeights/Brauer.lean"
    if source is True:
        url = f"https://raw.githubusercontent.com/openai/math/{OPENAI_REVISION}/lean/{name}"
        with urlopen(url, timeout=60) as response:
            data = response.read()
    else:
        data = source.read_bytes()
    if hashlib.sha256(data).hexdigest() != OPENAI_SHA256:
        raise ValueError("OpenAI Brauer.lean differs from the pinned source")
    print(f"OpenAI {OPENAI_REVISION} · Brauer.lean SHA-256 {OPENAI_SHA256}", flush=True)
    original = root / name
    original.parent.mkdir(parents=True)
    original.write_bytes(data)
    subprocess.run(["lake", "env", "lean", "--trust=0", f"--root={root}", "-o",
                    original.with_suffix(".olean"), original], check=True)
    env = dict(os.environ, LEAN_PATH=str(root))
    subprocess.run(["lake", "env", "lean", "--trust=0", "-o", root / "CompareOpenAI.olean",
                    "CompareOpenAI.lean"], env=env, check=True)
    return env

def inspect_export(path, targets):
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
                if name in targets and "value" in theorem:
                    found.add(name)
            elif line.startswith(b'{"axiom":'):
                axioms.add(names[json.loads(line)["axiom"]["name"]])
    if found != targets:
        raise ValueError(f"Missing theorems: {sorted(targets - found)}")
    if axioms != AXIOMS:
        raise ValueError(f"Unexpected axiom set: {sorted(axioms)}")
    print(f"{len(found)} theorems. Axioms: {sorted(axioms)}", flush=True)
    print(f"Export SHA-256: {digest.hexdigest()}", flush=True)

def replay(directory, checker, reference=None):
    modules, targets, env = MODULES, THEOREMS, None
    if reference:
        env = compile_comparison(directory / "comparison", reference)
        modules = (*MODULES, "CompareOpenAI")
        targets = THEOREMS | {OPENAI_TARGET}
    proof = directory / "proof.jsonl"
    with proof.open("xb") as output:
        subprocess.run(
            ["lake", "env", "leanexport", *modules, "--", *sorted(targets)],
            stdout=output, env=env, check=True,
        )
    inspect_export(proof, targets)
    config = directory / "nanoda.json"

    def run(allowed):
        config.write_text(json.dumps({
            "use_stdin": False,
            "export_file_path": str(proof),
            "permitted_axioms": sorted(allowed),
            "unpermitted_axiom_hard_error": True,
            "num_threads": 2,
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
    parser.add_argument("--openai", nargs="?", const=True, type=lambda s: Path(s).resolve(),
                        metavar="BRAUER.LEAN", help="Also check OpenAI’s formulation using the pinned "
                        "source from GitHub or an identical local file")
    args = parser.parse_args()
    directory = args.keep.resolve() if args.keep else None
    os.chdir(Path(__file__).resolve().parent)
    os.environ["LEAN_ABORT_ON_PANIC"] = "1"
    os.environ["RUST_MIN_STACK"] = "67108864"
    prefix = subprocess.check_output(["lean", "--print-prefix"], text=True).strip()
    checker = Path(prefix) / "bin" / "nanoda_bin"
    if not checker.is_file():
        raise FileNotFoundError(checker)
    subprocess.run(["lake", "build", *MODULES], check=True)
    subprocess.run(["lake", "env", "lean", "--trust=0", "Audit.lean"], check=True)
    if directory:
        directory.mkdir()
        replay(directory, checker, args.openai)
    else:
        with tempfile.TemporaryDirectory() as name:
            replay(Path(name), checker, args.openai)

if __name__ == "__main__":
    main()
