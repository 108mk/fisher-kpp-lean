# Reproducing the checks

## Environment

The [toolchain file](../lean-toolchain) selects Lean 4.36.0. The [Lake manifest](../lake-manifest.json) fixes Mathlib to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and locks its transitive dependencies. The only external Lean imports in the proof sources are Mathlib modules. The library has no dependency on a private project.

For the initial setup, see the [README](../README.md). Check that `lean --version` in the project root reports the pinned version. Reuse an existing matching Mathlib cache when available. Never commit the cache or generated compiler products.

## Serial checker

Run these commands from the repository root, one at a time.

```sh
# All source modules and the aggregate import
LEAN_NUM_THREADS=1 lake env python3 scripts/check.py

# One statement with its transitive local prerequisites
LEAN_NUM_THREADS=1 lake env python3 scripts/check.py FisherKPP.LongTaylor

# Retain intermediate imports in a new directory for a separate replay
LEAN_NUM_THREADS=1 lake env python3 scripts/check.py --output .lake/replay FisherKPP.LongStep
LEAN_NUM_THREADS=1 lake env sh -c 'LEAN_PATH="$PWD/.lake/replay:$LEAN_PATH" lean -j1 -R . FisherKPP/LongStep.lean'
```

The first command is the recommended release check. The second and third examples are alternatives for development. Choose a new output directory for each retained run. The default checker uses an automatically cleaned directory.

[The checker](../scripts/check.py) reads the local import graph and requires every source to be reachable from [FisherKPP.lean](../FisherKPP.lean) on a full run. It invokes Lean once per module, rejects warnings and failures, and compares the ordered `#print axioms` requests with Lean's responses. The permitted standard axioms are `propext`, `Classical.choice` and `Quot.sound`. A source scan flags prohibited shortcuts. The scan is intentionally conservative and also sees comments. The proof terms are checked by Lean.

Elapsed times include process startup. On macOS the script reports maximum resident set size and peak memory footprint in bytes from `/usr/bin/time -l`. With GNU time on Linux it reports peak RSS in KiB. Take the maximum of the individual peaks, since the checks run sequentially. File-backed memory can contribute substantially to RSS.

## Adding a result

1. Add a module under `FisherKPP/`, importing its immediate prerequisites. Use one import per line and the existing module syntax. Keep the numerical parameters and model hypotheses visible in the theorem statement.
2. Include `#print axioms` for the new declarations. Avoid proof placeholders, new axioms and native decision procedures.
3. Add the module to the aggregate imports or make it reachable through a later entry. Update the [statement index](statements.md) with a link to the source, the declaration name, assumptions and any difference from the paper.
4. Check the module and its prerequisites, then run the full serial check before release. Review the formal statements against the exact paper version independently of the kernel check. Record the commit, toolchain and dependency pins with the release.

Keep the published paper's commit fixed. Describe subsequent corrections in new commits and link each new manuscript version to its corresponding snapshot.
