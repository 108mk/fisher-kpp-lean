# fisher-kpp-lean

Lean 4 formalisation of selected results from *Preconditioned quantum Taylor and Chebyshev solvers for dissipative Fisher–KPP equations*.

[Statement index](docs/statements.md) · [Checking and extending the library](docs/verification.md) · [All imports](FisherKPP.lean)

The proofs connect the finite Dirichlet grid and its classical solution to the Taylor and Chebyshev history systems. They cover stability, error bounds, shift perturbations and a resource comparison. The [scope of Theorem 12.1](docs/statements.md#what-theorem-121-establishes) separates readout, ideal amplification and conditional circuit costs. See also [boundaries of coverage](docs/statements.md#boundaries-of-coverage).

## Start with a theorem

| What to check | File | Declaration |
|---|---|---|
| Degree-independent stage bounds | [Theorem 11.2](FisherKPP/Theorem11_2.lean) | `FisherKPP.Theorem11_2.theorem11_2` |
| Robustness under shift perturbations | [Theorem 11.3](FisherKPP/Theorem11_3.lean) | `FisherKPP.Physical.theorem11_3` |
| Resource comparison | [Theorem 12.1](FisherKPP/Theorem12_1.lean) | `FisherKPP.Physical.theorem12_1` |
| Theorem 12.1 by assumption | [Separate statements](FisherKPP/Theorem12_1Layers.lean) | `theorem12_1_readout`, `theorem12_1_amplification`, `theorem12_1_costs` |
| Stability for longer Taylor steps | [Proposition 12.2](FisherKPP/LongTaylor.lean) | `FisherKPP.LongTaylor.proposition12_2` |
| Effect of the longer step on the two Taylor representations | [After Proposition 12.2](FisherKPP/LongStep.lean) | `FisherKPP.LongStep.common_mesh`, `histories`, `resource_orders` |
| Accuracy at a fixed degree | [Fixed-degree comparison](FisherKPP/FixedDegree.lean) | `FisherKPP.FixedDegree.fixed_degree`, `sufficient_degrees`, `integrated_integer` |
| Interior values | [Fractional steps](FisherKPP/InteriorValues.lean) | `FisherKPP.InteriorValues.short_mesh`, `cheb_error` |
| Common-mesh resource comparison | [Conditional costs](FisherKPP/ResourceComparison.lean) | `FisherKPP.CommonMeshResources.common_mesh`, `multiplier` |

## Check the proofs

Use Lean **4.36.0**, Git, Python 3.9 or newer and the dependencies pinned in [lake-manifest.json](lake-manifest.json). On a fresh machine with Elan available, provision the matching binary cache first. Skip the cache command if the dependencies are already present.

```sh
git clone https://github.com/108mk/fisher-kpp-lean.git
cd fisher-kpp-lean
lake exe cache get
LEAN_NUM_THREADS=1 lake env python3 scripts/check.py
```

The last command checks the entire library in dependency order. Each Lean process runs with one worker. The checker records timing, checks the printed axiom dependencies and removes its temporary compilation products automatically. For a smaller first run, check just the endpoint coefficients and their dependencies.

```sh
LEAN_NUM_THREADS=1 lake env python3 scripts/check.py FisherKPP.TaylorEndpoint
```

## Scope

The library proves results about the spatially discretised Fisher–KPP equation and the algorithms in the stated model. The cost results quantify over implementations satisfying the specified coherent solver, oracle access, compilation and per-operation cost hypotheses. The [statement index](docs/statements.md) explains these boundaries. The repository does not claim a verified gate-level implementation or cover the entire manuscript.

The formalisation was developed with AI assistance. For a reproducible citation, record the exact commit and the declaration names. A link to a specific snapshot has the form `https://github.com/108mk/fisher-kpp-lean/tree/COMMIT`.
