# Statement index

Each row links a mathematical claim to its Lean file. Open the named declaration for the exact hypotheses. Numbers follow the revised manuscript. The headings also identify the results if numbering changes in a later version.

## Local estimates and history systems

| Paper result | Lean entry points | Scope |
|---|---|---|
| Lemma 11.1a | [TaylorEndpoint](../FisherKPP/TaylorEndpoint.lean) · `taylorEndpoint_coefficients`, [TaylorLocal](../FisherKPP/TaylorLocal.lean) · `endpoint_response`, `source_stack` | Convex coefficients, the exceptional zero, response and stack bounds |
| Remark 11.1b | [FiniteProductDegree](../FisherKPP/FiniteProductDegree.lean) · `finiteProduct_degree`, `finiteProduct_convex` | Finite degree and convex expansion |
| Lemma 11.1c | [TrialHistory](../FisherKPP/TrialHistory.lean) · `trial_identities`, [InverseLowerBounds](../FisherKPP/InverseLowerBounds.lean) · `trial_ratio`, `inverse_lower_bounds` | Trial vector, residuals and two lower bounds |
| Theorem 11.2 | [Theorem11_2](../FisherKPP/Theorem11_2.lean) · `theorem11_2` | Both meshes, history inverses and one-query compression for the normalised generator |
| Perturbed lower bound | [PerturbedLower](../FisherKPP/PerturbedLower.lean) · `perturbation_lower`, `lifted_lower` | Dependence on the perturbation in the stationary direction |

Theorem 11.2 combines [collocation defects](../FisherKPP/DirectDefect.lean), [Chebyshev estimates](../FisherKPP/ChebyshevLocal.lean), [Poisson smoothing](../FisherKPP/PoissonFour.lean), [shifted powers](../FisherKPP/ShiftedPower.lean), the [grid spectrum](../FisherKPP/GridSpectrum.lean) and the [finite lift](../FisherKPP/LiftedGenerator.lean).

## Physical trajectories and shifts

| Paper result | Lean entry points | Scope |
|---|---|---|
| Grid solution used by Theorem 11.3 | [GlobalExistence](../FisherKPP/GlobalExistence.lean) · `global_exists`, [GlobalUniqueness](../FisherKPP/GlobalUniqueness.lean) · `global_exists_unique`, [GlobalNonvanishing](../FisherKPP/GlobalNonvanishing.lean) · `global_nonvanishing` | Global classical solution of the finite grid ODE, uniqueness and nonvanishing |
| Theorem 11.3 | [Theorem11_3](../FisherKPP/Theorem11_3.lean) · `theorem11_3` | Error, probability and resource bounds under the stated shift tolerances |
| Remark 11.4 | [Remark11_4](../FisherKPP/Remark11_4.lean) · `remark11_4` | Choice of shift tolerance |
| Reusing a certified gap estimate | [CertifiedGap](../FisherKPP/CertifiedGap.lean) · `certified_gap` | Consequences of a valid certificate |

## Costs and longer steps

| Paper result | Lean entry points | Scope |
|---|---|---|
| Theorem 12.1 | [Theorem12_1](../FisherKPP/Theorem12_1.lean) · `theorem12_1` | Direct and preconditioned representations, readout and costs |
| Constants in the query comparison | [QueryConstants](../FisherKPP/QueryConstants.lean) · `query_constants` | Comparison of sufficient upper estimates |
| Other generator perturbations | [GeneratorPerturbations](../FisherKPP/GeneratorPerturbations.lean) · `other_generator_perturbations` | Fixed-mesh operator error and conditional readout guarantees |
| Proposition 12.2 | [LongTaylor](../FisherKPP/LongTaylor.lean) · `proposition12_2` | Powers and least sufficient Taylor degree for the common mesh |
| Long-step consequences immediately following Proposition 12.2 | [LongStep](../FisherKPP/LongStep.lean) · `shift_power`, `histories`, `polynomial_link`, `common_mesh`, `readout`, `resource_orders` | Scaled stage and polynomial systems, mass of the marked subspace and cost transfer |
| Accuracy at a fixed degree | [FixedDegree](../FisherKPP/FixedDegree.lean) · `fixed_degree`, `sufficient_degrees`, `rounding`, `integrated_integer`, `preconditioned_costs` | Common-mesh error coefficients, degree growth and integrated encoding without dyadic rounding |
| Interior values | [InteriorValues](../FisherKPP/InteriorValues.lean) · `chebRow_norm`, `cheb_stack_eval`, `cheb_error`, `taylorRow_norm`, `taylor_eval`, `taylor_error`, `short_mesh` | Anchored Chebyshev and scaled Taylor rows, with unweighted errors at every fractional step |

### Reading the hypotheses

The matrix and propagation estimates are mathematical statements about the grid and finite history systems. A proof about an implementation quantifies over implementations satisfying the given solver, access, error and gate-cost contracts. For example, inspect `Implementation` and `Counts` in Theorem 12.1 alongside its final statement. The solver itself, elementary gate synthesis and input oracle construction are outside this library.

In the long-step estimates, the polynomial uses the full step $X=\tau H$, with $\|X\|\le2$. The norm controlling its powers comes from $B=-X/2$. The implementation uses one generator branch for the scaled stages and $k$ controlled positions for a degree-$k$ polynomial link. The cost transfer uses the existing work and gate functions, with a larger absolute constant. These estimates do not order actual runtimes.

The fixed-degree result compares sufficient error bounds. It makes no claim about the ratio of measured errors. The integer Chebyshev degree and the least permitted dyadic degree can differ. For instance, `rounding_example` checks that at $\Lambda=3$ they are 5 and 8. The integrated encoding is proved at the least integer degree. The dyadic test remains available for the Fourier implementation.

Both interior estimates apply to the unweighted full lift after any number $j\ge 0$ of completed intervals. The Chebyshev row has Euclidean norm at most $3$ including the start. At $x=1$ it returns the interval start (`cheb_start`), and at $x=-1$ it agrees with the history endpoint (`cheb_end`). As $x$ runs from $1$ to $-1$, it evaluates the anchored polynomial at time $(j+(1-x)/2)\tau$. For $r\ge4$, $B=-\tau H/2$, $\|B\|\le1$ and $\|(I-B)^a\|\le C$ for every natural $a$, the error is at most $24C\|y_0\|/(2^r r!)$ with $C\ge1$.

The Taylor row evaluates $P_k(\theta X)$ on the interval start and has norm at most $\sqrt{2}$ for $0\le\theta\le1$. Its stage-zero coefficient is $1$ even at $\theta=0$. For $k\ge3$, $X=\tau H$, $\|X\|\le1$ and $\|(I+X)^a\|\le C$ for every natural $a$ with $C\ge1$, `fractional_contract` propagates the endpoint error in the same dagger norm. The coefficient $5$ in `endpoint_error` and the additional $1$ in `exact_sample_remainder` give $6C\|y_0\|/(k+1)!$ at time $(j+\theta)\tau$. On the short grid mesh $m=\lceil T\alpha_H\rceil$, `short_mesh` derives the operator bounds and the degree floor.

These are evaluation and discretisation estimates. They give no quantum speedup or cost bound for selecting a time, preparing an observable or recovering classical values. Coverage stops before the following paragraph on resource comparison.
