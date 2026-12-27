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
| Resource comparison on the common mesh | [ResourceComparison](../FisherKPP/ResourceComparison.lean) · `CommonMeshResources.common_mesh`, `rows`, `of_implementation`, `multiplier` | Conditional propagation costs for scaled Taylor and integrated Chebyshev, with two-sided bounds on the shared multiplier |

### Reading the hypotheses

The matrix and propagation estimates are mathematical statements about the grid and finite history systems. A proof about an implementation quantifies over implementations satisfying the given solver, access, error and gate-cost contracts. For example, inspect `Implementation` and `Counts` in Theorem 12.1 alongside its final statement. The solver itself, elementary gate synthesis and input oracle construction are outside this library.

In the long-step estimates, the polynomial uses the full step $X=\tau H$, with $\|X\|\le2$. The norm controlling its powers comes from $B=-X/2$. The implementation uses one generator branch for the scaled stages and $k$ controlled positions for a degree-$k$ polynomial link. The cost transfer uses the existing work and gate functions, with a larger absolute constant. These estimates do not order actual runtimes.

The fixed-degree result compares sufficient error bounds. It makes no claim about the ratio of measured errors. The integer Chebyshev degree and the least permitted dyadic degree can differ. For instance, `rounding_example` checks that at $\Lambda=3$ they are 5 and 8. The integrated encoding is proved at the least integer degree. The dyadic test remains available for the Fourier implementation.

Both interior estimates apply to the unweighted full lift after any number $j\ge 0$ of completed intervals. The Chebyshev row has Euclidean norm at most $3$ including the start. At $x=1$ it returns the interval start (`cheb_start`), and at $x=-1$ it agrees with the history endpoint (`cheb_end`). As $x$ runs from $1$ to $-1$, it evaluates the anchored polynomial at time $(j+(1-x)/2)\tau$. For $r\ge4$, $B=-\tau H/2$, $\|B\|\le1$ and $\|(I-B)^a\|\le C$ for every natural $a$, the error is at most $24C\|y_0\|/(2^r r!)$ with $C\ge1$.

The Taylor row evaluates $P_k(\theta X)$ on the interval start and has norm at most $\sqrt{2}$ for $0\le\theta\le1$. Its stage-zero coefficient is $1$ even at $\theta=0$. For $k\ge3$, $X=\tau H$, $\|X\|\le1$ and $\|(I+X)^a\|\le C$ for every natural $a$ with $C\ge1$, `fractional_contract` propagates the endpoint error in the same dagger norm. The coefficient $5$ in `endpoint_error` and the additional $1$ in `exact_sample_remainder` give $6C\|y_0\|/(k+1)!$ at time $(j+\theta)\tau$. On the short grid mesh $m=\lceil T\alpha_H\rceil$, `short_mesh` derives the operator bounds and the degree floor.

These are evaluation and discretisation estimates. They give no quantum speedup or cost bound for selecting a time, preparing an observable or recovering classical values.

### Resource comparison on the common mesh

For a nonzero nonnegative grid input $x$ with $n\ge1$, take $D,\beta,T,\delta>0$, $R=\beta\|x\|/\delta<1$, $0<\varepsilon\le1$ and a positive lower bound $\alpha_0$ on the first sine overlap of the normalized input. Both histories use $N=\lceil\log(8/\varepsilon)/\log(1/R)\rceil$, $C^2=\sum_{j=0}^{N-1}R^j$, $\alpha_H=N(4h-a+\sqrt R\,\delta)+\delta$ and $m=\lceil T\alpha_H/2\rceil$. With $\Lambda=C^2(1+R)/(\varepsilon\alpha_0)$, take the least $k\ge4$ with $(k+1)!\ge(14/5)2^{k+1}(1+8\Lambda)$ for the scaled full step and the least integer $r\ge4$ with $2^r r!\ge192\Lambda$ for the integrated rows. The latter needs no dyadic Fourier rounding.

For $d=k$ or $r$, put $W=m(1+R)C^2\log(2C(1+R)/\varepsilon)$, $B=N\log(2nN)+\log^2(2+m+d)$ and $\ell=\lceil\log_2(2+WB/\varepsilon)\rceil$. Each encoding uses one generator call. For nonnegative primitive costs in the Clifford+$T$ model, `Bounds` gives

$$
Q_F\le K W,\qquad Q_x\le K N W,\qquad
G_{\rm CT}\le K W(Ng_x+g_F+B\ell^4).
$$

`Row` assumes a fixed solver constant $A>0$, at most $A\kappa\log(2z/\varepsilon)$ steps per attempt and at most $128z$ uses including adjoints. Here $K=12288\,A f$ times `ShiftRobustness.overhead`. Scaled Taylor uses `longCondition` with $z=65536C(1+R)$ and $f=16384$. Integrated Chebyshev uses `conditionBudget` with $z=8192C(1+R)$ and $f=1$. Both select `direct = false`. The factors are absolute apart from fixed solver and access conventions. `of_implementation` uses the solver fields of `Physical.Implementation`. The estimates remain conditional on the oracle, compilation, per-operation precision and success contracts. They do not construct an implementation. For the explicit stencil and reaction, external matrix calls vanish and $g_F=0$, while the generator gates still count.

For $U=\sqrt{1/(1-R)}$ and $L=(1+T\alpha_H)\log(2/\varepsilon)$, `multiplier` proves

$$
L/3\le W\le (1+R)U^2\left(1+\frac{\log(U(1+R))}{\log 2}\right)L.
$$

This holds even for $m=1$ and varying $N$. Only the upper constant depends on $R$. The scale $\alpha_H$ retains both $N$ and $h$. The lower estimate concerns $W$ alone. Condition-number lower bounds apply to the specified weighted history matrices on their stated meshes. Neither gives a lower bound on solver calls or gates, optimality, a runtime ordering or a quantum advantage.

Propagation excludes classical circuit generation, constructing the input oracle from data, spatial discretisation and estimating observables. These bounds give no extra interior readout guarantee. Coverage ends with “Resource comparison” on the common mesh.
