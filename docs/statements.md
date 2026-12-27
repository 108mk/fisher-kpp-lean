# Statement index

Each row links a mathematical claim to its Lean file. Open the named declaration for the exact hypotheses. Numbers follow the revised manuscript. The headings also identify the results if numbering changes in a later version.

## Local estimates and history systems

| Paper result | Lean entry points | Scope |
|---|---|---|
| Lemma 11.1a | [TaylorEndpoint](../FisherKPP/TaylorEndpoint.lean) · `taylorEndpoint_coefficients`, [TaylorLocal](../FisherKPP/TaylorLocal.lean) · `Q_contract`, `endpoint_response`, `endpoint_bound`, `source_stack`, `homogeneous_stack`, [StageSystems](../FisherKPP/StageSystems.lean) · `history_bound` | Convex coefficients and the exceptional zero, with dyadic stage response, stack and history bounds |
| Remark 11.1b | [FiniteProductDegree](../FisherKPP/FiniteProductDegree.lean) · `finiteProduct_degree`, `finiteProduct_convex` | Finite degree and convex expansion only |
| Lemma 11.1c | [TrialHistory](../FisherKPP/TrialHistory.lean) · `trial_identities`, [InverseLowerBounds](../FisherKPP/InverseLowerBounds.lean) · `trial_ratio`, `inverse_lower_bounds` | Trial vector, residuals and two lower bounds |
| Theorem 11.2 | [Theorem11_2](../FisherKPP/Theorem11_2.lean) · `theorem11_2` | Both meshes, history inverses and one-query compression for the normalised generator |
| Perturbed lower bound | [PerturbedLower](../FisherKPP/PerturbedLower.lean) · `perturbation_lower`, `lifted_lower` | Dependence on the perturbation in the stationary direction |

Theorem 11.2 combines [collocation defects](../FisherKPP/DirectDefect.lean), [Chebyshev estimates](../FisherKPP/ChebyshevLocal.lean), [Poisson smoothing](../FisherKPP/PoissonFour.lean), [shifted powers](../FisherKPP/ShiftedPower.lean), the [grid spectrum](../FisherKPP/GridSpectrum.lean) and the [finite lift](../FisherKPP/LiftedGenerator.lean).

## Physical trajectories and shifts

| Paper result | Lean entry points | Scope |
|---|---|---|
| Grid solution used by Theorem 11.3 | [GlobalExistence](../FisherKPP/GlobalExistence.lean) · `global_exists`, [GlobalUniqueness](../FisherKPP/GlobalUniqueness.lean) · `global_exists_unique`, [GlobalNonvanishing](../FisherKPP/GlobalNonvanishing.lean) · `global_nonvanishing` | Global classical solution of the finite grid ODE, uniqueness and nonvanishing |
| Theorem 11.3 | [Theorem11_3](../FisherKPP/Theorem11_3.lean) · `theorem11_3` | Error, probability and resource bounds under the stated shift tolerances |
| Remark 11.4 | [Remark11_4](../FisherKPP/Remark11_4.lean) · `remark11_4`, [ShiftTolerance](../FisherKPP/ShiftTolerance.lean) · `taylor_threshold`, `chebyshev_threshold`, `inverse_lower_test`, `common_tests`, `taylor_transfer`, `chebyshev_transfer` | Precision and rounding, the thresholds $205/1348$, $23/179$, $5/23$, and transfer to coefficients 7 and 36 |
| Reusing a certified gap estimate | [CertifiedGap](../FisherKPP/CertifiedGap.lean) · `certified_gap` | Consequences of a valid certificate |

## Costs and longer steps

| Paper result | Lean entry points | Scope |
|---|---|---|
| Theorem 12.1 | [Theorem12_1](../FisherKPP/Theorem12_1.lean) · `theorem12_1` | Combined result with solver and implementation contracts |
| Theorem 12.1 by assumption | [Theorem12_1Layers](../FisherKPP/Theorem12_1Layers.lean) · `theorem12_1_readout`, `theorem12_1_amplification`, `theorem12_1_costs` | Grid readout, ideal-plane amplification and conditional costs with a common solver bound |
| Constants in the query comparison | [QueryConstants](../FisherKPP/QueryConstants.lean) · `query_constants` | Arithmetic comparison of the listed formulas. Attainment by implementations is outside the claim. |
| Other generator perturbations | [GeneratorPerturbations](../FisherKPP/GeneratorPerturbations.lean) · `other_generator_perturbations` | Fixed-mesh operator error and conditional readout guarantees |
| Proposition 12.2 | [LongTaylor](../FisherKPP/LongTaylor.lean) · `proposition12_2`, `long_pointwise`, `half_step` | Power boundedness, dagger norm comparison, pointwise and induced estimates, least sufficient degree |
| Long-step consequences immediately following Proposition 12.2 | [LongStep](../FisherKPP/LongStep.lean) · `shift_power`, `histories`, `polynomial_link`, `common_mesh`, `readout`, `resource_orders` | Scaled stage and polynomial systems, mass of the marked subspace and cost transfer |
| Accuracy at a fixed degree | [FixedDegree](../FisherKPP/FixedDegree.lean) · `fixed_degree`, `sufficient_degrees`, `rounding`, `integrated_integer`, `preconditioned_costs` | Common-mesh error coefficients, degree growth and integrated encoding without dyadic rounding |
| Interior values | [InteriorValues](../FisherKPP/InteriorValues.lean) · `chebRow_norm`, `cheb_stack_eval`, `cheb_error`, `taylorRow_norm`, `taylor_eval`, `taylor_error`, `short_mesh` | Anchored Chebyshev and scaled Taylor rows, with unweighted errors at every fractional step |
| Resource comparison on the common mesh | [ResourceComparison](../FisherKPP/ResourceComparison.lean) · `CommonMeshResources.common_mesh`, `rows`, `of_implementation`, `multiplier` | Conditional propagation costs for scaled Taylor and integrated Chebyshev, with two-sided bounds on the shared multiplier |

## What Theorem 12.1 establishes

The [combined statement](../FisherKPP/Theorem12_1.lean) keeps the grid hypotheses, the common classical solution, both schemes and the permitted shifts together. The [separate results](../FisherKPP/Theorem12_1Layers.lean) are in `FisherKPP.Physical`.

1. **History matrices and readout.** `theorem12_1_readout` starts from a nonzero nonnegative grid vector with positive diffusion, reaction and gap and $R<1$. For any admissible overlap estimate and tolerance, `ReadoutPair` displays the inequalities for the stage and direct representations of each scheme on its unperturbed mesh. For each normalized solve, $w$ is its projection onto the uniform terminal copies and degree one. The result gives $1/(9Z^2)\le\|w\|^2\le1$ and normalized direction error at most $\varepsilon/2$. These estimates require no solver implementation. `row_readout` also exposes the estimates for any certified row, including the admissible shifted stage systems.
2. **Amplification model.** `theorem12_1_amplification` takes those three inequalities and an `Attempt` satisfying flag, approximation and compilation bounds. `reflectStep` models exact reflections in the real good/bad plane. A uniformly selected iterate has mean success at least $1/4$. Four independent trials give success greater than $2/3$, at most $128Z$ uses including adjoints, and direction error at most $\varepsilon$ up to sign on success. The ideal witness of `Nonempty (Attempt ...)` only shows consistency. Connecting the plane to a constructed quantum circuit is outside this proof.
3. **Conditional resource estimates.** `theorem12_1_costs` assumes the readout estimate and a `CostContract`. A single cap $A_{\max}>0$ on the solver constant fixes $K=12288 A_{\max}$ times `ShiftRobustness.overhead` **before** quantification over schemes, rows, grid sizes, degrees, meshes and tolerances. The theorem applies to every implementation meeting this common cap. A separate unconstrained constant for each instance would not supply this uniform conclusion. Existence of such an implementation family remains an assumption.

### Assumptions and units

`CostContract.uniform` requires $A\le A_{\max}$. The [implementation specification](../FisherKPP/Theorem12_1.lean) in `CostContract.run` supplies $Q_0\le A\kappa\log(2Z/\varepsilon)$ steps with $A>0$, flag probability at least $1/2$, projected solver error at most $\varepsilon/(100Z)$, a contractive output and the elementary error bounds along a compilation sequence. The charges per attempt are bounded by $Q_0$ times $q_H$ generator calls, $N$ input calls and $B_0$ other operations. The proof bounds accumulated error and applies the two gate-cost models in `Counts`. The solver, oracle circuits and elementary gate synthesis are external inputs.

The histories use real-linear equivalences on complex spaces. For the preconditioned rows, `StageAccess` gives an operator identity $L=\alpha P^\dagger U P$ with the other unitaries fixed before a valid generator oracle is supplied. This controls oracle calls. The cost of implementing the fixed operations is a separate assumption.

| Table row | Operator statement in Lean | Remaining implementation assumptions |
|---|---|---|
| Scaled Taylor stages | One controlled generator use, scale $8$ | Gate costs and synthesis of the fixed operations |
| Integrated Chebyshev rows | One controlled generator use, scale $30$ | Gate costs and synthesis of the fixed operations |
| Direct Taylor endpoints | `DirectAccess` gives the polynomial selector with $k$ controlled positions | Assembly and cost of the full history encoding at the stated normalization |
| Direct Chebyshev derivative rows | `DirectAccess` relates the direct matrix to the integrated matrix via coordinate maps. `ordinary_profile` and `derivative_equations` identify the collocation equations. | The Fourier and differentiation encodings, their normalization and gate costs |

For direct rows `scaleEnvelope` bounds the operator norm by $180$ and $180r^{5/2}$ respectively. A norm bound alone supplies no efficient block encoding. All four rows in `RowResult` use an inverse bound of $512C m\mathcal C_\omega$. The sharper bounds $\sqrt{1+46C^2/3}$ and $72C$ for the two unperturbed stage inverses after division by $m\mathcal C_\omega$ are proved in Theorem 11.2.

[QueryConstants](../FisherKPP/QueryConstants.lean) compares the formulas `uniformScale` and `listedInverse` in the manuscript. In particular, the arithmetic uses the direct-row inverse factors $\sqrt{1+2C^2}$ and $14C$. Here the direct operator proofs establish the coarser bounds above. Likewise, the unpadded stage scale formulas in the comparison differ from the proved compression scales $8$ and $30$. The comparison makes no claim about attained costs. `FixedDegree.preconditioned_costs` is an identity obtained by unfolding the preconditioned cost definitions.

## Proposition 12.2 and the common mesh

`LongTaylor.proposition12_2` includes the power bound and $\|v\|\le\|v\|_\dagger\le C\|v\|$ for every vector. For every degree $k\ge4$ and power $j\ge0$ it bounds both $\|P^jv\|_\dagger$ and $\|(P^j-E^j)v\|_\dagger$ before giving the corresponding operator bounds. The pointwise estimates control the defining suprema directly.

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

Propagation excludes classical circuit generation, constructing the input oracle from data, spatial discretisation and estimating observables. These bounds give no extra interior readout guarantee. The last paragraph covered in manuscript order is “Resource comparison” on the common mesh.

## Boundaries of coverage

Some earlier results enter the library only through the special cases needed by the later theorems.

| Manuscript result | Scope at this snapshot |
|---|---|
| Theorem 2.1 and Example 2.2 | This library does not cover the general lower bound for every diagonalizer or the example. |
| Theorem 3.1 | The [remainder induction](../FisherKPP/RelativeSignal.lean) proves positivity of the signed tail (`remainder_bounds`), the alternating identity (`alternating`) and the sitewise relative estimate (`site_bounds`) for the scaled Dirichlet grid under its stated hypotheses. The general Metzler theorem remains outside this library. |
| Lemma 6.1 | [PoissonFour](../FisherKPP/PoissonFour.lean) supplies order four, the case needed for the histories. The arbitrary-order theorem remains outside this library. |
| Theorem 7.1 and Corollary 7.2 | The [extremal inequality](../FisherKPP/HeatKernel.lean), [boundary envelope](../FisherKPP/HeatEnvelope.lean) and [weighted estimates](../FisherKPP/WeightedHeat.lean) support the physical bounds. The full two-sided $\sqrt n$ law and the weight thresholds $1/4$ and $1/2$ are outside this library. |
| Theorem 9.1 and Lemma 9.2 | The implementation assumptions above remain external. The complete circuit constructions and their gate counts are outside this library. |
| Proposition 11.1 and Lemma 11.1a | The dyadic scaling used for Theorem 11.2 is covered. The general scaling criterion and arbitrary-scale endpoint formula remain outside this library. |
| Remark 11.1b | The degree bound and convex expansion are proved. The separate inverse bound with $K_{mk}=\max_{0\le a\le mk}\lVert V^a\rVert$ has no Lean declaration here. |
| Proposition 13.1 and Appendices A and B | The late-time theorem and the appendix results remain outside this snapshot. |

Numerical experiments and empirical comparisons have their own reproducibility checks outside Lean.
