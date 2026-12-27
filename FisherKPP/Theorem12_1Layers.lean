module

public import FisherKPP.Theorem12_1

/-!
# Theorem 12.1 by assumption

The combined statement remains in Theorem12_1. Here the first result starts
with grid data. The second analyzes ideal reflections for an admissible attempt.
The third derives a single cost multiplier for all covered implementations.
-/

set_option Elab.async false
set_option autoImplicit false
set_option relaxedAutoImplicit false

open Real FisherKPP.TrialHistory FisherKPP.InverseBounds FisherKPP.Stages
open FisherKPP.GridSpectrum FisherKPP.ShiftedPower FisherKPP.Theorem11_2
open FisherKPP.ShiftRobustness
open FisherKPP.LiftedGenerator (Lift project)

namespace FisherKPP.Physical
public section
noncomputable section

variable {n N m d : ℕ} {D a β R ε : ℝ}

/-- Extract the mathematical estimates for any row, including admissible
shift perturbations. No implementation witness is needed. -/
theorem row_readout [NeZero n] [NeZero N] {direct : Bool} {s : Scheme}
    {l : ℕ} {y : Lift ℂ n N} {target : Sites ℂ n}
    {e : History (Lift ℂ n N) m l ≃L[ℝ] History (Lift ℂ n N) m l}
    (h : RowResult direct s m d N R ε y target e) :
    let C := liftCost R N
    let w := copies project (solvedState e y)
    inverseNorm e ≤ m * clockCost (clock m) m * (512*C) ∧
    ‖e.toContinuousLinearMap‖ ≤ scaleEnvelope direct s d ∧
    1/(9*Z C R^2) ≤ ‖w‖^2 ∧ ‖w‖^2 ≤ 1 ∧
    ‖direction w - direction target‖ ≤ ε/2 :=
  ⟨h.2.1, h.2.2.1, h.2.2.2.2.1⟩

/-- Explicit readout inequalities on one mesh for the stage and direct systems. -/
@[expose] def ReadoutPair [NeZero n] [NeZero N] (s : Scheme) (m d : ℕ)
    (A R ε τ : ℝ) (H : Module.End ℝ (Lift ℂ n N)) (y : Lift ℂ n N)
    (target : Sites ℂ n) : Prop :=
  let C := liftCost R N
  ∃ e : History (Lift ℂ n N) m d ≃L[ℝ] History (Lift ℂ n N) m d,
    Represents s (clock m) τ H e ∧ StageAccess s m d A H e ∧
    inverseNorm e ≤ m * clockCost (clock m) m * (512*C) ∧
    ‖e.toContinuousLinearMap‖ ≤ scale s ∧
    (let w := copies project (solvedState e y)
     1/(9*Z C R^2) ≤ ‖w‖^2 ∧ ‖w‖^2 ≤ 1 ∧ ‖direction w - target‖ ≤ ε/2) ∧
    ∃ f : History (Lift ℂ n N) m (width s d) ≃L[ℝ] History (Lift ℂ n N) m (width s d),
      DirectRows s m d τ H f ∧ DirectAccess s m d τ A H e f ∧
      inverseNorm f ≤ m * clockCost (clock m) m * (512*C) ∧
      ‖f.toContinuousLinearMap‖ ≤ scaleEnvelope true s d ∧
      (let w := copies project (solvedState f y)
       1/(9*Z C R^2) ≤ ‖w‖^2 ∧ ‖w‖^2 ≤ 1 ∧ ‖direction w - target‖ ≤ ε/2)

/-- Both representations for each scheme on its unperturbed mesh. The
displayed components are projections of the exact normalized solves onto
the uniform terminal copies and physical degree one. The same trajectory
works for every horizon and tolerance. StageAccess and DirectAccess make
different assertions about use of the generator oracle. -/
theorem theorem12_1_readout [NeZero n] (x : Sites ℝ n)
    (hx : ∀ i, 0 ≤ x i) (hne : x ≠ 0) (hD : 0 < D) (hβ : 0 < β)
    (hδ : 0 < gap n D a) (hr : β*‖x‖ / gap n D a < 1) :
    let R := β*‖x‖ / gap n D a
    let v := direction x
    ∃ u : Curve n, Solution D a β ‖x‖ v u ∧ (∀ i : Fin n, u 0 i = x i) ∧
      (∀ T : ℝ, 0 ≤ T → 0 < ‖embed (u T)‖) ∧
      ∀ α₀ : ℝ, 0 < α₀ → α₀ ≤ transform n v 0 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ s : Scheme,
      let N := order R ε
      let A := normalization n N D a R
      ∃ hN : NeZero N, letI := hN; ∃ d : ℕ, IsLeast {j | eligible s (accuracy R ε α₀) j} d ∧
      ∀ T : ℝ, 0 < T →
        let m := ⌈T*A/budget s⌉₊
        ReadoutPair s m d A R ε (T/(m:ℝ)) (G n N hD a R) (initial N (√R) v)
          (direction (embed (u T))) := by
  intro R v
  obtain ⟨_,_,u,hu,hx0,_,hn,hrun⟩ := theorem12_1 x hx hne hD hβ hδ hr
  refine ⟨u,hu,hx0,hn,?_⟩
  intro α₀ hα hav ε he he1 s N A
  have both := hrun α₀ hα hav ε he he1
  have scheme : ResourceComparison s hD a R ε α₀ v u := by
    cases s
    · exact both.1
    · exact both.2
  obtain ⟨hN,d,hd,ht⟩ := scheme
  let _ : NeZero N := hN
  refine ⟨hN,d,hd,?_⟩
  intro T hT m
  have base := (ht T hT).1
  unfold Comparison at base
  simp only [zero_smul, add_zero] at base
  obtain ⟨_,_,e,rep,hnorm,access,row,other⟩ := base
  obtain ⟨f,hf,haccess,df,_⟩ := other trivial
  have re := row_readout row
  have rf := row_readout df
  exact ⟨e,rep,access,re.1,hnorm,re.2.2,f,hf,haccess,rf⟩

/-- The exact good/bad plane model. The input satisfies the flag, solver
and compilation error contract. The success expression uses four independent
trials. A successful direction is determined up to a real sign. -/
theorem theorem12_1_amplification {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {w y : V} {z : ℝ}
    (hmass : 1/(9*z^2) ≤ ‖w‖^2) (hunit : ‖w‖^2 ≤ 1)
    (hdir : ‖direction w - direction y‖ ≤ ε/2)
    (hz : 1 ≤ z) (he : 0 < ε) (he1 : ε ≤ 1) (t : Attempt w z ε) :
    let θ := arcsin (‖t.compiled‖/√2)
    ∃ k : ℕ, let J : ℕ := 2^k;
      (8*z ≤ (J:ℝ) ∧ (J:ℝ) < 16*z ∧
        ∀ i : ℕ, 8*z ≤ (↑(2^i : ℕ) : ℝ) → k ≤ i) ∧
      1/4 ≤ meanSuccess θ J ∧ meanSuccess θ J ≤ 1 ∧
      2/3 < 1-(1-meanSuccess θ J)^4 ∧
      (4:ℝ)*(2*J-1) ≤ 128*z ∧
      ∀ j < J, (orbit θ j).1 ≠ 0 →
        ∃ σ : ℝ, |σ| = 1 ∧
          ‖σ • direction ((orbit θ j).1 • direction t.compiled) - direction y‖ ≤ ε :=
  amplify ⟨hmass,hunit,hdir⟩ hz he he1 t

/-- One row of the conditional resource claim. Fix Amax independently of
the problem parameters. The coherent solver, oracle access and synthesis
assumptions are the fields of Implementation. These include the flag and
accuracy requirements, the solver step bound, the per-operation precision
bounds and the three operation budgets. The parameter Amax bounds the
solver constant for this row. No existence of circuits is asserted. -/
structure CostContract (Amax : ℝ) (direct : Bool) (s : Scheme)
    (n N m d : ℕ) (C R ε : ℝ) {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (w : V) where
  run : Implementation w (Z C R) ε (conditionBudget direct s m d C)
    (queryFactor direct s d) N (rowWork direct s m d C R ε) (rowGates direct s n N m d)
  uniform : run.A ≤ Amax

/-- Choose the common multiplier before the grid, mesh, scheme, tolerance
and implementation. Both gate models charge the same amplified step budget.
The normalization, per-step costs and synthesis are those of CostContract. -/
theorem theorem12_1_costs (Amax : ℝ) (hA : 0 < Amax) :
    ∃ K : ℝ, 0 < K ∧ K = 12288*Amax*overhead ∧
      ∀ (direct : Bool) (s : Scheme) (n N m d : ℕ) [NeZero n] [NeZero N]
        (C R ε : ℝ), 1 ≤ m → 1 ≤ d → 1 ≤ C → 0 < R → 0 < ε → ε ≤ 1 →
      ∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {w y : V},
        Readable w y (Z C R) ε →
      ∀ c : CostContract Amax direct s n N m d C R ε w,
        let q := queryFactor direct s d
        let W := rowWork direct s m d C R ε
        let B := rowGates direct s n N m d
        let l := precision W B ε
        let steps := 128 * Z C R * c.run.Q₀
        (∃ t : Attempt w (Z C R) ε,
          t.compiled = c.run.hybrid c.run.changes ∧ Amplified t y) ∧
        steps ≤ K*W ∧ q*steps ≤ K*(q*W) ∧ N*steps ≤ K*(N*W) ∧
        ∀ gx gF : ℝ, 0 ≤ gx → 0 ≤ gF →
          steps*(N*gx+q*gF+B) ≤ K*(W*(N*gx+q*gF+B)) ∧
          steps*(N*gx+q*gF+B*l^4) ≤ K*(W*(N*gx+q*gF+B*l^4)) := by
  refine ⟨12288*Amax*overhead, by unfold overhead; positivity, rfl, ?_⟩
  intro direct s n N m d hn hN C R ε hm hd hc hr he he1 V inst ip w y hw c
  have hz : 1 ≤ Z C R := by
    unfold Z
    nlinarith [one_le_mul_of_one_le_of_one_le hc (show 1 ≤ 1+R by linarith)]
  have ha := accounting (n := n) (N := N) direct s hm hd hc hr he he1
  obtain ⟨t,ht,hamp,_⟩ := realize_costs hm hd hc hr he he1 hz hw ha c.run
  have hs := c.run.solver_steps
  have hp := nonneg_of_mul_nonneg_right (c.run.Qpos.trans hs) c.run.Apos
  have cap := hs.trans (mul_le_mul_of_nonneg_right c.uniform hp)
  exact ⟨⟨t,ht,hamp⟩, ha.2.2.2.2 Amax c.run.Q₀ (128*Z C R) hA c.run.Qpos
    (mul_nonneg (by norm_num) (zero_le_one.trans hz)) cap le_rfl⟩

#print axioms row_readout
#print axioms ReadoutPair
#print axioms theorem12_1_readout
#print axioms theorem12_1_amplification
#print axioms CostContract
#print axioms theorem12_1_costs

end
end
end FisherKPP.Physical
