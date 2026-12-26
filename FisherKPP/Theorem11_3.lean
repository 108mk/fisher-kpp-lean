module

public import FisherKPP.GlobalNonvanishing

/-!
# Theorem 11.3. Robustness of the two preconditioned histories
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset FisherKPP.TrialHistory FisherKPP.InverseBounds FisherKPP.Stages
open FisherKPP.GridSpectrum FisherKPP.ShiftedPower FisherKPP.Theorem11_2
open FisherKPP.ShiftRobustness
open FisherKPP.LiftedGenerator (Lift project project_norm)
namespace FisherKPP.Physical
public section
noncomputable section

variable {n N m d : ℕ} {s : Scheme} {τ C ζ T R ε α₀ D a β α U : ℝ}

section Solve
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {H : Module.End ℝ E}

/-- Only the first start row is populated. The dyadic factor disappears
upon normalization. -/
@[expose] def startRows (m : ℕ) (y : E) : Rows E where
  start i := if i = 1 then clock m 1 • y else 0
  aux _ _ := 0
  copy _ := 0

theorem start_norm (hm : 1 ≤ m) (d : ℕ) (y : E) :
    ‖(startRows m y).pack m d‖ = clock m 1 * ‖y‖ := by
  have hw := ((clock_weights m).1 1 le_rfl hm).1
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hw.le (norm_nonneg _))).mp
  rw [pack_norm_sq]
  have h0 : 0 ∈ range m := mem_range.mpr hm
  rw [sum_eq_single_of_mem 0 h0]
  · simp [startRows,norm_smul,Real.norm_of_nonneg hw.le]
  · intro i _ hi
    simp [startRows,hi]

private theorem unit_direction {x : E} (hx : 0 < ‖x‖) : ‖direction x‖ = 1 := by
  rw [direction,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hx).le,inv_mul_cancel₀ hx.ne']

/-- Identify the inverse image using every row of the shifted operator.
The equivalence may be any implementation of these rows. -/
theorem inverse_start [FiniteDimensional ℝ E] (p : Path s m d τ C ζ H) (hm : 1 ≤ m) (y : E)
    {e : History E m d ≃L[ℝ] History E m d}
    (he : Represents s (clock m) τ (H + ζ • 1) e) :
    e.symm ((startRows m y).pack m d) = (history p y).pack m d := by
  apply e.injective
  rw [e.apply_symm_apply, he]
  obtain ⟨h₁,h₂,h₃⟩ := history_rows p hm y
  apply PiLp.ext
  rintro ((i | ⟨i,j⟩) | i)
  · change (if i.val + 1 = 1 then clock m 1 • y else 0) = _
    simp only [show i.val + 1 = 1 ↔ i.val = 0 by omega]
    exact (h₁ i.val i.isLt).symm
  · exact (h₂ (i.val+1) (j.val+1) (Nat.succ_pos _) j.isLt).symm
  · exact (h₃ i.val).symm

/-- Uniform bra on the m terminal labels followed by the spatial projection. -/
@[expose] def copies (π₁ : E →ₗ[ℝ] V) (x : History E m d) : V :=
  (Real.sqrt m)⁻¹ • ∑ i : Fin m, π₁ (x (.inr i))

theorem copies_direction [FiniteDimensional ℝ E] (p : Path s m d τ C ζ H) (hm : 1 ≤ m)
    (π₁ : E →ₗ[ℝ] V) (y : E) :
    copies π₁ (direction ((history p y).pack m d)) =
      (Real.sqrt m / ‖(history p y).pack m d‖) • π₁ ((p.P^m) y) := by
  let x := (history p y).pack m d
  have hh (i : Fin m) : π₁ (direction x (.inr i)) = ‖x‖⁻¹ • π₁ ((p.P^m) y) := by
    change π₁ (‖x‖⁻¹ • (p.P^m) y) = _
    rw [map_smul]
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hq := Real.sqrt_pos.mpr hm'
  change (Real.sqrt m)⁻¹ • ∑ i : Fin m, π₁ (direction x (.inr i)) = _
  simp only [hh,sum_const,card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
  rw [← mul_assoc,show (Real.sqrt m)⁻¹ * (m:ℝ) = Real.sqrt m by
    rw [mul_comm,← div_eq_mul_inv,div_eq_iff hq.ne',← sq,Real.sq_sqrt hm'.le],
    div_eq_mul_inv]

/-- The actual state obtained by normalizing the inverse of the unit
right-hand side. Both normalizations used below are proved nonzero. -/
@[expose] def solvedState (e : History E m d ≃L[ℝ] History E m d) (y : E) :=
  direction (e.symm (direction ((startRows m y).pack m d)))

/-- Evaluate the squared amplitude and direction of the very same solve.
The upper bound one follows from the copy contribution to history energy. -/
theorem inverse_readout [FiniteDimensional ℝ E] (p : Path s m d τ C ζ H) (hm : 1 ≤ m)
    (π₁ : E →ₗ[ℝ] V) (hπ : ∀ x, ‖π₁ x‖ ≤ ‖x‖) {y : E} (hy : 0 < ‖y‖)
    (hp : 0 < ‖π₁ ((p.P^m) y)‖)
    {e : History E m d ≃L[ℝ] History E m d}
    (he : Represents s (clock m) τ (H + ζ • 1) e) :
    let b := direction ((startRows m y).pack m d)
    let z := solvedState e y
    let w := copies π₁ z
    ‖b‖ = 1 ∧ 0 < ‖e.symm b‖ ∧ ‖z‖ = 1 ∧
    z = direction ((history p y).pack m d) ∧
    0 < ‖w‖ ∧ ‖direction w‖ = 1 ∧ direction w = direction (π₁ ((p.P^m) y)) ∧
    ‖w‖^2 = probability p π₁ y ∧ ‖w‖^2 ≤ 1 := by
  intro b z w
  have hb : 0 < ‖(startRows m y).pack m d‖ := by
    rw [start_norm hm]
    exact mul_pos ((clock_weights m).1 1 le_rfl hm).1 hy
  have hb1 : ‖b‖ = 1 := unit_direction hb
  have hinv : 0 < ‖e.symm b‖ := by
    apply norm_pos_iff.mpr
    intro h
    have hb0 : b = 0 := e.symm.injective (h.trans (map_zero e.symm).symm)
    rw [hb0,norm_zero] at hb1
    exact zero_ne_one hb1
  let x := (history p y).pack m d
  have hx : 0 < ‖x‖ := by
    rw [show x = _ from (inverse_start p hm y he).symm]
    apply norm_pos_iff.mpr
    intro h
    exact (norm_pos_iff.mp hb) (e.symm.injective (h.trans (map_zero e.symm).symm))
  have hz : z = direction x := by
    change direction (e.symm (‖(startRows m y).pack m d‖⁻¹ • (startRows m y).pack m d)) = _
    rw [map_smul,positive_scale (inv_pos.mpr hb),inverse_start p hm y he]
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hq := div_pos (Real.sqrt_pos.mpr hm') hx
  have hw : w = (Real.sqrt m / ‖x‖) • π₁ ((p.P^m) y) :=
    (congrArg (copies π₁) hz).trans (copies_direction p hm π₁ y)
  have hw' : 0 < ‖w‖ := by
    rw [hw,norm_smul,Real.norm_of_nonneg hq.le]
    exact mul_pos hq hp
  have hprob : ‖w‖^2 = probability p π₁ y := by
    rw [hw,norm_smul,Real.norm_of_nonneg hq.le,mul_pow,div_pow,
      Real.sq_sqrt hm'.le,div_mul_eq_mul_div]
    rfl
  refine ⟨hb1,hinv,unit_direction hinv,hz,hw',unit_direction hw',?_,hprob,?_⟩
  · rw [hw,positive_scale hq]
  · rw [hprob,probability,div_le_iff₀ (sq_pos_of_pos hx),one_mul,history_energy]
    exact (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hπ _) 2) hm'.le).trans
        (le_add_of_nonneg_left (sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)))

end Solve

/-- Resource bounds of cmp:res for one generator call per encoding.
The invocation model is the same Charges interface as in ShiftRobustness.
The solver constant A is independent of the problem parameters. -/
@[expose] def Resources (s : Scheme) (n N m d : ℕ) (U C R ε : ℝ) : Prop :=
  let term := solverTerm s m U C R ε
  let W := work m C R ε
  let B₀ := otherGates m d (N * Real.log (2*(n:ℝ)*N))
  let l := precision W B₀ ε
  term ≤ overhead * W ∧
  ∀ A gx gF : ℝ, 0 ≤ A → 0 ≤ gx → 0 ≤ gF →
    ∀ b : Charges N A term gx gF B₀ l,
      b.generatorCalls ≤ (A*overhead)*W ∧
      b.inputCalls ≤ (A*overhead)*(N*W) ∧
      b.rotations ≤ (A*overhead)*(W*(N*gx + gF + B₀)) ∧
      b.cliffordT ≤ (A*overhead)*(W*(N*gx + gF + B₀*l^4))

theorem resources_of_budget [NeZero n] [NeZero N]
    (ht : solverTerm s m U C R ε ≤ overhead * work m C R ε) :
    Resources s n N m d U C R ε := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hN : (1:ℝ) ≤ N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hb : 0 ≤ (N:ℝ) * Real.log (2*(n:ℝ)*N) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hn) hN))
  exact ⟨ht,fun _ _ _ hA hx hf b => cost_transfer hA hx hf hb ht b⟩

/-- Packing is onto. Thus the certified map and any realization used
to solve the rows agree on the full history space. -/
theorem rows_unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Module.End ℝ E} {e f : History E m d ≃L[ℝ] History E m d}
    (he : Represents s (clock m) τ H e) (hf : Represents s (clock m) τ H f) :
    e = f := by
  apply ContinuousLinearEquiv.ext
  funext z
  obtain ⟨x,rfl⟩ := pack_surjective (E := E) m d z
  exact (he x).trans (hf x).symm

/-- Convert the actual good amplitude w and inverse norm I into the
solver cost factor in the resource comparison. Its precision logarithm uses the known
Z. The factor three comes from the square root of the probability bound. -/
theorem amplified_budget {w I : ℝ} (hm : 1 ≤ m) (hC : 1 ≤ C) (hR : 0 < R)
    (he : 0 < ε) (he1 : ε ≤ 1) (hw : 0 < w) (hp : 1/(9*Z C R^2) ≤ w^2)
    (hi : 0 ≤ I) (hu : I / ((m:ℝ)*clockCost (clock m) m) ≤ U)
    (hb : solverTerm s m U C R ε ≤ overhead * work m C R ε) :
    w⁻¹ * (scale s * I) * Real.log (2*Z C R/ε) ≤ 3*(overhead * work m C R ε) := by
  have hz : 1 ≤ Z C R := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) hC) (le_add_of_nonneg_right hR.le)
  have hz0 := zero_lt_one.trans_le hz
  have hamp : w⁻¹ ≤ 3*Z C R := by
    apply (sq_le_sq₀ (inv_pos.mpr hw).le (by positivity : 0 ≤ 3*Z C R)).mp
    rw [inv_pow,inv_eq_one_div,div_le_iff₀ (sq_pos_of_pos hw),mul_pow,
      show (3:ℝ)^2 = 9 by norm_num,mul_comm (9*Z C R^2)]
    exact (div_le_iff₀ (by positivity : 0 < 9*Z C R^2)).mp hp
  have hden := mul_pos (Nat.cast_pos.mpr hm : (0:ℝ) < m)
    (clockCost_pos (clock m) hm (clock_weights m).1)
  have hI := ((div_le_iff₀ hden).mp hu).trans_eq (mul_comm U _)
  have hlog : 0 ≤ Real.log (2*Z C R/ε) := Real.log_nonneg
    ((le_div_iff₀ he).mpr (by linarith only [he1,hz]))
  have hs := (scale_bounds s).1
  have hmul := mul_le_mul hamp (mul_le_mul_of_nonneg_left hI hs.le)
    (mul_nonneg hs.le hi) (by positivity)
  apply (mul_le_mul_of_nonneg_right hmul hlog).trans
  rw [mul_assoc 3,mul_assoc 3]
  exact mul_le_mul_of_nonneg_left hb (by norm_num)

section PhysicalData
variable [NeZero n] {v : Sites ℝ n} {u : Curve n}

/-- A single mesh and degree for the encoded operator, its inverse,
the normalized physical readout and all four cost bounds. Certified
quantifies over every permitted generator oracle. The readout below
holds for every equivalence realizing the specified history rows. -/
@[expose] def MeshResult (s : Scheme) (m d : ℕ) (T α U R ε α₀ ζ : ℝ)
    (N : ℕ) [NeZero N] (hD : 0 < D) (a : ℝ) (v : Sites ℝ n) (u : Curve n) : Prop :=
  let τ := T/(m:ℝ)
  let C := liftCost R N
  let H := G n N hD a R
  let H' := H + ζ • 1
  let y := initial N (Real.sqrt R) v
  Mesh s T α (C^2*(1+R)/(ε*α₀)) m d τ ∧
  1 ≤ m ∧ 0 < τ ∧ τ*α ≤ budget s ∧
  (∃ o, Oracle α H' o) ∧ Certified s m d τ α U H' ∧
  (∃! e : History (Lift ℂ n N) m d ≃L[ℝ] History (Lift ℂ n N) m d,
    Represents s (clock m) τ H' e) ∧
  Resources s n N m d U C R ε ∧ Resources s n N m d (128*C) C R ε ∧
  ∃ p : Path s m d τ C ζ H,
    let f := project ((p.P^m) y)
    0 < ‖f‖ ∧ ‖direction f - direction (embed (u T))‖ ≤ ε/2 ∧
    ∀ e : History (Lift ℂ n N) m d ≃L[ℝ] History (Lift ℂ n N) m d,
      Represents s (clock m) τ H' e →
      let b := direction ((startRows m y).pack m d)
      let z := solvedState e y
      let w := copies project z
      1 ≤ ‖e.toContinuousLinearMap‖ ∧ ‖e.toContinuousLinearMap‖ ≤ scale s ∧ scale s ≤ 30 ∧
      1 ≤ inverseNorm e / ((m:ℝ)*clockCost (clock m) m) ∧
      inverseNorm e / ((m:ℝ)*clockCost (clock m) m) ≤ U ∧
      ‖b‖ = 1 ∧ 0 < ‖e.symm b‖ ∧ ‖z‖ = 1 ∧
      z = direction ((history p y).pack m d) ∧
      0 < ‖w‖ ∧ ‖direction w‖ = 1 ∧ direction w = direction f ∧
      ‖direction w - direction (embed (u T))‖ ≤ ε/2 ∧
      ‖w‖^2 = probability p project y ∧ 1/(9*Z C R^2) ≤ ‖w‖^2 ∧ ‖w‖^2 ≤ 1 ∧
      ‖w‖⁻¹ * (scale s * inverseNorm e) * Real.log (2*Z C R/ε) ≤
        3*(overhead * work m C R ε)

set_option maxHeartbeats 500000 in
theorem assemble_mesh [NeZero N] (hD : 0 < D) (hR : 0 < R) (hr : R < 1)
    (hv : ‖v‖ = 1) (hT : 0 < T) (hα : 0 < α) (he : 0 < ε) (he1 : ε ≤ 1)
    (h : PhysicalOutcome s m d T (T/m) α U R ε α₀ ζ N hD a v u) :
    MeshResult s m d T α U R ε α₀ ζ N hD a v u := by
  have mesh := h.1.1
  obtain ⟨p,hp,hd,hprob⟩ := h.2
  obtain ⟨hm,_,ht,hs⟩ := mesh_bounds mesh hT hα
  have hC := (lift_bounds hR.le hr (Nat.pos_of_ne_zero (NeZero.ne N))).1
  have hy : 0 < ‖initial N (Real.sqrt R) v‖ := by
    rw [norm_initial N (Real.sqrt_pos.mpr hR) hv,Real.sq_sqrt hR.le]
    exact mul_pos (Real.sqrt_pos.mpr hR) (zero_lt_one.trans_le hC)
  have hmax := solver_budget s hm hC hR he he1
    (by positivity : 0 ≤ 128 * liftCost R N) le_rfl
  obtain ⟨o,ho⟩ := h.1.2.1
  obtain ⟨_,enc⟩ := h.1.2.2.1
  obtain ⟨f,_,hf,h1,h2,h3,h4,h5⟩ := enc o ho
  refine ⟨mesh,hm,ht,hs,h.1.2.1,h.1.2.2.1,⟨f,hf,fun _ hx => rows_unique hx hf⟩,
    resources_of_budget h.1.2.2.2.1,resources_of_budget hmax,
    p,hp,hd,?_⟩
  intro e hL
  have hfe : e = f := rows_unique hL hf
  subst e
  obtain ⟨hb,hinv,hz,heq,hw,hw1,hdir,hmass,hub⟩ :=
    inverse_readout p hm project project_norm hy hp hL
  have hl := hprob.trans_eq hmass.symm
  exact ⟨h1,h2,h3,h4,h5,hb,hinv,hz,heq,hw,hw1,hdir,by rw [hdir]; exact hd,
    hmass,hl,hub,amplified_budget hm hC hR he he1 hw hl (norm_nonneg _) h5 h.1.2.2.2.1⟩

/-- The perturbation threshold required by the two-sided result is
automatic under the one-sided rounding hypothesis. -/
theorem downward_tolerance {δ : ℝ} (hT : 0 < T) (hz : 0 ≤ -ζ)
    (hd : -ζ ≤ min δ (1/(8*T))) : T*|ζ| ≤ 1/8 := by
  rw [abs_of_nonpos (neg_nonneg.mp hz)]
  have h := (le_div_iff₀ (by positivity : 0 < 8*T)).mp (le_min_iff.mp hd).2
  linarith only [h]

/-- The least eligible degree is selected outside both the time and shift
quantifiers. The two formulations retain their own mesh and constants. -/
@[expose] def Robust (s : Scheme) (hD : 0 < D) (a R ε α₀ : ℝ)
    (v : Sites ℝ n) (u : Curve n) : Prop :=
  let K := order R ε
  let C := liftCost R K
  let A := normalization n K D a R
  ∃ hK : NeZero K, letI := hK; ∃ d, IsLeast {j | eligible s (accuracy R ε α₀) j} d ∧
    ∀ T, 0 < T → ∀ ζ : ℝ,
      let m₀ := ⌈T*A/budget s⌉₊
      let B := FisherKPP.ShiftRobustness.pad A T
      let m := ⌈T*B/budget s⌉₊
      (T*|ζ| ≤ 1/8 →
        growth T ζ ≤ 8/7 ∧ m₀ ≤ m ∧ m ≤ m₀+1 ∧
        MeshResult s m d T B (robustUpper s T ζ C) R ε α₀ ζ K hD a v u) ∧
      (0 ≤ -ζ → -ζ ≤ min (gap n D a) (1/(8*T)) →
        MeshResult s m₀ d T A (upper s C) R ε α₀ ζ K hD a v u)

/-- Full grid-data statement. A single classical solution works for all
precisions, admissible overlap estimates, horizons and shifts. The explicit
sine bound supplies an admissible overlap from the grid size alone. -/
theorem theorem11_3 (x : Sites ℝ n) (hx : ∀ i, 0 ≤ x i) (hne : x ≠ 0)
    (hD : 0 < D) (hβ : 0 < β) (hδ : 0 < gap n D a)
    (hr : β*‖x‖ / gap n D a < 1) :
    let R := β*‖x‖ / gap n D a
    let v := direction x
    let safe := amplitude n * Real.sin (Real.pi / q n)
    0 < R ∧ ‖v‖ = 1 ∧ 0 < safe ∧ safe ≤ transform n v 0 ∧
    ∃ u : Curve n, Solution D a β ‖x‖ v u ∧ (∀ i, u 0 i = x i) ∧ ContDiff ℝ 1 u ∧
      (∀ y : Curve n, Solution D a β ‖x‖ v y → Set.EqOn y u (Set.Ici (0:ℝ))) ∧
      (∀ t, 0 ≤ t → u t ≠ 0 ∧ 0 < ‖embed (u t)‖ ∧ ‖direction (embed (u t))‖ = 1) ∧
      ∀ α₀, 0 < α₀ → α₀ ≤ transform n v 0 →
        (∀ t, 0 ≤ t → 0 < ‖x‖*α₀*Real.exp (-(gap n D a*t))/(1+R) ∧
          ‖x‖*α₀*Real.exp (-(gap n D a*t))/(1+R) ≤ ‖embed (u t)‖) ∧
        ∀ ε, 0 < ε → ε ≤ 1 →
          Robust .taylor hD a R ε α₀ v u ∧ Robust .chebyshev hD a R ε α₀ v u := by
  intro R v safe
  have hM := norm_pos_iff.mpr hne
  have hR : 0 < R := div_pos (mul_pos hβ hM) hδ
  have hv : ∀ i, 0 ≤ v i := fun i => mul_nonneg (inv_pos.mpr hM).le (hx i)
  have hv1 : ‖v‖ = 1 := unit_direction hM
  obtain ⟨hsa,hsb⟩ := safe_overlap hv hv1
  obtain ⟨u,e,hc,hu,_,hn,hlo,run⟩ := nonvanishing11_3 hD hδ hM hβ (R := R) rfl hr hv hv1
  have hstart (i) : u 0 i = x i := by
    rw [e.start]
    change ‖x‖ * (‖x‖⁻¹ * x i) = x i
    rw [← mul_assoc,mul_inv_cancel₀ hM.ne',one_mul]
  refine ⟨hR,hv1,hsa,hsb,u,e,hstart,hc,hu,hn,?_⟩
  intro α₀ ha hav
  refine ⟨fun t ht => hlo t ht α₀ ha hav,?_⟩
  intro ε he he1
  let K := order R ε
  let A := normalization n K D a R
  let hK : NeZero K := ⟨(order_pos hR hr he he1).ne'⟩
  have hA : 0 < A := (normalized K hD hδ R).1
  suffices both : ∀ s, Robust s hD a R ε α₀ v u from ⟨both .taylor,both .chebyshev⟩
  intro s
  obtain ⟨_,d,_,_,hd,_⟩ := mesh_exists s 1 A (accuracy R ε α₀)
  refine ⟨hK,d,hd,?_⟩
  intro T hT ζ m₀ B m
  have hB : 0 < B := add_pos hA (by positivity)
  constructor
  · intro hz
    obtain ⟨hg,hl,hr',_,j,hj,_⟩ := run s α₀ ε T ζ ha hav he he1 hT hz
    have heq : j = d := IsLeast.unique hj.1.1.2.1 hd
    subst j
    exact ⟨hg,hl,hr',assemble_mesh hD hR hr hv1 hT hB he he1 hj⟩
  · intro hz0 hdwn
    have hz := downward_tolerance hT hz0 hdwn
    obtain ⟨_,_,_,_,j,hj,hdown⟩ := run s α₀ ε T ζ ha hav he he1 hT hz
    have heq : j = d := IsLeast.unique hj.1.1.2.1 hd
    subst j
    exact assemble_mesh hD hR hr hv1 hT hA he he1 (hdown hz0 hdwn)

end PhysicalData

#print axioms startRows
#print axioms start_norm
#print axioms unit_direction
#print axioms inverse_start
#print axioms copies
#print axioms copies_direction
#print axioms solvedState
#print axioms inverse_readout
#print axioms Resources
#print axioms resources_of_budget
#print axioms rows_unique
#print axioms amplified_budget
#print axioms MeshResult
#print axioms assemble_mesh
#print axioms downward_tolerance
#print axioms Robust
#print axioms theorem11_3

end
end
end FisherKPP.Physical
