module

public import FisherKPP.ShiftDefect
public import FisherKPP.ShiftHistory
import all FisherKPP.PoissonFour
import all FisherKPP.DirectDefect
import all FisherKPP.ChebyshevLocal
import all FisherKPP.StageSystems

/-!
# Theorem 11.3. Perturbing the fourth power and telescoping the product
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset Real FisherKPP.TrialHistory FisherKPP.Stages FisherKPP.ChebyshevLocal
open FisherKPP.DirectDefect (flow)
namespace FisherKPP.ShiftRobustness
public section
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {m r n : ℕ} {τ C z : ℝ} {H L X : Module.End ℝ E} {q : Seminorm ℝ E}

theorem iterate (h : ∀ v, q (L v) ≤ q v) (n : ℕ) (v : E) :
    q ((L ^ n) v) ≤ q v := by
  induction n with
  | zero => rw [pow_zero, one_apply_eq_self]
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact (h _).trans ih

theorem perturb_powers (h : X = L - z • 1)
    (hx : ∀ v, q (X v) ≤ q v) (hl : ∀ v, q (L v) ≤ q v) (n : ℕ) (v : E) :
    q ((X^n) v - (L^n) v) ≤ n*|z| * q v := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he : (X^(n+1)) v - (L^(n+1)) v =
        X ((X^n) v - (L^n) v) + (-z) • ((L^n) v) := by
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, map_sub, h,
        LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        one_apply_eq_self, LinearMap.smul_apply, one_apply_eq_self, neg_smul]
      abel
    rw [he]
    apply (map_add_le_add q _ _).trans
    rw [map_smul_eq_mul, Real.norm_eq_abs, abs_neg, Nat.cast_succ]
    exact (add_le_add ((hx _).trans ih)
      (mul_le_mul_of_nonneg_left (iterate hl n v) (abs_nonneg z))).trans_eq (by ring1)

theorem perturbed_sum {Y : Module.End ℝ E} {K : ℝ}
    (h : X = L - z • 1) (hx : ∀ v, q (X v) ≤ q v) (hl : ∀ v, q (L v) ≤ q v)
    (hy : ∀ v, q (Y v) ≤ q v)
    (hs : ∀ v, ∑ i ∈ range n, q ((L ^ 4) ((Y ^ i) v)) ≤ K * q v) (v : E) :
    ∑ i ∈ range n, q ((X ^ 4) ((Y ^ i) v)) ≤ (K + 4*n*|z|) * q v := by
  have hh (w : E) : q ((X ^ 4) w) ≤ q ((L ^ 4) w) + 4*|z| * q w := by
    have hp := perturb_powers h hx hl 4 w
    norm_num only [Nat.cast_ofNat] at hp
    exact (show q ((X ^ 4) w) ≤ q ((L ^ 4) w) + q ((X^4) w - (L^4) w) by
      have hu := map_add_le_add q ((X^4) w - (L^4) w) ((L^4) w)
      rw [sub_add_cancel, add_comm (q _)] at hu
      exact hu).trans (add_le_add le_rfl hp)
  calc
    _ ≤ ∑ i ∈ range n, (q ((L ^ 4) ((Y ^ i) v)) + 4*|z| * q v) :=
      sum_le_sum fun i _ => (hh _).trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (iterate hy i v) (by positivity)))
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
      exact (add_le_add (hs v) le_rfl).trans_eq (by ring1)

/-- The first shifted factor may be a partial step. The argument also
works with constant families, in which case it treats endpoint products. -/
theorem telescope {P Y : ℝ → Module.End ℝ E} {K b : ℝ}
    (hb : 0 ≤ b) (hK : (11/10)*b*K ≤ 1/10)
    (hy : ∀ θ v, q (Y θ v) ≤ q v)
    (hs : ∀ n ≤ m, ∀ v, ∑ i ∈ range n, q ((X^4) ((Y π ^ i) v)) ≤ K * q v)
    (hd : ∀ θ v, q (P θ v - Y θ v) ≤ b * q ((X^4) v))
    (hn : n < m) (θ : ℝ) (v : E) :
    q (P θ ((P π ^ n) v) - Y θ ((Y π ^ n) v)) ≤ 11/10*b*K*q v ∧
    q (P θ ((P π ^ n) v)) ≤ 11/10*q v := by
  have finish (i : ℕ) (hi : i < m) (w : E)
      (he : q (P θ ((P π ^ i) w) - Y θ ((Y π ^ i) w)) ≤
        11/10*b*∑ j ∈ range (i+1), q ((X^4) ((Y π ^ j) w))) :
      q (P θ ((P π ^ i) w) - Y θ ((Y π ^ i) w)) ≤ 11/10*b*K*q w ∧
      q (P θ ((P π ^ i) w)) ≤ 11/10*q w := by
    have hu := he.trans (mul_le_mul_of_nonneg_left (hs (i+1) hi w) (by positivity))
    rw [← mul_assoc] at hu
    refine ⟨hu, ?_⟩
    have h1 := hu.trans (mul_le_mul_of_nonneg_right hK (apply_nonneg _ _))
    have h2 := (hy θ _).trans (iterate (hy π) i w)
    have h3 := map_add_le_add q (P θ ((P π ^ i) w) - Y θ ((Y π ^ i) w)) (Y θ ((Y π ^ i) w))
    rw [sub_add_cancel] at h3
    exact h3.trans ((add_le_add h1 h2).trans_eq (by ring1))
  apply finish n hn v
  induction n generalizing v with
  | zero =>
    rw [Nat.zero_add, sum_range_one]
    simp only [pow_zero, one_apply_eq_self]
    exact (hd θ v).trans ((le_mul_of_one_le_left (mul_nonneg hb (apply_nonneg _ _))
      (by norm_num : (1:ℝ) ≤ 11/10)).trans_eq (by ring1))
  | succ n ih =>
    let w := P π v - Y π v
    have hn' : n < m := by omega
    have h₁ := (finish n hn' w (ih hn' w)).2.trans
      (mul_le_mul_of_nonneg_left (hd π v) (by norm_num : (0:ℝ) ≤ 11/10))
    have h₂ := ih hn' (Y π v)
    have he : P θ ((P π ^ (n+1)) v) - Y θ ((Y π ^ (n+1)) v) =
        P θ ((P π ^ n) w) +
          (P θ ((P π ^ n) (Y π v)) - Y θ ((Y π ^ n) (Y π v))) := by
      rw [pow_succ, pow_succ, mul_apply_eq_comp, mul_apply_eq_comp]
      unfold w
      rw [map_sub, map_sub, sub_add_sub_cancel]
    rw [he]
    apply (map_add_le_add q _ _).trans
    apply (add_le_add h₁ h₂).trans_eq
    rw [sum_range_succ' (fun i => q ((X ^ 4) ((Y π ^ i) v))) (n+1)]
    simp only [pow_succ (Y π), mul_apply_eq_comp, pow_zero, one_apply_eq_self]
    ring1

/-- Commutation passes the shifted contraction to the unshifted orbit norm. -/
theorem orbit_perturbed (hb : TaylorLocal.PowerBound (-L) C) (he : X = L - z • 1)
    (hs : ∀ v, ‖X v‖ ≤ ‖v‖) (v : E) :
    PoissonFour.orbitNorm hb (X v) ≤ PoissonFour.orbitNorm hb v := by
  change TaylorLocal.dagger (-L) (X v) ≤ TaylorLocal.dagger (-L) v
  apply ciSup_le
  intro i
  have hc : (PoissonFour.shiftMap L ^ i) (X v) = X ((PoissonFour.shiftMap L ^ i) v) := by
    simp only [he, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, map_sub,
      map_smul, PoissonFour.commute_power]
  change ‖(PoissonFour.shiftMap L ^ i) (X v)‖ ≤ _
  rw [hc]
  exact (hs _).trans (TaylorLocal.orbit_le hb i v)

variable [FiniteDimensional ℝ E]

theorem controls (hC : 1 ≤ C) (hb : TaylorLocal.PowerBound (-L) C)
    (he : X = L - z • 1) (hs : ∀ v, ‖X v‖ ≤ ‖v‖)
    (hz : Real.exp (2*|z|) ≤ 8/7) : Controlled X C z (PoissonFour.orbitNorm hb) := by
  refine ⟨hC, TaylorLocal.norm_le_dagger hb, TaylorLocal.dagger_le hb,
    orbit_perturbed hb he hs, hz, ?_⟩
  intro t ht v
  rw [he, shifted_flow, smul_apply, map_smul_eq_mul,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  simpa only [neg_neg] using PoissonFour.flow_contract (q := PoissonFour.orbitNorm hb)
    (TaylorLocal.dagger_le hb) (PoissonFour.orbit_shift hb) (neg_nonneg.mpr ht) v

/-- Local and reference maps for the same operator, time step and shift. -/
structure Collocation (r : ℕ) (m : ℕ) (τ C z : ℝ) (H L : Module.End ℝ E) where
  degree : 4 ≤ r
  cost : 1 ≤ C
  eqn : B τ H = L - z • 1
  power : TaylorLocal.PowerBound (-L) C
  original : ∀ v, ‖L v‖ ≤ ‖v‖
  small : ∀ v, ‖B τ H v‖ ≤ ‖v‖
  horizon : 2*m*|z| ≤ 1/8
  count : 1 ≤ m
  smooth : ∀ i v, ∑ j ∈ range i, PoissonFour.orbitNorm power
    ((L^4) ((DirectDefect.transfer L π ^ j) v)) ≤ 14/5 * PoissonFour.orbitNorm power v

variable (a : Collocation r m τ C z H L)
@[expose] def metric (a : Collocation r m τ C z H L) := PoissonFour.orbitNorm a.power

include a in
theorem horizon_growth : Real.exp (2*|z|) ≤ 8/7 := by
  have hm : (1:ℝ) ≤ m := by exact_mod_cast a.count
  have hz : 2*|z| ≤ 1/8 := by
    linarith only [a.horizon, mul_le_mul_of_nonneg_right hm (abs_nonneg z)]
  have h := Real.add_one_le_exp (-(2*|z|))
  rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)] at h
  linarith only [h, mul_le_mul_of_nonneg_right hz (Real.exp_pos (2*|z|)).le]

theorem control : Controlled (B τ H) C z (metric a) :=
  controls a.cost a.power a.eqn a.small (horizon_growth a)

include a in
theorem peak_bound : peak z ≤ 8/7 :=
  (Real.exp_le_exp.mpr (max_le (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
    (by positivity))).trans (horizon_growth a)

theorem forced_profile (v : E) (c : ℕ → E) (θ : ℝ) :
    metric a (profile r v c θ) ≤ 2 * metric a v +
      33 * C * auxSize r (residual r τ H v c) := by
  let f := residual r τ H v c
  let g := correction f
  let b := auxSize r f
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hc := zero_le_one.trans a.cost
  have hg' (t : ℝ) : ‖profile r 0 g t‖ ≤ 3*b := correction_bound r f t
  have hw (l : ℕ) (hl : 1 ≤ l) (hlr : l ≤ r) :
      ‖slope r (c-g) (angle r l) - B τ H (profile r v (c-g) (angle r l))‖ ≤ 3*b := by
    have h := corrected_defect τ H v c hl hlr
    change slope r (c-g) (angle r l) - B τ H (profile r v (c-g) (angle r l)) =
      B τ H (profile r 0 g (angle r l)) at h
    rw [h]
    exact (a.small _).trans (hg' _)
  have hd := shifted_defect a.degree (control a) v (c-g) (3*b) (by positivity) hw θ
  have ht := control a
  have hg := (gain_le z θ).trans (peak_bound a)
  have hG := (ht.upper _).trans (mul_le_mul_of_nonneg_left (hg' θ) hc)
  have hη := mul_le_mul (mul_le_mul hg
      (mul_le_mul_of_nonneg_left (eta_bound a.degree).2 (by norm_num : (0:ℝ) ≤ 4/3))
      (mul_nonneg (by norm_num) (eta_bound a.degree).1) (by norm_num))
    (iterate ht.contract (r+1) v) (apply_nonneg _ _) (by norm_num)
  have he := ht.propagate _ (sub_nonpos.mpr (Real.cos_le_one θ)) v
  rw [neg_sub] at he
  have he' := he.trans (mul_le_mul_of_nonneg_right hg (apply_nonneg _ _))
  rw [split_profile r v c g θ]
  apply (map_add_le_add _ _ _).trans
  have herr := map_add_le_add (metric a)
    (profile r v (c-g) θ - flow (B τ H) (cos θ - 1) v) (flow (B τ H) (cos θ - 1) v)
  rw [sub_add_cancel] at herr
  apply (add_le_add (herr.trans (add_le_add hd he')) hG).trans
  change _ ≤ 2 * metric a v + 33 * C * b
  linarith only [hη, apply_nonneg (metric a) v]

include a in
theorem collocation_injective : Function.Injective (system r τ H) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have hv : x.1 = 0 := congrArg Prod.fst hx
  let c := readCoeffs r E x
  have hf : auxSize r (residual r τ H x.1 c) = 0 := by
    apply aux_zero
    intro j hj hju
    cases j with
    | zero => omega
    | succ i =>
      exact congrArg (fun y : Coords r E => y.2 ⟨i,hju⟩) hx
  have he (θ : ℝ) : ‖profile r x.1 c θ‖ ≤ 0 := by
    have h := ((control a).lower _).trans (forced_profile a x.1 c θ)
    rw [hf, mul_zero, add_zero] at h
    have hz : metric a x.1 = 0 := by rw [hv, map_zero]
    rwa [hz, mul_zero] at h
  have hc := coefficients (by have := a.degree; omega) a.small x.1 c he
  rw [hf, mul_zero, add_zero] at hc
  refine Prod.ext hv ?_
  funext i
  have hi := (aux_component c i).trans hc
  exact (read_val x i).symm.trans (norm_le_zero_iff.mp hi)

/-- A genuine inverse for every right hand side, without a solvability premise. -/
@[expose] noncomputable def collocationSolve (a : Collocation r m τ C z H L) : Coords r E ≃ₗ[ℝ] Coords r E :=
  (LinearEquiv.ofInjectiveEndo (system r τ H) (collocation_injective a)).symm

theorem collocationSolve_rows (y : Coords r E) : system r τ H (collocationSolve a y) = y :=
  (LinearEquiv.ofInjectiveEndo _ (collocation_injective a)).apply_symm_apply y

/-- Auxiliary coefficients for the homogeneous right hand side (v,0). -/
@[expose] noncomputable def freeCoeffs (a : Collocation r m τ C z H L) : E →ₗ[ℝ] (ℕ → E) :=
  (readCoeffs r E).comp ((collocationSolve a).toLinearMap.comp (LinearMap.inl ℝ E (Fin r → E)))

theorem freeCoeffs_rows (v : E) (j : ℕ) (hj : 1 ≤ j) (hjr : j ≤ r) :
    residual r τ H v (freeCoeffs a v) j = 0 := by
  let x := collocationSolve a (v,0)
  have hx : system r τ H x = (v,0) := collocationSolve_rows a _
  have hv : x.1 = v := congrArg Prod.fst hx
  change residual r τ H v (readCoeffs r E x) j = 0
  rw [← hv]
  cases j with
  | zero => omega
  | succ i => exact congrArg (fun y : Coords r E => y.2 ⟨i,hjr⟩) hx

/-- Pₛ, with s = 1 − cos θ. The endpoint map is numerical a π. -/
@[expose] noncomputable def numerical (a : Collocation r m τ C z H L) (θ : ℝ) : E →ₗ[ℝ] E where
  toFun v := profile r v (freeCoeffs a v) θ
  map_add' x y := by simp [profile, smul_add, sum_add_distrib, add_add_add_comm]
  map_smul' t v := by
    simp only [profile, map_smul, Pi.smul_apply, RingHom.id_apply, smul_add, Finset.smul_sum,
      smul_comm t]

@[expose] noncomputable def stackTransfer (a : Collocation r m τ C z H L) : E →ₗ[ℝ] Stack E r where
  toFun v := WithLp.toLp 2 (Sum.elim (fun _ => v)
    (fun i : Fin r => freeCoeffs a v (i.val+1)))
  map_add' v w := by
    apply PiLp.ext
    intro i
    cases i <;> simp
  map_smul' t v := by
    apply PiLp.ext
    intro i
    cases i <;> simp

theorem stackTransfer_norm (v : E) :
    ‖stackTransfer a v‖ = block r v (freeCoeffs a v) := by
  rw [block, ← Real.sqrt_sq (norm_nonneg (stackTransfer a v)), PiLp.norm_sq_eq_of_L2,
    Fintype.sum_sum_type]
  simp [stackTransfer, ← Fin.sum_univ_eq_sum_range]

/-- cmp:cstack. A uniform pointwise upper bound controls the homogeneous stack. -/
theorem freeCoeffs_stack (v : E) {A : ℝ} (h : ∀ θ, ‖profile r v (freeCoeffs a v) θ‖ ≤ A) :
    ‖v‖ ≤ ‖stackTransfer a v‖ ∧ ‖stackTransfer a v‖ ≤ Real.sqrt 5 * A := by
  have hv : ‖v‖ ≤ A := by simpa only [profile_start] using h 0
  have ha := (norm_nonneg _).trans hv
  have hc := coefficients (le_trans (by decide : 1 ≤ 4) a.degree) a.small v (freeCoeffs a v) h
  rw [aux_zero (freeCoeffs_rows a v), add_zero] at hc
  have hs : ‖stackTransfer a v‖ ^ 2 = ‖v‖ ^ 2 + auxSize r (freeCoeffs a v) ^ 2 := by
    have hp := sum_nonneg (s := range r) (f := fun i => ‖freeCoeffs a v (i+1)‖ ^ 2)
      (fun _ _ => sq_nonneg _)
    rw [stackTransfer_norm, block, auxSize, Real.sq_sqrt (add_nonneg (sq_nonneg _) hp), Real.sq_sqrt hp]
  constructor
  · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [hs]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) ha)).mp
    rw [hs, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
    have h0 : 0 ≤ auxSize r (freeCoeffs a v) := Real.sqrt_nonneg _
    exact (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hv 2)
      (pow_le_pow_left₀ h0 hc 2)).trans_eq (by ring1)


@[expose] def rescaled (a : Collocation r m τ C z H L) (θ : ℝ) : Module.End ℝ E :=
  (gain z θ)⁻¹ • numerical a θ

theorem homogeneous_error (θ : ℝ) (v : E) :
    metric a (rescaled a θ v - DirectDefect.transfer L θ v) ≤
      (4/3 * eta r) * metric a ((B τ H ^ 4) v) := by
  have hn (l : ℕ) (hl : 1 ≤ l) (hlr : l ≤ r) :
      ‖slope r (freeCoeffs a v) (angle r l) - B τ H (profile r v (freeCoeffs a v)
        (angle r l))‖ ≤ 0 := by
    rw [nodal_identity τ H v _ hl hlr, add_sub_cancel_left]
    have hsum : ∑ i ∈ range r,
        D i (angle r l) • residual r τ H v (freeCoeffs a v) (i+1) = 0 :=
      sum_eq_zero fun i hi => by
        rw [freeCoeffs_rows a v _ (Nat.succ_pos _) (mem_range.mp hi), smul_zero]
    rw [hsum, norm_zero]
  have h := shifted_defect a.degree (control a) v _ 0 le_rfl hn θ
  rw [mul_zero, add_zero] at h
  have he : flow (B τ H) (cos θ - 1) v = gain z θ • DirectDefect.transfer L θ v := by
    rw [a.eqn, shifted_flow, neg_sub]
    rfl
  rw [he] at h
  have hg : 0 < gain z θ := Real.exp_pos _
  rw [rescaled, LinearMap.smul_apply, ← inv_smul_smul₀ hg.ne' (DirectDefect.transfer L θ v),
    ← smul_sub, map_smul_eq_mul, Real.norm_of_nonneg (inv_pos.mpr hg).le, inv_mul_le_iff₀ hg]
  apply h.trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hg.le
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (eta_bound a.degree).1)
  rw [show B τ H ^ (r+1) = B τ H ^ (r+1-4) * B τ H ^ 4 by
    rw [← pow_add, Nat.sub_add_cancel (by have := a.degree; omega)]]
  exact iterate (control a).contract _ _

theorem chebyshev_products (hn : n < m) (θ : ℝ) (v : E) :
    metric a (rescaled a θ ((rescaled a π ^ n) v) -
      DirectDefect.transfer L θ ((DirectDefect.transfer L π ^ n) v)) ≤
      36 / (2^r * (r.factorial:ℝ)) * metric a v ∧
    metric a (rescaled a θ ((rescaled a π ^ n) v)) ≤ 11/10 * metric a v := by
  have h0 := PoissonFour.admissible (q := metric a) a.cost
    (TaylorLocal.norm_le_dagger a.power) (TaylorLocal.dagger_le a.power)
    (PoissonFour.orbit_shift a.power) (PoissonFour.orbit_generator a.power a.original)
  have hy (θ : ℝ) (v : E) : metric a (DirectDefect.transfer L θ v) ≤ metric a v :=
    h0.propagate _ (sub_nonpos.mpr (Real.cos_le_one θ)) v
  have hs (i : ℕ) (hi : i ≤ m) (w : E) :
      ∑ j ∈ range i, metric a ((B τ H ^ 4) ((DirectDefect.transfer L π ^ j) w)) ≤
        61/20 * metric a w := by
    apply (perturbed_sum a.eqn (control a).contract h0.contract (hy π) (a.smooth i) w).trans
    apply mul_le_mul_of_nonneg_right _ (apply_nonneg _ _)
    linarith only [a.horizon, mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hi : (i:ℝ) ≤ m) (abs_nonneg z)]
  obtain ⟨he, hb⟩ := telescope (mul_nonneg (by norm_num : (0:ℝ) ≤ 4/3) (eta_bound a.degree).1)
    (by linarith only [(eta_bound a.degree).2] : (11/10)*(4/3*eta r)*(61/20) ≤ 1/10)
    hy hs (homogeneous_error a) hn θ v
  refine ⟨he.trans (mul_le_mul_of_nonneg_right ?_ (apply_nonneg _ _)), hb⟩
  rw [eta]
  field_simp
  norm_num

theorem unscaled_products (hn : n < m) (θ : ℝ) (v : E) :
    metric a (numerical a θ ((numerical a π ^ n) v)) ≤ 44/35 * metric a v := by
  have h := (chebyshev_products a hn θ v).2
  have hg : 0 < gain z θ := Real.exp_pos _
  have hp : 0 < gain z π := Real.exp_pos _
  rw [rescaled, rescaled, smul_pow, LinearMap.smul_apply, LinearMap.smul_apply, map_smul (numerical a θ),
    map_smul_eq_mul, map_smul_eq_mul, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hg, inv_pow,
    inv_mul_le_iff₀ (pow_pos hp n), ← mul_assoc] at h
  have hsum : gain z π ^ n * gain z θ ≤ 8/7 := by
    rw [gain, gain, ← Real.exp_nat_mul, ← Real.exp_add, Real.cos_pi]
    apply le_trans _ (show Real.exp ((1/8:ℝ)*|1|) ≤ 8/7 from
      (growth_bounds (by norm_num : (0:ℝ)<1/8) (by norm_num : (1/8:ℝ)*|1| ≤ 1/8)).2)
    rw [Real.exp_le_exp, abs_one, mul_one]
    have h1 : (n:ℝ)+1 ≤ m := by exact_mod_cast hn
    have h2 := mul_le_mul_of_nonneg_right h1 (abs_nonneg z)
    have h3 := mul_le_mul_of_nonneg_left (le_abs_self z) (show 0 ≤ 1 - cos θ from
      sub_nonneg.mpr (Real.cos_le_one _))
    linarith only [a.horizon, h2, h3, mul_le_mul_of_nonneg_right
      (Real.neg_one_le_cos θ) (abs_nonneg z),
      mul_le_mul_of_nonneg_left (le_abs_self z) (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  exact h.trans ((mul_le_mul_of_nonneg_right hsum
    (mul_nonneg (by norm_num) (apply_nonneg _ _))).trans_eq (by ring1))

include a in
theorem chebyshev_window :
    Nonempty (Window .chebyshev m r τ (112*C) (50*C) H (Stack E r)) := by
  apply window_of_response (numerical a π) (stackTransfer a)
  · exact fun v => ⟨freeCoeffs a v, (profile_end _ _ _).symm, (stackTransfer_norm a v).symm,
      freeCoeffs_rows a v⟩
  intro v g
  let f := residual r τ H v g
  let b := block r v f
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hc := zero_le_one.trans a.cost
  have hv : ‖v‖ ≤ b := by
    apply (sq_le_sq₀ (norm_nonneg _) hb).mp
    rw [show b = block r v f from rfl, block_sq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hf : auxSize r f ≤ b := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) hb).mp
    rw [show b = block r v f from rfl, block_sq]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hprof (θ : ℝ) : metric a (profile r v g θ) ≤ 39*C*b := by
    apply (forced_profile a v g θ).trans
    have h1 := ((control a).upper v).trans (mul_le_mul_of_nonneg_left hv hc)
    change 2 * metric a v + 33 * C * auxSize r f ≤ _
    linarith only [h1, mul_le_mul_of_nonneg_left hf hc, mul_nonneg hc hb]
  have h39 := hprof π
  rw [profile_end] at h39
  constructor
  · have hg := coefficients (by have := a.degree; omega : 1 ≤ r) a.small v g
      (fun θ => ((control a).lower _).trans (hprof θ))
    have h1 := hv.trans (le_mul_of_one_le_left hb a.cost)
    have h2 : auxSize r g ≤ 79*C*b := by
      apply hg.trans
      change 2 * (39 * C * b) + auxSize r f ≤ _
      linarith only [hf.trans (le_mul_of_one_le_left hb a.cost)]
    change block r v g ≤ 112*C*b
    apply le_of_sq_le_sq _ (by positivity)
    rw [block_sq]
    apply (add_le_add (pow_le_pow_left₀ (norm_nonneg _) h1 2)
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2)).trans
    linarith only [sq_nonneg (C*b)]
  · intro i hi
    let u := (numerical a π ^ i) (endpoint .chebyshev r v g)
    have h (θ : ℝ) : ‖profile r u (freeCoeffs a u) θ‖ ≤ 50*C*b := by
      apply ((control a).lower _).trans
      apply (unscaled_products a hi θ _).trans
      linarith only [h39, mul_nonneg hc hb]
    have h0 := h 0
    rw [profile_start] at h0
    refine ⟨h0, ((freeCoeffs_stack a u h).2).trans ?_⟩
    have ht : Real.sqrt 5 ≤ 56/25 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    exact (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ 50*C*b)).trans_eq (by
      change 56/25*(50*C*b) = 112*C*b
      ring1)

theorem chebyshev_smooth (hc : 1 ≤ C) (hb : TaylorLocal.PowerBound (-(B τ H)) C)
    (hs : ∀ v, ‖B τ H v‖ ≤ ‖v‖) (i : ℕ) (v : E) :
    ∑ j ∈ range i, PoissonFour.orbitNorm hb
      ((B τ H ^ 4) ((DirectDefect.transfer (B τ H) π ^ j) v)) ≤
      14/5 * PoissonFour.orbitNorm hb v := by
  exact smooth_sum (PoissonFour.chebyshevAnalysis (le_refl 4) hc hb hs) i v

/-- Build all the inputs from the original, unshifted Euler power bound. -/
theorem collocationData (hr : 4 ≤ r) (hm : 1 ≤ m) (hc : 1 ≤ C)
    (hb : TaylorLocal.PowerBound (-(B τ H)) C)
    (hs : ∀ v, ‖B τ H v‖ ≤ ‖v‖) {ζ : ℝ}
    (hx : ∀ v, ‖B τ (H + ζ • 1) v‖ ≤ ‖v‖) (hz : 2*m*|τ/2*ζ| ≤ 1/8) :
    Collocation r m τ C (τ/2*ζ) (H + ζ • 1) (B τ H) where
  degree := hr
  count := hm
  cost := hc
  power := hb
  original := hs
  small := hx
  horizon := hz
  eqn := by rw [B, B, smul_add, smul_smul, neg_div, neg_mul, neg_smul, neg_smul, sub_eq_add_neg]
  smooth := chebyshev_smooth hc hb hs

#print axioms iterate
#print axioms perturb_powers
#print axioms perturbed_sum
#print axioms telescope
#print axioms orbit_perturbed
#print axioms controls
#print axioms Collocation
#print axioms metric
#print axioms horizon_growth
#print axioms control
#print axioms peak_bound
#print axioms forced_profile
#print axioms collocation_injective
#print axioms collocationSolve
#print axioms collocationSolve_rows
#print axioms freeCoeffs
#print axioms freeCoeffs_rows
#print axioms numerical
#print axioms stackTransfer
#print axioms stackTransfer_norm
#print axioms freeCoeffs_stack
#print axioms rescaled
#print axioms homogeneous_error
#print axioms chebyshev_products
#print axioms unscaled_products
#print axioms chebyshev_window
#print axioms chebyshev_smooth
#print axioms collocationData

end
end
end FisherKPP.ShiftRobustness
