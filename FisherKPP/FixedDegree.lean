module

public import FisherKPP.LongStep
public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import all FisherKPP.ChebyshevLocal
import all FisherKPP.PoissonFour
import all FisherKPP.DirectDefect

/-!
# Accuracy at a fixed degree

Comparison on the common mesh after Proposition 12.2. The quotient
compares sufficient bounds, with Taylor in the numerator. The proofs
also treat the integer and dyadic versions of the Chebyshev degree.
-/
set_option Elab.async false
set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset Filter Asymptotics
open FisherKPP.TrialHistory FisherKPP.Stages FisherKPP.Theorem11_2
open FisherKPP.LongTaylor FisherKPP.Physical FisherKPP.ShiftRobustness
open FisherKPP.ChebyshevLocal (Analysis B)
open Real (log exp)

namespace FisherKPP.FixedDegree
public section
noncomputable section

variable {r k n N m : ℕ} {Λ C R ε τ : ℝ}

/-! ### Two error certificates at the same degree -/

@[expose] def cheb (r : ℕ) : ℝ := 24 / (2^r * (r.factorial:ℝ))

@[expose] def taylor (r : ℕ) : ℝ := defect r / (1-defect r)

theorem cheb_pos (r : ℕ) : 0 < cheb r := by unfold cheb; positivity

/-- Combine the partial-step defect and the finite smoothing sum.
The coefficient 24 covers the interior of every interval as well. -/
theorem cheb_error {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Module.End ℝ E} (a : Analysis r τ C H)
    (j : ℕ) (v : E) (θ : ℝ) :
    ‖ChebyshevLocal.transfer a θ ((ChebyshevLocal.transfer a Real.pi ^ j) v) -
      a.R θ ((a.R Real.pi ^ j) v)‖ ≤ cheb r * (C * ‖v‖) := by
  have h := ChebyshevLocal.propagated_error a j v θ
  have he := (ChebyshevLocal.eta_bound a.degree).1
  apply (a.lower _).trans
  apply h.trans
  apply (mul_le_mul_of_nonneg_left (ChebyshevLocal.smooth_sum a (j+1) v)
    (by positivity)).trans
  rw [← mul_assoc]
  apply mul_le_mul _ (a.upper v) ((norm_nonneg v).trans (a.lower v)) (cheb_pos r).le
  rw [ChebyshevLocal.eta, cheb]
  field_simp
  norm_num

/-- The formula in the paper. Neither actual error is divided by the other. -/
theorem accuracy_ratio (hr : 4 ≤ r) :
    taylor r / cheb r = 7 * 4^r / (30 * ((r:ℝ)+1) * (1-defect r)) := by
  have h := sub_pos.mpr (defect_lt_one hr)
  have hd : defect r * ((r:ℝ)+1) * (r.factorial:ℝ) = 14/5 * 2^(r+1) := by
    unfold LongTaylor.defect
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    field_simp
  rw [taylor, cheb, show (4:ℝ)^r = 2^r * 2^r by rw [← mul_pow]; norm_num]
  field_simp
  rw [pow_succ] at hd
  linear_combination 30 * hd

theorem ratio_lower (hr : 4 ≤ r) :
    (7/30:ℝ) * 2^r ≤ taylor r / cheb r := by
  have h := sub_pos.mpr (defect_lt_one hr)
  have hpow : (r:ℝ)+1 ≤ 2^r := by exact_mod_cast (show r+1 ≤ 2^r from Nat.lt_two_pow_self)
  have haux : ((r:ℝ)+1)*(1-defect r) ≤ 2^r :=
    (mul_le_of_le_one_right (by positivity) (sub_le_self _ (defect_pos r).le)).trans hpow
  rw [accuracy_ratio hr, le_div_iff₀ (by positivity),
    show (4:ℝ)^r = 2^r * 2^r by rw [← mul_pow]; norm_num]
  rw [← mul_assoc (7:ℝ) (2^r) (2^r)]
  apply le_trans _ (mul_le_mul_of_nonneg_left haux (by positivity : (0:ℝ) ≤ 7*2^r))
  exact le_of_eq (by ring1)

theorem strict_comparison (hr : 4 ≤ r) : cheb r < taylor r := by
  have h : (16:ℝ) ≤ 2^r := (by norm_num : (16:ℝ) ≤ 2^4).trans
    (pow_le_pow_right₀ (by norm_num) hr)
  exact (one_lt_div (cheb_pos r)).mp ((by linarith only [h] : (1:ℝ) < 7/30*2^r).trans_le
    (ratio_lower hr))

theorem ratio_tends_to_infinity : Tendsto (fun r => taylor r / cheb r) atTop atTop := by
  apply tendsto_atTop_mono' _ (eventually_atTop.2 ⟨4, fun _ h => ratio_lower h⟩)
  exact Tendsto.const_mul_atTop (by norm_num : (0:ℝ) < 7/30)
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))

/-! ### The least integer and the least admissible power of two -/

@[expose] def qualifies (Λ : ℝ) (r : ℕ) : Prop :=
  4 ≤ r ∧ 192*Λ ≤ (2:ℝ)^r * r.factorial

theorem budget_iff (hΛ : 0 < Λ) (hr : 4 ≤ r) :
    qualifies Λ r ↔ cheb r ≤ 1/(8*Λ) := by
  rw [qualifies, and_iff_right hr, cheb, div_le_div_iff₀ (by positivity) (by positivity)]
  constructor <;> intro h <;> linarith only [h]

theorem integer_of_dyadic (h : eligible .chebyshev Λ r) : qualifies Λ r :=
  ⟨h.1, h.2.2⟩

theorem dyadic_exists (Λ : ℝ) : ∃ r, eligible .chebyshev Λ r := by
  obtain ⟨_,r,_,_,hr,_⟩ := mesh_exists .chebyshev 1 1 Λ
  exact ⟨r,hr.1⟩

theorem integer_exists (Λ : ℝ) : ∃ r, qualifies Λ r := by
  obtain ⟨r,hr⟩ := dyadic_exists Λ
  exact ⟨r,integer_of_dyadic hr⟩

open Classical in
@[expose] def integerDegree (Λ : ℝ) := Nat.find (integer_exists Λ)

open Classical in
@[expose] def dyadicDegree (Λ : ℝ) := Nat.find (dyadic_exists Λ)

theorem integer_least (Λ : ℝ) : IsLeast {r | qualifies Λ r} (integerDegree Λ) := by
  classical
  exact ⟨Nat.find_spec (integer_exists Λ), fun _ h => Nat.find_min' (integer_exists Λ) h⟩

theorem dyadic_least (Λ : ℝ) :
    IsLeast {r | eligible .chebyshev Λ r} (dyadicDegree Λ) := by
  classical
  exact ⟨Nat.find_spec (dyadic_exists Λ), fun _ h => Nat.find_min' (dyadic_exists Λ) h⟩

theorem qualifies_mono (h : qualifies Λ r) (hr : r ≤ k) : qualifies Λ k := by
  exact ⟨h.1.trans hr, h.2.trans (mul_le_mul (pow_le_pow_right₀ (by norm_num) hr)
    (Nat.cast_le.mpr (Nat.factorial_le hr)) (by positivity) (by positivity))⟩

theorem rounding (Λ : ℝ) :
    integerDegree Λ ≤ dyadicDegree Λ ∧ dyadicDegree Λ < 2 * integerDegree Λ ∧
    (integerDegree Λ = dyadicDegree Λ ↔ ∃ j : ℕ, integerDegree Λ = 2^j) := by
  let d := integerDegree Λ
  have hi : qualifies Λ d := (integer_least Λ).1
  have hd : eligible .chebyshev Λ (dyadicDegree Λ) := (dyadic_least Λ).1
  have hl : d ≤ dyadicDegree Λ := (integer_least Λ).2 (integer_of_dyadic hd)
  have lift (j : ℕ) (h : d ≤ 2^j) : dyadicDegree Λ ≤ 2^j := by
    have hu := qualifies_mono hi h
    exact (dyadic_least Λ).2 ⟨hu.1, ⟨j,rfl⟩, hu.2⟩
  refine ⟨hl, ?_, ?_⟩
  · have hpos := hi.1
    have hp := Nat.pow_log_le_self 2 (by omega : d ≠ 0)
    have hu := Nat.lt_pow_succ_log_self Nat.one_lt_two d
    rcases hp.eq_or_lt with h | h
    · have hh := lift _ h.ge
      change dyadicDegree Λ < 2*d
      omega
    · apply (lift _ hu.le).trans_lt
      rw [pow_succ', Nat.mul_lt_mul_left (by decide : 0 < 2)]
      exact h
  · constructor
    · intro h
      rw [h]
      exact hd.2.1
    · rintro ⟨j,h⟩
      exact le_antisymm hl ((lift j h.le).trans h.ge)

/-- At Λ = 3 the integer test accepts degree 5 while the dyadic test
has to jump from 4 to 8. -/
theorem rounding_example : integerDegree 3 = 5 ∧ dyadicDegree 3 = 8 := by
  have hi := integer_least 3
  have hd := dyadic_least 3
  have h5 : qualifies 3 5 := by norm_num [qualifies, Nat.factorial]
  have h4 : ¬qualifies 3 4 := by norm_num [qualifies, Nat.factorial]
  have h : integerDegree 3 = 5 := by
    have hle := hi.2 h5
    have hgt : ¬integerDegree 3 ≤ 4 := fun h => h4 (qualifies_mono hi.1 h)
    omega
  have hr := (rounding 3).1
  have hd' : eligible .chebyshev 3 (dyadicDegree 3) := hd.1
  obtain ⟨j,hj⟩ := hd'.2.1
  have h8 : dyadicDegree 3 ≤ 2^3 :=
    hd.2 ⟨by norm_num, ⟨3,rfl⟩, (qualifies_mono h5 (by norm_num : 5 ≤ 2^3)).2⟩
  refine ⟨h, le_antisymm h8 ?_⟩
  by_cases ht : 3 ≤ j
  · rw [hj]
    exact pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) ht
  · have hl := pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (by omega : j ≤ 2)
    omega

theorem integer_le_taylor (hΛ : 0 < Λ) : integerDegree Λ ≤ degree Λ := by
  have h := (degree_least Λ).1
  apply (integer_least Λ).2
  apply (budget_iff hΛ h.1).mpr
  exact (strict_comparison h.1).le.trans (LongTaylor.accuracy_ratio hΛ h)

/-! ### Elementary inversion of the factorial tests -/

@[expose] def rate (Λ : ℝ) : ℝ := log Λ / log (log Λ)

private theorem log_range (h : exp 64 ≤ Λ) :
    0 < Λ ∧ 64 ≤ log Λ ∧ 1 ≤ log (log Λ) ∧ 1 ≤ rate Λ := by
  have hp := (Real.exp_pos _).trans_le h
  have ht := (Real.le_log_iff_exp_le hp).mpr h
  have ht0 : 0 < log Λ := by linarith
  have hl : 1 ≤ log (log Λ) := (Real.le_log_iff_exp_le ht0).mpr
    (Real.exp_one_lt_three.le.trans (by linarith))
  exact ⟨hp,ht,hl,(one_le_div (zero_lt_one.trans_le hl)).mpr
    ((Real.log_le_sub_one_of_pos ht0).trans (sub_le_self _ zero_le_one))⟩

/-- Any admissible integer must be large enough, since r! ≤ r^r. -/
theorem degree_lower (h : exp 64 ≤ Λ) (hr : qualifies Λ r) : rate Λ ≤ 2*r := by
  obtain ⟨hp, ht, hl, _⟩ := log_range h
  have ht0 : 0 < log Λ := by linarith
  have hr0 : (0:ℝ) < r := Nat.cast_pos.mpr (by have := hr.1; omega)
  rw [rate, div_le_iff₀ (zero_lt_one.trans_le hl)]
  by_cases hrt : (r:ℝ) ≤ log Λ
  · have hfac : (r.factorial:ℝ) ≤ (r:ℝ)^r := by exact_mod_cast Nat.factorial_le_pow r
    have hu : Λ ≤ (2:ℝ)^r * (r:ℝ)^r :=
      ((show Λ ≤ 192*Λ by linarith).trans hr.2).trans
        (mul_le_mul_of_nonneg_left hfac (by positivity))
    have hh := Real.log_le_log hp hu
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hh
    have h2 : log 2 ≤ log (log Λ) := Real.log_le_log (by norm_num) (by linarith)
    linarith only [hh,mul_le_mul_of_nonneg_left h2 hr0.le,
      mul_le_mul_of_nonneg_left (Real.log_le_log hr0 hrt) hr0.le]
  · apply le_trans _ (le_mul_of_one_le_right (by positivity : (0:ℝ) ≤ 2*r) hl)
    linarith

private theorem log_half {l : ℝ} (hl : 0 < l) : log l ≤ l/2 := by
  have h := Real.log_le_sub_one_of_pos (half_pos hl)
  rw [Real.log_div hl.ne' (by norm_num)] at h
  linarith only [h, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

/-- For q ≥ 8 log Λ / log log Λ, the last q factors of (2q)! already
pay for the long Taylor threshold, including the power of two. -/
theorem factorial_majorant (h : exp 64 ≤ Λ) {q : ℕ} (hq : 8*rate Λ ≤ q) :
    (2:ℝ)^(2*q) * (64*Λ) ≤ ((2*q).factorial:ℝ) := by
  obtain ⟨hp, ht, hl, hy⟩ := log_range h
  have ht0 : 0 < log Λ := by linarith
  have hl0 := zero_lt_one.trans_le hl
  have hq0 : (0:ℝ) < q := by linarith
  have hlog : log 4 + log (log Λ)/2 ≤ log q := by
    have hg : 4*log Λ/log (log Λ) ≤ q := by
      rw [mul_div_assoc]
      exact (show 4*rate Λ ≤ 8*rate Λ by linarith).trans hq
    apply le_trans _ (Real.log_le_log (by positivity) hg)
    rw [Real.log_div (by positivity) hl0.ne', Real.log_mul (by norm_num) ht0.ne']
    linarith only [log_half hl0]
  have hpaid : 8*log Λ ≤ q * log (log Λ) := by
    rw [rate, ← mul_div_assoc, div_le_iff₀ hl0] at hq
    exact hq
  have hfac : (q:ℝ)^q ≤ ((2*q).factorial:ℝ) := by
    have hn : q^q ≤ (2*q).factorial := by
      rw [two_mul]
      exact (pow_le_pow_left' (Nat.le_succ q) q).trans
        ((Nat.le_mul_of_pos_left _ (Nat.factorial_pos q)).trans Nat.factorial_mul_pow_le_factorial)
    exact_mod_cast hn
  apply le_trans _ hfac
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) hp.ne',
    Real.log_pow, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
  rw [show log 4 = 2*log 2 by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num] at hlog
  linarith only [mul_le_mul_of_nonneg_left hlog hq0.le, hpaid, ht,
    Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 64)]

theorem degree_upper (h : exp 64 ≤ Λ) : (degree Λ : ℝ) ≤ 18*rate Λ := by
  let q := ⌈8*rate Λ⌉₊
  obtain ⟨hp, ht, _, hy⟩ := log_range h
  have hq : 8*rate Λ ≤ q := Nat.le_ceil _
  have hq' : 8 ≤ q := by exact_mod_cast (show (8:ℝ) ≤ q by linarith)
  have h1 : 1 ≤ Λ := (Real.one_le_exp (by norm_num : (0:ℝ) ≤ 64)).trans h
  have hs : sufficient Λ (2*q) := by
    refine ⟨by omega,?_⟩
    apply le_trans _ (Nat.cast_le.mpr (Nat.factorial_le (Nat.le_succ (2*q))))
    apply le_trans _ (factorial_majorant h hq)
    rw [pow_succ]
    have ha := mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ 2^(2*q))
    linarith only [ha, show (0:ℝ) ≤ 2^(2*q) by positivity]
  have hle : (degree Λ:ℝ) ≤ ↑(2*q:ℕ) := Nat.cast_le.mpr ((degree_least Λ).2 _ hs)
  have hceil : (q:ℝ) < 8*rate Λ+1 := Nat.ceil_lt_add_one (by positivity)
  rw [Nat.cast_mul, Nat.cast_ofNat] at hle
  linarith

/-- Uniform witnesses for all three degree conventions. -/
theorem growth_bounds (h : exp 64 ≤ Λ) :
    ∀ d ∈ ({degree Λ, integerDegree Λ, dyadicDegree Λ} : Set ℕ),
      rate Λ ≤ 2*(d:ℝ) ∧ (d:ℝ) ≤ 36*rate Λ := by
  obtain ⟨hp,_,_,hy⟩ := log_range h
  have hi := degree_lower h (r := integerDegree Λ) (integer_least Λ).1
  have hl := degree_upper h
  have hm := Nat.cast_le (α := ℝ) |>.mpr (integer_le_taylor hp)
  have hd := Nat.cast_le (α := ℝ) |>.mpr (rounding Λ).1
  have hd' : (dyadicDegree Λ:ℝ) < 2*integerDegree Λ := by exact_mod_cast (rounding Λ).2.1
  intro d hd0
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd0
  rcases hd0 with rfl|rfl|rfl <;> constructor <;> linarith

theorem degree_theta (f : ℝ → ℕ)
    (hf : ∀ x, f x ∈ ({degree x, integerDegree x, dyadicDegree x} : Set ℕ)) :
    (fun x => (f x : ℝ)) =Θ[atTop] rate := by
  constructor
  · refine isBigO_iff.mpr ⟨36, eventually_atTop.2 ⟨exp 64, ?_⟩⟩
    intro x hx
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (zero_le_one.trans (log_range hx).2.2.2)]
    exact (growth_bounds hx _ (hf x)).2
  · refine isBigO_iff.mpr ⟨2, eventually_atTop.2 ⟨exp 64, ?_⟩⟩
    intro x hx
    rw [Real.norm_of_nonneg (zero_le_one.trans (log_range hx).2.2.2),
      Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact (growth_bounds hx _ (hf x)).1

theorem sufficient_degrees :
    ((fun x => (degree x:ℝ)) =Θ[atTop] rate) ∧
    ((fun x => (integerDegree x:ℝ)) =Θ[atTop] rate) ∧
    ((fun x => (dyadicDegree x:ℝ)) =Θ[atTop] rate) :=
  ⟨degree_theta degree (by simp), degree_theta integerDegree (by simp),
    degree_theta dyadicDegree (by simp)⟩

/-! ### Degree dependence of the preconditioned rows -/

/-- Definitional identities in the two preconditioned cost models.
The degree affects the register term
and the precision computed from that term. It does not multiply work. -/
theorem preconditioned_costs (s : Scheme) (n N m r : ℕ) (C R ε : ℝ) :
    let registers := N * log (2*(n:ℝ)*N) + log (2+(m:ℝ)+r)^2
    queryFactor false s r = 1 ∧
    rowWork false s m r C R ε = work m C R ε ∧
    rowGates false s n N m r = registers ∧
    conditionBudget false s m r C = scale s * (m*clockCost (clock m) m * (512*C)) ∧
    precision (rowWork false s m r C R ε) (rowGates false s n N m r) ε =
      precision (work m C R ε) registers ε := by
  cases s <;> simp [queryFactor, rowWork, extraWork, rowGates, otherGates, conditionBudget,
    scaleEnvelope]

/-- The long-step Taylor variant retains a degree-independent upper
envelope, even though its sharper inverse estimate contains Dᵣ and σᵣ. -/
theorem long_cost_cap (hr : 4 ≤ r) (hm : 1 ≤ m) (hc : 1 ≤ C) :
    LongStep.longCondition false m r C ≤
      512 * (scale .taylor * (m*clockCost (clock m) m * (512*C))) := by
  exact LongStep.compare_condition hm hr hc false

/-! ### Common-mesh applications -/

/-- Both estimates use the same exact endpoint map. The Chebyshev
analysis above is valid for every integer degree r ≥ 4. -/
theorem fixed_degree {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Module.End ℝ E} (hr : 4 ≤ r) (hc : 1 ≤ C)
    (hb : TaylorLocal.PowerBound (-(B τ H)) C) (hl : ∀ v, ‖B τ H v‖ ≤ ‖v‖)
    (v : E) (j : ℕ) :
    let a := PoissonFour.chebyshevAnalysis hr hc hb hl
    let P := ChebyshevLocal.transfer a Real.pi
    let Q := polynomial (B τ H) r
    let Y := LongTaylor.exactStep (B τ H)
    ‖(P^j) v - (Y^j) v‖ ≤ cheb r * (C*‖v‖) ∧
    ‖(Q^j) v - (Y^j) v‖ ≤ taylor r * (C*‖v‖) ∧
    cheb r < taylor r ∧
    taylor r / cheb r = 7 * 4^r / (30 * ((r:ℝ)+1) * (1-defect r)) := by
  intro a P Q Y
  refine ⟨?_, (long_powers hr hc hb hl j).2.2 v, strict_comparison hr, accuracy_ratio hr⟩
  have hp := zero_lt_one.trans_le hc
  have hpos := cheb_pos r
  cases j with
  | zero => simp only [pow_zero, sub_self, norm_zero]; positivity
  | succ i =>
    unfold Y
    rw [exact_endpoint, pow_succ' P, pow_succ' (DirectDefect.transfer _ _),
      mul_apply_eq_comp, mul_apply_eq_comp]
    exact cheb_error a i v Real.pi

private theorem encoding {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [InnerProductSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    [FiniteDimensional ℝ E] [Nontrivial E] {H : Module.End ℝ E} {α : ℝ}
    (hR : 0 ≤ R) (hr : R < 1) (hN : 1 ≤ N)
    (hm : 1 ≤ m) (hd : 4 ≤ r) (ht : 0 < τ) (ha : 0 < α)
    (hs : τ*α ≤ budget .chebyshev) (a : Analysis r τ (liftCost R N) H)
    {u : E} (hu : ‖u‖ = 1) (hHu : H u = 0) :
    Encoded .chebyshev m r τ α R N H := by
  have hd1 : 1 ≤ r := by omega
  obtain ⟨gates,hg⟩ := primitives (E := E) hm hd1 ht ha hs
  exact ⟨gates,fun o ho => to_conclusion (degree_independent hR hr hN hm hd1 ht
    (ChebyshevLocal.chebyshevIntervalData a) (hg H o ho) hu hHu)⟩

/-- The concrete integrated operator and one-query compression at the
least integer degree. The interval count comes from the Chebyshev mesh.
No dyadic restriction is imposed on this operator's degree. -/
theorem integrated_integer [NeZero n] [NeZero N] {D a T : ℝ}
    (hD : 0 < D) (hδ : 0 < GridSpectrum.gap n D a)
    (hR : 0 ≤ R) (hr : R < 1) (hT : 0 < T) (hΛ : 0 < Λ) :
    let A := normalization n N D a R
    let m := ⌈T*A/2⌉₊
    let τ := T/(m:ℝ)
    let H := G n N hD a R
    let d := integerDegree Λ
    IsLeast {k | 4 ≤ k ∧ cheb k ≤ 1/(8*Λ)} d ∧
    Encoded .chebyshev m d τ A R N H := by
  intro A m τ H d
  have hd : qualifies Λ d := (integer_least Λ).1
  have hN : 1 ≤ N := NeZero.pos N
  have hc := (lift_bounds hR hr hN).1
  have ha : 0 < A := (normalized N hD hδ R).1
  obtain ⟨_,q,_,_,hq,_⟩ := mesh_exists .chebyshev T A Λ
  have hmesh : Mesh .chebyshev T A Λ m q τ := ⟨rfl,hq,rfl⟩
  obtain ⟨hm,_,ht,hs⟩ := mesh_bounds hmesh hT ha
  obtain ⟨hb,hl⟩ := half_step (N := N) hD hδ hR hT
  obtain ⟨hu,hHu⟩ := LiftedGenerator.stationary n N hD a (Real.sqrt R)
  refine ⟨⟨⟨hd.1,(budget_iff hΛ hd.1).mp hd⟩,?_⟩,?_⟩
  · intro j hj
    exact (integer_least Λ).2 ((budget_iff hΛ hj.1).mpr hj.2)
  · exact encoding hR hr hN hm hd.1 ht ha hs (PoissonFour.chebyshevAnalysis hd.1 hc hb hl)
      hu hHu

#print axioms cheb
#print axioms taylor
#print axioms cheb_pos
#print axioms cheb_error
#print axioms accuracy_ratio
#print axioms ratio_lower
#print axioms strict_comparison
#print axioms ratio_tends_to_infinity
#print axioms qualifies
#print axioms budget_iff
#print axioms integer_of_dyadic
#print axioms dyadic_exists
#print axioms integer_exists
#print axioms integerDegree
#print axioms dyadicDegree
#print axioms integer_least
#print axioms dyadic_least
#print axioms qualifies_mono
#print axioms rounding
#print axioms rounding_example
#print axioms integer_le_taylor
#print axioms rate
#print axioms log_range
#print axioms degree_lower
#print axioms log_half
#print axioms factorial_majorant
#print axioms degree_upper
#print axioms growth_bounds
#print axioms degree_theta
#print axioms sufficient_degrees
#print axioms preconditioned_costs
#print axioms long_cost_cap
#print axioms fixed_degree
#print axioms encoding
#print axioms integrated_integer

end
end
end FisherKPP.FixedDegree
