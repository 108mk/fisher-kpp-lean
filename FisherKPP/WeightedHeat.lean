module

public import FisherKPP.HeatEnvelope
public import FisherKPP.ShiftHistory
import all FisherKPP.GridSpectrum

/-!
# Dyadically weighted heat history
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset Real FisherKPP.GridSpectrum FisherKPP.ShiftedPower
namespace FisherKPP.Physical
public section
noncomputable section

open FisherKPP.TrialHistory FisherKPP.InverseBounds FisherKPP.Stages
open FisherKPP.Theorem11_2
variable {m n i : ℕ} {D a T τ : ℝ}

theorem base_eight : base ^ 8 = (2:ℝ)^3 := by
  rw [base, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    show (3:ℝ)/8*(↑(8:ℕ):ℝ) = (↑(3:ℕ):ℝ) by norm_num, Real.rpow_natCast]

private theorem clock_eight (hi : 1 ≤ i) (hm : 1 ≤ m) :
    clock m i ^ 8 ≤ (2*(i:ℝ)/m)^3 := by
  rw [clock, div_pow, ← pow_mul, ← pow_mul, Nat.mul_comm _ 8, pow_mul, base_eight,
    Nat.mul_comm (Nat.log 2 m) 8, pow_mul, base_eight, ← pow_mul, ← pow_mul,
    Nat.mul_comm 3, Nat.mul_comm 3, pow_mul, pow_mul, ← div_pow]
  have h1 : (2:ℝ)^(Nat.log 2 i) ≤ i := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : i ≠ 0)
  have h2 : (m:ℝ) ≤ 2^(Nat.log 2 m)*2 := by
    rw [← pow_succ]
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) m).le
  apply pow_le_pow_left₀ (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul h1 h2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans_eq (by ring1)

private theorem full_shell (k : ℕ) :
    ∑ i ∈ range (2^k-1), (base^k/base^(Nat.log 2 (i+1)))^2 ≤ 6*((2:ℝ)^k-1) := by
  have hp := zero_lt_one.trans_le base_bounds.1
  induction k with
  | zero => norm_num
  | succ k ih =>
    have ht := pow_pos (by decide : 0 < (2:ℕ)) k
    have e : 2^(k+1)-1 = (2^k-1)+2^k := by rw [pow_succ]; omega
    rw [e, sum_range_add]
    have h1 : (∑ i ∈ range (2^k-1), (base^(k+1) / base^(Nat.log 2 (i+1)))^2) ≤
        (13/10:ℝ)^2 * (6 * (2^k-1)) := by
      apply le_trans _ (mul_le_mul (pow_le_pow_left₀ hp.le base_bounds.2 2) ih
        (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
      rw [mul_sum]
      apply le_of_eq
      exact sum_congr rfl fun _ _ => by rw [pow_succ base k, mul_comm (base^k), mul_div_assoc, mul_pow]
    refine le_trans (b := (13/10:ℝ)^2 * (6*(2^k-1)) +
      ∑ _i ∈ range (2^k), (13/10:ℝ)^2) (add_le_add h1 ?_) ?_
    · apply sum_le_sum
      intro i hi
      have hi' := mem_range.mp hi
      rw [Nat.log_eq_of_pow_le_of_lt_pow
        (show 2^k ≤ 2^k-1+i+1 by omega)
        (show 2^k-1+i+1 < 2^(k+1) by rw [pow_succ]; omega),
        pow_succ base k, mul_comm (base^k), mul_div_cancel_right₀ _ (pow_pos hp _).ne']
      exact pow_le_pow_left₀ hp.le base_bounds.2 _
    · rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, pow_succ (2:ℝ) k]
      linarith only [show (0:ℝ) ≤ 2^k by positivity]

theorem clock_mass (hm : 1 ≤ m) : W (clock m) m ≤ 6*m := by
  let k := Nat.log 2 m
  have ht := pow_pos (by decide : 0 < (2:ℕ)) k
  have hl : 2^k ≤ m := Nat.pow_log_le_self 2 (by omega)
  have hu : m < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide) m
  let l := m - (2^k-1)
  have he : 2^k-1 + l = m := by unfold l; omega
  simp only [W,clock,inv_div]
  change ∑ i ∈ range m, (base^k / base^(Nat.log 2 (i+1)))^2 ≤ _
  conv_lhs => arg 1; rw [← he]
  rw [sum_range_add]
  refine (add_le_add (full_shell k) (show
    (∑ i ∈ range l, (base^k/base^(Nat.log 2 (2^k-1+i+1)))^2) ≤ ∑ _i ∈ range l, (1:ℝ)
    from ?_)).trans ?_
  · apply sum_le_sum
    intro i hi
    have hi' := mem_range.mp hi
    rw [Nat.log_eq_of_pow_le_of_lt_pow
      (show 2^k ≤ 2^k-1+i+1 by omega) (show 2^k-1+i+1 < 2^(k+1) by omega),
      div_self (pow_pos (zero_lt_one.trans_le base_bounds.1) _).ne',one_pow]
  · rw [sum_const,card_range,nsmul_eq_mul]
    have h : (2:ℝ)^k + l = (m:ℝ)+1 := by exact_mod_cast (show 2^k+l=m+1 by omega)
    linarith only [h,Nat.cast_nonneg l (α := ℝ)]

theorem inverse_clock (hm : 1 ≤ m) : clockCost (clock m) m ≤ base*2 := by
  have hw := clock_mass hm
  rw [W_clockCost _ hm] at hw
  have hp : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have h := (mul_le_mul_iff_right₀ hp).mp (hw.trans_eq (mul_comm _ _))
  have hb : (3:ℝ)/2 ≤ base^2 := by
    apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (sq_nonneg _)
    rw [← pow_mul, show 2*4 = 8 by rfl, base_eight]
    norm_num
  apply le_of_sq_le_sq _ (mul_nonneg (zero_le_one.trans base_bounds.1) (by norm_num))
  linarith only [h,hb]

variable [NeZero n]

omit [NeZero n] in
private theorem spread_ratio (hD : 0 < D) (ht : 0 < τ) (hm : 1 ≤ m)
    (hT : T = (m:ℝ)*τ) (hmesh : meshRate D n * T ≤ m) (hi : i < m) :
    clock m (i+1)^4 * spread n D T ^ 3 ≤ 8 * spread n D (i*τ)^3 := by
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hp : 0 < T := hT.symm ▸ mul_pos hm' ht
  have hi' : (i:ℝ)+1 ≤ m := by exact_mod_cast hi
  have hh : 0 ≤ meshRate D n := mul_nonneg hD.le (sq_nonneg _)
  have h1 := spread_basic n hD hp.le
  have h2 := spread_basic n hD (by positivity : 0 ≤ (i:ℝ)*τ)
  have h3 : 2*(↑(i+1:ℕ):ℝ)/m * spread n D T ^ 2 ≤ 4 * spread n D (i*τ)^2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hm', h1.2, h2.2, Nat.cast_succ, hT]
    rw [hT] at hmesh
    linarith only [hmesh,hi',show 0 ≤ meshRate D n * (m:ℝ) * i * τ by positivity]
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (pow_nonneg (zero_le_one.trans h2.1) _))
  rw [mul_pow,mul_pow,← pow_mul, show 4*2 = 8 by rfl, ← pow_mul, ← pow_mul,
    show 3*2 = 2*3 by rfl, pow_mul, pow_mul]
  apply (mul_le_mul_of_nonneg_right (clock_eight (Nat.succ_pos _) hm)
    (by positivity : 0 ≤ (spread n D T ^ 2)^3)).trans
  rw [← mul_pow]
  apply (pow_le_pow_left₀ (by positivity) h3 3).trans_eq
  ring1

theorem weighted_point (hD : 0 < D) (a : ℝ) (ht : 0 < τ) (hm : 1 ≤ m)
    (hT : T = (m:ℝ)*τ) (hmesh : meshRate D n * T ≤ m) (hi : i < m)
    {v : Sites ℝ n} (hv : ∀ k, 0 ≤ v k) :
    clock m (i+1)^4 * ‖heat D a (i*τ) v‖^2 ≤ 40970 * ‖heat D a T v‖^2 := by
  have hst := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi.le : (i:ℝ) ≤ m) ht.le).trans_eq hT.symm
  have hs : 0 ≤ (i:ℝ)*τ := by positivity
  have hp : 0 < boundary n D a T := ker_pos ..
  have hq := q_pos n
  have hy := zero_lt_one.trans_le (spread_basic n hD (hs.trans hst)).1
  have hx := zero_lt_one.trans_le (spread_basic n hD hs).1
  have hw := (clock_weights m).1 (i+1) (Nat.succ_pos _) hi
  have hb : clock m (i+1)^4 * boundary n D a (i*τ) ≤ 40970 * boundary n D a T := by
    apply (mul_le_mul_of_nonneg_left (boundary_upper hD a hs)
      (pow_nonneg hw.1.le 4)).trans
    rw [mul_add]
    have hlow := principal_lower n D a T
    have h1 := mul_le_of_le_one_left (by positivity : 0 ≤ 20/(q n)^3)
      (pow_le_one₀ hw.1.le hw.2 (n := 4))
    have h2 : clock m (i+1)^4 * (20/spread n D (i*τ)^3) ≤
        40960 * (1/(256*spread n D T ^ 3)) := by
      rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [spread_ratio hD ht hm hT hmesh hi]
    have h3 : 20/(q n)^3 ≤ 10*boundary n D a T := by
      exact le_trans (by rw [← mul_div_assoc]; norm_num) (mul_le_mul_of_nonneg_left hlow
        (by norm_num : (0:ℝ) ≤ 10))
    linarith only [h1,h2,h3,spread_lower (n := n) hD a (hs.trans hst)]
  have he := (div_le_div_iff₀ (show 0 < boundary n D a (i*τ) from ker_pos ..) hp).mp
    (extremal hD a hs hst hv)
  apply le_of_mul_le_mul_right _ hp
  linarith only [mul_le_mul_of_nonneg_left he (pow_nonneg hw.1.le 4),
    mul_le_mul_of_nonneg_left hb (sq_nonneg (‖heat D a T v‖))]

/-- cmp:heat for the actual dyadic clock at exponent 3/8. -/
theorem weighted_heat (hD : 0 < D) (a : ℝ) (ht : 0 < τ) (hm : 1 ≤ m)
    (hT : T = (m:ℝ)*τ) (hmesh : meshRate D n * T ≤ m)
    {v : Sites ℝ n} (hv : ∀ k, 0 ≤ v k) :
    ∑ i ∈ range m, clock m (i+1)^2 * ‖heat D a (i*τ) v‖^2 ≤
      1024^2 * m * ‖heat D a T v‖^2 := by
  calc
    _ ≤ ∑ i ∈ range m, (clock m (i+1))⁻¹ ^ 2 * (40970*‖heat D a T v‖^2) := by
      apply sum_le_sum
      intro i hi
      have hi' := mem_range.mp hi
      have hw := ((clock_weights m).1 (i+1) (Nat.succ_pos _) hi').1
      rw [inv_pow, le_inv_mul_iff₀ (pow_pos hw 2), ← mul_assoc, ← pow_add]
      exact weighted_point hD a ht hm hT hmesh hi' hv
    _ = W (clock m) m * (40970*‖heat D a T v‖^2) := (sum_mul _ _ _).symm
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_right (clock_mass hm) (by positivity :
        0 ≤ 40970*‖heat D a T v‖^2)).trans
      linarith only [show 0 ≤ (m:ℝ)*‖heat D a T v‖^2 by positivity]

/-- No separate lower bound on m is required in the application.
Both the original and the padded scales dominate the grid rate. -/
theorem mesh_heat {N d : ℕ} [NeZero N] {s : Scheme} {α Λ R : ℝ}
    (hD : 0 < D) (hδ : 0 < gap n D a) (hT : 0 < T)
    (hm : Mesh s T α Λ m d τ) (hn : normalization n N D a R ≤ α) :
    meshRate D n * T ≤ m := by
  have hq := q_pos n
  have h2 : 2 ≤ q n := by
    have := NeZero.pos n
    unfold q
    norm_cast
    omega
  have hc : 0 ≤ Real.cos (phase (0:Fin n)) := by
    apply Real.cos_nonneg_of_mem_Icc
    simp only [phase,Fin.val_zero,Nat.zero_add,Nat.cast_one,one_mul,Set.mem_Icc]
    constructor
    · exact (neg_nonpos.mpr (by positivity : 0 ≤ π/2)).trans (by positivity)
    · rw [div_le_div_iff₀ hq (by norm_num)]
      exact mul_le_mul_of_nonneg_left h2 pi_pos.le
  have hh : 0 ≤ meshRate D n := mul_nonneg hD.le (sq_nonneg _)
  have ha : a ≤ 2*meshRate D n := by
    have h0 := hδ
    rw [gap,rate_cos] at h0
    linarith only [h0, mul_nonneg hh hc]
  have hs : 2*meshRate D n ≤ FisherKPP.LiftedGenerator.siteScale n D a + √R * gap n D a := by
    unfold FisherKPP.LiftedGenerator.siteScale
    linarith only [ha,mul_nonneg (sqrt_nonneg R) hδ.le]
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (NeZero.pos N)
  have hb : 0 < budget s ∧ budget s ≤ 2 := by cases s <;> norm_num [budget]
  have hl : budget s * meshRate D n ≤ α := by
    apply le_trans _ hn
    unfold normalization FisherKPP.LiftedGenerator.alpha
    exact ((mul_le_mul_of_nonneg_right hb.2 hh).trans hs).trans
      ((le_mul_of_one_le_left ((by positivity : 0 ≤ 2*meshRate D n).trans hs) hN).trans
        (le_add_of_nonneg_right hδ.le))
  have hu : T*α/budget s ≤ (m:ℝ) := by rw [hm.1]; exact Nat.le_ceil _
  apply le_of_mul_le_mul_right _ hb.1
  linarith only [mul_le_mul_of_nonneg_left hl hT.le,(div_le_iff₀ hb.1).mp hu]

#print axioms base_eight
#print axioms clock_eight
#print axioms full_shell
#print axioms clock_mass
#print axioms inverse_clock
#print axioms spread_ratio
#print axioms weighted_point
#print axioms weighted_heat
#print axioms mesh_heat

end
end
end FisherKPP.Physical
