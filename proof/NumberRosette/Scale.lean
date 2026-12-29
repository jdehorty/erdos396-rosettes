module

public import NumberRosette.Rotate
public import Chowla.Ladder.Deck

@[expose] public section

/-! # Cold and hot scales

U is the integer used by the Mellin estimate. N sets the cutoff and center.
All constants are fixed before the base tends to infinity. -/
open Finset Filter Real Chowla.Mellin Chowla.Ladder
noncomputable section
namespace RosetteSieve
variable {L N M q : ℕ} {D z t U : ℝ}

theorem room_log {E : ℝ} (he : 0 < E) :
    ∀ᶠ U : ℝ in atTop, E * R U * saving U ^ 4 ≤ log U := by
  have small := isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 99/100)
  filter_upwards [tendsto_log_atTop.eventually_gt_atTop 0,
    tendsto_log_atTop.eventually (small.bound (inv_pos.mpr he))] with U h h'
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos h _)] at h'
  have ha : E * R U ≤ (log U)^((99:ℝ)/100) := by
    rw [← le_inv_mul_iff₀ he]
    exact (le_abs_self _).trans h'
  apply (mul_le_mul_of_nonneg_right ha (sq_nonneg (saving U ^ 2) |>.trans_eq (by ring))).trans_eq
  rw [saving,← rpow_mul_natCast h.le,← rpow_add h]
  norm_num

def charge (L : ℕ) (D : ℝ) := cost L * (6*(2*D+4)+5)

theorem charge_pos (L : ℕ) (hd : 1 ≤ D) : 0 < charge L D :=
  mul_pos (cost_pos L) (by linarith)

/-- Conditions sufficient for every cofactor interval in a fixed power of log U. -/
structure Scale (L N : ℕ) (D U : ℝ) : Prop where
  ell : 2 ≤ L
  width : 1 ≤ D
  cutoff_pos : 0 < N
  base : 1 < U
  log_big : 1 ≤ log U
  loglog : 1 ≤ R U
  near : |log N - log U| ≤ D * R U
  span : 4*(D+4) * R U ≤ log U
  transit : D * R U ≤ cut L N
  margin : 17 * charge L D * R U * saving U ^ 4 ≤ cut L N

theorem enough (hl : 2 ≤ L) (hd : 1 ≤ D) :
    ∀ᶠ U : ℝ in atTop, ∀ N : ℕ, 0 < N → |log N - log U| ≤ D * R U → Scale L N D U := by
  have hd' : 0 < D := by linarith
  have hl' : (0:ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hcost := charge_pos L hd
  filter_upwards [eventually_gt_atTop 1,tendsto_log_atTop.eventually_ge_atTop 1,
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop 1,
    room_log (by positivity : 0 < 4*(D+4)),room_log (by positivity : 0 < 2*L*D),
    room_log (by positivity : 0 < 2*L*(17 * charge L D))] with U hu he hr h1 h2 h3
  intro N hn h
  change 1 ≤ R U at hr
  have hr' : 0 < R U := by linarith
  have hs : 1 ≤ saving U ^ 4 := one_le_pow₀ (Real.one_le_rpow he (by norm_num))
  have ha := (le_mul_of_one_le_right (by positivity) hs).trans h1
  have hb := (le_mul_of_one_le_right (by positivity) hs).trans h2
  have hx : log U ≤ 2 * log N := by linarith only [ha,(abs_le.mp h).1,hr,he]
  refine ⟨hl,hd,hn,hu,he,hr,h,ha,?_,?_⟩
  · rw [cut,le_div_iff₀ hl']; linarith only [hb,hx]
  rw [cut,le_div_iff₀ hl']; linarith only [h3,hx]

namespace Scale
variable (s : Scale L N D U)

include s
theorem four : 1 ≤ cut L N :=
  (one_le_mul_of_one_le_of_one_le s.width s.loglog).trans s.transit

theorem save : 1 ≤ saving U := Real.one_le_rpow s.log_big (by norm_num)

theorem ok {d : ℕ} (hd : 0 < d) (hb : log d ≤ D * R U) : d ^ L ≤ N :=
  (permitted (by have := s.ell; omega) s.cutoff_pos hd).mpr (hb.trans s.transit)

theorem log_save {d : ℕ} (hd : 0 < d) (hb : (d:ℝ) ≤ saving U) : log d ≤ R U := by
  refine (log_le_log (by positivity) hb).trans ?_
  rw [saving,log_rpow (zero_lt_one.trans_le s.log_big)]
  change 1/400 * R U ≤ R U
  linarith [s.loglog]

theorem tiny {d : ℕ} (hd : 0 < d) (hb : (d:ℝ) ≤ saving U) : d ^ L ≤ N :=
  s.ok hd ((s.log_save hd hb).trans (le_mul_of_one_le_left
    (zero_le_one.trans s.loglog) s.width))

theorem geometry (hz : 0 < z) (hz' : |log z - log U| ≤ D * R U) :
    1 ≤ z ∧ Near L N ⌊4*z⌋₊ ∧
    |log ⌊4*z⌋₊ - log N| ≤ (2*D+4) * R U := by
  have ha := s.span
  have hr := s.loglog
  obtain ⟨h₁,h₂⟩ := abs_le.mp s.near
  obtain ⟨h₃,h₄⟩ := abs_le.mp hz'
  have hdr := mul_nonneg (zero_le_one.trans s.width) (zero_le_one.trans hr)
  have hlz : 1 ≤ z := (log_nonneg_iff hz).mp (by linarith)
  obtain ⟨hb,hml,hu,h₅,h₆⟩ := block_bounds hlz
  have h₇ := log_le_log hz h₅
  have h₈ := log_le_log (hz.trans_le h₅) h₆
  rw [log_mul (by norm_num) hz.ne'] at h₈
  have h₉ := log_le_self (by norm_num : (0:ℝ) ≤ 4)
  refine ⟨hlz,⟨hb.trans_le hml,?_,by linarith⟩,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  have hl : (2:ℝ) ≤ L := by exact_mod_cast s.ell
  have hn : 0 ≤ log N := log_nonneg (by exact_mod_cast s.cutoff_pos)
  refine le_trans (div_le_div_of_nonneg_left hn (by norm_num) hl) ?_
  linarith [log_le_self (hz.le.trans h₅)]

theorem sharp [σ : Selection] (hz : 0 < z) (hz' : |log z - log U| ≤ D * R U)
    (hq : 0 < q) (hsmall : (q:ℝ) ≤ saving U) (χ : DirichletCharacter ℂ q)
    (ht : |t| ≤ saving U ^ 2) :
    ‖∑ n ∈ block z 4, twisted L N χ t n‖ ≤ 4*z/saving U := by
  obtain ⟨hz₁,hm,hlog⟩ := s.geometry hz hz'
  have hr := s.loglog
  have hs := s.save
  have hp := zero_lt_one.trans_le hs
  have hc := zero_lt_one.trans_le s.four
  have hcost := cost_pos L
  have hcharge := charge_pos L s.width
  have hR := zero_lt_one.trans_le hr
  have hfee : fee L N ⌊4*z⌋₊ ≤ 4*z*(charge L D * R U)/cut L N := by
    unfold fee
    apply div_le_div_of_nonneg_right _ hc.le
    apply mul_le_mul (Nat.floor_le (by positivity)) _ (by positivity) (by positivity)
    rw [charge,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hcost.le
    linarith only [hlog,hr]
  have hfreq : 1+16*|t| ≤ 17*saving U ^ 2 := by
    linarith only [ht,one_le_pow₀ (n:=2) hs]
  refine (block_turn (by have := s.ell; omega) s.cutoff_pos s.four hz₁ hm hq
    (s.tiny hq hsmall) χ t).trans ?_
  refine (mul_le_mul (mul_le_mul hsmall hfee (fee_nonneg s.four _) hp.le) hfreq
    (by positivity) (by positivity)).trans ?_
  rw [le_div_iff₀ hp,← mul_div_assoc,div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ hc]
  linarith only [mul_le_mul_of_nonneg_left s.margin (show 0 ≤ 4*z by positivity)]

end Scale
end RosetteSieve
#print axioms RosetteSieve.Scale.sharp
