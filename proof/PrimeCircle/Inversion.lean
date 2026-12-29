module

public import PrimeCircle.Pair

@[expose] public section

/-! # The two Mellin identities used at positive integral arguments

One difference of powers supplies the ramp. Subtracting two such
differences supplies the displaced pole.
-/
open Complex Filter MeasureTheory Finset
open scoped Topology
noncomputable section
namespace PrimeCircle
variable {x : ℝ} {a : ℂ} {X : ℕ}

lemma pair_neg (x t : ℝ) : pair x (-1) t = tent x (line 2 t) := by
  rw [tent,pair,reciprocal,sub_neg_eq_add,mul_one_div]

lemma tent_int (hx : 0 < x) : Integrable (fun t => tent x (line 2 t)) := by
  simp_rw [← pair_neg]
  exact pair_int (by norm_num) hx

theorem tent_eq (hx : 0 < x) :
    factor * (∫ t : ℝ, tent x (line 2 t)) =
      if 1 ≤ x then 1 - 1/(x:ℂ) else 0 := by
  simp_rw [← pair_neg]
  rw [pair_identity (by norm_num) (by norm_num) hx,cpow_neg_one]
  split
  · rw [one_div,div_neg_eq_neg_div,div_one,neg_sub]
  rfl

def double (x : ℝ) (a : ℂ) (t : ℝ) :=
  (x:ℂ)^(line 2 t)/((line 2 t-a)*line 2 t*(line 2 t+1))

theorem double_eq (ha : a.re ≤ 1) (hn : a ≠ -1) (x : ℝ) :
    double x a = fun t => (pair x a t - pair x (-1) t)/(1+a) := by
  funext t
  obtain ⟨hs,hz⟩ := line_pair ha t
  have hs₀ := norm_pos_iff.mp (zero_lt_one.trans_le hs)
  have hz₀ := norm_pos_iff.mp (zero_lt_one.trans_le hz)
  have hs₁ : line 2 t+1 ≠ 0 := ne_of_apply_ne re (by norm_num)
  have hz₁ : 1 + a ≠ 0 := by rw [add_comm]; exact mt eq_neg_of_add_eq_zero_left hn
  unfold double pair reciprocal
  rw [sub_neg_eq_add]
  field_simp
  ring

theorem double_int (hx : 0 < x) (ha : a.re ≤ 1) (hn : a ≠ -1) :
    Integrable (double x a) := by
  rw [double_eq ha hn]
  exact ((pair_int ha hx).sub (pair_int (by norm_num) hx)).div_const _

theorem double_eval (hx : 1 ≤ x) (ha : a.re ≤ 1) (h₀ : a ≠ 0) (hn : a ≠ -1) :
    factor * (∫ t : ℝ, double x a t) =
      (x:ℂ)^a/(a*(a+1)) - 1/a + (x:ℂ)^(-1:ℂ)/(1+a) := by
  have hp := zero_lt_one.trans_le hx
  have hz : 1 + a ≠ 0 := by rw [add_comm]; exact mt eq_neg_of_add_eq_zero_left hn
  rw [double_eq ha hn,integral_div,integral_sub (pair_int ha hp) (pair_int (by norm_num) hp),
    ← mul_div_assoc,mul_sub,pair_identity ha h₀ hp,pair_identity (by norm_num) (by norm_num) hp,
    ite_eq_left hx,ite_eq_left hx,add_comm 1 a] at *
  field_simp
  ring

def summand (f : ℕ → ℂ) (X n : ℕ) (t : ℝ) :=
  LSeries.term f (line 2 t) n * tent X (line 2 t)

lemma summand_eq (f : ℕ → ℂ) (X : ℕ) {n : ℕ} (hn : 0 < n) :
    summand f X n = fun t => f n * tent ((X:ℝ)/n) (line 2 t) := by
  funext t
  rw [summand,LSeries.term_of_ne_zero hn.ne',tent,tent,ofReal_div,div_cpow_ofReal_nonneg
    (by positivity) (by positivity),ofReal_natCast,ofReal_natCast]
  ring

lemma summand_int (f : ℕ → ℂ) (hX : 1 ≤ X) (n : ℕ) :
    Integrable (summand f X n) := by
  by_cases hn : n = 0
  · subst n
    have he : summand f X 0 = fun _ => 0 := by funext t; simp [summand,LSeries.term_def]
    rw [he]; exact integrable_zero ..
  rw [summand_eq f X (Nat.pos_of_ne_zero hn)]
  exact (tent_int (by positivity)).const_mul _

lemma summand_eval (f : ℕ → ℂ) (hX : 1 ≤ X) (n : ℕ) :
    factor * (∫ t : ℝ, summand f X n t) =
      if n ∈ Ioo 0 X then f n*(1-(n:ℂ)/X) else 0 := by
  by_cases hn : n = 0
  · subst n; simp [summand,LSeries.term_def]
  have hn' : (0:ℝ) < n := by positivity
  have eq : (1:ℝ) ≤ (X:ℝ)/n ↔ n ≤ X := by rw [one_le_div hn']; exact Nat.cast_le
  rw [summand_eq f X (Nat.pos_of_ne_zero hn),integral_const_mul,mul_left_comm,
    tent_eq (by positivity),ofReal_div,ofReal_natCast,ofReal_natCast,one_div,inv_div]
  simp only [eq]
  rcases lt_trichotomy n X with h|h|h
  · rw [ite_eq_left h.le,ite_eq_left (mem_Ioo.mpr ⟨Nat.pos_of_ne_zero hn,h⟩)]
  · subst X; simp [hn]
  rw [ite_eq_right h.not_ge,ite_eq_right (by simp [h.not_gt]),mul_zero]

theorem weighted (f : ℕ → ℂ) (ha : Summable fun n : ℕ => ‖f n‖/(n:ℝ)^((2:ℝ)))
    (hX : 1 ≤ X) :
    factor * (∫ t : ℝ, LSeries f (line 2 t) * tent X (line 2 t)) =
      ∑ n ∈ Ioo 0 X, f n*(1-(n:ℂ)/X) := by
  let G := summand f X
  have hsum : Summable fun n => ∫ t : ℝ, ‖G n t‖ := by
    let B := ∫ t : ℝ, ‖tent X (line 2 t)‖
    refine (ha.mul_right B).congr ?_
    intro n
    by_cases hn : n = 0
    · subst n; simp [G,summand,LSeries.term_def]
    simp only [G,summand,norm_mul,LSeries.norm_term_eq,ite_eq_right hn,re_line,
      integral_const_mul,B]
  have he (t : ℝ) : LSeries f (line 2 t) * tent X (line 2 t) = ∑' n, G n t := by
    rw [LSeries,← tsum_mul_right]; rfl
  simp_rw [he]
  rw [← integral_tsum_of_summable_integral_norm (summand_int f hX) hsum,← tsum_mul_left]
  rw [tsum_eq_sum (s:=Ioo 0 X) (fun n hn => (summand_eval f hX n).trans (ite_eq_right hn))]
  exact Finset.sum_congr rfl fun n hn => (summand_eval f hX n).trans (ite_eq_left hn)

end PrimeCircle
#print axioms PrimeCircle.weighted
#print axioms PrimeCircle.double_eval
