module

public import PrimeCircle.Frequency
public import PrimeCircle.Inversion

@[expose] public section

/-! # The twisted series on the absolutely convergent line -/
open Complex Set Filter MeasureTheory DirichletCharacter
open scoped Classical ArithmeticFunction.vonMangoldt
noncomputable section
namespace PrimeCircle

variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (u : ℝ)

def freq (u : ℝ) := (u:ℂ)*I
def pole (u : ℝ) := 1 + freq u
def delta (χ : DirichletCharacter ℂ N) : ℂ := if χ = 1 then 1 else 0
def weight (χ : DirichletCharacter ℂ N) (u : ℝ) (n : ℕ) :=
  χ n * (Λ n:ℂ) * (n:ℂ)^freq u
def dir (χ : DirichletCharacter ℂ N) (u : ℝ) := LSeries (weight χ u)

@[simp] theorem pole_re : (pole u).re = 1 := by simp [pole,freq]
@[simp] theorem pole_im : (pole u).im = u := by simp [pole,freq]
theorem pole_ne : pole u ≠ 0 := ne_of_apply_ne re (by simp)
theorem pole_ne_neg : pole u ≠ -1 := ne_of_apply_ne re (by norm_num)
theorem away_right (t : ℝ) : line 2 t - pole u ≠ 0 :=
  sub_ne_zero.mpr (ne_of_apply_ne re (by norm_num))

theorem sum_on_right (t : ℝ) :
    LSeriesHasSum (weight χ u) (line 2 t)
      (delta χ / (line 2 t - pole u) - along χ u (line 2 t)) := by
  have h : 1 < (displacement u (line 2 t)).re := by simp
  have he : displacement u (line 2 t) - 1 = line 2 t - pole u := by
    unfold displacement pole freq; ring
  have hh := LSeriesHasSum_mul_vonMangoldt χ h
  rw [he] at hh
  unfold LSeriesHasSum at *
  have hw : LSeries.term (weight χ u) (line 2 t) =
      LSeries.term (fun n : ℕ => χ n * (Λ n:ℂ)) (displacement u (line 2 t)) := by
    funext n
    by_cases hn : n = 0
    · subst n; simp [LSeries.term_def]
    rw [LSeries.term_of_ne_zero hn,LSeries.term_of_ne_zero hn,weight,displacement,
      cpow_sub _ _ (Nat.cast_ne_zero.mpr hn),div_div_eq_mul_div]
    rfl
  rw [hw]
  exact hh

lemma on_right (t : ℝ) :
    dir χ u (line 2 t) = delta χ / (line 2 t - pole u) - along χ u (line 2 t) :=
  (sum_on_right χ u t).LSeries_eq

omit [NeZero N] in
lemma series_norm (t : ℝ) (n : ℕ) :
    ‖LSeries.term (weight χ u) (line 2 t) n‖ = ‖weight χ u n‖/(n:ℝ)^((2:ℝ)) := by
  rw [LSeries.norm_term_eq,re_line]
  by_cases h : n = 0
  · subst n; simp
  exact ite_eq_right h

lemma absolute : Summable (fun n : ℕ => ‖weight χ u n‖/(n:ℝ)^((2:ℝ))) := by
  have hs : HasSum (LSeries.term (weight χ u) (line 2 0)) _ := sum_on_right χ u 0
  exact hs.summable.norm.congr (series_norm χ u 0)

lemma dir_norm (t : ℝ) :
    ‖dir χ u (line 2 t)‖ ≤ ∑' n : ℕ, ‖weight χ u n‖/(n:ℝ)^((2:ℝ)) := by
  have hs : HasSum (LSeries.term (weight χ u) (line 2 t)) _ := sum_on_right χ u t
  apply (norm_tsum_le_tsum_norm hs.summable.norm).trans_eq
  exact tsum_congr (series_norm χ u t)

lemma dir_cont (h : ZeroFree) : Continuous (fun t : ℝ => dir χ u (line 2 t)) := by
  simp_rw [on_right]
  apply Continuous.sub
  · exact continuous_const.div ((line_continuous 2).sub continuous_const) (away_right u)
  exact continuous_iff_continuousAt.mpr (fun t => (along_reg χ h u (line 2 t)
    (by simpa using (show (2:ℝ) ∈ Icc edge 2 from ⟨edge_le,le_rfl⟩))).continuousAt.comp
    (line_continuous 2).continuousAt)

lemma integral_dir (h : ZeroFree) {x : ℝ} (hx : 0 < x) :
    Integrable (fun t => dir χ u (line 2 t) * tent x (line 2 t)) := by
  let B := ∑' n : ℕ, ‖weight χ u n‖/(n:ℝ)^((2:ℝ))
  have hk := tent_int hx
  refine (hk.norm.const_mul B).mono'
    ((dir_cont χ u h).aestronglyMeasurable.mul hk.aestronglyMeasurable)
    (ae_of_all _ (fun t => ?_))
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (dir_norm χ u t) (norm_nonneg _)

end PrimeCircle
#print axioms PrimeCircle.integral_dir
