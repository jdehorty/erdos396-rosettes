module

public import PrimeCircle.Growth
public import PrimeCircle.Disc
public import PrimeCircle.Strip

@[expose] public section

/-! # A common estimate through a fixed strip, uniformly after vertical translation -/
open Complex Filter Topology MeasureTheory Metric Set DirichletCharacter
open scoped Classical
noncomputable section
namespace PrimeCircle

def ZeroFree : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0

variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ} {t u c : ℝ}

theorem away (h : ZeroFree) (hs : 1/2 < s.re) : entireL χ s ≠ 0 := by
  by_cases he : s = 1
  · exact entireL_ne_zero χ (by simp [he])
  rw [entireL]
  split
  · rw [LFunctionTrivChar₁,Function.update_of_ne he]
    exact mul_ne_zero (sub_ne_zero.mpr he) (h N 1 s hs (Or.inr he))
  exact h N χ s hs (Or.inr he)

theorem analytic_ratio (h : ZeroFree) (hs : 1/2 < s.re) :
    AnalyticAt ℂ (logDeriv (entireL χ)) s :=
  (analyticAt_entireL χ s).deriv.div (analyticAt_entireL χ s) (away χ h hs)

lemma right_bound (hs : s.re = 2) : ‖χ.LFunction s‖ ≤ 2 := by
  rw [χ.LFunction_eq_LSeries (by linarith)]
  exact (norm_LSeries_char_le χ (A:=1) (by norm_num) (by linarith)).trans_eq (by norm_num)

lemma right_lower (t : ℝ) : 1/2 ≤ ‖χ.LFunction (line 2 t)‖ := by
  have he : 1 + ((1:ℝ):ℂ) + I*(t:ℂ) = line 2 t := by simp [line]; ring
  have hp := χ.norm_LFunction_product_ge_one (show (0:ℝ) < 1 by norm_num) t
  rw [norm_mul,norm_mul,norm_pow,norm_pow,he] at hp
  have h₀ := right_bound (1:DirichletCharacter ℂ N) (s:=1+((1:ℝ):ℂ)) (by norm_num)
  have h₁ := right_bound (χ^2) (s:=1+((1:ℝ):ℂ)+2*I*(t:ℂ)) (by norm_num)
  have hb : 1 ≤ 2^3 * ‖χ.LFunction (line 2 t)‖^4 * 2 := by
    apply hp.trans
    change ‖LFunction (1:DirichletCharacter ℂ N) _‖ ^ 3 * _ * _ ≤ _
    gcongr
  by_contra! he
  have hx := pow_lt_pow_left₀ he (norm_nonneg _) (by decide : (4:ℕ) ≠ 0)
  linarith

lemma center (t : ℝ) : 1/2 ≤ ‖entireL χ (line 2 t)‖ := by
  have he : line 2 t ≠ 1 := ne_of_apply_ne re (by norm_num)
  have hr := right_lower χ t
  rw [entireL]
  split_ifs with hc
  · subst χ
    rw [LFunctionTrivChar₁,Function.update_of_ne he,norm_mul]
    have h := re_le_norm (line 2 t - 1)
    refine hr.trans (le_mul_of_one_le_left (norm_nonneg _) ?_)
    norm_num at h
    exact h
  exact hr

lemma disk_half (t : ℝ) {z : ℂ} (hz : z ∈ ball (0:ℂ) (3/2)) :
    1/2 < (line 2 t + z).re := by
  rw [add_re,re_line]
  linarith [neg_le_abs z.re,abs_re_le_norm z,mem_ball_zero_iff.mp hz]

lemma disk_norm (t : ℝ) {z : ℂ} (hz : z ∈ ball (0:ℂ) (3/2)) :
    ‖entireL χ (line 2 t + z)‖ ≤ 100*N*(ht t)^2 := by
  let w := line 2 t + z
  have h₁ : 1/2 < w.re := disk_half t hz
  have h₂ : ‖w‖ ≤ 4 * ht t := by
    apply (norm_add_le _ _).trans
    have h := norm_le_abs_re_add_abs_im (line 2 t)
    rw [re_line,im_line,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
    unfold ht
    linarith [mem_ball_zero_iff.mp hz,abs_nonneg t]
  have hw : w ≠ 0 := ne_of_apply_ne re (by rw [zero_re]; linarith)
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast NeZero.one_le
  have h₃ := ht_one t
  have h₄ : ‖regularL χ w‖ ≤ 17*N*ht t := by
    apply (norm_regularL_le_linear χ h₁.le).trans
    linarith only [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) N),
      one_le_mul_of_one_le_of_one_le hn h₃]
  let d := if χ = 1 then w else 1
  have hdn : d ≠ 0 := by unfold d; split; exact hw; exact one_ne_zero
  have hd : ‖d‖ ≤ 4*ht t := by unfold d; split; exact h₂; rw [norm_one]; linarith
  have he : entireL χ w = regularL χ w * d := (div_mul_cancel₀ (entireL χ w) hdn).symm
  change ‖entireL χ w‖ ≤ _
  rw [he,norm_mul]
  have hth := ht_pos t
  apply (mul_le_mul h₄ hd (norm_nonneg _) (by positivity)).trans
  linarith only [show 0 ≤ (N:ℝ)*ht t^2 by positivity]

lemma disk_bound (h : ZeroFree) (hc : c ∈ Icc edge 2) (t : ℝ) :
    ‖logDeriv (entireL χ) (line c t)‖ ≤ 3072 * Real.log (200*N*(ht t)^2) := by
  let z : ℂ := ((c-2:ℝ):ℂ)
  let p := fun w : ℂ => line 2 t + w
  let f := entireL χ ∘ p
  have he : p z = line c t := by unfold p z line; push_cast; ring
  have h₁ : 1 ≤ (N:ℝ) := by exact_mod_cast NeZero.one_le
  have ht₁ := ht_one t
  have hm : 1 < 200*(N:ℝ)*(ht t)^2 := by
    linarith [one_le_mul_of_one_le_of_one_le h₁ (one_le_pow₀ (n:=2) ht₁)]
  have hn (w) (hw : w ∈ ball (0:ℂ) (3/2)) : f w ≠ 0 := away χ h (disk_half t hw)
  have ha (w) (_hw : w ∈ ball (0:ℂ) (3/2)) : AnalyticAt ℂ f w :=
    (analyticAt_entireL χ _).comp (by unfold p; fun_prop)
  have hb (w) (hw : w ∈ ball (0:ℂ) (3/2)) :
      ‖f w‖ ≤ ‖f 0‖ * Real.exp (Real.log (200*N*(ht t)^2)) := by
    rw [Real.exp_log (zero_lt_one.trans hm)]
    have hh : 1/2 ≤ ‖f 0‖ := by simpa only [f,Function.comp_apply,p,add_zero] using center χ t
    apply (disk_norm χ t hw).trans
    linarith only [mul_le_mul_of_nonneg_right hh (zero_lt_one.trans hm).le]
  have hz : ‖z‖ ≤ 23/16 := by
    rw [show z = ((c-2:ℝ):ℂ) from rfl,norm_real,Real.norm_eq_abs,abs_le]
    have h₀ := hc.1
    unfold edge at h₀
    constructor <;> linarith [hc.2]
  have hp : HasDerivAt p 1 z := (hasDerivAt_id' z).const_add _
  have e := logDeriv_comp (analyticAt_entireL χ (p z)).differentiableAt hp.differentiableAt
  rw [he,hp.deriv,mul_one] at e
  rw [← e]
  exact disc_bound ha hn (Real.log_pos hm) hb hz

end PrimeCircle
#print axioms PrimeCircle.disk_bound
