module

public import PrimeCircle.Cross

@[expose] public section

/-! # A single two-pole identity by direct Mellin inversion

The truncated difference t^(-a)-1 is continuous across t=1. Varying a
gives both the endpoint ramp (a=-1) and the moving pole (a=1+iu).
All inputs here are from Mathlib or the fixed-strip estimates. -/
open Complex Filter Set MeasureTheory
open scoped Topology
noncomputable section
namespace PrimeCircle

variable {a : ℂ} {x : ℝ}
def diffPower (a : ℂ) (x : ℝ) : ℂ :=
  (Ioc (0:ℝ) 1).indicator (fun y => (y:ℂ)^(-a)) x -
  (Ioc (0:ℝ) 1).indicator (fun _ => (1:ℂ)) x

lemma diff_at (a : ℂ) (hx : 0 < x) :
    diffPower a x = ((min x 1:ℝ):ℂ)^(-a) - 1 := by
  rcases le_total x 1 with he|he
  · have h : x ∈ Ioc (0:ℝ) 1 := ⟨hx,he⟩
    rw [diffPower,indicator_of_mem h,indicator_of_mem h,min_eq_left he]
  rw [min_eq_right he,ofReal_one,one_cpow,sub_self]
  by_cases hx' : x = 1
  · simp [diffPower,hx']
  have hm : x ∉ Ioc (0:ℝ) 1 := fun h => hx' (h.2.antisymm he)
  rw [diffPower,indicator_of_notMem hm,indicator_of_notMem hm,sub_zero]

lemma diff_cont (a : ℂ) (hx : 0 < x) : ContinuousAt (diffPower a) x := by
  have hp : 0 < min x 1 := lt_min hx one_pos
  have he : diffPower a =ᶠ[𝓝 x] (fun y => ((min y 1:ℝ):ℂ)^(-a) - 1) := by
    filter_upwards [lt_mem_nhds hx] with y hy
    exact diff_at a hy
  apply ContinuousAt.congr _ he.symm
  apply ContinuousAt.sub _ continuousAt_const
  have hsl : ((min x 1:ℝ):ℂ) ∈ slitPlane := ofReal_mem_slitPlane.mpr hp
  have hc : ContinuousAt (fun y : ℝ => ((min y 1:ℝ):ℂ)) x := by fun_prop
  exact hc.cpow continuousAt_const hsl

def reciprocal (a s : ℂ) := 1/(s*(s-a))

lemma line_pair (ha : a.re ≤ 1) (t : ℝ) :
    1 ≤ ‖line 2 t‖ ∧ 1 ≤ ‖line 2 t - a‖ := by
  constructor
  · apply le_trans _ (re_le_norm _); norm_num
  apply le_trans _ (re_le_norm _)
  rw [sub_re,re_line]
  linarith

theorem diff_transform (ha : a.re ≤ 1) (t : ℝ) :
    HasMellin (diffPower a) (line 2 t) (a * reciprocal a (line 2 t)) := by
  have h1 := hasMellin_cpow_Ioc (-a) (s:=line 2 t) (by rw [re_line,neg_re]; linarith)
  have h2 := hasMellin_one_Ioc (s:=line 2 t) (by simp)
  have hh := hasMellin_sub h1.1 h2.1
  obtain ⟨h₃,h₄⟩ := line_pair ha t
  have hz := norm_pos_iff.mp (zero_lt_one.trans_le h₃)
  have hz' := norm_pos_iff.mp (zero_lt_one.trans_le h₄)
  rw [h1.2,h2.2,← sub_eq_add_neg] at hh
  refine ⟨hh.1,hh.2.trans ?_⟩
  rw [reciprocal]
  field_simp
  ring

theorem reciprocal_int (ha : a.re ≤ 1) :
    Integrable (fun t : ℝ => reciprocal a (line 2 t)) := by
  have hcont : Continuous (fun t : ℝ => reciprocal a (line 2 t)) :=
    continuous_const.div ((line_continuous 2).mul ((line_continuous 2).sub continuous_const))
      (fun t => mul_ne_zero (norm_pos_iff.mp (zero_lt_one.trans_le (line_pair ha t).1))
        (norm_pos_iff.mp (zero_lt_one.trans_le (line_pair ha t).2)))
  have hi : Integrable (fun t : ℝ => (ht t)^(-(2:ℝ))) := by
    simpa only [Real.norm_eq_abs,ht] using
      (integrable_one_add_norm (E:=ℝ) (μ:=volume) (r:=2) (by norm_num))
  apply (hi.const_mul (9*(1+‖a‖))).mono' hcont.aestronglyMeasurable
  refine ae_of_all _ fun t => ?_
  obtain ⟨h₁,h₂⟩ := line_pair ha t
  have h₃ := (height_margin edge_le t).1
  have h₄ : ht t ≤ 3*(1+‖a‖)*‖line 2 t - a‖ := by
    linarith only [h₃,norm_le_norm_sub_add (line 2 t) a,
      mul_le_mul_of_nonneg_left h₂ (norm_nonneg a)]
  have hp := ht_pos t
  have hd := zero_lt_one.trans_le h₁
  have hd' := zero_lt_one.trans_le h₂
  simp only [reciprocal,norm_div,norm_one,norm_mul,Real.rpow_neg hp.le,Real.rpow_two,← div_eq_mul_inv]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul h₃ h₄ hp.le (by positivity)]

def pair (x : ℝ) (a : ℂ) (t : ℝ) :=
  (x:ℂ)^(line 2 t) * reciprocal a (line 2 t)

lemma pair_int (ha : a.re ≤ 1) (hx : 0 < x) : Integrable (pair x a) := by
  have h₁ := reciprocal_int ha
  have hc : Continuous (fun t : ℝ => (x:ℂ)^line 2 t) :=
    continuous_const.cpow (line_continuous 2) (fun _ => ofReal_mem_slitPlane.mpr hx)
  apply (h₁.norm.const_mul (x^(2:ℝ))).mono' (hc.aestronglyMeasurable.mul h₁.aestronglyMeasurable)
  refine ae_of_all _ fun t => ?_
  change ‖pair x a t‖ ≤ (x^(2:ℝ))*‖reciprocal a (line 2 t)‖
  rw [pair,norm_mul,norm_cpow_eq_rpow_re_of_pos hx,re_line]

lemma flip (hx : 0 < x) (s : ℂ) :
    ((x⁻¹:ℝ):ℂ)^(-s) = (x:ℂ)^s := by
  rw [ofReal_inv,inv_cpow_ofReal_nonneg hx.le,cpow_neg,inv_inv]

theorem pair_identity (ha : a.re ≤ 1) (ha' : a ≠ 0) (hx : 0 < x) :
    factor * (∫ t : ℝ, pair x a t) = if 1 ≤ x then ((x:ℂ)^a - 1)/a else 0 := by
  have h₁ : MellinConvergent (diffPower a) ((2:ℝ):ℂ) := by
    simpa only [line,ofReal_zero,zero_mul,add_zero] using (diff_transform ha 0).1
  have h₂ : VerticalIntegrable (mellin (diffPower a)) 2 :=
    ((reciprocal_int ha).const_mul a).congr
      (ae_of_all _ fun t => (diff_transform ha t).2.symm)
  have he := mellinInv_mellin_eq 2 (diffPower a) (inv_pos.mpr hx) h₁ h₂ (diff_cont _ (by positivity))
  have hr : diffPower a x⁻¹ = if 1 ≤ x then (x:ℂ)^a - 1 else 0 := by
    rw [diffPower]
    split
    next h =>
      have hm : x⁻¹ ∈ Ioc (0:ℝ) 1 := ⟨by positivity,inv_le_one_of_one_le₀ h⟩
      rw [indicator_of_mem hm,indicator_of_mem hm,flip hx]
    next h =>
      have hm : x⁻¹ ∉ Ioc (0:ℝ) 1 := fun e => h ((inv_le_one₀ hx).mp e.2)
      rw [indicator_of_notMem hm,indicator_of_notMem hm,sub_zero]
  have hF : mellinInv 2 (mellin (diffPower a)) x⁻¹ =
      (factor * ∫ t : ℝ, pair x a t) * a := by
    rw [mellinInv,Complex.real_smul]
    have hconst : (((1/(2*Real.pi):ℝ)):ℂ) = factor := by simp [factor]
    rw [hconst,mul_assoc,← integral_mul_const]
    refine congrArg (_ * ·) (integral_congr_ae (ae_of_all _ fun t => ?_))
    change ((x⁻¹:ℝ):ℂ)^(-line 2 t) * mellin (diffPower a) (line 2 t) = pair x a t * a
    rw [flip hx,(diff_transform ha t).2,pair]
    ring
  rw [hF,hr] at he
  rw [← eq_div_iff ha'] at he
  simpa only [ite_div,zero_div] using he

end PrimeCircle
#print axioms PrimeCircle.pair_identity
