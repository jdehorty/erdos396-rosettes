module

public import Mathlib

@[expose] public section

/-! # A fixed vertical strip and a single integrable envelope -/
open Complex Filter Topology MeasureTheory Set
noncomputable section
namespace PrimeCircle

def edge : ℝ := 9/16
lemma edge_pos : 0 < edge := by norm_num [edge]
lemma edge_half : 1/2 < edge := by norm_num [edge]
lemma edge_le : edge ≤ 2 := by norm_num [edge]

def line (c t : ℝ) : ℂ := (c:ℂ) + (t:ℂ)*I
@[simp] lemma re_line (c t : ℝ) : (line c t).re = c := by simp [line]
@[simp] lemma im_line (c t : ℝ) : (line c t).im = t := by simp [line]
@[fun_prop] lemma line_continuous (c : ℝ) : Continuous (line c) := by unfold line; fun_prop

def ht (t : ℝ) : ℝ := 1 + |t|
theorem ht_one (t : ℝ) : 1 ≤ ht t := by unfold ht; simp
theorem ht_pos (t : ℝ) : 0 < ht t := zero_lt_one.trans_le (ht_one t)
def envelope (t : ℝ) := ht t ^ (-(65/64:ℝ))
theorem envelope_pos (t : ℝ) : 0 < envelope t := Real.rpow_pos_of_pos (ht_pos _) _

theorem envelope_int : Integrable envelope := by
  change Integrable (fun x : ℝ => (1+|x|)^(-(65/64:ℝ)))
  simpa only [Real.norm_eq_abs] using
    (integrable_one_add_norm (E:=ℝ) (μ:=volume)
      (by norm_num : (Module.finrank ℝ ℝ:ℝ) < 65/64))

theorem envelope_zero : Tendsto envelope atTop (𝓝 0) := by
  have h : Tendsto ht atTop atTop :=
    tendsto_atTop_mono (fun t => show t ≤ ht t by unfold ht; linarith [le_abs_self t]) tendsto_id
  exact (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 65/64)).comp h

def Regular (F : ℂ → ℂ) := ∀ s : ℂ, s.re ∈ Icc edge 2 → DifferentiableAt ℂ F s
def Control (F : ℂ → ℂ) (C : ℝ) :=
  ∀ c ∈ Icc edge 2, ∀ t : ℝ, ‖F (line c t)‖ ≤ C * envelope t

variable {F : ℂ → ℂ} {C c : ℝ}

theorem Regular.int (hf : Regular F) (h : Control F C) (hc : c ∈ Icc edge 2) :
    Integrable (fun t => F (line c t)) := by
  have hcont : Continuous (fun t => F (line c t)) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    exact (hf _ (by simpa using hc : (line c t).re ∈ _)).continuousAt.comp
      (line_continuous c).continuousAt
  exact (envelope_int.const_mul C).mono' hcont.aestronglyMeasurable (ae_of_all _ (h _ hc))

theorem cross_zero (h : Control F C) (f : ℝ → ℝ) (he : ∀ t, envelope (f t) = envelope t) :
    Tendsto (fun t : ℝ => ∫ x in edge..2, F (line x (f t))) atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun T => ?_)
    (by simpa only [mul_zero,zero_mul] using ((envelope_zero.const_mul C).mul_const |2-edge|))
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  rw [uIoc_of_le edge_le] at hx
  simpa only [he] using h x ⟨hx.1.le,hx.2⟩ (f T)

def vertical (F : ℂ → ℂ) (c : ℝ) := ∫ t : ℝ, F (line c t)

theorem slide (hf : Regular F) (h : Control F C) : vertical F 2 = vertical F edge := by
  have hb (T : ℝ) :
      (∫ x in edge..2, F (line x (-T))) - (∫ x in edge..2, F (line x T)) +
      I * (∫ t in -T..T, F (line 2 t)) - I * (∫ t in -T..T, F (line edge t)) = 0 := by
    have ha := integral_boundary_rect_eq_zero_of_differentiableOn F (line edge (-T)) (line 2 T)
    simp only [re_line,im_line,uIcc_of_le edge_le] at ha
    exact ha (fun s hs => (hf s hs.1).differentiableWithinAt)
  have ha := cross_zero h (fun t => -t) (fun t => by simp [envelope,ht])
  have hd := cross_zero h id (fun _ => rfl)
  have hv (c : ℝ) (hc : c ∈ Icc edge 2) :
      Tendsto (fun T : ℝ => ∫ t in -T..T, F (line c t)) atTop (𝓝 (vertical F c)) :=
    intervalIntegral_tendsto_integral (hf.int h hc) tendsto_neg_atTop_atBot tendsto_id
  have he := ((ha.sub hd).add ((hv 2 ⟨edge_le,le_rfl⟩).const_mul I)).sub
    ((hv edge ⟨le_rfl,edge_le⟩).const_mul I)
  have e : 0 - 0 + I * vertical F 2 - I * vertical F edge = 0 :=
    tendsto_nhds_unique he (tendsto_const_nhds.congr (fun T => (hb T).symm))
  rw [sub_zero,zero_add,sub_eq_zero] at e
  exact mul_left_cancel₀ I_ne_zero e

end PrimeCircle
#print axioms PrimeCircle.slide
