module

public import NumberRosette.Admit
public import Chowla.Waves.Tracking

@[expose] public section

/-! # Freeze the cutoff, even for a fixed multiple of the original interval -/
open Finset Filter Real Chowla Chowla.Ladder Chowla.Wave
open scoped Topology
noncomputable section
namespace RosetteSieve

variable {L N d : ℕ} {X c : ℝ}

theorem divide (hd : 0 < d) : Tendsto (fun n : ℕ => n/d) atTop atTop := by
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [eventually_ge_atTop (n*d)] with m hm
  exact (Nat.le_div_iff_mul_le hd).mpr hm

theorem coarser (hd : 0 < d) (hc : 1 ≤ c) :
    ∀ᶠ X : ℝ in atTop, ∀ N, Close c X N → Close (2*d*c) X (N/d) := by
  have hc' := zero_lt_one.trans_le hc
  have hdp : (1:ℝ) ≤ d := by exact_mod_cast hd
  filter_upwards [eventually_ge_atTop (c*d)] with X hx
  intro N hn
  have hdn : d ≤ N := Nat.cast_le.mp (le_of_mul_le_mul_left (hx.trans hn.1) hc')
  have hdn' : N ≤ 2*d*(N/d) := by
    have hm := Nat.mod_lt N hd
    have hs := Nat.mod_add_div N d
    have h := Nat.le_mul_of_pos_right d (Nat.div_pos hdn hd)
    rw [mul_assoc]; omega
  refine ⟨hn.1.trans ?_, (Nat.cast_le.mpr (Nat.div_le_self N d)).trans (hn.2.trans ?_)⟩
  · have he := mul_le_mul_of_nonneg_left (show (N:ℝ) ≤ 2*d*(N/d:ℕ) by exact_mod_cast hdn') hc'.le
    linarith only [he]
  have he := mul_le_mul_of_nonneg_right (show 1 ≤ 2*(d:ℝ) by linarith)
    (mul_nonneg hc'.le (show 0 ≤ X by exact le_trans (by positivity) hx))
  linarith only [he]

theorem wide (hd : 0 < d) (hc : 1 ≤ c) : 1 ≤ 2*d*c :=
  one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (by norm_num) (by exact_mod_cast hd)) hc

variable [σ : Selection]

theorem little (hl : 2 ≤ L) (hc : 1 ≤ c) :
    ∀ᶠ X : ℝ in atTop, ∀ N, Close c X N →
      ∀ p : ℕ, p.Prime → log p ≤ R X → ∀ n, centeredBit L N (p*n) = centeredBit L N n := by
  filter_upwards [enough hl hc,eventually_gt_atTop 0,
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop 1] with X hX hx hr
  intro N hn p hp hpr
  obtain ⟨hn',ha⟩ := located hc hx hn
  change 1 ≤ R X at hr
  have s := hX N hn' (ha.trans (le_mul_of_one_le_right (zero_le_one.trans hc) hr))
  exact spin_bit hp.pos (s.ok hp.pos (hpr.trans (le_mul_of_one_le_left
    (zero_le_one.trans hr) hc)))

@[instance_reducible] def frozen (hl : 2 ≤ L) (hd : 0 < d) : Tape where
  atN := fun n => row L (n/d)
  moves := by
    intro p hp
    filter_upwards [(divide hd).eventually_ge_atTop (p^L)] with N hn
    exact spin_bit hp.pos hn
  small := by
    intro c hc
    filter_upwards [coarser hd hc,little hl (wide hd hc)] with X h h'
    exact fun N hn => h' _ (h N hn)
  input := by
    intro c a b B C J hc
    filter_upwards [coarser hd hc,everywhere hl (wide hd hc) a b B C J] with X h h'
    exact fun N hn => h' _ (h N hn)

open scoped Classical in
@[instance_reducible] def paint (L : ℕ) (hd : 0 < d) {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) :
    Palette where
  ink X n := if accepts L (X/d) n then 1 else 0
  key i := if i = 1 then 1-r else -r
  bounded := by
    intro i
    obtain ⟨h,h'⟩ := hr
    split <;> rw [abs_le] <;> constructor <;> linarith
  fixed := by
    intro a ha
    filter_upwards [(divide hd).eventually_ge_atTop (a^L)] with X hx
    intro n
    by_cases h : accepts L (X/d) n
    · rw [ite_eq_left h,ite_eq_left ((spin ha hx n).mpr h)]
    rw [ite_eq_right h,ite_eq_right (mt (spin ha hx n).mp h)]

open scoped Classical in
theorem tracks (hl : 2 ≤ L) (hd : 0 < d) : @Tracked (frozen hl hd) := by
  intro u
  let f := fun X : ℕ => density L (X/d)
  have hm : Set.Icc (0:ℝ) 1 ∈ u.U.map f := by
    change ∀ᶠ X in (u.U : Filter ℕ), f X ∈ Set.Icc _ _
    exact Eventually.of_forall fun _ => density_range _ _
  obtain ⟨r,hr,h⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hm
  have hf : Tendsto f (u.U : Filter ℕ) (𝓝 r) := h
  refine ⟨paint L hd hr,fun X => |f X - r|,?_,?_⟩
  · simpa using (hf.sub_const r).abs
  intro N n
  change |(if (if accepts L (N/d) n then (1:Fin 3) else 0) = 1 then 1-r else -r) -
    centeredBit L (N/d) n| ≤ |density L (N/d)-r|
  unfold centeredBit bit
  by_cases he : accepts L (N/d) n
  · rw [ite_eq_left he,ite_eq_left he,ite_eq_left rfl]
    exact le_of_eq (by congr 1; ring)
  rw [ite_eq_right he,ite_eq_right he,ite_eq_right (by decide : (0:Fin 3) ≠ 1)]
  exact le_of_eq (by congr 1; ring)

/-- Correlations on every positive fixed multiple, with center and cutoff frozen at N. -/
def ShiftDecay (L : ℕ) : Prop := ∀ d : ℕ, 0 < d → ∀ S : Finset ℕ, S.Nonempty →
  Tendsto (fun N => Chowla.mean (d*N) (fun n => ∏ i ∈ S, centeredBit L N (n+i)))
    atTop (𝓝 0)

theorem shift (hl : 2 ≤ L) (hm : ∀ d : ℕ, ∀ hd : 0 < d, @Moments (frozen hl hd)) :
    ShiftDecay L := by
  intro d hd S hs
  have h : Tendsto (fun N : ℕ => d*N) atTop atTop := by
    apply tendsto_atTop_mono (fun N => Nat.le_mul_of_pos_left N hd) tendsto_id
  have h' := (hm d hd S hs).comp h
  change Tendsto (fun N => Chowla.mean (d*N)
    (fun n => ∏ i ∈ S, centeredBit L (d*N/d) (n+i))) atTop (𝓝 0) at h'
  simpa only [Nat.mul_div_cancel_left _ hd] using h'
end RosetteSieve
#print axioms RosetteSieve.frozen
#print axioms RosetteSieve.tracks
#print axioms RosetteSieve.shift
