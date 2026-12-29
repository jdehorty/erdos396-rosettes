/- New Number Rosette interface for Vojdanovski’s ordinary Chowla framework. -/
module
public import Chowla.Waves.Prefix
public import Chowla.Law.Deduction

/-! # A varying center and a fixed alphabet at the limiting cut

A fixed number of tests sees arbitrarily small changes in the centering.
This permits scores on each finite grid to use its exact center. -/
@[expose] public noncomputable section
open Filter Finset
open scoped Topology ComplexConjugate
namespace Chowla.Wave
open Ladder Law

variable [τr : Tape]

def Tracks (u : Cut) (ϖ : Palette) : Prop :=
  ∃ e : ℕ → ℝ, Tendsto e (u.U : Filter ℕ) (𝓝 0) ∧
    ∀ N n, |@tile ϖ N n - (τr.atN N).y n| ≤ e N

def Tracked : Prop := ∀ u : Cut, ∃ ϖ : Palette, Tracks u ϖ

def Moments : Prop := ∀ s : Finset ℕ, s.Nonempty →
    Tendsto (fun N => Chowla.mean N (fun n => ∏ i ∈ s, fieldRow N (n+i))) atTop (𝓝 0)

variable {u : Cut} [ϖ : Palette]

omit ϖ τr in
theorem track_test {g : Obs} (hg : Bdd g) {b : ℕ} {K : ℝ} (_hK : 0 ≤ K)
    {e : ℕ → ℝ} (he : Tendsto e (u.U : Filter ℕ) (𝓝 0))
    (hw : ∀ X n, g X n ≤ K * e X) : Law.I u b g ≤ 0 := by
  have hlim := (he.const_mul K).const_mul (b:ℝ)
  simp only [mul_zero] at hlim
  refine le_of_tendsto_of_tendsto (tendsto_I u b hg) hlim ?_
  filter_upwards [(eventually_gt_atTop 0).filter_mono u.large] with X hX
  unfold raw
  rw [div_le_iff₀ (by positivity : 0 < (X:ℝ))]
  refine (sum_le_card_nsmul _ _ _ (fun i _ => hw X (i+1))).trans_eq ?_
  rw [card_range,nsmul_eq_mul,Nat.cast_mul]; ring

theorem Tracks.score (ht : Tracks u ϖ) (P : ℕ) {d : Type*} [Fintype d] [Nonempty d]
    (W : d → Fin P → ℂ) (hw : ∀ i j, ‖W i j‖ ≤ 1) :
    Law.I u (2*P) (waveMax W (markMean P) tile) ≤
      Law.I u (2*P) (waveMax W (markMean P) fieldRow) := by
  obtain ⟨e,he,h⟩ := ht
  have hb : Bdd (markMean P) := ⟨2*P, markMean_bound P⟩
  have h₁ := abs_I_waveMax_sub_le u (2*P) W hw hb bdd_L field_bdd
  have h₂ := track_test (b:=2*P) (K:=2*(P:ℝ))
    (hb.abs.mul (bdd_L.sub field_bdd).abs) (by positivity) he
    (fun X n => mul_le_mul (markMean_bound P X n) (h X n) (abs_nonneg _) (by positivity))
  exact sub_nonpos.mp ((le_abs_self _).trans (h₁.trans
    (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h₂)))

theorem Tracks.product (h : Tracks u ϖ) (s : Finset ℕ) :
    Law.I u 1 (fun X n => ∏ i ∈ s, fieldRow X (n+i)) ≤ correlation u s ∧
    correlation u s ≤ Law.I u 1 (fun X n => ∏ i ∈ s, fieldRow X (n+i)) := by
  obtain ⟨e,he,h⟩ := h
  have hu : UnitBound fieldRow := fun X n => (τr.atN X).bounded n
  have hb := (unit_L.prod_shifts s).bdd.sub (hu.prod_shifts s).bdd
  have hl := track_test (u:=u) (b:=1) (K:=(s.card:ℝ)) hb.abs (by positivity) he (by
    intro X n
    apply (prod_dist_le s (fun i => tile X (n+i)) (fun i => fieldRow X (n+i))
      (fun _ => tile_unit _ _) (fun _ => hu _ _)).trans
    simpa only [nsmul_eq_mul] using sum_le_card_nsmul s
      (fun i => |tile X (n+i)-fieldRow X (n+i)|) (e X) (fun i _ => h X (n+i)))
  have t := (abs_I_le u 1 hb).trans hl
  rw [I_sub _ _ (unit_L.prod_shifts s).bdd (hu.prod_shifts s).bdd] at t
  unfold correlation
  have hzero := sub_eq_zero.mp (abs_nonpos_iff.mp t)
  exact ⟨hzero.ge,hzero.le⟩

omit ϖ in
theorem moments_of_tests (ht : Tracked) (hcount : PrimeCount)
    (hr : ∀ [_w : Palette] (u : Cut), Recovery u)
    (hd : ∀ [w : Palette] (u : Cut), Tracks u w → ∀ s : Finset ℕ, 0 ∈ s → Detection u s) :
    Moments := by
  intro s hs
  let a := s.min' hs
  let S := s.image (fun i => i - a)
  have hz : 0 ∈ S := mem_image.mpr ⟨a, min'_mem _ _, Nat.sub_self _⟩
  have he : S.image (fun i => a+i) = s := by
    ext i
    constructor
    · intro hi
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
      rwa [Nat.add_sub_of_le (show a ≤ k from min'_le s k hk)]
    exact fun hi => mem_image.mpr ⟨i-a, mem_image.mpr ⟨i,hi,rfl⟩,
      Nat.add_sub_of_le (show a ≤ i from min'_le s i hi)⟩
  rw [tendsto_iff_ultrafilter]
  intro U hU
  let u : Cut := ⟨U,hU⟩
  obtain ⟨w,hw⟩ := ht u
  let _ : Palette := w
  have h : correlation u s = 0 := by
    rw [← he, correlation_shift]
    exact correlation_eq_zero u S hcount (hr u) (hd u hw S hz)
  have hu : UnitBound fieldRow := fun X n => (τr.atN X).bounded n
  have hi := tendsto_I u 1 (hu.prod_shifts s).bdd
  rw [le_antisymm (hw.product s).1 (hw.product s).2,h] at hi
  unfold raw at hi
  simpa only [Chowla.mean, one_mul] using hi
end Chowla.Wave
