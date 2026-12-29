/- Adapted from Vlado Vojdanovski, Ordinary Chowla, eb022d3b (Apache 2.0).
   Number Rosette project: positive dilation and cutoff-dependent letters. -/
module

public import Chowla.Ladder.Last
public import Chowla.Ladder.Deck

/-! # The maximal local correlation for arbitrarily slowly growing lengths -/

@[expose] public section
noncomputable section
open Filter
open scoped Topology

namespace Chowla.Ladder
open Levels Levels.Harmonic

section
variable [Brush]
/-- The maximum is taken after the starting point is chosen. -/
def peak (W : Waves) (u h : ℕ) : ℝ :=
  sSup {v : ℝ | ∃ a ∈ W.atoms, On u h a ∧ ‖corr plain a (Finset.Ico u (u+h))‖ = v}

def mean (W : Waves) (x h : ℕ) : ℝ :=
  (∑ u ∈ Finset.Ico x (2*x), peak W u h) / (x*h:ℝ)

theorem peak_nonneg (W : Waves) (u h : ℕ) : 0 ≤ peak W u h := by
  apply Real.sSup_nonneg
  rintro _ ⟨a,_,_,rfl⟩
  exact norm_nonneg _

theorem mean_nonneg (W : Waves) (x h : ℕ) : 0 ≤ mean W x h :=
  div_nonneg (Finset.sum_nonneg fun _ _ => peak_nonneg _ _ _) (by positivity)

variable {W : Waves} {x h N M J : ℕ} {v c b a C η : ℝ}

/-- Finite sums of suprema are bounded by the same bound as all
independent choices. No maximizer or compactness assumption enters. -/
theorem sum_peak_le (s : Finset ℕ)
    (hb : ∀ A : ℕ → Word, (∀ u ∈ s, A u ∈ W.atoms ∧ On u h (A u)) →
      ∑ u ∈ s, ‖corr plain (A u) (Finset.Ico u (u+h))‖ ≤ v) :
    ∑ u ∈ s, peak W u h ≤ v := by
  induction s using Finset.induction_on generalizing v with
  | empty =>
    simpa using hb 0 (by simp)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,← le_sub_iff_add_le]
    unfold peak
    refine csSup_le ?_ ?_
    · exact ⟨0,0,W.zero,fun n hn => (hn rfl).elim,by simp [corr]⟩
    rintro _ ⟨a,ha,ha',rfl⟩
    rw [le_sub_iff_add_le,add_comm,← le_sub_iff_add_le]
    apply ih
    intro A hA
    have hb' := hb (Function.update A i a) (by
      intro u hu
      rcases Finset.mem_insert.mp hu with he|hu
      · subst u
        simpa using And.intro ha ha'
      · have hne : u ≠ i := fun e => hi (e ▸ hu)
        simpa only [Function.update_of_ne hne] using hA u hu)
    rw [Finset.sum_insert hi,Function.update_self] at hb'
    have he : ∑ u ∈ s, ‖corr plain (Function.update A i a u) (Finset.Ico u (u+h))‖ =
        ∑ u ∈ s, ‖corr plain (A u) (Finset.Ico u (u+h))‖ := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [Function.update_of_ne (show u ≠ i from fun e => hi (e ▸ hu))]
    rw [he] at hb'
    linarith

/-- No lower bound on h as a function of x is required. -/
theorem mean_le (hb : 0 < b) (he : 0 < η) (hC : 0 ≤ C) (hJ : 2 ≤ J)
    (hphase : Phased W) (ht : Tail c b C J M) (d₀ : Early W c M)
    (hx : Big x a η) (hl : M ≤ height x) (late : Late W x a b c C η J)
    (hh : 2^M ≤ h) (hh' : h ≤ x) :
    mean W x h ≤ b := by
  have hpos : 0 < h := lt_of_lt_of_le (by positivity) hh
  have hx' := hpos.trans_le hh'
  unfold mean
  rw [div_le_iff₀ (by positivity),← mul_assoc]
  apply sum_peak_le
  intro A hA
  exact (sliding_bound hb he hC hJ hphase ht d₀ hx hl late hh hh'
    ⟨fun u hu => (hA u hu).1,fun u hu => (hA u hu).2⟩).le

end
variable [D : Tape]

/-- The starting length is uniform. For each fixed comparison ratio t
only sufficiently large bases are used. -/
theorem uniform (hc : 0 < c) (hc' : c < 1) (hphase : Phased W) (early : Early W c N)
    (hb : 0 < b) (ha : 0 < a) (he : 0 < η) (hC : 0 ≤ C) (hJ : 2 ≤ J)
    (late : ∀ t : ℝ, 1 ≤ t → ∀ᶠ x : ℕ in atTop, ∀ n, Close t x n →
      @Late (D.atN n) W x a b c C η J) :
    ∃ D₀ : ℕ, ∀ t : ℝ, 1 ≤ t → ∀ᶠ x : ℕ in atTop, ∀ n, Close t x n →
      ∀ h : ℕ, D₀ ≤ h → h ≤ x → @mean (D.atN n) W x h ≤ b := by
  obtain ⟨m,hm,ht⟩ := tail_exists (C := C) hc hc' hb J N
  have hd : Early W c m := fun H hh => early H (hm.trans hh)
  have h₁ := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (big_eventually ha he)
  have h₂ := (height_tendsto.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop m
  refine ⟨2^m,fun t ht' => ?_⟩
  filter_upwards [late t ht',h₁,h₂] with x hl hx hh₀ n hn h hh hh'
  let _ := D.atN n
  exact mean_le hb he hC hJ hphase ht hd hx hh₀ (hl n hn) hh hh'

def TerminalSupply (W : Waves) (c : ℝ) : Prop :=
  ∀ b : ℝ, 0 < b → ∃ (a η C : ℝ) (J : ℕ), 0 < a ∧ 0 < η ∧ 0 ≤ C ∧ 2 ≤ J ∧
    ∀ t : ℝ, 1 ≤ t → ∀ᶠ x : ℕ in atTop, ∀ n, Close t x n →
      @Late (D.atN n) W x a b c C η J

end Chowla.Ladder
