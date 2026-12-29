module

public import NumberRosette.Affine

@[expose] public section

/-! # The exact affine smoothness assertion for the H1 reduction -/
noncomputable section
open Finset Filter
open scoped Topology Classical
namespace RosetteSieve
def H1 : Prop :=
  ∀ L : ℕ, 2 ≤ L →
  let f := fun (X m : ℕ) => if 0 < m ∧ ∀ p ∈ m.primeFactors, p^L ≤ X then (1:ℝ) else 0
  ∀ (ι : Type) (s : Finset ι) (a b : ι → ℕ), (∀ i ∈ s, 0 < a i) →
    (∀ i ∈ s, ∀ j ∈ s, i ≠ j → a i * b j ≠ a j * b i) →
    ∀ lo hi : ℕ → ℕ, (∀ᶠ X : ℕ in atTop, hi X ≤ 2*X) →
    Tendsto (fun X : ℕ => ((∑ n ∈ Icc (lo X) (hi X),
        ∏ i ∈ s, f X (a i * n + b i)) -
          ((Icc (lo X) (hi X)).card : ℝ) * ((∑ m ∈ Icc 1 X, f X m) / (X:ℝ)) ^ s.card)
            / (X:ℝ)) atTop (𝓝 0)

def SelectedLaw (E : ℕ → ℕ → Prop) : Prop :=
  ∀ L : ℕ, 2 ≤ L →
  let f := fun (X m : ℕ) => if 0 < m ∧ ∀ p ∈ m.primeFactors, E X p → p^L ≤ X then (1:ℝ) else 0
  ∀ (ι : Type) (s : Finset ι) (a b : ι → ℕ), (∀ i ∈ s, 0 < a i) →
    (∀ i ∈ s, ∀ j ∈ s, i ≠ j → a i * b j ≠ a j * b i) →
    ∀ lo hi : ℕ → ℕ, (∀ᶠ X : ℕ in atTop, hi X ≤ 2*X) →
    Tendsto (fun X : ℕ => ((∑ n ∈ Icc (lo X) (hi X),
        ∏ i ∈ s, f X (a i * n + b i)) -
          ((Icc (lo X) (hi X)).card : ℝ) * ((∑ m ∈ Icc 1 X, f X m) / (X:ℝ)) ^ s.card)
            / (X:ℝ)) atTop (𝓝 0)

variable [σ : Selection]

lemma visible (L X m : ℕ) :
    (if 0 < m ∧ ∀ p ∈ m.primeFactors, σ.test X p → p^L ≤ X then (1:ℝ) else 0) = bit L X m := by
  unfold bit
  by_cases h : accepts L X m
  · rw [ite_eq_left h]
    exact ite_eq_left h
  rw [ite_eq_right h]
  exact ite_eq_right h

lemma density_eq (L X : ℕ) : (∑ m ∈ Icc 1 X, bit L X m) / (X:ℝ) = density L X := by
  rw [density, ← prefix_sum (bit L X) X X le_rfl]
  refine congrArg (fun a => a/(X:ℝ)) (sum_congr rfl fun i hi => ?_)
  rw [ite_eq_left (show i+1 ≤ X from mem_range.mp hi),one_mul]

lemma expand {ι : Type} (s : Finset ι) (a b : ι → ℕ) (I : Finset ℕ) (L X : ℕ) :
    ((∑ n ∈ I, ∏ i ∈ s, bit L X (a i * n+b i)) - (I.card:ℝ) * density L X ^ s.card) / (X:ℝ) =
      ∑ t ∈ s.powerset.erase ∅,
        ((∑ n ∈ I, ∏ i ∈ t, centeredBit L X (a i * n+b i)) / (X:ℝ)) *
          density L X ^ (s \ t).card := by
  let W := fun (t : Finset ι) n => (∏ i ∈ t, centeredBit L X (a i*n+b i)) *
    density L X ^ (s \ t).card
  have h (n : ℕ) : ∏ i ∈ s, bit L X (a i*n+b i) = ∑ t ∈ s.powerset, W t n := by
    simpa only [centeredBit,sub_add_cancel,prod_const,W] using prod_add
      (fun i => centeredBit L X (a i*n+b i)) (fun _ => density L X) s
  simp_rw [h]
  rw [sum_comm,← add_sum_erase _ _ (show ∅ ∈ s.powerset by simp)]
  have hz : ∑ n ∈ I, W ∅ n = (I.card:ℝ)*density L X ^ s.card := by simp [W]
  rw [hz,add_comm,add_sub_cancel_right,sum_div]
  refine sum_congr rfl fun t _ => ?_
  unfold W
  rw [← sum_mul,div_mul_eq_mul_div]

theorem affine_law (hd : ∀ L, 2 ≤ L → ShiftDecay L) : SelectedLaw σ.test := by
  intro L hl f ι s a b ha hab lo hi hw
  dsimp only [f]
  simp_rw [visible,density_eq,expand]
  have ht : ∀ t ∈ s.powerset.erase ∅, Tendsto (fun X =>
      ((∑ n ∈ Icc (lo X) (hi X), ∏ i ∈ t, centeredBit L X (a i*n+b i)) / (X:ℝ)) *
        density L X ^ (s \ t).card) atTop (𝓝 0) := by
    intro t h
    obtain ⟨hne,ht⟩ := mem_erase.mp h
    have hs := mem_powerset.mp ht
    have hlim := affine (hd L hl) (nonempty_iff_ne_empty.mpr hne)
      (fun i hi => ha i (hs hi)) (fun i hi j hj => hab i (hs hi) j (hs hj)) lo hi hw
    refine squeeze_zero_norm (fun X => ?_) (by simpa only [norm_zero] using hlim.norm)
    rw [norm_mul]
    apply mul_le_of_le_one_right (norm_nonneg _)
    obtain ⟨h₀,h₁⟩ := density_range L X
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_one₀ h₀ h₁
  simpa only [sum_const_zero] using tendsto_finsetSum _ ht

omit σ in
lemma visible_all (L X m : ℕ) :
    (if 0 < m ∧ ∀ p ∈ m.primeFactors, p^L ≤ X then (1:ℝ) else 0) =
      @bit allCircles L X m := by
  have eq : @accepts allCircles L X m ↔ 0 < m ∧ ∀ p ∈ m.primeFactors, p^L ≤ X := by
    change (0 < m ∧ ∀ p ∈ m.primeFactors, True → p^L ≤ X) ↔ _
    simp
  unfold bit
  by_cases h : @accepts allCircles L X m
  · rw [ite_eq_left h]
    exact ite_eq_left (eq.mp h)
  rw [ite_eq_right h]
  exact ite_eq_right (mt eq.mpr h)

omit σ in
theorem full_law (h : SelectedLaw allCircles.test) : H1 := by
  intro L hl f
  have hh := h L hl
  dsimp only [f]
  dsimp only at hh
  simp_rw [visible_all]
  simp_rw [@visible allCircles] at hh
  exact hh

end RosetteSieve
#print axioms RosetteSieve.affine_law
#print axioms RosetteSieve.full_law
