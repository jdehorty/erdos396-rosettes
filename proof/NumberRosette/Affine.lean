module

public import NumberRosette.Stride

@[expose] public section

/-! # Positive slopes and both moving endpoints -/
open Finset Filter
open scoped Topology
noncomputable section
namespace RosetteSieve
variable {ι : Type} {L A : ℕ} {S : Finset ℕ} {s : Finset ι} {a b : ι → ℕ}

theorem window_eq (f : ℕ → ℝ) (l r : ℕ) :
    ∑ n ∈ Icc l r, f n =
    (∑ n ∈ Icc 1 r, f n) - (∑ n ∈ Icc 1 (min r (l-1)), f n) +
      if l = 0 then f 0 else 0 := by
  by_cases h : l = 0
  · subst l
    have e : Icc 0 r = insert 0 (Icc 1 r) := by
      ext; simp only [mem_Icc,mem_insert]; omega
    rw [e,sum_insert (by simp)]
    simp [add_comm]
  have he : Icc 1 r = Icc l r ∪ Icc 1 (min r (l-1)) := by
    ext; simp only [mem_Icc,mem_union]; omega
  have hd : Disjoint (Icc l r) (Icc 1 (min r (l-1))) := by
    rw [disjoint_left]
    simp only [mem_Icc]
    intro; omega
  rw [ite_eq_right h,he,sum_union hd]
  ring

variable [σ : Selection]

theorem window (h : ShiftDecay L) (ha : 0 < A) (hs : S.Nonempty)
    (lo hi : ℕ → ℕ) (hw : ∀ᶠ X in atTop, hi X ≤ 2*X) :
    Tendsto (fun X => (∑ n ∈ Icc (lo X) (hi X), sample L S X (A*n)) / (X:ℝ)) atTop (𝓝 0) := by
  let e := fun X => if lo X = 0 then sample L S X (A*0) else 0
  have he : Tendsto (fun X => e X / (X:ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun X => ?_) (tendsto_const_div_atTop_nhds_zero_nat 1)
    rw [Real.norm_eq_abs,abs_div,Nat.abs_cast]
    apply div_le_div_of_nonneg_right _ (by positivity)
    unfold e
    split
    · exact sample_unit L S _ _
    simp
  let w := fun X => min (hi X) (lo X - 1)
  have h' := ((moving h ha hs hi hw).sub (moving h ha hs w
    (hw.mono fun _ hX => (min_le_left ..).trans hX))).add he
  rw [sub_zero,add_zero] at h'
  apply h'.congr
  intro X
  rw [window_eq _ (lo X) (hi X),add_div,sub_div]

/-- Fixed multipliers align the slopes without moving the smoothness cutoff. -/
theorem align (ha : ∀ i ∈ s, 0 < a i)
    (hab : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → a i * b j ≠ a j * b i) (L : ℕ) :
    ∃ (A : ℕ) (r : ι → ℕ), 0 < A ∧ Set.InjOn r (s:Set ι) ∧
      ∀ᶠ X : ℕ in atTop, ∀ i ∈ s, ∀ n : ℕ,
        centeredBit L X (a i*n+b i) = centeredBit L X (A*n+r i) := by
  let A := ∏ i ∈ s, a i
  let k := fun i => A/a i
  let r := fun i => k i * b i
  have hp : 0 < A := prod_pos ha
  have hk {i} (hi : i ∈ s) : k i * a i = A := Nat.div_mul_cancel (dvd_prod_of_mem a hi)
  have hk' {i} (hi : i ∈ s) : 0 < k i :=
    Nat.pos_of_mul_pos_right ((hk hi).symm ▸ hp : 0 < k i * a i)
  refine ⟨A,r,hp,?_,?_⟩
  · intro i hi j hj he
    by_contra hne
    apply hab i hi j hj hne
    apply Nat.eq_of_mul_eq_mul_left hp
    calc
      A * (a i * b j) = (a i*a j) * r j := by rw [← hk hj]; unfold r; ring
      _ = (a i*a j) * r i := by rw [he]
      _ = A * (a j * b i) := by rw [← hk hi]; unfold r; ring
  filter_upwards [eventually_ge_atTop (A^L)] with X hx
  intro i hi n
  have hle : k i ≤ A := Nat.div_le_self _ _
  have hx' := (Nat.pow_le_pow_left hle L).trans hx
  rw [← spin_bit (hk' hi) hx' (a i*n+b i), Nat.mul_add,← Nat.mul_assoc,hk hi]

theorem affine (h : ShiftDecay L) (hs : s.Nonempty) (ha : ∀ i ∈ s, 0 < a i)
    (hab : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → a i * b j ≠ a j * b i)
    (lo hi : ℕ → ℕ) (hw : ∀ᶠ X in atTop, hi X ≤ 2*X) :
    Tendsto (fun X => (∑ n ∈ Icc (lo X) (hi X),
      ∏ i ∈ s, centeredBit L X (a i*n+b i)) / (X:ℝ)) atTop (𝓝 0) := by
  obtain ⟨A,r,hA,hr,he⟩ := align ha hab L
  apply (window h hA (hs.image r) lo hi hw).congr'
  filter_upwards [he] with X hX
  simp only [sample,prod_image hr]
  exact congrArg (fun t => t/(X:ℝ)) (sum_congr rfl (fun n _ =>
    prod_congr rfl fun i hi => (hX i hi n).symm))

end RosetteSieve
#print axioms RosetteSieve.affine
