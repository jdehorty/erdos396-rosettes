module

public import NumberRosette.Scale

@[expose] public section

/-! # Remove an entire ordered tuple before applying the rotation estimate
The divisor, reciprocal and finite expansion adapt V. Vojdanovski's
Chowla/LogWeight/Tuples.lean, eb022d3b, Apache 2.0. The interval and
the arithmetic row here have a fixed cutoff and positive orientation. -/
open Finset Real Chowla Chowla.Mellin Chowla.PrimeTwist.Spectrum
open Chowla.Levels
noncomputable section
namespace RosetteSieve

variable {S : Finset ℕ} {L N d j q : ℕ} {Y U D t : ℝ}

variable [σ : Selection]

@[instance_reducible] def row (L N : ℕ) : Brush := ⟨centeredBit L N,center_bound L N⟩
def divisor (v : Fin j → ↥S) : ℕ := ∏ i, (v i : ℕ)

omit σ in
theorem reciprocal (S : Finset ℕ) (j : ℕ) :
    (∑ v : Fin j → ↥S, (divisor v : ℝ)⁻¹) = Band.mass S ^ j := by
  have he : Band.mass S = ∑ p : ↥S, ((p:ℕ):ℝ)⁻¹ := by
    rw [Band.mass, ← sum_attach, attach_eq_univ]
    simp only [one_div]
  calc
    _ = ∏ _i : Fin j, ∑ p : ↥S, ((p:ℕ):ℝ)⁻¹ := by
      rw [Fintype.prod_sum]
      simp only [divisor, Nat.cast_prod, prod_inv_distrib]
    _ = _ := by rw [← he, prod_const, card_univ, Fintype.card_fin]

theorem expansion (L N : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ) (S : Finset ℕ) (j : ℕ)
    (Y : ℝ) :
    @cofactor q (row L N) S Y j χ t =
    (((Band.mass S)⁻¹ ^ j : ℝ):ℂ) *
      ∑ v : Fin j → ↥S, ∑ n ∈ block Y 4 with divisor v ∣ n, twisted L N χ t n := by
  simp_rw [sum_filter]
  rw [sum_comm (s := (univ : Finset (Fin j → ↥S))), mul_sum]
  refine sum_congr rfl fun n _ => ?_
  have he : (Band.count S j n : ℂ) * twisted L N χ t n =
      ∑ v : Fin j → ↥S, if divisor v ∣ n then twisted L N χ t n else 0 := by
    rw [Band.count, Complex.ofReal_sum, sum_mul]
    refine sum_congr rfl fun v _ => ?_
    unfold divisor
    split <;> simp
  rw [← he]
  change (centeredBit L N n:ℂ) * χ n * (Band.ν S j n:ℂ) * osc t (log n) = _
  rw [Band.ν,Complex.ofReal_mul]
  unfold twisted
  ring

omit σ in
theorem mem_div (hY : 0 < Y) (hd : 0 < d) (m : ℕ) :
    m ∈ block (Y/d) 4 ↔ d*m ∈ block Y 4 := by
  rw [mem_block (by positivity),mem_block (by positivity),Nat.cast_mul,
    div_right_comm, ← mul_div_assoc, div_le_iff₀ (by positivity), le_div_iff₀ (by positivity),
    mul_comm (m:ℝ)]

theorem pull (hY : 0 < Y) (hd : 0 < d) (he : d^L ≤ N)
    (χ : DirichletCharacter ℂ q) (t : ℝ) :
    (∑ n ∈ block Y 4 with d ∣ n, twisted L N χ t n) =
      (χ d * osc t (log d)) * (∑ m ∈ block (Y/d) 4, twisted L N χ t m) := by
  rw [mul_sum]
  symm
  refine sum_bij (fun m _ => d*m) (fun m hm => mem_filter.mpr
    ⟨(mem_div hY hd _).mp hm,dvd_mul_right _ _⟩)
    (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hd h) ?_ ?_
  · intro n hn
    obtain ⟨hn,⟨m,rfl⟩⟩ := mem_filter.mp hn
    exact ⟨m,(mem_div hY hd _).mpr hn,rfl⟩
  intro m hm
  have hp := block_pos (by positivity) hm
  rw [twisted,twisted,spin_bit hd he m,Nat.cast_mul,Nat.cast_mul,map_mul,
    log_mul (by positivity) (by positivity),osc_add]
  ring

theorem marks (s : Scale L N D U) (hY : 0 < Y)
    (hd : ∀ v : Fin j → ↥S, 0 < divisor v ∧ divisor v ^ L ≤ N ∧
      |log (Y/divisor v) - log U| ≤ D * Ladder.R U)
    (hq : 0 < q) (hsmall : (q:ℝ) ≤ saving U) (χ : DirichletCharacter ℂ q)
    (ht : |t| ≤ saving U ^ 2) :
    ‖@cofactor q (row L N) S Y j χ t‖ ≤ 4*Y/saving U := by
  have hs := zero_lt_one.trans_le s.save
  have hh : 0 ≤ Band.mass S := sum_nonneg fun _ _ => by positivity
  have h : ∀ v : Fin j → ↥S,
      ‖∑ n ∈ block Y 4 with divisor v ∣ n, twisted L N χ t n‖ ≤
        (divisor v:ℝ)⁻¹ * (4*Y/saving U) := by
    intro v
    obtain ⟨hp,he,hv⟩ := hd v
    rw [pull hY hp he,norm_mul,norm_mul,norm_osc,mul_one]
    apply (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans
    apply (s.sharp (by positivity) hv hq hsmall χ ht).trans_eq
    ring
  rw [expansion,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le_of_le _ (fun v _ => h v))
    (by positivity)).trans
  rw [← sum_mul,reciprocal,← mul_assoc,inv_pow]
  apply mul_le_of_le_one_left (by positivity)
  by_cases hx : Band.mass S ^ j = 0
  · simp [hx]
  exact (inv_mul_cancel₀ hx).le

end RosetteSieve
#print axioms RosetteSieve.marks
