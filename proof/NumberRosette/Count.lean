module

public import NumberRosette.Center
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Data.Nat.GCD.BigOperators

@[expose] public section

/-! # Harmonic packing of active prime wheels

Each allowed small multiplier gives a distinct integer when paired
with the product of a set of forbidden primes. Weighted by reciprocal
radius, the packed points fit into the full harmonic sum. -/
open Finset Real
noncomputable section
namespace RosetteSieve
variable {P : Finset ℕ} {M T : ℕ} {B t : ℝ}

lemma active_sub {s : Finset ℕ} (hs : s ∈ active P M) : s ⊆ P :=
  mem_powerset.mp (mem_filter.mp hs).1

lemma positive (hp : ∀ p ∈ P, Nat.Prime p) {s : Finset ℕ} (hs : s ∈ active P M) :
    0 < wheel s := wheel_pos fun p h => hp p (active_sub hs h)

lemma wheel_coprime (hp : ∀ p ∈ P, Nat.Prime p) (ht : ∀ p ∈ P, T < p)
    {s : Finset ℕ} (hs : s ∈ active P M) {a : ℕ} (ha : a ∈ Icc 1 T) :
    (wheel s).Coprime a := by
  obtain ⟨ha₀,ha₁⟩ := mem_Icc.mp ha
  apply coprime_wheel
  intro p h
  have h' := active_sub hs h
  apply (hp _ h').coprime_iff_not_dvd.mpr
  exact fun hd => (ht _ h').not_ge ((Nat.le_of_dvd ha₀ hd).trans ha₁)

lemma unique (hp : ∀ p ∈ P, Nat.Prime p) (ht : ∀ p ∈ P, T < p) :
    Set.InjOn (fun z : Finset ℕ × ℕ => wheel z.1 * z.2)
      ((active P M ×ˢ Icc 1 T : Finset _) : Set _) := by
  rintro ⟨s,a⟩ hs ⟨r,b⟩ hr he
  obtain ⟨hs',ha⟩ := mem_product.mp hs
  obtain ⟨hr',hb⟩ := mem_product.mp hr
  change wheel s * a = wheel r * b at he
  have hsr : wheel s = wheel r := Nat.dvd_antisymm
    ((wheel_coprime hp ht hs' hb).dvd_of_dvd_mul_right (he ▸ dvd_mul_right _ a))
    ((wheel_coprime hp ht hr' ha).dvd_of_dvd_mul_right (he.symm ▸ dvd_mul_right _ b))
  have hc := recover hp (mem_filter.mp hs').1 (mem_filter.mp hr').1 hsr
  apply Prod.ext hc
  exact Nat.eq_of_mul_eq_mul_left (positive hp hs') (he.trans (by rw [hsr]))

def mass (P : Finset ℕ) (M : ℕ) := ∑ s ∈ active P M, (wheel s : ℝ)⁻¹

lemma packed (hp : ∀ p ∈ P, Nat.Prime p) (ht : ∀ p ∈ P, T < p) :
    mass P M * harmonic T ≤ (harmonic (M*T) : ℝ) := by
  let g := fun z : Finset ℕ × ℕ => wheel z.1*z.2
  have h : (active P M ×ˢ Icc 1 T).image g ⊆ Icc 1 (M*T) := by
    intro n hn
    obtain ⟨⟨s,a⟩,hsa,rfl⟩ := mem_image.mp hn
    obtain ⟨hs,ha⟩ := mem_product.mp hsa
    exact mem_Icc.mpr ⟨Nat.mul_pos (positive hp hs) (mem_Icc.mp ha).1,
      Nat.mul_le_mul (mem_filter.mp hs).2 (mem_Icc.mp ha).2⟩
  rw [harmonic_eq_sum_Icc,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_sum]
  simp only [Rat.cast_inv,Rat.cast_natCast]
  refine le_trans (b:=∑ n ∈ (active P M ×ˢ Icc 1 T).image g, (n:ℝ)⁻¹)
    ?_ (sum_le_sum_of_subset_of_nonneg h (fun n _ _ => by positivity))
  rw [sum_image (unique hp ht),sum_product,mass,sum_mul]
  simp only [Nat.cast_mul,mul_inv, mul_sum]
  exact le_rfl

lemma reciprocal_cap (hp : ∀ p ∈ P, Nat.Prime p) (ht : ∀ p ∈ P, t < log p)
    (ht₁ : 1 ≤ t) (hm : 1 ≤ M) (hb : log M ≤ B*t) :
    mass P M ≤ B+2 := by
  let T := ⌊exp t⌋₊
  have hT : 1 ≤ T := Nat.le_floor (by simpa using one_le_exp (show 0 ≤ t by linarith))
  have hsmall : ∀ p ∈ P, T < p := by
    intro p hp'
    exact (Nat.floor_lt (exp_pos _).le).mpr ((lt_log_iff_exp_lt
      (Nat.cast_pos.mpr (hp _ hp').pos)).mp (ht _ hp'))
  have hlow : t ≤ (harmonic T:ℝ) := by
    simpa only [log_exp] using log_le_harmonic_floor (exp t) (exp_pos _).le
  have hhi : log T ≤ t := log_le_iff_le_exp (by positivity : (0:ℝ) < T) |>.mpr
    (Nat.floor_le (exp_pos _).le)
  have hpos : 0 ≤ mass P M := sum_nonneg fun _ _ => by positivity
  apply le_of_mul_le_mul_right _ (show 0 < t by linarith)
  refine (mul_le_mul_of_nonneg_left hlow hpos).trans ((packed hp hsmall).trans
    ((harmonic_le_one_add_log _).trans ?_))
  rw [Nat.cast_mul,log_mul (by positivity) (by positivity)]
  linarith

lemma count_by_turn (hp : ∀ p ∈ P, Nat.Prime p) (ht : ∀ p ∈ P, t < log p)
    (ht₀ : 0 ≤ t) (hm : 1 ≤ M) :
    (active P M).card * t ≤ t + log 4 * M * mass P M := by
  let group := fun s : Finset ℕ => P.filter fun p => p ≤ M / wheel s
  have hcover : (active P M).erase ∅ ⊆ (active P M).biUnion
      (fun s => (group s).image (fun p => insert p s)) := by
    intro s hs
    obtain ⟨hne,hs⟩ := mem_erase.mp hs
    obtain ⟨p,h⟩ := nonempty_iff_ne_empty.mpr hne
    have e : p * wheel (s.erase p) = wheel s := by
      rw [mul_comm]; exact prod_erase_mul s id h
    have hr : s.erase p ∈ active P M := mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset ..).trans (active_sub hs)),
       (Nat.le_of_dvd (positive hp hs) (by rw [← e]; exact dvd_mul_left _ _)).trans
        (mem_filter.mp hs).2⟩
    exact mem_biUnion.mpr ⟨_,hr,mem_image.mpr ⟨p,mem_filter.mpr
      ⟨active_sub hs h,(Nat.le_div_iff_mul_le (positive hp hr)).mpr (e.le.trans
        (mem_filter.mp hs).2)⟩,insert_erase h⟩⟩
  have hcard : #((active P M).erase ∅) ≤ ∑ s ∈ active P M, #(group s) :=
    (card_le_card hcover).trans (card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le))
  have he : (∅ : Finset ℕ) ∈ active P M := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simpa [wheel] using hm⟩
  rw [← card_erase_add_one he, Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm _ t]
  refine add_le_add_right ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) ht₀).trans ?_) _
  rw [Nat.cast_sum,sum_mul,mass,mul_sum]
  refine sum_le_sum fun s hs => ?_
  let x := (M:ℝ) / wheel s
  have hsub : group s ⊆ (Ioc 0 ⌊x⌋₊).filter Nat.Prime := by
    intro p h
    obtain ⟨hP,hp'⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(hp _ hP).pos, Nat.le_floor
      ((Nat.cast_le.mpr hp').trans Nat.cast_div_le)⟩,hp _ hP⟩
  calc
    _ = ∑ _p ∈ group s, t := by simp
    _ ≤ ∑ p ∈ group s, log p := sum_le_sum fun p h => (ht _ (mem_filter.mp h).1).le
    _ ≤ Chebyshev.theta x := sum_le_sum_of_subset_of_nonneg hsub
      (fun p h _ => log_nonneg (by exact_mod_cast (mem_filter.mp h).2.one_lt.le))
    _ ≤ log 4 * x := Chebyshev.theta_le_log4_mul_x (by unfold x; positivity)
    _ = _ := by unfold x; ring

theorem count (hp : ∀ p ∈ P, Nat.Prime p) (ht : ∀ p ∈ P, t < log p)
    (ht₁ : 1 ≤ t) (hm : 1 ≤ M) (hb : log M ≤ B*t) (h : t ≤ M) :
    (active P M).card * t ≤ (1 + log 4 * (B+2)) * M := by
  have hu := reciprocal_cap hp ht ht₁ hm hb
  have hl := count_by_turn hp ht (by linarith) hm
  linarith only [h,hl,mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ log 4 * M)]
end RosetteSieve
#print axioms RosetteSieve.count
