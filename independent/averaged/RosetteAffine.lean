import Mathlib
/-! Number Rosette H1. Private working file. The finite wheel, progression and packing results come from the earlier local Number Rosette project. -/
section

/-! A finite Rosette sieve at a fixed smoothness cutoff. -/
open Finset
noncomputable section
namespace RosetteSieve

def wheel (s : Finset ℕ) := ∏ p ∈ s, p
def mask (P : Finset ℕ) (n : ℕ) : ℝ := if ∀ p ∈ P, ¬ p ∣ n then 1 else 0
def active (P : Finset ℕ) (M : ℕ) := P.powerset.filter fun s => wheel s ≤ M
def model (P : Finset ℕ) (M : ℕ) : ℝ :=
  ∑ s ∈ active P M, (-1:ℝ)^s.card / wheel s

variable {P : Finset ℕ} {M n : ℕ}

theorem wheel_pos (hP : ∀ p ∈ P, Nat.Prime p) : 0 < wheel P :=
  prod_pos fun p hp => (hP p hp).pos

theorem recover (hP : ∀ p ∈ P, Nat.Prime p) :
    Set.InjOn wheel (P.powerset : Set (Finset ℕ)) := by
  intro s hs t ht he
  rw [← Nat.primeFactors_prod (s:=s) (fun p hp => hP p (mem_powerset.mp hs hp)),
      ← Nat.primeFactors_prod (s:=t) (fun p hp => hP p (mem_powerset.mp ht hp))]
  exact congrArg Nat.primeFactors he

theorem unfold_mask (hP : ∀ p ∈ P, Nat.Prime p) (hn : 0 < n) (hm : n ≤ M) :
    mask P n = ∑ s ∈ active P M, if wheel s ∣ n then (-1:ℝ)^s.card else 0 := by
  have h : mask P n = ∏ p ∈ P, (1 + if p ∣ n then (-1:ℝ) else 0) := by
    rw [mask, ← prod_boole]
    apply prod_congr rfl
    intro p _
    by_cases hp : p ∣ n <;> simp [hp]
  rw [h,prod_one_add,active,sum_filter]
  refine sum_congr rfl fun s hs => ?_
  have hp : ∀ p ∈ s, Nat.Prime p := fun p h => hP p (mem_powerset.mp hs h)
  have he : (∀ p ∈ s, p ∣ n) ↔ wheel s ∣ n := by
    constructor
    · intro ha
      have hb : s ⊆ n.primeFactors := fun p h =>
        Nat.mem_primeFactors.mpr ⟨hp p h,ha p h,hn.ne'⟩
      exact (prod_dvd_prod_of_subset _ _ id hb).trans (Nat.prod_primeFactors_dvd n)
    · exact fun hd p h => (dvd_prod_of_mem id h).trans hd
  have eq : (∏ p ∈ s, if p ∣ n then (-1:ℝ) else 0) =
      (∏ _p ∈ s, (-1:ℝ)) * ∏ p ∈ s, if p ∣ n then (1:ℝ) else 0 := by
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro p _
    split <;> simp
  simp only [eq, prod_const, prod_boole, he]
  by_cases hd : wheel s ∣ n
  · simp [hd,(Nat.le_of_dvd hn hd).trans hm]
  · simp [hd]

theorem compare_counts (hP : ∀ p ∈ P, Nat.Prime p)
    (u : ℕ → ℕ) (K : ℕ) (hu : ∀ i ∈ range K, 0 < u i ∧ u i ≤ M)
    (ht : ∀ s ∈ active P M,
      |(∑ i ∈ range K, if wheel s ∣ u i then (1:ℝ) else 0) - (K:ℝ)/wheel s| ≤ 1) :
    |(∑ i ∈ range K, mask P (u i)) - K * model P M| ≤ (active P M).card := by
  have h (i : ℕ) (hi : i ∈ range K) := unfold_mask hP (hu i hi).1 (hu i hi).2
  rw [sum_congr rfl h, sum_comm, model, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  suffices hh : ∀ s ∈ active P M, |(∑ i ∈ range K,
      if wheel s ∣ u i then (-1:ℝ)^s.card else 0) - K*((-1:ℝ)^s.card / wheel s)| ≤ 1 by
    simpa using sum_le_sum hh
  intro s hs
  have he := ht s hs
  rw [show (∑ i ∈ range K, if wheel s ∣ u i then (-1:ℝ)^s.card else 0) =
      (-1:ℝ)^s.card * ∑ i ∈ range K, if wheel s ∣ u i then (1:ℝ) else 0 by
        rw [mul_sum]; simp [mul_ite],
    show (K:ℝ)*((-1:ℝ)^s.card / wheel s) = (-1:ℝ)^s.card*(K/wheel s) by ring,
    ← mul_sub,abs_mul,abs_pow]
  simpa using he

end RosetteSieve

end
end
section

open Finset
noncomputable section
namespace RosetteSieve
variable {d q : ℕ}

theorem periodic_hit (hd : 0 < d) (co : d.Coprime q) (a : ℕ) :
    ∃ t : ℕ, ∀ i : ℕ, d ∣ a+q*i ↔ d ∣ t+i+1 := by
  obtain ⟨m,h₁,h₂⟩ := Nat.chineseRemainder co a 0
  obtain ⟨b,rfl⟩ := Nat.modEq_zero_iff_dvd.mp h₂
  refine ⟨b+d-1,fun i => ?_⟩
  rw [← (h₁.add_right (q*i)).dvd_iff (dvd_refl d),← Nat.mul_add,co.dvd_mul_left,
    show b+d-1+i+1=d+(b+i) by omega]
  exact Nat.dvd_add_iff_right (dvd_refl d)

theorem round_cost (hd : 0 < d) (x : ℕ) :
    (↑(x/d):ℝ) ≤ (x:ℝ)/d ∧ (x:ℝ)/d < ↑(x/d) + 1 := by
  have h : 0 < (d:ℝ) := by positivity
  rw [le_div_iff₀ h,div_lt_iff₀ h,mul_comm,mul_comm _ (d:ℝ)]
  constructor
  · exact_mod_cast Nat.mul_div_le x d
  · exact_mod_cast Nat.lt_mul_div_succ x hd

theorem one_spoke (hd : 0 < d) (co : d.Coprime q) (a K : ℕ) :
    |(∑ i ∈ range K, if d ∣ a+q*i then (1:ℝ) else 0) - (K:ℝ)/d| ≤ 1 := by
  obtain ⟨t,ht⟩ := periodic_hit hd co a
  let g (n : ℕ) : ℝ := if d ∣ n+1 then 1 else 0
  have he (x : ℕ) : (∑ i ∈ range x, g i) = (↑(x/d):ℝ) := by
    unfold g; rw [sum_boole,Nat.card_multiples]
  have h := sum_range_add g t K
  rw [he,he] at h
  simp only [ht]
  change |(∑ i ∈ range K, g (t+i)) - (K:ℝ)/d| ≤ 1
  rw [eq_sub_iff_add_eq'.mpr h.symm]
  have hx := round_cost hd (t+K)
  rw [Nat.cast_add,add_div] at hx
  have hy := round_cost hd t
  rw [abs_le]; constructor <;> linarith

theorem coprime_wheel (s : Finset ℕ) (h : ∀ p ∈ s, Nat.Coprime p q) :
    (wheel s).Coprime q := by
  induction s using Finset.induction_on with
  | empty => simp [wheel]
  | @insert p s hp ih =>
    rw [wheel,prod_insert hp]
    exact (h p (mem_insert_self _ _)).mul_left (ih fun i hi => h i (mem_insert_of_mem hi))

theorem progression {M : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
    (hc : ∀ p ∈ P, ¬ p ∣ q) {a K : ℕ} (ha : 0 < a)
    (hb : ∀ i < K, a+q*i ≤ M) :
    |(∑ i ∈ range K, mask P (a+q*i)) - K * model P M| ≤ (active P M).card := by
  apply compare_counts hP (fun i => a+q*i) K
  · exact fun i hi => ⟨by omega,hb _ (mem_range.mp hi)⟩
  intro s hs
  have h := mem_powerset.mp (mem_filter.mp hs).1
  exact one_spoke (wheel_pos fun p hp => hP p (h hp))
    (coprime_wheel s fun p hp => (hP p (h hp)).coprime_iff_not_dvd.mpr (hc p (h hp))) a K
end RosetteSieve
#print axioms RosetteSieve.progression

end
end
section

open Finset
noncomputable section
namespace RosetteSieve

def mean (P : Finset ℕ) (N : ℕ) := (∑ i ∈ range N, mask P (i+1)) / (N:ℝ)

variable {N M : ℕ} {P : Finset ℕ}

theorem mean_model (hP : ∀ p ∈ P, Nat.Prime p) (hn : 0 < N) (hm : N ≤ M) :
    |mean P N - model P M| ≤ (active P M).card / (N:ℝ) := by
  have h := progression (M:=M) (K:=N) (q:=1) hP
    (fun p hp => (hP _ hp).not_dvd_one) (a:=1) (by decide)
    (fun i hi => by omega)
  simp only [one_mul, Nat.add_comm 1] at h
  have hp : 0 < (N:ℝ) := by positivity
  rw [mean, div_sub' hp.ne',abs_div, abs_of_pos hp]
  exact div_le_div_of_nonneg_right h hp.le

theorem drift (hP : ∀ p ∈ P, Nat.Prime p) (hn : 0 < N) (hm : N ≤ M) (hu : M ≤ 2*N) :
    |mean P N - mean P M| ≤ 3 * (active P M).card / (M:ℝ) := by
  have h₁ := mean_model hP hn hm
  have h₂ := mean_model hP (hn.trans_le hm) le_rfl
  have hn' : 0 < (N:ℝ) := by positivity
  have hm' : 0 < (M:ℝ) := by exact_mod_cast hn.trans_le hm
  have hu' : (M:ℝ) ≤ 2*N := by exact_mod_cast hu
  have h : ((active P M).card:ℝ) / N ≤ 2 * (active P M).card / (M:ℝ) := by
    rw [div_le_div_iff₀ hn' hm']
    linarith only [mul_le_mul_of_nonneg_left hu' (Nat.cast_nonneg (α:=ℝ) (active P M).card)]
  rw [abs_sub_comm] at h₂
  rw [mul_div_assoc] at h ⊢
  exact (abs_sub_le _ (model P M) _).trans (by linarith only [h₁,h₂,h])

theorem centered (hP : ∀ p ∈ P, Nat.Prime p) (hn : 0 < N)
    {q a K : ℕ} (hc : ∀ p ∈ P, ¬ p ∣ q) (ha : 0 < a) (hk : K ≤ N)
    (hb : ∀ i < K, a+q*i ≤ N) :
    |(∑ i ∈ range K, (mask P (a+q*i)-mean P N))| ≤ 2 * (active P N).card := by
  have h := progression hP hc ha hb
  have hd := mean_model hP hn le_rfl
  rw [abs_sub_comm] at hd
  have h' := (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α:=ℝ) K)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (by positivity))
  rw [mul_div_cancel₀ _ (by exact_mod_cast hn.ne' : (N:ℝ) ≠ 0)] at h'
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_range]
  apply (abs_sub_le _ ((K:ℝ)*model P N) _).trans
  rw [← mul_sub, abs_mul, Nat.abs_cast]
  linarith only [h,h']

/-- At each scale the selector can inspect any subset of the prime circles.
Only selected primes strictly above the cutoff can veto a position. -/
class Selection where
  test : ℕ → ℕ → Prop

/-- Testing all prime circles gives the usual smooth indicator. -/
@[instance_reducible] def allCircles : Selection := ⟨fun _ _ => True⟩

variable [σ : Selection]
open scoped Classical

def forbidden (X L M : ℕ) := (range (M+1)).filter fun p =>
  Nat.Prime p ∧ X < p^L ∧ σ.test X p
theorem smooth_mask (X L : ℕ) (hn : 0 < N) (hm : N ≤ M) :
    mask (forbidden X L M) N = if 0 < N ∧ ∀ p ∈ N.primeFactors, σ.test X p → p^L ≤ X
      then (1:ℝ) else 0 := by
  have eq : (∀ p ∈ forbidden X L M, ¬ p ∣ N) ↔
      0 < N ∧ ∀ p ∈ N.primeFactors, σ.test X p → p^L ≤ X := by
    constructor
    · intro h
      refine ⟨hn,fun p hp ht => ?_⟩
      obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hp
      exact le_of_not_gt fun he => h p (mem_filter.mpr
        ⟨mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_of_dvd hn hd).trans hm)),hpr,he,ht⟩) hd
    · rintro ⟨_,h⟩ p hp hd
      obtain ⟨_,hpr,hx,ht⟩ := mem_filter.mp hp
      exact hx.not_ge (h p (Nat.mem_primeFactors.mpr ⟨hpr,hd,hn.ne'⟩) ht)
  simp only [mask,eq]
end RosetteSieve
#print axioms RosetteSieve.drift
#print axioms RosetteSieve.centered
#print axioms RosetteSieve.smooth_mask

end
end
section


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

end
end
section


/-! # Frozen cutoff and moving rings. No density limit is used. -/
open Finset Real
noncomputable section
namespace RosetteSieve
open scoped Classical

variable [σ : Selection]

def accepts (L N m : ℕ) : Prop := 0 < m ∧ ∀ p ∈ m.primeFactors, σ.test N p → p^L ≤ N
open scoped Classical in
def bit (L N m : ℕ) : ℝ := if accepts L N m then 1 else 0
def density (L N : ℕ) := (∑ i ∈ range N, bit L N (i+1)) / (N:ℝ)
def centeredBit (L N m : ℕ) := bit L N m - density L N

variable {L N M H T : ℕ}

theorem bit_range (L N n : ℕ) : bit L N n ∈ Set.Icc (0:ℝ) 1 := by
  unfold bit; split <;> simp

theorem density_range (L N : ℕ) : density L N ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨div_nonneg (sum_nonneg fun n _ => (bit_range L N _).1) (by positivity), ?_⟩
  apply div_le_one_of_le₀ _ (by positivity)
  simpa using sum_le_sum (s:=range N)
    (g:=fun _ => (1:ℝ)) (fun n _ => (bit_range L N (n+1)).2)

theorem center_bound (L N n : ℕ) : |centeredBit L N n| ≤ 1 := by
  obtain ⟨h₁,h₂⟩ := bit_range L N n
  obtain ⟨h₃,h₄⟩ := density_range L N
  unfold centeredBit
  rw [abs_le]
  constructor <;> linarith

theorem spin {d : ℕ} (hd : 0 < d) (hs : d^L ≤ N) (m : ℕ) :
    accepts L N (d*m) ↔ accepts L N m := by
  constructor
  · rintro ⟨h,hf⟩
    exact ⟨Nat.pos_of_mul_pos_left h,fun p hp =>
      hf p (Nat.primeFactors_mono (dvd_mul_left m d) h.ne' hp)⟩
  · rintro ⟨h,hf⟩
    refine ⟨Nat.mul_pos hd h,fun p hp ht => ?_⟩
    obtain ⟨h₁,h₂,_⟩ := Nat.mem_primeFactors.mp hp
    rcases h₁.dvd_mul.mp h₂ with hq|hq
    · exact (Nat.pow_le_pow_left (Nat.le_of_dvd hd hq) _).trans hs
    · exact hf p (Nat.mem_primeFactors.mpr ⟨h₁,hq,h.ne'⟩) ht

theorem spin_bit {d : ℕ} (hd : 0 < d) (hs : d^L ≤ N) (m : ℕ) :
    centeredBit L N (d*m) = centeredBit L N m := by
  rw [centeredBit,centeredBit,bit,bit]
  by_cases h : accepts L N m
  · rw [ite_eq_left ((spin hd hs m).mpr h),ite_eq_left h]
  rw [ite_eq_right (mt (spin hd hs m).mp h),ite_eq_right h]

def cut (L N : ℕ) : ℝ := log N / L
def cost (L : ℕ) : ℝ := 1 + log 4 * (2*(L:ℝ)+2)
omit σ in
theorem cost_pos (L : ℕ) : 0 < cost L := by unfold cost; positivity

omit σ in
theorem permitted {d : ℕ} (hl : 0 < L) (hN : 0 < N) (hd : 0 < d) :
    d^L ≤ N ↔ log d ≤ cut L N := by
  unfold cut
  rw [le_div_iff₀ (by positivity),mul_comm,← log_pow]
  rw [log_le_log_iff (by positivity : 0 < (d:ℝ)^L) (by positivity)]
  exact_mod_cast Iff.rfl

lemma range_prime (p : ℕ) (h : p ∈ forbidden N L H) : p.Prime := (mem_filter.mp h).2.1

def Near (L N M : ℕ) : Prop :=
  0 < M ∧ cut L N ≤ M ∧ log M ≤ 2 * log N

omit σ in
theorem own (L : ℕ) (hN : 0 < N) : Near L N N := by
  have hlog := log_nonneg (by exact_mod_cast hN : (1:ℝ) ≤ N)
  refine ⟨hN,?_,by linarith⟩
  by_cases h : L = 0
  · simp [cut,h]
  exact (div_le_self hlog (by exact_mod_cast Nat.pos_of_ne_zero h : (1:ℝ) ≤ L)).trans
    (log_le_self (by positivity))

omit σ in
theorem Near.between (ha : Near L N M) (hb : Near L N H) (hm : M ≤ T) (hh : T ≤ H) :
    Near L N T := ⟨ha.1.trans_le hm,ha.2.1.trans (Nat.cast_le.mpr hm),
      (log_le_log (Nat.cast_pos.mpr (ha.1.trans_le hm)) (Nat.cast_le.mpr hh)).trans hb.2.2⟩

theorem active_cost (hl : 0 < L) (hn : 0 < N) (hc : 1 ≤ cut L N) (hm : Near L N M) (H : ℕ) :
    (active (forbidden N L H) M).card * cut L N ≤ cost L * M := by
  apply count range_prime _ hc hm.1 _ hm.2.1
  · intro p hp
    exact lt_of_not_ge (fun h => (mem_filter.mp hp).2.2.1.not_ge
      ((permitted hl hn (range_prime p hp).pos).mpr h))
  · apply hm.2.2.trans_eq
    unfold cut
    field_simp

theorem step_drift (hl : 0 < L) (hn : 0 < N) (hc : 1 ≤ cut L N) (hT : Near L N T)
    (hm : 0 < M) (h : M ≤ T) (hh : T ≤ 2*M) (H : ℕ) :
    |mean (forbidden N L H) M - mean (forbidden N L H) T| * cut L N ≤ 3*cost L := by
  have ht := hT.1
  apply (mul_le_mul_of_nonneg_right (drift range_prime hm h hh)
    (by linarith : 0 ≤ cut L N)).trans
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [active_cost hl hn hc hT H]

theorem climb (hl : 0 < L) (hn : 0 < N) (hc : 1 ≤ cut L N) (hM : Near L N M)
    (H : ℕ) (k : ℕ) (hT : Near L N T) (h : M ≤ T) (hh : T ≤ 2^k*M) :
    |mean (forbidden N L H) M - mean (forbidden N L H) T| * cut L N ≤ k*(3*cost L) := by
  induction k generalizing T with
  | zero =>
    simp only [pow_zero, one_mul] at hh
    simp [h.antisymm hh]
  | succ k ih =>
    let D := min T (2^k*M)
    have h1 : M ≤ D := le_min h (Nat.le_mul_of_pos_left _ (by positivity))
    have h2 := min_le_left T (2^k*M)
    have h3 : T ≤ 2*D := by
      rw [pow_succ',mul_assoc] at hh
      unfold D; omega
    have hD := hM.between hT h1 h2
    refine (mul_le_mul_of_nonneg_right (abs_sub_le _ (mean (forbidden N L H) D) _)
      (by linarith : 0 ≤ cut L N)).trans ?_
    rw [add_mul,Nat.cast_succ,add_mul,one_mul]
    exact add_le_add (ih hD h1 (min_le_right ..)) (step_drift hl hn hc hT hD.1 h2 h3 H)

theorem change (hl : 0 < L) (hn : 0 < N) (hc : 1 ≤ cut L N) (hM : Near L N M)
    (hT : Near L N T) (H : ℕ) :
    |mean (forbidden N L H) M - mean (forbidden N L H) T| * cut L N ≤
      (2*|log M - log T| + 1)*(3*cost L) := by
  let k := ⌈2*|log M-log T|⌉₊
  have hb : (k:ℝ) ≤ 2*|log M-log T| + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (by have := cost_pos L; positivity))
  have ht : |log M - log T| ≤ log ((2:ℝ)^k) := by
    rw [log_pow]
    have hg := Nat.le_ceil (2*|log M-log T|)
    have h2 : 1/2 ≤ log 2 := by
      linarith [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) k)]
  have hp := hM.1
  have hp' := hT.1
  rcases le_total M T with h|h
  · apply climb hl hn hc hM H k hT h
    have e := (abs_le.mp ht).1
    have hlog : log T ≤ log ((2:ℝ)^k*M) := by rw [log_mul (by positivity) (by positivity)]; linarith
    exact_mod_cast (log_le_log_iff (by positivity) (by positivity)).mp hlog
  rw [abs_sub_comm]
  apply climb hl hn hc hT H k hM h
  have e := (abs_le.mp ht).2
  have hlog : log M ≤ log ((2:ℝ)^k*T) := by rw [log_mul (by positivity) (by positivity)]; linarith
  exact_mod_cast (log_le_log_iff (by positivity) (by positivity)).mp hlog

end RosetteSieve
#print axioms RosetteSieve.change

end
end


/- The two propositions are copied verbatim from the private R2 proposal.
No imported proof of either proposition occurs here. -/
namespace OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R1_H2_R2_H2_R1_H2_R2
open Finset Filter
open scoped Topology Classical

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


end OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R1_H2_R2_H2_R1_H2_R2

/-! ## Weight -/
section
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace RosetteSieve
structure Frame (P : Finset ℕ) (M : ℕ) (t B : ℝ) : Prop where
  prime : ∀ p ∈ P, Nat.Prime p
  high : ∀ p ∈ P, t < log p
  ht : 1 ≤ t
  hB : 1 ≤ B
  hm : 1 ≤ M
  hb : log M ≤ B*t

variable {P Q : Finset ℕ} {M : ℕ} {t B : ℝ}
lemma Frame.sub (h : Frame P M t B) (hs : Q ⊆ P) : Frame Q M t B :=
  ⟨fun p hp => h.prime p (hs hp),fun p hp => h.high p (hs hp),h.ht,h.hB,h.hm,h.hb⟩
lemma Frame.cap (h : Frame P M t B) : mass P M ≤ B+2 :=
  reciprocal_cap h.prime h.high h.ht h.hm h.hb

lemma Frame.size (h : Frame P M t B) (hs : Q ∈ active P M) : (Q.card:ℝ) ≤ B := by
  have hp := fun p hp => (h.prime p (active_sub hs hp)).pos
  have he : (Q.card:ℝ) * t ≤ log (wheel Q) := by
    rw [wheel,Nat.cast_prod,Real.log_prod (fun p hq => by exact_mod_cast (hp p hq).ne')]
    simpa using sum_le_sum (s:=Q) (fun p hq => (h.high p (active_sub hs hq)).le)
  exact (mul_le_mul_iff_left₀ (zero_lt_one.trans_le h.ht)).mp (he.trans
    ((log_le_log (Nat.cast_pos.mpr (positive h.prime hs))
      (Nat.cast_le.mpr (mem_filter.mp hs).2)).trans h.hb))

lemma Frame.fiber (h : Frame P M t B) (p : ℕ) (hp : p ∈ P) :
    (∑ s ∈ (active P M).filter (fun s => p ∈ s), (wheel s:ℝ)⁻¹) ≤ (B+2)/t := by
  have ht := zero_lt_one.trans_le h.ht
  apply le_trans _ (div_le_div_of_nonneg_right h.cap ht.le)
  unfold mass
  rw [sum_div]
  have e (s) (hs : s ∈ (active P M).filter (fun s => p ∈ s)) :
      p * wheel (s.erase p) = wheel s := by
    rw [mul_comm]; exact prod_erase_mul s id (mem_filter.mp hs).2
  apply sum_le_sum_of_injOn (fun s => s.erase p)
  · intro s hs u hu eq
    exact (insert_erase (mem_filter.mp hs).2).symm.trans
      ((congrArg (insert p) eq).trans (insert_erase (mem_filter.mp hu).2))
  · intro w hw
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hw
    have h₁ := (mem_filter.mp hs).1
    refine mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset ..).trans (active_sub h₁)), ?_⟩
    exact (Nat.le_of_dvd (positive h.prime h₁) (by rw [← e s hs]; exact dvd_mul_left _ _)).trans
      (mem_filter.mp h₁).2
  · intro s hs
    have hp' : t ≤ p := (h.high p hp).le.trans (log_le_self (Nat.cast_nonneg _))
    rw [← e s hs,Nat.cast_mul,mul_inv,div_eq_mul_inv,mul_comm]
    exact mul_le_mul_of_nonneg_left (by simpa using one_div_le_one_div_of_le ht hp') (by positivity)
  · intros; positivity

lemma Frame.erase_cost (h : Frame P M t B) (hs : Q ∈ active P M) :
    |model (P \ Q) M - model P M| ≤ B*((B+2)/t) := by
  let S := active P M
  let T := active (P \ Q) M
  have sub : T ⊆ S := by
    intro s h'
    exact mem_filter.mpr ⟨mem_powerset.mpr ((active_sub h').trans sdiff_subset),
      (mem_filter.mp h').2⟩
  unfold model
  rw [abs_sub_comm,← sum_sdiff_eq_sub sub]
  apply (abs_sum_le_sum_abs _ _).trans
  simp only [abs_div,abs_pow,abs_neg,abs_one,one_pow,Nat.abs_cast,one_div]
  let U := fun p => S.filter (fun s => p ∈ s)
  have cov : S \ T ⊆ Q.biUnion U := by
    intro s ht
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp ht
    by_contra h₃
    refine h₂ (mem_filter.mpr ⟨mem_powerset.mpr ?_,(mem_filter.mp h₁).2⟩)
    intro p hp
    exact mem_sdiff.mpr ⟨active_sub h₁ hp, fun hq =>
      h₃ (mem_biUnion.mpr ⟨p,hq,mem_filter.mpr ⟨h₁,hp⟩⟩)⟩
  apply (sum_le_sum_of_subset_of_nonneg cov (fun _ _ _ => by positivity)).trans
  have union (A : Finset ℕ) : ∑ s ∈ A.biUnion U, (wheel s:ℝ)⁻¹ ≤
      ∑ p ∈ A, ∑ s ∈ U p, (wheel s:ℝ)⁻¹ := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert a A ha ih =>
      rw [biUnion_insert,sum_insert ha]
      apply le_trans _ (add_le_add le_rfl ih)
      rw [← sum_union_inter]
      exact le_add_of_nonneg_right (sum_nonneg fun _ _ => by positivity)
  apply (union Q).trans
  have hh := sum_le_sum (s:=Q) (fun p hp => h.fiber p (active_sub hs hp))
  rw [sum_const,nsmul_eq_mul] at hh
  have ht := h.ht
  have hb := h.hB
  exact hh.trans (mul_le_mul_of_nonneg_right (h.size hs) (by positivity))

end RosetteSieve
end
end

/-! ## Walk -/
section
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace RosetteSieve
variable {ι : Type}
def readRow (P : Finset ℕ) (F : ι → ℕ → ℕ) (l : List ι) (n : ℕ) :=
  (l.map fun i => mask P (F i n)).prod

def hits (K : ℕ) (U : ℕ → Prop) : ℝ := ∑ n ∈ range K, if U n then (1:ℝ) else 0
def actual (K : ℕ) (P : Finset ℕ) (F : ι → ℕ → ℕ) (l : List ι) (U : ℕ → Prop) :=
  ∑ n ∈ range K, if U n then readRow P F l n else 0

/-- Only completed choices whose combined period exceeds the cap. -/
def beyond (M K : ℕ) (F : ι → ℕ → ℕ) :
    List ι → Finset ℕ → ℕ → (ℕ → Prop) → ℝ
  | [], _, D, U => if M < D then hits K U - K/(D:ℝ) else 0
  | i::l, Q, D, U => ∑ w ∈ active Q M, (-1:ℝ)^w.card *
      beyond M K F l (Q \ w) (D*wheel w) (fun n => U n ∧ wheel w ∣ F i n)

structure State (F : ι → ℕ → ℕ) (M K : ℕ) (P Q : Finset ℕ) (l : List ι)
    (D : ℕ) (U : ℕ → Prop) : Prop where
  pos : 0 < D
  live : Q ⊆ P
  free : ∀ p ∈ Q, ¬ p ∣ D
  phase : ∃ c : ℕ, ∀ n, U n ↔ D ∣ c+n
  norm : ∀ i ∈ l, ∀ n < K, 0 < F i n ∧ F i n ≤ M
  linear : ∀ i ∈ l, ∃ u v : ℕ, (∀ n, F i n = u+v*n) ∧ ∀ p ∈ P, ¬ p ∣ v
  sep : ∀ i ∈ l, ∀ j ∈ l, i ≠ j → ∀ p ∈ P, ∀ n, p ∣ F i n → ¬ p ∣ F j n
  safe : ∀ p ∈ P, p ∉ Q → ∀ n, U n → ∀ i ∈ l, ¬ p ∣ F i n

variable {M K D : ℕ} {P Q : Finset ℕ} {l : List ι} {i : ι} {F : ι → ℕ → ℕ} {U : ℕ → Prop}

lemma State.step (h : State F M K P Q (i::l) D U) (hi : i ∉ l)
    (hp : ∀ p ∈ P, Nat.Prime p) {w : Finset ℕ} (hw : w ∈ active Q M) :
    State F M K P (Q \ w) l (D*wheel w) (fun n => U n ∧ wheel w ∣ F i n) := by
  have hs := active_sub hw
  have hwp : ∀ p ∈ w, Nat.Prime p := fun p hg => hp p (h.live (hs hg))
  have hpos := wheel_pos hwp
  have co : (wheel w).Coprime D :=
    coprime_wheel w fun p hq => (hwp p hq).coprime_iff_not_dvd.mpr (h.free _ (hs hq))
  refine ⟨Nat.mul_pos h.pos hpos,sdiff_subset.trans h.live,?_,?_,
    fun j hj => h.norm j (List.mem_cons_of_mem _ hj),
    fun j hj => h.linear j (List.mem_cons_of_mem _ hj),
    fun j hj k hk => h.sep j (List.mem_cons_of_mem _ hj) k (List.mem_cons_of_mem _ hk),?_⟩
  · intro p hq hd
    obtain ⟨hq,hout⟩ := mem_sdiff.mp hq
    have hpr := hp p (h.live hq)
    have hh := (hpr.dvd_mul.mp hd).resolve_left (h.free _ hq)
    apply hout
    have e : (wheel w).primeFactors = w := Nat.primeFactors_prod hwp
    rw [← e]
    exact hpr.mem_primeFactors hh hpos.ne'
  · obtain ⟨a,b,hf,hb⟩ := h.linear i (by simp)
    obtain ⟨u,hu⟩ := h.phase
    obtain ⟨v,hv⟩ := periodic_hit hpos (coprime_wheel w
      (fun p hh => (hwp p hh).coprime_iff_not_dvd.mpr (hb p (h.live (hs hh))))) a
    obtain ⟨c,hc,hc'⟩ := Nat.chineseRemainder co.symm u (v+1)
    refine ⟨c, fun n => ?_⟩
    rw [hu,hf,hv,show v+n+1=v+1+n by omega,← (hc.add_right n).dvd_iff (dvd_refl D),
      ← (hc'.add_right n).dvd_iff (dvd_refl (wheel w))]
    exact ⟨fun hh => co.symm.mul_dvd_of_dvd_of_dvd hh.1 hh.2,
      fun hh => ⟨(dvd_mul_right ..).trans hh,(dvd_mul_left ..).trans hh⟩⟩
  · intro p h₁ h₂ n hn j hj
    by_cases e : p ∈ Q
    · have hmem : p ∈ w := Classical.byContradiction (fun hn => h₂ (mem_sdiff.mpr ⟨e,hn⟩))
      exact h.sep _ (List.mem_cons_self ..) j (List.mem_cons_of_mem _ hj)
        (fun he => hi (he.symm ▸ hj)) p h₁ n ((dvd_prod_of_mem id hmem).trans hn.2)
    · exact h.safe p h₁ e n hn.1 j (List.mem_cons_of_mem _ hj)

lemma State.split (h : State F M K P Q (i::l) D U) (hp : ∀ p ∈ P, Nat.Prime p) :
    actual K P F (i::l) U = ∑ w ∈ active Q M, (-1:ℝ)^w.card *
      actual K P F l (fun n => U n ∧ wheel w ∣ F i n) := by
  unfold actual
  simp_rw [mul_sum]
  rw [sum_comm (s:=active Q M)]
  refine sum_congr rfl fun n hn => ?_
  by_cases hu : U n
  · have he : mask P (F i n) = mask Q (F i n) := by
      have hh : (∀ p ∈ P, ¬ p ∣ F i n) ↔ ∀ p ∈ Q, ¬ p ∣ F i n := by
        refine ⟨fun g p hq => g p (h.live hq), fun g p hq => ?_⟩
        by_cases h' : p ∈ Q
        · exact g p h'
        · exact h.safe p hq h' n hu i (by simp)
      simp only [mask,hh]
    obtain ⟨hf,hb⟩ := h.norm i (by simp) n (mem_range.mp hn)
    rw [ite_eq_left hu,show readRow P F (i::l) n = mask P (F i n)*readRow P F l n by simp [readRow],
      he,unfold_mask (fun p hq => hp p (h.live hq)) hf hb,sum_mul]
    refine sum_congr rfl fun w _ => ?_
    by_cases hg : wheel w ∣ F i n <;> simp [hu,hg]
  · simp [hu]

end RosetteSieve
end
end

/-! ## Short -/
section
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace RosetteSieve
variable {M D : ℕ} {P : Finset ℕ} {t B : ℝ}

def edge (M D : ℕ) : ℝ := if D ≤ M then 1 else 0

theorem short_count (h : Frame P M t B) (hd : 0 < D) :
    (∑ w ∈ active P M, edge M (D*wheel w)) ≤
      edge M D + (log 4 * (B+2)) * ((M:ℝ)/D) * (1/t) := by
  have ht := zero_lt_one.trans_le h.ht
  have hB := h.hB
  have hlog : 0 < log 4 := log_pos (by norm_num)
  have e : (active P M).filter (fun w => D*wheel w ≤ M) = active P (M/D) := by
    ext w
    simp only [active,mem_filter,Nat.le_div_iff_mul_le hd, Nat.mul_comm D]
    exact ⟨fun hx => ⟨hx.1.1,hx.2⟩, fun hx => ⟨⟨hx.1,(Nat.le_of_mul_le_mul_right
      (hx.2.trans (Nat.le_mul_of_pos_right M hd)) hd)⟩,hx.2⟩⟩
  simp only [edge,sum_boole,e]
  by_cases he : D ≤ M
  · rw [ite_eq_left he]
    have hn := Nat.div_pos he hd
    have hg := count_by_turn h.prime h.high ht.le hn
    have hb : log ((M/D:ℕ):ℝ) ≤ B*t :=
      (log_le_log (Nat.cast_pos.mpr hn) (Nat.cast_le.mpr (Nat.div_le_self M D))).trans h.hb
    have hc := reciprocal_cap h.prime h.high h.ht hn hb
    have hu := mul_le_mul (mul_le_mul_of_nonneg_left
      (Nat.cast_div_le (m:=M) (n:=D) (α:=ℝ)) hlog.le) hc
      (show 0 ≤ mass P (M/D) from sum_nonneg (fun _ _ => by positivity)) (by positivity)
    rw [← div_eq_mul_one_div, show (1:ℝ) + log 4 * (B+2) * (M/D) / t =
      (t + log 4*(B+2)*(M/D))/t by field_simp]
    rw [le_div_iff₀ ht]
    linarith
  · have hz : active P (M/D) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro w hw
      have hh := (mem_filter.mp hw).2
      rw [Nat.div_eq_of_lt (by omega : M < D)] at hh
      exact (positive h.prime hw).not_ge hh
    rw [hz,card_empty,Nat.cast_zero,ite_eq_right he]
    positivity

def rate (B : ℝ) (μ : ℝ) (M : ℕ) (P : Finset ℕ) := 1/B + |model P M - μ|
def amp (B : ℝ) : ℕ → ℝ
  | 0 => 0
  | k+1 => 1 + log 4*(B+2) + amp B k * (1+B*(B+2))*(B+2)

lemma amp_pos (hb : 1 ≤ B) (k : ℕ) : 0 ≤ amp B k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [amp]
    have := log_pos (by norm_num : (1:ℝ)<4)
    positivity

lemma rate_step (h : Frame P M t B) (μ : ℝ) {w : Finset ℕ} (hw : w ∈ active P M) :
    rate t μ M (P \ w) ≤ (1+B*(B+2))*rate t μ M P := by
  have ht := h.ht
  have hb := h.hB
  have he := (abs_sub_le (model (P \ w) M) (model P M) μ).trans
    (add_le_add (h.erase_cost hw) le_rfl)
  unfold rate
  rw [show B*((B+2)/t) = B*(B+2)*(1/t) by ring] at he
  linarith [mul_nonneg (by positivity : 0 ≤ B*(B+2)) (abs_nonneg (model P M-μ))]

end RosetteSieve
end
end

/-! ## Gap -/
section
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace RosetteSieve
variable {M K D : ℕ} {P Q : Finset ℕ} {t B μ : ℝ} {ι : Type} {F : ι → ℕ → ℕ}
variable {l : List ι} {U : ℕ → Prop}

def delta (M K : ℕ) (μ : ℝ) (P Q : Finset ℕ) (F : ι → ℕ → ℕ) (l : List ι) (D : ℕ) (U : ℕ → Prop) :=
  actual K P F l U - ((K:ℝ)/D) * μ^l.length - beyond M K F l Q D U

lemma child_total (h : Frame Q M t B) (hd : 0 < D) (μ : ℝ) (k : ℕ) :
    ∑ w ∈ active Q M, (edge M (D*wheel w) + amp B k*((M:ℝ)/(D*wheel w:ℕ))*rate t μ M (Q \ w))
    ≤ edge M D + (amp B (k+1)-1) * ((M:ℝ)/D) * rate t μ M Q := by
  have ht := h.ht
  have hb := h.hB
  have ha := amp_pos hb k
  have hr : 0 ≤ rate t μ M Q := by unfold rate; positivity
  let A := amp B k*((M:ℝ)/D)*((1+B*(B+2))*rate t μ M Q)
  have he (w) (hw : w ∈ active Q M) :
      amp B k*((M:ℝ)/(D*wheel w:ℕ))*rate t μ M (Q \ w) ≤ A * (wheel w:ℝ)⁻¹ := by
    apply (mul_le_mul_of_nonneg_left (rate_step h μ hw) (by positivity :
      0 ≤ amp B k*((M:ℝ)/(D*wheel w:ℕ)))).trans
    unfold A
    rw [Nat.cast_mul]
    exact le_of_eq (by simp only [div_eq_mul_inv,mul_inv]; ring)
  have hg := sum_le_sum he
  rw [← mul_sum] at hg
  have hh := hg.trans (mul_le_mul_of_nonneg_left h.cap (by unfold A; positivity))
  have hs := short_count h hd
  have hlog := log_pos (by norm_num : (1:ℝ) < 4)
  have hu := mul_le_mul_of_nonneg_left
    (show 1/t ≤ rate t μ M Q from le_add_of_nonneg_right (abs_nonneg _))
    (show 0 ≤ log 4*(B+2)*(M/D:ℝ) by positivity)
  rw [sum_add_distrib]
  rw [amp]
  unfold A at hh
  linarith

lemma state_bound (h : Frame P M t B) (hs : State F M K P Q l D U)
    (hn : l.Nodup) (hk : K ≤ M) (hμ : |μ| ≤ 1) :
    |delta M K μ P Q F l D U| ≤ edge M D + amp B l.length * ((M:ℝ)/D) * rate t μ M Q := by
  induction l generalizing D U Q with
  | nil =>
    simp only [delta,actual,readRow,List.map_nil,List.prod_nil,List.length_nil,pow_zero,
      mul_one,amp,zero_mul,add_zero,beyond]
    by_cases hd : M < D
    · simp [hd,hits,edge,hd.not_ge]
    obtain ⟨c,hc⟩ := hs.phase
    have g := one_spoke hs.pos (Nat.coprime_one_right D) c K
    simp only [hc,ite_eq_right hd,sub_zero,edge,ite_eq_left (le_of_not_gt hd),hits]
    simpa only [one_mul] using g
  | cons i l ih =>
    have hQ := h.sub hs.live
    obtain ⟨hi,hnd⟩ := List.nodup_cons.mp hn
    let child (w : Finset ℕ) := delta M K μ P (Q \ w) F l (D*wheel w)
      (fun n => U n ∧ wheel w ∣ F i n)
    have he : delta M K μ P Q F (i::l) D U =
        (∑ w ∈ active Q M, (-1:ℝ)^w.card * child w) +
        (K/(D:ℝ))*μ^l.length*(model Q M-μ) := by
      unfold child delta
      rw [hs.split h.prime,beyond,List.length_cons,pow_succ]
      simp_rw [mul_sub,sum_sub_distrib]
      have ea : (∑ w ∈ active Q M, (-1:ℝ)^w.card * (K/(D*wheel w:ℕ) * μ^l.length)) =
          (K/(D:ℝ))*μ^l.length*model Q M := by
        rw [model,mul_sum]
        apply sum_congr rfl
        intro w _
        rw [Nat.cast_mul]
        simp only [div_eq_mul_inv,mul_inv]; ring
      rw [ea]
      ring
    have hc : |∑ w ∈ active Q M, (-1:ℝ)^w.card * child w| ≤
        edge M D + (amp B (l.length+1)-1)*((M:ℝ)/D)*rate t μ M Q := by
      apply (abs_sum_le_sum_abs _ _).trans
      apply le_trans _ (child_total hQ hs.pos μ l.length)
      refine sum_le_sum fun w hw => ?_
      rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
      exact ih (hs.step hi h.prime hw) hnd
    have hf : |(K/(D:ℝ))*μ^l.length*(model Q M-μ)| ≤ ((M:ℝ)/D)*rate t μ M Q := by
      rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (K:ℝ)/D),abs_pow]
      apply mul_le_mul _ (show |model Q M-μ| ≤ rate t μ M Q by
        have := h.ht; exact le_add_of_nonneg_left (by positivity)) (abs_nonneg _) (by positivity)
      exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) hμ)).trans
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr hk) (by positivity))
    rw [he,List.length_cons]
    apply (abs_add_le _ _).trans
    linarith
#print axioms state_bound
end RosetteSieve
end
end

/-! ## Scale -/
section
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace RosetteSieve
local instance : Selection := allCircles
variable {ι : Type}
def smooth (L X n : ℕ) := if 0 < n ∧ ∀ p ∈ n.primeFactors, p^L ≤ X then (1:ℝ) else 0
def rho (L X : ℕ) := (∑ n ∈ Icc 1 X, smooth L X n) / (X:ℝ)
def size (s : Finset ι) (a b : ι → ℕ) := 2*(s.sup a+1)+s.sup b
def forms (a b : ι → ℕ) (lo : ℕ) := fun i n => a i * (lo+n) + b i
def test (s : Finset ι) (a b : ι → ℕ) (L X n : ℕ) := ∏ i ∈ s, smooth L X (a i*n+b i)
def discrepancy (s : Finset ι) (a b : ι → ℕ) (L X lo hi : ℕ) :=
  (∑ n ∈ Icc lo hi, test s a b L X n) - ((Icc lo hi).card:ℝ)*(rho L X)^s.card
def remainder (s : Finset ι) (a b : ι → ℕ) (L X lo hi : ℕ) :=
  let M := size s a b * X
  let P := forbidden X L M
  beyond M (hi+1-max 1 lo) (forms a b (max 1 lo)) s.toList P 1 (fun _ => True)

lemma mask_all {m M : ℕ} (L X : ℕ) (hm : 0 < m) (hu : m ≤ M) :
    mask (forbidden X L M) m = smooth L X m := by
  rw [smooth_mask X L hm hu]
  have hh (p : ℕ) : Selection.test X p := by exact True.intro
  simp only [smooth,hh,true_implies]

lemma mean_all {X M : ℕ} (L : ℕ) (hm : X ≤ M) :
    mean (forbidden X L M) X = rho L X := by
  unfold mean rho
  congr 1
  apply sum_bij' (s:=range X) (t:=Icc 1 X) (fun n _ => n+1) (fun n _ => n-1)
  · intro n hn; exact mem_Icc.mpr ⟨Nat.succ_pos n,mem_range.mp hn⟩
  · intro n hn; obtain ⟨_,_⟩ := mem_Icc.mp hn; exact mem_range.mpr (by omega)
  · intros; omega
  · intro n hn; have := (mem_Icc.mp hn).1; omega
  · intro n hn; exact mask_all L X (by omega) (le_trans (mem_range.mp hn) hm)

lemma rho_unit (L X : ℕ) : |rho L X| ≤ 1 := by
  have sub (n : ℕ) : |smooth L X n| ≤ 1 := by unfold smooth; split <;> simp
  rw [rho,abs_div,Nat.abs_cast]
  apply div_le_one_of_le₀ _ (by positivity)
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun n _ => sub n).trans_eq (by simp))

lemma model_cost {L X C : ℕ} (hl : 0 < L) (hx : 0 < X) (hc : 1 ≤ C)
    (ht : 1 ≤ cut L X) (hM : Near L X (C*X)) :
    rate (cut L X) (rho L X) (C*X) (forbidden X L (C*X)) ≤ (1+cost L*C)/cut L X := by
  have hm := Nat.le_mul_of_pos_left X hc
  have h := mean_model (P:=forbidden X L (C*X)) (M:=C*X) range_prime hx hm
  rw [mean_all L hm,abs_sub_comm] at h
  rw [rate,add_div]
  apply add_le_add le_rfl (h.trans _)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hh := active_cost hl hx ht hM (C*X)
  rw [Nat.cast_mul] at hh
  linarith

lemma frame_at {L X C : ℕ} (hl : 0 < L) (hc : 1 ≤ C) (hx : C ≤ X) (ht : 1 ≤ cut L X) :
    Near L X (C*X) ∧ Frame (forbidden X L (C*X)) (C*X) (cut L X) (2*L) := by
  have hx' : 0 < X := by omega
  have hC : 0 < C := hc
  have hM : Near L X (C*X) := by
    refine ⟨by positivity,(own L hx').2.1.trans (Nat.cast_le.mpr (Nat.le_mul_of_pos_left X hC)),?_⟩
    rw [Nat.cast_mul,log_mul (by positivity) (by positivity)]
    linarith [log_le_log (Nat.cast_pos.mpr hC) (Nat.cast_le (α:=ℝ) |>.mpr hx)]
  have hh : (1:ℝ) ≤ L := by exact_mod_cast hl
  refine ⟨hM,range_prime,?_,ht,by linarith,hM.1,?_⟩
  · intro p hp
    exact lt_of_not_ge fun h => (mem_filter.mp hp).2.2.1.not_ge
      ((permitted hl hx' (range_prime p hp).pos).mpr h)
  · apply hM.2.2.trans_eq
    unfold cut
    field_simp
end RosetteSieve
end
end

/-! ## Initial -/
section
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace RosetteSieve
local instance : Selection := allCircles
variable {ι : Type} {s : Finset ι} {a b : ι → ℕ}

lemma root_separation {L X M : ℕ} (_hl : 0 < L) (ha : ∀ i ∈ s, 0 < a i)
    (hab : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → a i*b j ≠ a j*b i)
    (hX : ((s.sup a+1)*(s.sup b+1))^L ≤ X) (lo : ℕ) :
    (∀ i ∈ s, ∀ p ∈ forbidden X L M, ¬ p ∣ a i) ∧
    ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ p ∈ forbidden X L M, ∀ n,
      p ∣ forms a b lo i n → ¬ p ∣ forms a b lo j n := by
  have hp (p) (h : p ∈ forbidden X L M) : (s.sup a+1)*(s.sup b+1) < p :=
    lt_of_not_ge fun hle => (mem_filter.mp h).2.2.1.not_ge ((Nat.pow_le_pow_left hle L).trans hX)
  constructor
  · intro i hi p h hd
    have he := ((Nat.le_of_dvd (ha i hi) hd).trans (le_sup (f:=a) hi))
    have hg := Nat.le_mul_of_pos_right (s.sup a+1) (by omega : 0 < s.sup b+1)
    have := hp p h
    omega
  intro i hi j hj hn p h n hd he
  have hx (i) (hi : i ∈ s) (j) (hj : j ∈ s) : a i*b j < p :=
    (Nat.mul_le_mul (Nat.le_succ_of_le (le_sup hi)) (Nat.le_succ_of_le (le_sup hj))).trans_lt (hp p h)
  have hu := Nat.dvd_sub (dvd_mul_of_dvd_right he (a i)) (dvd_mul_of_dvd_right hd (a j))
  have hv := Nat.dvd_sub (dvd_mul_of_dvd_right hd (a j)) (dvd_mul_of_dvd_right he (a i))
  unfold forms at hu hv
  simp only [Nat.mul_add,← Nat.mul_assoc,Nat.mul_comm (a j) (a i),Nat.add_sub_add_left] at hu hv
  have hu' := Nat.eq_zero_of_dvd_of_lt hu ((Nat.sub_le ..).trans_lt (hx _ hi _ hj))
  have hv' := Nat.eq_zero_of_dvd_of_lt hv ((Nat.sub_le ..).trans_lt (hx _ hj _ hi))
  apply hab i hi j hj hn
  omega

lemma start_state {L X lo hi : ℕ} (hl : 0 < L) (ha : ∀ i ∈ s, 0 < a i)
    (hab : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → a i*b j ≠ a j*b i)
    (hX : ((s.sup a+1)*(s.sup b+1))^L ≤ X) (hu : hi ≤ 2*X) (hx : 0 < X) (hlo : 1 ≤ lo) :
    let M := size s a b * X
    let P := forbidden X L M
    State (forms a b lo) M (hi+1-lo) P P s.toList 1 (fun _ => True) := by
  let M := size s a b * X
  obtain ⟨h₁,h₂⟩ := root_separation (M:=M) hl ha hab hX lo
  refine ⟨by decide,Subset.rfl,fun p hp => (range_prime p hp).not_dvd_one,⟨0,by simp⟩,?_,?_,?_,
    fun _ h h' => (h' h).elim⟩
  · intro i h n hn
    have hi' := mem_toList.mp h
    unfold forms
    have := ha i hi'
    refine ⟨by positivity,?_⟩
    have hmul := Nat.mul_le_mul (le_sup (f:=a) hi') (show lo+n ≤ 2*X by omega)
    have hbb := (le_sup (f:=b) hi').trans (Nat.le_mul_of_pos_right _ hx)
    unfold size
    linarith
  · intro i h
    exact ⟨a i*lo+b i,a i, fun n => by unfold forms; ring,h₁ i (mem_toList.mp h)⟩
  · exact fun i h j g => h₂ i (mem_toList.mp h) j (mem_toList.mp g)

end RosetteSieve
end
end

/-! ## CloseBound -/
section
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace RosetteSieve
local instance : Selection := allCircles
variable {ι : Type} {s : Finset ι} {a b : ι → ℕ}
def allowance (C L k : ℕ) := amp (2*L) k * C * (1+cost L*C)
lemma window_small {L X lo hi : ℕ} (hl : 0 < L) (ha : ∀ i ∈ s, 0 < a i)
    (hab : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → a i*b j ≠ a j*b i)
    (hX : ((s.sup a+1)*(s.sup b+1))^L ≤ X) (hu : hi ≤ 2*X)
    (hc : size s a b ≤ X) (ht : 1 ≤ cut L X) (hlo : 1 ≤ lo) :
    |discrepancy s a b L X lo hi - remainder s a b L X lo hi| ≤
      1 + allowance (size s a b) L s.card * X / cut L X := by
  let C := size s a b
  let M := C*X
  let P := forbidden X L M
  have hC : 2 ≤ C := by unfold C size; omega
  have hx : 0 < X := by omega
  obtain ⟨hN,hF⟩ := frame_at hl (by omega : 1 ≤ C) hc ht
  have st := start_state (lo:=lo) hl ha hab hX hu hx hlo
  have hk : hi+1-lo ≤ M := (show hi+1-lo ≤ 2*X by omega).trans (Nat.mul_le_mul_right X hC)
  have e : (∑ n ∈ Icc lo hi, test s a b L X n) =
      actual (hi+1-lo) P (forms a b lo) s.toList (fun _ => True) := by
    rw [← Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range]
    unfold actual
    apply sum_congr rfl
    intro n hn
    simp only [ite_true,readRow,prod_map_toList,test]
    apply prod_congr rfl
    intro i h
    obtain ⟨hp,hb⟩ := st.norm i (mem_toList.mpr h) n (mem_range.mp hn)
    exact (mask_all L X hp hb).symm
  have hh := state_bound hF st s.nodup_toList hk (rho_unit L X)
  rw [delta,length_toList,Nat.cast_one,div_one,edge,ite_eq_left hF.hm] at hh
  rw [discrepancy,e,Nat.card_Icc,remainder,max_eq_right hlo]
  apply hh.trans
  have hA := amp_pos hF.hB s.card
  apply add_le_add le_rfl
  rw [div_one]
  apply (mul_le_mul_of_nonneg_left (model_cost hl hx (by omega : 1 ≤ C) ht hN)
    (by positivity : 0 ≤ amp (2*L) s.card * (↑(C*X):ℝ))).trans
  unfold allowance C; push_cast; exact le_of_eq (by ring)

lemma zero_cost (s : Finset ι) (a b : ι → ℕ) (L X lo hi : ℕ) :
    |discrepancy s a b L X lo hi - discrepancy s a b L X (max 1 lo) hi| ≤ 2 := by
  by_cases h : lo = 0
  · subst lo
    have hu : |test s a b L X 0| ≤ 1 := by
      simp only [test,smooth,prod_boole]; split <;> simp
    have hv : |(rho L X)^s.card| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (rho_unit ..)
    have e : Icc 0 hi = insert 0 (Icc 1 hi) := by ext; simp only [mem_Icc,mem_insert]; omega
    rw [discrepancy,discrepancy,e,max_eq_left (by decide),sum_insert (by simp),
      card_insert_of_notMem (by simp),Nat.cast_add,Nat.cast_one]
    rw [abs_le] at *
    constructor <;> linarith
  · rw [max_eq_right (by omega : 1 ≤ lo),sub_self,abs_zero]; norm_num

theorem window_bound {L X lo hi : ℕ} (hl : 0 < L) (ha : ∀ i ∈ s, 0 < a i)
    (hab : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → a i*b j ≠ a j*b i)
    (hX : ((s.sup a+1)*(s.sup b+1))^L ≤ X) (hu : hi ≤ 2*X)
    (hc : size s a b ≤ X) (ht : 1 ≤ cut L X) :
    |discrepancy s a b L X lo hi - remainder s a b L X lo hi| ≤
      3 + allowance (size s a b) L s.card * X / cut L X := by
  have hh := window_small hl ha hab hX hu hc ht (le_max_left 1 lo)
  have he : remainder s a b L X (max 1 lo) hi = remainder s a b L X lo hi := by
    simp only [remainder,show max 1 (max 1 lo) = max 1 lo by omega]
  rw [he] at hh
  exact (abs_sub_le _ (discrepancy s a b L X (max 1 lo) hi) _).trans
    ((add_le_add (zero_cost ..) hh).trans_eq (by ring))
#print axioms window_bound
end RosetteSieve
end
end

/-! ## Iff -/
section
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace RosetteSieve
open OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R1_H2_R2_H2_R1_H2_R2
variable {ι : Type} {s : Finset ι} {a b : ι → ℕ} {L : ℕ}

theorem small_error (hl : 0 < L) (ha : ∀ i ∈ s, 0 < a i)
    (hab : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → a i*b j ≠ a j*b i)
    (lo hi : ℕ → ℕ) (hu : ∀ᶠ X in atTop, hi X ≤ 2*X) :
    Tendsto (fun X : ℕ => discrepancy s a b L X (lo X) (hi X)/X -
      remainder s a b L X (lo X) (hi X)/X) atTop (𝓝 0) := by
  have hc : Tendsto (cut L) atTop atTop :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const
      (show 0 < (L:ℝ) by positivity)
  let A := allowance (size s a b) L s.card
  have h := (tendsto_const_div_atTop_nhds_zero_nat (3:ℝ)).add (hc.const_div_atTop A)
  rw [add_zero] at h
  refine squeeze_zero_norm' ?_ h
  filter_upwards [hu,eventually_ge_atTop (((s.sup a+1)*(s.sup b+1))^L),
    eventually_ge_atTop (size s a b),hc.eventually_ge_atTop 1,eventually_gt_atTop 0]
    with X hx hX hd ht hp
  rw [Real.norm_eq_abs,← sub_div,abs_div,Nat.abs_cast]
  apply (div_le_div_of_nonneg_right (window_bound hl ha hab hX hx hd ht) (by positivity)).trans
  rw [add_div]
  exact le_of_eq (by unfold A; field_simp)

theorem long_iff (hl : 0 < L) (ha : ∀ i ∈ s, 0 < a i)
    (hab : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → a i*b j ≠ a j*b i)
    (lo hi : ℕ → ℕ) (hu : ∀ᶠ X in atTop, hi X ≤ 2*X) :
    Tendsto (fun X : ℕ => discrepancy s a b L X (lo X) (hi X)/X) atTop (𝓝 0) ↔
    Tendsto (fun X : ℕ => remainder s a b L X (lo X) (hi X)/X) atTop (𝓝 0) := by
  have h := small_error hl ha hab lo hi hu
  constructor
  · intro he; simpa only [sub_zero,sub_sub_cancel] using he.sub h
  · intro he; simpa only [add_zero,sub_add_cancel] using h.add he

theorem single_site (hl : 0 < L) (ha : ∀ i ∈ s, 0 < a i) (hs : s.card ≤ 1)
    (lo hi : ℕ → ℕ) (hu : ∀ᶠ X in atTop, hi X ≤ 2*X) :
    Tendsto (fun X : ℕ => discrepancy s a b L X (lo X) (hi X)/X) atTop (𝓝 0) := by
  apply (long_iff hl ha (fun i h j g he => (he
    (card_le_one_iff_subsingleton.mp hs h g)).elim) lo hi hu).mpr
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop 0] with X hx
  have hh : 1 ≤ size s a b * X := Nat.mul_pos (by unfold size; omega) hx
  have hlen : s.toList.length ≤ 1 := by simpa
  unfold remainder
  rcases Nat.eq_zero_or_pos s.toList.length with h|h
  · rw [List.length_eq_zero_iff.mp h,beyond,ite_eq_right hh.not_gt,zero_div]
  obtain ⟨i,hi⟩ := List.length_eq_one_iff.mp (by omega : s.toList.length = 1)
  dsimp only
  rw [hi,beyond]
  symm
  apply (div_eq_zero_iff.mpr ∘ Or.inl)
  refine sum_eq_zero (fun w hw => ?_)
  rw [beyond,one_mul,ite_eq_right (mem_filter.mp hw).2.not_gt,mul_zero]

def LongWheelLaw : Prop :=
  ∀ L : ℕ, 2 ≤ L → ∀ (ι : Type) (s : Finset ι) (a b : ι → ℕ),
  (∀ i ∈ s, 0 < a i) → (∀ i ∈ s, ∀ j ∈ s, i ≠ j → a i*b j ≠ a j*b i) →
  ∀ lo hi : ℕ → ℕ, (∀ᶠ X in atTop, hi X ≤ 2*X) →
  Tendsto (fun X => remainder s a b L X (lo X) (hi X)/(X:ℝ)) atTop (𝓝 0)

theorem h1_iff : H1 ↔ LongWheelLaw := by
  constructor
  · intro h L hl ι s a b ha hab lo hi hu
    exact (long_iff (by omega : 0 < L) ha hab lo hi hu).mp (h L hl ι s a b ha hab lo hi hu)
  · intro h L hl f ι s a b ha hab lo hi hu
    exact (long_iff (by omega : 0 < L) ha hab lo hi hu).mpr (h L hl ι s a b ha hab lo hi hu)
#print axioms h1_iff
#print axioms single_site
end RosetteSieve
end
end

/-! ## Pair -/
section
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace RosetteSieve
namespace Pair
def vetoes (X : ℕ) := (Icc 1 X).filter fun p => p.Prime ∧ X < p^2
def bad (X n : ℕ) : ℝ := ∑ p ∈ vetoes X, if p ∣ n then 1 else 0
def B (X : ℕ) : ℝ := ∑ p ∈ vetoes X, ((X/p:ℕ):ℝ)
def seat (X p q : ℕ) := (Icc 1 (X-1)).filter fun n => p ∣ n ∧ q ∣ n+1
def pairs (X : ℕ) : ℝ := ∑ p ∈ vetoes X, ∑ q ∈ vetoes X, (#(seat X p q):ℝ)
def adjacent (X : ℕ) := (∑ n ∈ Icc 1 (X-1), smooth 2 X n * smooth 2 X (n+1)) -
                         ((Icc 1 (X-1)).card:ℝ) * (rho 2 X)^2
variable {X p q n : ℕ}
lemma large (hp : p ∈ vetoes X) (hq : q ∈ vetoes X) : X < p*q := by
  have ha := (mem_filter.mp hp).2.2
  have hb := (mem_filter.mp hq).2.2
  rcases le_total p q with h|h
  · exact ha.trans_le (by rw [sq]; exact Nat.mul_le_mul_left p h)
  · exact hb.trans_le (by rw [sq]; exact Nat.mul_le_mul_right q h)

theorem one_seat (hp : p ∈ vetoes X) (hq : q ∈ vetoes X) : #(seat X p q) ≤ 1 := by
  apply card_le_one_iff_subsingleton.mpr
  intro a ha b hb
  obtain ⟨ha,ap,aq⟩ := mem_filter.mp ha
  obtain ⟨hb,bp,bq⟩ := mem_filter.mp hb
  have he : p ≠ q := by
    intro e
    subst q
    have hd := Nat.dvd_sub aq ap
    rw [show a+1-a=1 by omega] at hd
    exact (mem_filter.mp hp).2.1.not_dvd_one hd
  have co := (Nat.coprime_primes (mem_filter.mp hp).2.1 (mem_filter.mp hq).2.1).mpr he
  have hm : a ≡ b [MOD p*q] := by
    apply (Nat.modEq_and_modEq_iff_modEq_mul co).mp
    refine ⟨(Nat.modEq_zero_iff_dvd.mpr ap).trans (Nat.modEq_zero_iff_dvd.mpr bp).symm,?_⟩
    exact (Nat.ModEq.refl 1).add_right_cancel ((Nat.modEq_zero_iff_dvd.mpr aq).trans
      (Nat.modEq_zero_iff_dvd.mpr bq).symm)
  have := large hp hq
  have := (mem_Icc.mp ha).2
  have := (mem_Icc.mp hb).2
  exact hm.eq_of_lt_of_lt (by omega) (by omega)

lemma indicator (hn : n ∈ Icc 1 X) : smooth 2 X n = 1 - bad X n := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hn
  unfold smooth bad
  split
  · rename_i h
    have he : ∀ p ∈ vetoes X, ¬ p ∣ n := fun p hp hd => (mem_filter.mp hp).2.2.not_ge
      (h.2 p ((mem_filter.mp hp).2.1.mem_primeFactors hd (by omega)))
    rw [sum_eq_zero (fun p hp => ite_eq_right (he p hp)),sub_zero]
  · rename_i h
    push Not at h
    obtain ⟨p,hp,hg⟩ := h hl
    obtain ⟨hpr,hd,hne⟩ := Nat.mem_primeFactors.mp hp
    have hq : p ∈ vetoes X := mem_filter.mpr
      ⟨mem_Icc.mpr ⟨hpr.pos,(Nat.le_of_dvd hl hd).trans hu⟩,hpr,hg⟩
    rw [sum_eq_single_of_mem p hq,ite_eq_left hd,sub_self]
    intro r hr hne'
    apply ite_eq_right
    intro hr'
    have hc := (Nat.coprime_primes (mem_filter.mp hr).2.1 hpr).mpr hne'
    exact (large hr hq).not_ge ((Nat.le_of_dvd hl (hc.mul_dvd_of_dvd_of_dvd hr' hd)).trans hu)

lemma bad_total (X : ℕ) : ∑ n ∈ Icc 1 X, bad X n = B X := by
  unfold bad B
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [← Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range,Nat.add_sub_cancel]
  simp only [Nat.add_comm 1, sum_boole,Nat.card_multiples]

theorem pair_total (X : ℕ) :
    ∑ n ∈ Icc 1 (X-1), bad X n * bad X (n+1) = pairs X := by
  unfold bad pairs seat
  simp_rw [sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [card_filter,Nat.cast_sum]
  refine sum_congr rfl fun n _ => ?_
  by_cases hp : p ∣ n <;> by_cases hq : q ∣ n+1 <;> simp [hp,hq]
end Pair
end RosetteSieve
end
end

/-! ## Square -/
section
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace RosetteSieve
namespace Pair
lemma bad_one (X : ℕ) : bad X 1 = 0 :=
  sum_eq_zero fun _ hp => ite_eq_right (mem_filter.mp hp).2.1.not_dvd_one

lemma rho_mul {X : ℕ} (hx : 0 < X) : rho 2 X * X = X-B X := by
  rw [rho,div_mul_cancel₀ _ (by positivity : (X:ℝ) ≠ 0)]
  rw [sum_congr rfl (fun _ hn => indicator hn),sum_sub_distrib,bad_total]
  simp

lemma cut_totals {X : ℕ} (hx : 0 < X) :
    (∑ n ∈ Icc 1 (X-1), bad X n) + bad X X = B X ∧
    (∑ n ∈ Icc 1 (X-1), bad X (n+1)) = B X := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hx.ne'
  rw [← bad_total, Nat.succ_sub_one]
  simp only [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  constructor
  · rw [sum_range_succ]; simp [Nat.add_comm]
  · rw [sum_range_succ' (fun x => bad _ (1+x)),Nat.add_zero,bad_one,add_zero]
    simp [Nat.add_assoc]

theorem finite_identity {X : ℕ} (hx : 0 < X) :
    adjacent X = (pairs X - B X^2/X) + (bad X X - 1 + (rho 2 X)^2) := by
  have he (n : ℕ) (hn : n ∈ Icc 1 (X-1)) :
      smooth 2 X n * smooth 2 X (n+1) =
      1 - bad X n - bad X (n+1) + bad X n * bad X (n+1) := by
    obtain ⟨hl,hu⟩ := mem_Icc.mp hn
    rw [indicator (mem_Icc.mpr (by omega) : n ∈ Icc 1 X),
        indicator (mem_Icc.mpr (by omega) : n+1 ∈ Icc 1 X)]
    ring
  obtain ⟨h₁,h₂⟩ := cut_totals hx
  rw [adjacent,sum_congr rfl he,sum_add_distrib,sum_sub_distrib,sum_sub_distrib,
      sum_const,nsmul_eq_mul,mul_one,pair_total,h₂,eq_sub_iff_add_eq.mpr h₁]
  have hcard : #(Icc 1 (X-1)) = X-1 := by simp
  rw [hcard,Nat.cast_sub hx,Nat.cast_one]
  have hm := rho_mul hx
  rw [show B X = (X:ℝ)-rho 2 X*X by linarith]
  field_simp; ring

theorem adjacent_iff :
    Tendsto (fun X : ℕ => adjacent X / X) atTop (𝓝 0) ↔
    Tendsto (fun X : ℕ => (pairs X - B X^2/X)/X) atTop (𝓝 0) := by
  have he : Tendsto (fun X : ℕ => adjacent X / X - (pairs X - B X^2/X)/X) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (tendsto_const_div_atTop_nhds_zero_nat (2:ℝ))
    filter_upwards [eventually_gt_atTop 0] with X hx
    rw [← sub_div,finite_identity hx,add_sub_cancel_left,Real.norm_eq_abs,abs_div,Nat.abs_cast]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hh : |smooth 2 X X| ≤ 1 := by unfold smooth; split <;> simp
    rw [indicator (mem_Icc.mpr ⟨hx,le_rfl⟩ : X ∈ Icc 1 X),abs_sub_comm] at hh
    have hu := rho_unit 2 X
    exact (abs_add_le _ _).trans (by rw [abs_pow]; nlinarith [abs_nonneg (rho 2 X)])
  constructor
  · intro h; simpa only [sub_zero,sub_sub_cancel] using h.sub he
  · intro h; simpa only [add_zero,sub_add_cancel] using he.add h

theorem required (h : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R1_H2_R2_H2_R1_H2_R2.H1) :
    Tendsto (fun X : ℕ => (pairs X - B X^2/X)/X) atTop (𝓝 0) := by
  apply adjacent_iff.mp
  have ht := h 2 le_rfl ℕ {0,1} (fun _ => 1) id (fun _ _ => by decide)
    (fun i _ j _ hn => by simpa using hn.symm) (fun _ => 1) (fun X => X-1)
    (Eventually.of_forall fun X => by omega)
  simpa only [adjacent,rho,smooth,prod_insert (show (0:ℕ) ∉ ({1}:Finset ℕ) by decide),
    prod_singleton,one_mul,id_eq,Nat.add_zero,card_insert_of_notMem
      (show (0:ℕ) ∉ ({1}:Finset ℕ) by decide),card_singleton] using ht
#print axioms finite_identity
#print axioms adjacent_iff
#print axioms required
end Pair
end RosetteSieve
end
end

/-! ## Dilation -/
section
open Finset Filter
open scoped Classical Topology
noncomputable section
namespace Core396
def primes (a b : ℕ) := (Ioc a b).filter Nat.Prime
def divs (u X : ℕ) := (Icc 1 X).filter (fun n => u ∣ n)
lemma divs_le (u X : ℕ) : (#(divs u X):ℝ) ≤ X/(u:ℝ) := by
  apply le_trans _ Nat.cast_div_le
  apply Nat.cast_le.mpr
  suffices #(divs u X) ≤ #(Icc 1 (X/u)) by simpa using this
  apply card_le_card_of_injOn (fun n => n/u)
  · intro n hn
    obtain ⟨h,hd⟩ := mem_filter.mp hn
    obtain ⟨ha,hb⟩ := mem_Icc.mp h
    have hu : 0 < u := Nat.pos_of_dvd_of_pos hd ha
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd ha hd) hu,Nat.div_le_div_right hb⟩
  · intro n hn m hm he
    have hx := congrArg (u*·) he
    simpa only [Nat.mul_div_cancel' (mem_filter.mp hn).2,Nat.mul_div_cancel' (mem_filter.mp hm).2] using hx

lemma divs_floor {p X : ℕ} (hp : 0 < p) : X/p ≤ #(divs p X) := by
  rw [show X/p = #(Icc 1 (X/p)) by simp]
  apply card_le_card_of_injOn (p*·)
  · intro j hj
    obtain ⟨h,g⟩ := mem_Icc.mp hj
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hp h,by
      dsimp only; rw [mul_comm]; exact (Nat.le_div_iff_mul_le hp).mp g⟩,dvd_mul_right _ _⟩
  · intro i _ j _ h; exact Nat.eq_of_mul_eq_mul_left hp h

def massP (P : Finset ℕ) := ∑ p ∈ P, 1/(p:ℝ)
def degree (P : Finset ℕ) (m : ℕ) : ℝ := ∑ p ∈ P, if p ∣ m then (1:ℝ) else 0
theorem mass_large (a : ℕ) (C : ℝ) : ∃ b ≥ a, C < massP (primes (a^6) (b^6)) := by
  by_contra! h
  let f : ℕ → ℝ := {p : ℕ | Nat.Prime p}.indicator (fun n => 1 / (n:ℝ))
  have hf (n : ℕ) : 0 ≤ f n := by simp [f,Set.indicator]; split <;> positivity
  apply not_summable_one_div_on_primes
  apply summable_of_sum_range_le (c:=(∑ p ∈ range (a^6+1), f p)+C) hf
  intro n
  let b := a+n+1
  have hab : a ≤ b := by unfold b; omega
  have hh := Nat.pow_le_pow_left hab 6
  have hn := Nat.le_self_pow (by decide : 6 ≠ 0) b
  calc
    _ ≤ ∑ p ∈ range (b^6+1), f p :=
      sum_le_sum_of_subset_of_nonneg (range_mono (by unfold b at *; omega)) fun p _ _ => hf p
    _ = (∑ p ∈ range (a^6+1), f p)+massP (primes (a^6) (b^6)) := by
      rw [← sum_range_add_sum_Ico f (show a^6+1 ≤ b^6+1 by omega)]
      unfold massP primes
      rw [sum_filter,show Ico (a^6+1) (b^6+1) = Ioc (a^6) (b^6) by ext; simp]
      simp [f,Set.indicator]; congr 1; ext x; split <;> simp_all
    _ ≤ _ := add_le_add le_rfl (h b hab)

theorem deg_mean {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime) (X : ℕ) :
    massP P * X ≤ (∑ m ∈ Icc 1 X, degree P m) + P.card := by
  unfold degree massP
  rw [sum_comm,sum_mul]
  have hh (p : ℕ) (h : p ∈ P) :
      (1/(p:ℝ))*X ≤ (∑ m ∈ Icc 1 X, if p ∣ m then (1:ℝ) else 0)+1 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,one_div,inv_mul_eq_div,
      div_le_iff₀ (Nat.cast_pos.mpr (hp p h).pos)]
    change (X:ℝ) ≤ ((#(divs p X):ℝ)+1)*p
    have ht := Nat.lt_mul_div_succ X (hp p h).pos
    have hf := Nat.mul_le_mul_left p (Nat.succ_le_succ (divs_floor (X:=X) (hp p h).pos))
    rw [mul_comm]
    exact_mod_cast ht.le.trans hf
  simpa only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] using sum_le_sum hh

theorem deg_sq {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime) (X : ℕ) :
    ∑ m ∈ Icc 1 X, (degree P m)^2 ≤ (massP P + (massP P)^2)*X := by
  let e (p m : ℕ) : ℝ := if p ∣ m then 1 else 0
  have he (p : ℕ) : ∑ m ∈ Icc 1 X, e p m ≤ X/(p:ℝ) := by
    unfold e; rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]; exact divs_le _ _
  have h (p : ℕ) (h₁ : p ∈ P) (q : ℕ) (h₂ : q ∈ P) :
      ∑ m ∈ Icc 1 X, e p m * e q m ≤
      (if q=p then 1/(p:ℝ)*X else 0) + 1/(p:ℝ)*(1/(q:ℝ))*X := by
    by_cases hq : p=q
    · subst q
      have hm (m : ℕ) : e p m * e p m = e p m := by unfold e; split <;> simp
      simp only [hm,ite_true]
      exact (he p).trans (by rw [one_div,inv_mul_eq_div]; exact le_add_of_nonneg_right (by positivity))
    have hc := (Nat.coprime_primes (hp p h₁) (hp q h₂)).mpr hq
    have hm (m : ℕ) (_ : m ∈ Icc 1 X) : e p m * e q m ≤ e (p*q) m := by
      unfold e
      by_cases h₃ : p ∣ m
      · by_cases h₄ : q ∣ m
        · simp [h₃,h₄,hc.mul_dvd_of_dvd_of_dvd h₃ h₄]
        · simp [h₄]; split <;> norm_num
      · simp [h₃]; split <;> norm_num
    apply (sum_le_sum hm).trans
    rw [ite_eq_right (Ne.symm hq),zero_add,one_div_mul_one_div,one_div,inv_mul_eq_div,← Nat.cast_mul]
    exact he _
  have heq (m : ℕ) : (degree P m)^2 = ∑ p ∈ P, ∑ q ∈ P, e p m*e q m := by
    unfold degree e; rw [sq,sum_mul]; simp_rw [mul_sum]
  simp_rw [heq]
  rw [sum_comm]
  have h' (p : ℕ) (h₁ : p ∈ P) :
      ∑ m ∈ Icc 1 X, ∑ q ∈ P, e p m * e q m ≤ (1/(p:ℝ) + 1/p*massP P)*X := by
    rw [sum_comm]; apply (sum_le_sum (h p h₁)).trans
    rw [sum_add_distrib,← sum_mul,← mul_sum,sum_ite_eq',ite_eq_left h₁]
    unfold massP; exact le_of_eq (by ring)
  apply (sum_le_sum h').trans
  rw [← sum_mul,sum_add_distrib,← sum_mul]
  unfold massP; exact le_of_eq (by ring)

def weighted (f : ℕ → ℕ → ℝ) (X q : ℕ) := ∑ m ∈ divs q X, f X m
theorem reweight (f : ℕ → ℕ → ℝ) (P : Finset ℕ) (X : ℕ) :
    ∑ q ∈ P, weighted f X q = ∑ m ∈ Icc 1 X, degree P m * f X m := by
  unfold weighted divs degree
  simp_rw [sum_filter,sum_mul,ite_mul,one_mul,zero_mul]
  exact sum_comm

theorem amp_bound (f : ℕ → ℕ → ℝ) {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime)
    (X : ℕ) (hx : 2*P.card ≤ X) (C : ℝ) (hb : ∀ n ∈ Icc 1 X, |f X n| ≤ C)
    {δ : ℝ} (hd : 0 < δ) :
    massP P * (∑ m ∈ Icc 1 X, f X m) ≤ (∑ q ∈ P, weighted f X q)
      + (δ * (2*massP P) + C^2/δ)*X := by
  let M := massP P
  have hm : 0 ≤ M := sum_nonneg (fun i _ => by positivity)
  have hV : ∑ m ∈ Icc 1 X, (M-degree P m)^2 ≤ 2*M*X := by
    simp_rw [sub_sq,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,
      Nat.card_Icc,Nat.add_sub_cancel,← mul_sum]
    have he : 2*(P.card:ℝ) ≤ X := by exact_mod_cast hx
    unfold M
    linarith [deg_sq hp X, mul_le_mul_of_nonneg_left (deg_mean hp X) hm,
      mul_le_mul_of_nonneg_left he hm]
  have h (m : ℕ) (hn : m ∈ Icc 1 X) : M*f X m ≤ degree P m * f X m +
      (δ * (M-degree P m)^2 + C^2/δ) := by
    have h₁ := sq_le_sq.mpr ((hb m hn).trans (le_abs_self _))
    have h₂ : C^2/δ * δ = C^2 := div_mul_cancel₀ _ hd.ne'
    apply (mul_le_mul_iff_left₀ hd).mp
    nlinarith [sq_nonneg (δ*(M-degree P m)-f X m),sq_nonneg (δ*(M-degree P m))]
  have ht := sum_le_sum h
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,
    Nat.card_Icc,Nat.add_sub_cancel] at ht
  rw [reweight]
  apply ht.trans
  have hg := mul_le_mul_of_nonneg_left hV hd.le
  unfold M at *
  linarith


end Core396
end
/-! # Each residue class retains the original center
The progression may be short, and its starting point is arbitrary.
-/
open Finset Real
noncomputable section
namespace RosetteSieve
open scoped Classical

variable {L N M q a K b : ℕ}

def fee (L N M : ℕ) := (M:ℝ) * (cost L * (6*|log M-log N|+5)) / cut L N

lemma fee_nonneg (hc : 1 ≤ cut L N) (M : ℕ) : 0 ≤ fee L N M := by
  have := cost_pos L
  have : 0 < cut L N := by linarith
  unfold fee
  positivity

variable [σ : Selection]

lemma bit_mask {H m : ℕ} (hm : 0 < m) (h : m ≤ H) :
    bit L N m = mask (forbidden N L H) m := by
  rw [smooth_mask N L hm h,bit]
  by_cases e : accepts L N m
  · rw [ite_eq_left e]
    exact (ite_eq_left e).symm
  rw [ite_eq_right e]
  exact (ite_eq_right e).symm

lemma density_mask {H : ℕ} (h : N ≤ H) : density L N = mean (forbidden N L H) N := by
  unfold density mean
  congr 1
  refine sum_congr rfl fun i hi => ?_
  exact bit_mask (Nat.succ_pos i) (le_trans (mem_range.mp hi) h)

theorem slice (hl : 0 < L) (hn : 0 < N) (hc : 1 ≤ cut L N) (hm : Near L N M)
    (hq : 0 < q) (hq' : q^L ≤ N) (ha : 0 < a) (hk : K ≤ M)
    (hb : ∀ i < K, a+q*i ≤ M) :
    |∑ i ∈ range K, centeredBit L N (a+q*i)| ≤ fee L N M := by
  let H := max M N
  let P := forbidden N L H
  have hq₁ : ∀ p ∈ P, ¬ p ∣ q := by
    intro p hp hd
    exact (mem_filter.mp hp).2.2.1.not_ge ((Nat.pow_le_pow_left (Nat.le_of_dvd hq hd) _).trans hq')
  have he : ∑ i ∈ range K, centeredBit L N (a+q*i) =
      (∑ i ∈ range K, (mask P (a+q*i)-mean P M)) + (K:ℝ)*(mean P M-mean P N) := by
    have hrewrite : (K:ℝ)*(mean P M-mean P N) =
        ∑ _i ∈ range K, (mean P M-mean P N) := by simp [mul_sub]
    rw [hrewrite,← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [sub_add_sub_cancel,centeredBit,density_mask (le_max_right M N)]
    congr 1
    unfold P H
    exact bit_mask (by omega : 0 < a+q*i) ((hb i (mem_range.mp hi)).trans (le_max_left M N))
  have h₁ := centered range_prime hm.1 hq₁ ha hk hb
  have h₂ := change hl hn hc hm (own L hn) H
  have h₃ := active_cost hl hn hc hm H
  have hp : 0 < cut L N := by linarith
  rw [he,fee,le_div_iff₀ hp]
  refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) hp.le).trans ?_
  rw [add_mul,abs_mul,Nat.abs_cast,mul_assoc (K:ℝ)]
  have h₄ := mul_le_mul_of_nonneg_right h₁ hp.le
  have h₅ := mul_le_mul (Nat.cast_le.mpr hk : (K:ℝ) ≤ M) h₂
    (by positivity) (Nat.cast_nonneg _)
  unfold P at *
  linarith only [h₃,h₄,h₅]

def length (q K a : ℕ) := (K+q-1-a)/q

omit σ in
theorem length_iff (hq : 0 < q) (ha : a < q) (i : ℕ) :
    i < length q K a ↔ a + q*i < K := by
  unfold length
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hq, Nat.add_mul, Nat.one_mul, Nat.mul_comm i q]
  omega

omit σ in
theorem class_sum (G : ℕ → ℂ) (hq : 0 < q) (K : ℕ) :
    ∑ i ∈ range K, G i = ∑ a ∈ range q, ∑ i ∈ range (length q K a), G (a+q*i) := by
  let T := fun a => range (length q K a)
  let F := fun z : (Σ _ : ℕ, ℕ) => G (z.1+q*z.2)
  refine Eq.trans ?_ (sum_sigma (range q) T F)
  refine sum_bij' (fun i _ => ⟨i%q,i/q⟩) (fun z _ => z.1+q*z.2) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    have ha := Nat.mod_lt i hq
    exact mem_sigma.mpr ⟨mem_range.mpr ha,mem_range.mpr ((length_iff hq ha _).mpr
      (by rwa [Nat.mod_add_div,← mem_range]))⟩
  · rintro ⟨a,i⟩ h
    obtain ⟨ha,hi⟩ := mem_sigma.mp h
    exact mem_range.mpr ((length_iff hq (mem_range.mp ha) _).mp (mem_range.mp hi))
  · exact fun i _ => Nat.mod_add_div _ _
  · rintro ⟨a,i⟩ h
    have ha : a < q := mem_range.mp (mem_sigma.mp h).1
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha,Nat.add_mul_div_left _ _ hq,
      Nat.div_eq_of_lt ha,zero_add]
  · intro i _
    exact congrArg G (Nat.mod_add_div i q).symm


end RosetteSieve
end

end

/-! ## NearPhase -/
section
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace RosetteSieve
variable [σ : Selection]
open Core396
def wave (L X : ℕ) (z : ℂ) := ∑ m ∈ Icc 1 X, z^m * (centeredBit L X m:ℂ)
theorem near_phase {L X q : ℕ} (hl : 0 < L) (hx : 0 < X) (hc : 1 ≤ cut L X)
    (hq : 0 < q) (hs : q^L ≤ X) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖wave L X z‖ ≤ q * ((1+X*‖z^q-1‖)*fee L X X) := by
  unfold wave
  rw [← Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range,Nat.add_sub_cancel,class_sum _ hq]
  apply (norm_sum_le _ _).trans
  apply le_trans (b:=∑ _a ∈ range q, (1+X*‖z^q-1‖)*fee L X X) _ (by simp)
  apply sum_le_sum
  intro a ha
  have ha' := mem_range.mp ha
  let K := length q X a
  let f := fun i : ℕ => z^(1+(a+q*i))
  let g := fun i : ℕ => (centeredBit L X (1+(a+q*i)):ℂ)
  have hk : K ≤ X := le_of_not_gt fun h => by
    have h' := (length_iff hq ha' X).mp h
    have := Nat.le_mul_of_pos_left X hq
    omega
  have hb (m : ℕ) (hm : m ≤ K) : ‖∑ i ∈ range m, g i‖ ≤ fee L X X := by
    simp only [g,← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs,← Nat.add_assoc]
    apply RosetteSieve.slice hl hx hc (own L hx) hq hs (by omega) (hm.trans hk)
    intro i hi
    have := (length_iff hq ha' i).mp (hi.trans_le hm)
    omega
  have hu (i : ℕ) : ‖f i‖ = 1 := by simp [f,norm_pow,hz]
  have hd (i : ℕ) : ‖f (i+1)-f i‖ = ‖z^q-1‖ := by
    have he : f (i+1)=f i*z^q := by unfold f; rw [← pow_add,Nat.mul_succ]; congr 1; omega
    rw [he,← mul_sub_one,norm_mul,hu,one_mul]
  have h := sum_range_by_parts f g K
  simp only [smul_eq_mul] at h
  change ‖∑ i ∈ range K, f i * g i‖ ≤ _
  rw [h]
  apply (norm_sub_le ..).trans
  rw [norm_mul,hu,one_mul,add_mul,one_mul]
  apply add_le_add (hb K le_rfl)
  apply (norm_sum_le _ _).trans
  apply le_trans (b:=∑ _ ∈ range (K-1), ‖z^q-1‖*fee L X X)
  · apply sum_le_sum
    intro i hi
    rw [norm_mul,hd]
    exact mul_le_mul_of_nonneg_left (hb _ (by have := mem_range.mp hi; omega)) (norm_nonneg _)
  · rw [sum_const,nsmul_eq_mul,card_range,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega))
      (norm_nonneg _)) (fee_nonneg hc X)

theorem resonant {L B : ℕ} (hl : 0 < L) {δ R : ℝ} (hd : 0 < δ) (_hr : 0 < R) :
    ∀ᶠ X : ℕ in atTop, ∀ z : ℂ, ‖z‖ = 1 → ∀ q : ℕ, 0 < q → q ≤ B →
      X * ‖z^q-1‖ ≤ R → ‖wave L X z‖ ≤ δ*X := by
  have ht : Tendsto (cut L) atTop atTop :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const
      (show 0 < (L:ℝ) by positivity)
  filter_upwards [eventually_gt_atTop 0,ht.eventually_ge_atTop 1,
    eventually_ge_atTop (B^L),ht.eventually_ge_atTop (B*((1+R)*(cost L*5))/δ)]
    with X hx hc hq hδ z hz q hp hb he
  apply (near_phase hl hx hc hp ((Nat.pow_le_pow_left hb L).trans hq) hz).trans
  have hf := fee_nonneg hc X
  apply le_trans (b:=(B:ℝ)*((1+R)*fee L X X)) (by gcongr) 
  rw [fee,sub_self,abs_zero,mul_zero,zero_add,← mul_div_assoc,← mul_div_assoc,
      div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ hd).mp hδ) (Nat.cast_nonneg (α:=ℝ) X)]

end RosetteSieve
end
end

/-! ## Far -/
section
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace RosetteSieve
open Core396 ComplexConjugate
def spoke (X : ℕ) (z : ℂ) (q m : ℕ) : ℂ :=
  if m ≤ X/q then z^(q*m) else 0

lemma geom_cap {z : ℂ} (hz : ‖z‖ = 1) (n : ℕ) :
    ‖∑ i ∈ Icc 1 n, z^i‖ * ‖z-1‖ ≤ 2 := by
  rw [← Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range,Nat.add_sub_cancel]
  simp_rw [pow_add,pow_one]
  rw [← mul_sum,norm_mul,hz,one_mul,← norm_mul,geom_sum_mul]
  exact (norm_sub_le _ _).trans (by simp [norm_pow,hz]; norm_num)

lemma separated_phase {z : ℂ} (hz : ‖z‖ = 1) {p q : ℕ} (h : q < p) (n : ℕ) :
    ‖∑ i ∈ Icc 1 n, z^(p*i)*conj (z^(q*i))‖ * ‖z^(p-q)-1‖ ≤ 2 := by
  have he (i : ℕ) : z^(p*i)*conj (z^(q*i)) = (z^(p-q))^i := by
    rw [show p*i = (p-q)*i+q*i by rw [← add_mul,Nat.sub_add_cancel h.le],
      pow_add,mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_pow,hz,
      one_pow,one_pow,Complex.ofReal_one,mul_one,pow_mul]
  simp_rw [he]
  exact geom_cap (by rw [norm_pow,hz,one_pow]) n

lemma two_spokes {X B p q : ℕ} {R : ℝ} {z : ℂ} (hz : ‖z‖ = 1) (hp : p ≤ B) (hq : q ≤ B)
    (hr : 0 < R) (hd : p ≠ q)
    (h : ∀ j : ℕ, 0 < j → j ≤ B → R < X * ‖z^j - 1‖) :
    ‖∑ i ∈ Icc 1 X, spoke X z p i * conj (spoke X z q i)‖ ≤ 2*X/R := by
  let n := min X (min (X/p) (X/q))
  have he : (∑ i ∈ Icc 1 X, spoke X z p i * conj (spoke X z q i)) =
      ∑ i ∈ Icc 1 n, z^(p*i)*conj (z^(q*i)) := by
    have hf : (Icc 1 X).filter (fun i => i ≤ X/p ∧ i ≤ X/q) = Icc 1 n := by
      ext; simp [n,and_assoc]
    rw [← hf,sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases h₁ : i ≤ X/p <;> by_cases h₂ : i ≤ X/q <;> simp [spoke,h₁,h₂]
  rw [he]
  have go (a b : ℕ) (ha : a ≤ B) (hab : b < a) :
      ‖∑ i ∈ Icc 1 n, z^(a*i)*conj (z^(b*i))‖ ≤ 2*X/R := by
    rw [le_div_iff₀ hr]
    apply (mul_le_mul_of_nonneg_left (h (a-b) (by omega) (by omega)).le (norm_nonneg _)).trans
    rw [mul_left_comm,mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left (separated_phase hz hab n) (Nat.cast_nonneg _)
  rcases lt_or_gt_of_ne hd with e|e
  · rw [← Complex.norm_conj, map_sum]
    simp_rw [map_mul,starRingEnd_self_apply, mul_comm (conj _)]
    exact go _ _ hq e
  exact go _ _ hp e

def beam (P : Finset ℕ) (X : ℕ) (z : ℂ) (m : ℕ) := ∑ q ∈ P, spoke X z q m
lemma beam_sq {X B : ℕ} {R : ℝ} {z : ℂ} {P : Finset ℕ} (hz : ‖z‖ = 1)
    (hp : ∀ p ∈ P, p ≤ B) (hr : 0 < R)
    (h : ∀ j : ℕ, 0 < j → j ≤ B → R < X * ‖z^j - 1‖) :
    ∑ m ∈ Icc 1 X, ‖beam P X z m‖^2 ≤ massP P * X + P.card * (P.card * (2*X/R)) := by
  let c := fun p q m => (spoke X z p m * conj (spoke X z q m)).re
  have h₁ (p : ℕ) (h₁ : p ∈ P) (q : ℕ) (h₂ : q ∈ P) :
      ∑ m ∈ Icc 1 X, c p q m ≤ (if q=p then 1/(p:ℝ)*X else 0) + 2*X/R := by
    by_cases he : p=q
    · subst q
      rw [ite_eq_left rfl]
      have e (m : ℕ) : c p p m = if m ≤ X/p then 1 else 0 := by
        unfold c; rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]; unfold spoke; split <;> simp [norm_pow,hz]
      simp_rw [e]
      have hf : (Icc 1 X).filter (fun i => i ≤ X/p) = Icc 1 (X/p) := by
        ext; simp only [mem_filter,mem_Icc]; have := Nat.div_le_self X p; omega
      rw [← sum_filter,hf,sum_const,nsmul_eq_mul,mul_one,Nat.card_Icc,Nat.add_sub_cancel,
        one_div,inv_mul_eq_div]
      exact Nat.cast_div_le.trans (le_add_of_nonneg_right (by positivity))
    rw [ite_eq_right (Ne.symm he),zero_add]
    unfold c
    rw [← Complex.re_sum]
    exact (Complex.re_le_norm _).trans (two_spokes hz (hp _ h₁) (hp _ h₂) hr he h)
  have h₂ (p : ℕ) (h₁' : p ∈ P) : ∑ q ∈ P, ∑ m ∈ Icc 1 X, c p q m ≤
      1/(p:ℝ)*X + P.card * (2*X/R) :=
    (sum_le_sum (h₁ p h₁')).trans_eq (by simp [sum_add_distrib,h₁'])
  have e (m : ℕ) : ‖beam P X z m‖^2 = ∑ p ∈ P, ∑ q ∈ P, c p q m := by
    rw [← Complex.normSq_eq_norm_sq,← Complex.ofReal_re (Complex.normSq _),← Complex.mul_conj,
      beam, map_sum, sum_mul]
    simp_rw [mul_sum,Complex.re_sum,c]
  simp_rw [e]
  rw [sum_comm]
  apply le_trans (b:=∑ p ∈ P, (1/(p:ℝ)*X + P.card*(2*X/R)))
  · exact sum_le_sum fun p hp => by rw [sum_comm]; exact h₂ p hp
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_mul,massP]

end RosetteSieve
end
end

/-! ## Rotation -/
section
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace RosetteSieve
open Core396
variable [σ : Selection]
omit σ in
lemma tilt {P : Finset ℕ} {X : ℕ} {δ : ℝ} (hP : ∀ p ∈ P, Nat.Prime p)
    (hx : 2*P.card ≤ X) (hd : 0 < δ) :
    (∑ m ∈ Icc 1 X, |massP P - degree P m|) ≤ (δ*(2*massP P)+1/δ)*X := by
  let f : ℕ → ℕ → ℝ := fun _ m => if degree P m ≤ massP P then 1 else -1
  have hg := amp_bound f hP X hx 1 (fun n _ => by unfold f; split <;> simp) hd
  rw [reweight,mul_sum,one_pow,← sub_le_iff_le_add',← sum_sub_distrib] at hg
  apply le_trans _ hg
  apply sum_le_sum
  intro m _
  unfold f; split
  · rename_i h; rw [abs_of_nonneg (by linarith)]; simp
  · rename_i h; rw [abs_of_neg (by linarith)]; linarith

lemma gather {L X : ℕ} (z : ℂ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, Nat.Prime p) (hX : ∀ p ∈ P, p^L ≤ X) :
    (∑ m ∈ Icc 1 X, (degree P m:ℂ) * (z^m * (centeredBit L X m:ℂ))) =
    ∑ t ∈ Icc 1 X, beam P X z t * (centeredBit L X t:ℂ) := by
  simp only [degree,beam,Complex.ofReal_sum,sum_mul]
  rw [sum_comm,sum_comm (s:=Icc 1 X) (t:=P) (f:=fun t q => spoke X z q t * (centeredBit L X t:ℂ))]
  apply sum_congr rfl
  intro q hq
  have hp := (hP q hq).pos
  simp only [spoke,apply_ite Complex.ofReal,Complex.ofReal_one,Complex.ofReal_zero,ite_mul,
    one_mul,zero_mul,← sum_filter]
  apply sum_bij' (fun m _ => m/q) (fun t _ => q*t)
  · intro m hm
    obtain ⟨h,g⟩ := mem_filter.mp hm
    obtain ⟨hl,hu⟩ := mem_Icc.mp h
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hl g) hp,
      (Nat.div_le_self m q).trans hu⟩,Nat.div_le_div_right hu⟩
  · intro t ht
    obtain ⟨h,g⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hp (mem_Icc.mp h).1,
      by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hp).mp g⟩,dvd_mul_right _ _⟩
  · intro m hm; exact Nat.mul_div_cancel' (mem_filter.mp hm).2
  · intro t _; exact Nat.mul_div_cancel_left t hp
  · intro m hm
    rw [← spin_bit hp (hX q hq) (m/q),Nat.mul_div_cancel' (mem_filter.mp hm).2]

lemma reassemble {L X : ℕ} {P : Finset ℕ} {z : ℂ} (hz : ‖z‖ = 1)
    (hP : ∀ p ∈ P, Nat.Prime p) (hX : ∀ p ∈ P, p^L ≤ X) :
    massP P * ‖wave L X z‖ ≤ (∑ m ∈ Icc 1 X, |massP P - degree P m|) +
      ∑ m ∈ Icc 1 X, ‖beam P X z m‖ := by
  have hm : 0 ≤ massP P := sum_nonneg (fun _ _ => by positivity)
  have e : (massP P:ℂ) * wave L X z =
      (∑ m ∈ Icc 1 X, ((massP P - degree P m:ℝ):ℂ) * (z^m * (centeredBit L X m:ℂ))) +
      ∑ t ∈ Icc 1 X, beam P X z t * (centeredBit L X t:ℂ) := by
    rw [← gather z hP hX,← sum_add_distrib,wave,mul_sum]
    exact sum_congr rfl fun m _ => by rw [Complex.ofReal_sub]; ring
  conv_lhs => rw [← abs_of_nonneg hm,← Real.norm_eq_abs,← Complex.norm_real,← norm_mul,e]
  apply (norm_add_le ..).trans
  apply add_le_add
  · apply (norm_sum_le ..).trans
    refine sum_le_sum fun m _ => ?_
    simp only [norm_mul,norm_pow,hz,one_pow,one_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (center_bound L X m)
  · apply (norm_sum_le ..).trans
    refine sum_le_sum fun m _ => ?_
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (norm_nonneg _) (center_bound L X m)

end RosetteSieve
end
end

/-! ## Wave -/
section
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace RosetteSieve
open Core396
variable [σ : Selection]

omit σ in
lemma beam_cap {P : Finset ℕ} {X B : ℕ} {z : ℂ} (hz : ‖z‖ = 1)
    (hp : ∀ p ∈ P, p ≤ B) {δ : ℝ} (hd : 0 < δ)
    (h : ∀ j : ℕ, 0 < j → j ≤ B → 2*(P.card:ℝ)^2+1 < X * ‖z^j-1‖) :
    ∑ m ∈ Icc 1 X, ‖beam P X z m‖ ≤ (δ*(massP P+1)+1/δ)*X := by
  have hc : (P.card:ℝ)*(P.card*(2*X/(2*(P.card:ℝ)^2+1))) ≤ X := by
    rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α:=ℝ) X]
  have he (m : ℕ) (_ : m ∈ Icc 1 X) :
      ‖beam P X z m‖ ≤ δ * ‖beam P X z m‖^2 + 1/δ := by
    have hh : 1/δ*δ = 1 := div_mul_cancel₀ _ hd.ne'
    apply (mul_le_mul_iff_left₀ hd).mp
    nlinarith [sq_nonneg (δ*‖beam P X z m‖-1),sq_nonneg (δ*‖beam P X z m‖)]
  have h₁ := sum_le_sum he
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel] at h₁
  have h₂ := (beam_sq hz hp (by positivity) h).trans (add_le_add le_rfl hc)
  linarith [mul_le_mul_of_nonneg_left h₂ hd.le]

/-- Uniform over the entire circle, including frequencies changing with X. -/
theorem all_waves {L : ℕ} (hl : 0 < L) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ z : ℂ, ‖z‖=1 → ‖wave L X z‖ ≤ ε*X := by
  let δ := ε/4
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨b,_,hm⟩ := mass_large 1 ((δ+2/δ)/δ)
  let P := primes (1^6) (b^6)
  have hh : δ+2/δ < massP P * δ := (div_lt_iff₀ hd).mp hm
  have hp : ∀ p ∈ P, p.Prime := fun _ h => (mem_filter.mp h).2
  have hb : ∀ p ∈ P, p ≤ b^6 := fun _ h => (mem_Ioc.mp (mem_filter.mp h).1).2
  have hM : 0 < massP P := lt_trans (by positivity) hm
  filter_upwards [eventually_ge_atTop (2*P.card),eventually_ge_atTop ((b^6)^L),
    resonant (B:=b^6) hl he (show 0 < 2*(P.card:ℝ)^2+1 by positivity)]
    with X hx hX hc z hz
  by_cases h : ∀ j : ℕ, 0 < j → j ≤ b^6 → 2*(P.card:ℝ)^2+1 < X * ‖z^j-1‖
  · have hs : ∀ p ∈ P, p^L ≤ X := fun p h => (Nat.pow_le_pow_left (hb p h) L).trans hX
    apply (mul_le_mul_iff_right₀ hM).mp
    apply (reassemble hz hp hs).trans
    apply (add_le_add (tilt hp hx hd) (beam_cap hz hb hd h)).trans
    rw [← add_mul,← mul_assoc (massP P) ε]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    have hε : ε = 4*δ := by unfold δ; ring
    rw [hε]
    linarith [show 2/δ=1/δ+1/δ by ring]
  push Not at h
  obtain ⟨j,hj,hb',hg⟩ := h
  exact hc z hz j hj hb' hg
#print axioms all_waves
end RosetteSieve
end
end

/-! ## DFT -/
section
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace RosetteSieve
open ZMod AddChar ComplexConjugate
variable {N : ℕ} [NeZero N]

def link (f g : ZMod N → ℂ) (h : ZMod N) := ∑ t, f (h+t)*g t

lemma power_transform (f : ZMod N → ℂ) :
    ∑ k, ‖dft f k‖^2 = (N:ℝ)*∑ t, ‖f t‖^2 := by
  have he (x : ℂ) : ((‖x‖^2:ℝ):ℂ) = x*conj x := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_sum,mul_sum]
  simp_rw [he]
  have e (k : ZMod N) : dft f k * conj (dft f k) =
      ∑ t, (stdAddChar (-(k*(-t))) * dft f k)*conj (f t) := by
    conv_lhs => rhs; rw [dft_apply]
    rw [map_sum,mul_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [smul_eq_mul,map_mul,← map_neg_eq_conj,mul_neg,mul_comm k t]; ring
  simp_rw [e]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [← sum_mul]
  have h := congrFun (dft_dft f) (-t)
  rw [dft_apply] at h
  simp only [smul_eq_mul,neg_neg] at h
  rw [h,mul_assoc]

lemma link_transform (f g : ZMod N → ℂ) (k : ZMod N) :
    dft (link f g) k = dft f k * dft g (-k) := by
  rw [dft_apply,dft_apply g, mul_sum]
  simp only [link,smul_eq_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [dft_apply, sum_mul]
  apply Fintype.sum_equiv (Equiv.addRight t)
  intro h
  simp only [show Equiv.addRight t h = h+t by rfl,smul_eq_mul]
  have he : -(h*k) = -((h+t)*k)+ -(t*(-k)) := by ring
  rw [he, map_add_eq_mul]; ring

theorem link_power {B : ℝ} (f g : ZMod N → ℂ) (hf : ∀ k, ‖dft f k‖ ≤ B)
    (hg : ∀ i, ‖g i‖ ≤ 1) :
    ∑ h, ‖link f g h‖^2 ≤ B^2*(N:ℝ) := by
  have hn := NeZero.pos N
  apply (mul_le_mul_iff_right₀ (show (0:ℝ)<N by positivity)).mp
  rw [← power_transform]
  simp_rw [link_transform,norm_mul,mul_pow]
  have h (k : ZMod N) (_ : k ∈ univ) :
      ‖dft f k‖^2*‖dft g (-k)‖^2 ≤ B^2*‖dft g (-k)‖^2 :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hf k) 2) (by positivity)
  apply (sum_le_sum h).trans
  rw [← mul_sum]
  have he : (∑ k : ZMod N, ‖dft g (-k)‖^2) = ∑ k, ‖dft g k‖^2 :=
    Fintype.sum_equiv (Equiv.neg _) _ _ (fun _ => rfl)
  rw [he,power_transform,mul_left_comm (N:ℝ)]
  have hu : ∑ t, ‖g t‖^2 ≤ (N:ℝ) := by
    simpa [ZMod.card] using (sum_le_sum (s:=univ) (fun t _ =>
      pow_le_one₀ (norm_nonneg _) (hg t) (n:=2)))
  gcongr

end RosetteSieve
end
end

/-! ## Almost -/
section
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace RosetteSieve
open ZMod AddChar
variable [σ : Selection] {N : ℕ} [NeZero N]
def tape (L N : ℕ) [NeZero N] (t : ZMod N) : ℂ := centeredBit L N (t.val+1)

lemma cycle_wave (L : ℕ) (k : ZMod N) :
    ‖dft (tape L N) k‖ = ‖wave L N (stdAddChar (-k))‖ := by
  let z := stdAddChar (-k)
  have hz : ‖z‖=1 := by unfold z; rw [stdAddChar_apply,Circle.norm_coe]
  have e : z * dft (tape L N) k = wave L N z := by
    rw [dft_apply, mul_sum,wave,← Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range,Nat.add_sub_cancel]
    apply sum_bij (fun t _ => t.val)
    · exact fun t _ => mem_range.mpr t.val_lt
    · exact fun _ _ _ _ h => val_injective _ h
    · intro n hn
      exact ⟨(n:ZMod N),mem_univ _,by rw [val_natCast,Nat.mod_eq_of_lt (mem_range.mp hn)]⟩
    · intro t _
      change z * (stdAddChar (-(t*k)) • tape L N t) = z^(1+t.val) * _
      have he : stdAddChar (-(t*k)) = z^t.val := by
        unfold z
        rw [← map_nsmul_eq_pow,nsmul_eq_mul,natCast_zmod_val,mul_neg]
      rw [smul_eq_mul,he,pow_add,pow_one,← mul_assoc, Nat.add_comm 1]
      rfl
  rw [show stdAddChar (-k) = z by rfl, ← e,norm_mul,hz,one_mul]

/-- Arbitrary bounded companion, including a product of other sites. -/
theorem almost_every_shift {L : ℕ} (hl : 0 < L) {δ ε : ℝ} (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], ∀ g : ZMod N → ℂ, (∀ i, ‖g i‖ ≤ 1) →
      (#{h : ZMod N | δ*N ≤ ‖link (tape L N) g h‖}:ℝ) ≤ ε*N := by
  have hs := Real.sqrt_pos.mpr he
  filter_upwards [all_waves hl (mul_pos hd hs)] with N hN
  intro inst g hg
  have hn := NeZero.pos N
  have hf (k : ZMod N) : ‖dft (tape L N) k‖ ≤ δ*√ε*N := by
    rw [cycle_wave]
    exact hN _ (by rw [stdAddChar_apply,Circle.norm_coe])
  let A := univ.filter fun h => δ*N ≤ ‖link (tape L N) g h‖
  have h : (A.card:ℝ)*(δ*N)^2 ≤ ∑ h, ‖link (tape L N) g h‖^2 := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (show A ⊆ univ from subset_univ _) (fun _ _ _ => sq_nonneg _))
    exact sum_le_sum (fun h hh => pow_le_pow_left₀ (by positivity) (mem_filter.mp hh).2 _)
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < (δ*N)^2)).mp
  apply (h.trans (link_power _ _ hf hg)).trans_eq
  rw [mul_pow,mul_pow,Real.sq_sqrt he.le]; ring

/-- In particular the centered two-site law holds outside a vanishing proportion of lags. -/
theorem typical_pairs {L : ℕ} (hl : 0 < L) {δ ε : ℝ} (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
      (#{h : ZMod N | δ*N ≤ ‖link (tape L N) (tape L N) h‖}:ℝ) ≤ ε*N := by
  filter_upwards [almost_every_shift hl hd he] with N h
  intro inst
  exact h _ (fun i => by rw [tape,Complex.norm_real,Real.norm_eq_abs]; exact center_bound ..)
#print axioms typical_pairs
#print axioms almost_every_shift

end RosetteSieve
end
end

/-! ## Offsets -/
section
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace RosetteSieve
open ZMod
local instance : Selection := allCircles

lemma center_eq (L X n : ℕ) :
    centeredBit L X n = smooth L X n - rho L X := by
  rw [centeredBit,density_mask (le_refl X),mean_all L (le_refl X)]
  simp only [bit,accepts,smooth,show ∀ p, Selection.test X p from fun _ => True.intro,true_implies]

def companion (N T : ℕ) [NeZero N] (g : ℕ → ℝ) (i : ZMod N) : ℂ :=
  if i.val < T then g (i.val+1) else 0
def difference (L N T h : ℕ) (g : ℕ → ℝ) :=
  ∑ n ∈ Icc 1 T, (smooth L N (n+h) - rho L N)*g n

theorem unwrap {N T h : ℕ} [NeZero N] (hl : T+h ≤ N) (L : ℕ) (g : ℕ → ℝ) :
    link (tape L N) (companion N T g) (h:ZMod N) = (difference L N T h g:ℂ) := by
  rw [link,difference,Complex.ofReal_sum,← Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range,Nat.add_sub_cancel]
  simp only [companion,mul_ite,mul_zero,← sum_filter]
  apply sum_bij (fun i _ => i.val)
  · exact fun i hi => mem_range.mpr (mem_filter.mp hi).2
  · exact fun _ _ _ _ e => val_injective _ e
  · intro n hn
    have ht := mem_range.mp hn
    have he : (n:ZMod N).val=n := by rw [val_natCast,Nat.mod_eq_of_lt (by omega)]
    exact ⟨n,mem_filter.mpr ⟨mem_univ _,he.symm ▸ ht⟩,he⟩
  · intro i hi
    have ht := (mem_filter.mp hi).2
    have he : ((h:ZMod N)+i).val = h+i.val := by
      rw [val_add,val_natCast,Nat.mod_eq_of_lt (by omega : h<N),Nat.mod_eq_of_lt (by omega)]
    simp only [tape,he,center_eq,Complex.ofReal_mul,show h+i.val+1=1+i.val+h by omega,
      show i.val+1=1+i.val by omega]

/-- Unwrapped, with any bounded test and any fitting window, no wrap-around. -/
theorem offsets {L : ℕ} (hl : 0 < L) {δ ε : ℝ} (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ T H : ℕ, T+H ≤ X → ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
      (#{h ∈ range H | δ*X ≤ |difference L X T h g|}:ℝ) ≤ ε*X := by
  filter_upwards [almost_every_shift hl hd he,eventually_gt_atTop 0] with X hx hp
  let : NeZero X := ⟨hp.ne'⟩
  intro T H hT g hg
  have hu (i : ZMod X) : ‖companion X T g i‖ ≤ 1 := by
    unfold companion
    split
    · rw [Complex.norm_real,Real.norm_eq_abs]; exact hg _
    · simp
  apply le_trans _ (hx _ hu)
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun n : ℕ => (n:ZMod X))
  · intro h hh
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hh
    have := mem_range.mp h₁
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rw [unwrap (by omega : T+h ≤ X),Complex.norm_real,Real.norm_eq_abs]; exact h₂
  · intro h hh k hk e
    have := mem_range.mp (mem_filter.mp hh).1
    have := mem_range.mp (mem_filter.mp hk).1
    have he := congrArg ZMod.val e
    simpa only [val_natCast,Nat.mod_eq_of_lt (by omega : h < X),
      Nat.mod_eq_of_lt (by omega : k < X)] using he
#print axioms offsets
end RosetteSieve
end
end

/-! ## Patterns -/
section
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace RosetteSieve
def pattern (L X T : ℕ) {r H : ℕ} (v : Fin r → Fin H) (g : ℕ → ℝ) :=
  (∑ n ∈ Icc 1 T, (∏ i, smooth L X (n+(v i).val))*g n) -
      (rho L X)^r * ∑ n ∈ Icc 1 T, g n
def restWeight (L X : ℕ) {r H : ℕ} (v : Fin r → Fin H) (g : ℕ → ℝ) (n : ℕ) :=
  (∏ i, smooth L X (n+(v i).val))*g n

lemma rest_le (L X : ℕ) {r H : ℕ} (v : Fin r → Fin H) {g : ℕ → ℝ} (hg : ∀ n, |g n| ≤ 1) :
    ∀ n, |restWeight L X v g n| ≤ 1 := by
  intro n; simp only [restWeight,smooth,prod_boole]; split <;> simp [hg]

lemma peel (L X T : ℕ) {r H : ℕ} (v : Fin r → Fin H) (a : Fin H) (g : ℕ → ℝ) :
    pattern L X T ((Fin.consEquiv (fun _ : Fin (r+1) => Fin H)) (a,v)) g =
    difference L X T a.val (restWeight L X v g) + rho L X * pattern L X T v g := by
  unfold pattern difference restWeight
  simp only [Fin.consEquiv_apply,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
  simp_rw [sub_mul,sum_sub_distrib,← mul_sum, mul_assoc]
  rw [pow_succ]; ring

theorem patterns {L : ℕ} (hl : 0 < L) (r : ℕ) :
    ∀ δ ε : ℝ, 0 < δ → 0 < ε →
    ∀ᶠ X : ℕ in atTop, ∀ T H : ℕ, T+H ≤ X → ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
    (#{v : Fin r → Fin H | δ*X ≤ |pattern L X T v g|}:ℝ) ≤ ε*(X:ℝ)^r := by
  induction r with
  | zero =>
    intro δ ε hd he
    filter_upwards [eventually_gt_atTop 0] with X hx T H hT g hg
    have hp : 0 < δ*X := by positivity
    simp [pattern,hp.not_ge,he.le]
  | succ r ih =>
    intro δ ε hd he
    filter_upwards [ih _ _ (half_pos hd) (half_pos he),offsets hl (half_pos hd) (half_pos he)]
      with X h₁ h₂ T H hT g hg
    let E := Fin.consEquiv (fun _ : Fin (r+1) => Fin H)
    let hit := fun v : Fin (r+1) → Fin H => if δ*X ≤ |pattern L X T v g| then (1:ℝ) else 0
    let old := fun v : Fin r → Fin H => if δ/2*X ≤ |pattern L X T v g| then (1:ℝ) else 0
    let fail := fun (v : Fin r → Fin H) (a : ℕ) =>
      δ/2*X ≤ |difference L X T a (restWeight L X v g)|
    have step (v : Fin r → Fin H) : ∑ a : Fin H, hit (E (a,v)) ≤ ε/2*X + (H:ℝ)*old v := by
      have hpt (a : Fin H) (_ : a ∈ univ) :
          hit (E (a,v)) ≤ (if fail v a.val then (1:ℝ) else 0) + old v := by
        unfold hit E fail old
        rw [peel]
        have hx := (abs_add_le (difference L X T a.val (restWeight L X v g)) (rho L X*pattern L X T v g))
        rw [abs_mul] at hx
        have hh := mul_le_of_le_one_left (abs_nonneg (pattern L X T v g)) (rho_unit L X)
        split_ifs <;> linarith
      apply (sum_le_sum hpt).trans
      rw [sum_add_distrib,sum_boole,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      apply add_le_add _ le_rfl
      apply le_trans _ (h₂ T H hT _ (rest_le L X v hg))
      apply Nat.cast_le.mpr
      apply card_le_card_of_injOn Fin.val
      · intro a ha; exact mem_filter.mpr ⟨mem_range.mpr a.isLt,(mem_filter.mp ha).2⟩
      · exact fun _ _ _ _ h => Fin.ext h
    rw [← sum_boole]
    change (∑ v, hit v) ≤ _
    rw [← Fintype.sum_equiv E (fun x => hit (E x)) hit (fun _ => rfl),Fintype.sum_prod_type,sum_comm]
    apply (sum_le_sum fun v _ => step v).trans
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow,← mul_sum]
    have ho : (∑ v, old v) ≤ ε/2*(X:ℝ)^r := by
      unfold old; rw [sum_boole]; exact h₁ T H hT g hg
    have hh : (H:ℝ) ≤ X := by exact_mod_cast (show H ≤ X by omega)
    have hp := pow_le_pow_left₀ (Nat.cast_nonneg _) hh r
    have hm : 0 ≤ ∑ v, old v := by unfold old; apply sum_nonneg; intros; split <;> norm_num
    rw [pow_succ]
    linarith [mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ ε/2*X),
      mul_le_mul hh ho hm (Nat.cast_nonneg _)]
#print axioms patterns
end RosetteSieve
end
end

/-! ## Rescale -/
section
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace RosetteSieve
@[instance_reducible] def lifted (L C : ℕ) : Selection := ⟨fun Y p => Y/C < p^L⟩
def mu (L C X : ℕ) := @density (lifted L C) (L+1) (C*X)
def bigRow (L C X n : ℕ) := @centeredBit (lifted L C) (L+1) (C*X) n

lemma lifted_bit {L C X : ℕ} (hc : 0 < C) (hx : C^L ≤ X) (n : ℕ) :
    @bit (lifted L C) (L+1) (C*X) n = smooth L X n := by
  have he : @accepts (lifted L C) (L+1) (C*X) n ↔
      0 < n ∧ ∀ p ∈ n.primeFactors, p^L ≤ X := by
    unfold accepts
    change (0 < n ∧ ∀ p ∈ n.primeFactors, C*X/C < p^L → p^(L+1) ≤ C*X) ↔ _
    rw [Nat.mul_div_cancel_left _ hc]
    refine and_congr_right fun _ => ⟨fun h p hp => ?_,fun h p hp h' => ((h _ hp).not_gt h').elim⟩
    by_contra! hg
    have h' := h p hp hg
    have ht : C < p := lt_of_not_ge fun h => hg.not_ge ((Nat.pow_le_pow_left h _).trans hx)
    rw [pow_succ'] at h'
    exact (Nat.mul_lt_mul_of_pos_left hg hc).not_ge (h'.trans' (Nat.mul_le_mul_right _ ht.le))
  simp only [bit,smooth,he]

lemma big_eq {L C X : ℕ} (hc : 0 < C) (hx : C^L ≤ X) (n : ℕ) :
    bigRow L C X n = smooth L X n - mu L C X := by
  unfold bigRow centeredBit mu; rw [lifted_bit hc hx]

lemma close_mu {L C : ℕ} (hc : 0 < C) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, |rho L X - mu L C X| ≤ δ := by
  let : Selection := lifted L C
  have ht : Tendsto (fun X : ℕ => cut (L+1) (C*X)) atTop atTop := by
    have hu : Tendsto (fun X : ℕ => C*X) atTop atTop :=
      tendsto_atTop_mono (fun X => Nat.le_mul_of_pos_left X hc) tendsto_id
    exact ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp hu).atTop_div_const
      (show (0:ℝ)< ↑(L+1:ℕ) by positivity)
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop (C^L),ht.eventually_ge_atTop 1,
    ht.eventually_ge_atTop ((C:ℝ)*(cost (L+1)*5)/δ)] with X hX hx hh he
  have h₁ : 0 < C*X := Nat.mul_pos hc hX
  have h₂ := Nat.le_mul_of_pos_left X hc
  have hs := RosetteSieve.slice (q:=1) (a:=1) (K:=X) (Nat.succ_pos L) h₁ hh
    (own _ h₁) Nat.one_pos (by rw [one_pow]; exact h₁) Nat.one_pos h₂ (fun i hi => by omega)
  have hf (i : ℕ) : centeredBit (L+1) (C*X) (1+1*i) = smooth L X (1+i)-mu L C X := by
    rw [one_mul]; exact big_eq hc hx _
  simp_rw [hf] at hs
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_range,fee,sub_self,abs_zero,
    mul_zero,zero_add,le_div_iff₀ (by positivity)] at hs
  have hg : (rho L X)*X = ∑ i ∈ range X, smooth L X (1+i) := by
    rw [rho,div_mul_cancel₀ _ (by positivity : (X:ℝ) ≠ 0),
      ← Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range,Nat.add_sub_cancel]
  rw [← hg,mul_comm (X:ℝ) _,← sub_mul,abs_mul,Nat.abs_cast,Nat.cast_mul] at hs
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < (X:ℝ)*cut (L+1) (C*X))).mp
  linarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ hd).mp he) (Nat.cast_nonneg (α:=ℝ) X)]

end RosetteSieve
end
end

/-! ## Embed -/
section
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace RosetteSieve
open ZMod
def track (a l u : ℕ) := (Icc l u).image (fun n => a*n-1)
def embed (N a l u : ℕ) [NeZero N] (g : ℕ → ℝ) (t : ZMod N) : ℂ :=
  if t.val ∈ track a l u then g ((t.val+1)/a) else 0

lemma embed_eq {L C X l u a b : ℕ} [NeZero (C*X)] (ha : 0 < a) (hl : 1 ≤ l)
    (hh : a*u + b ≤ C*X) (g : ℕ → ℝ) :
    link (@tape (lifted L C) (L+1) (C*X) _) (embed (C*X) a l u g) (b:ZMod (C*X)) =
      (↑(∑ n ∈ Icc l u, bigRow L C X (a*n+b) * g n):ℂ) := by
  let f := fun n : ℕ => ((a*n-1:ℕ):ZMod (C*X))
  have h₀ (n : ℕ) (hn : n ∈ Icc l u) :
      0 < a*n ∧ a*n+b ≤ C*X ∧ (f n).val = a*n-1 := by
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hn
    have hp := Nat.mul_pos ha (hl.trans h₁)
    have he := Nat.mul_le_mul_left a h₂
    exact ⟨hp,by omega,by rw [show f n = _ from rfl]; unfold f; rw [val_natCast,Nat.mod_eq_of_lt (by omega)]⟩
  rw [link,Complex.ofReal_sum]
  simp only [embed,mul_ite,mul_zero,← sum_filter]
  symm
  apply sum_bij (fun n _ => f n)
  · intro n hn
    apply mem_filter.mpr
    exact ⟨mem_univ _,mem_image.mpr ⟨n,hn,(h₀ n hn).2.2.symm⟩⟩
  · intro n hn m hm he
    obtain ⟨hp,_,hn'⟩ := h₀ n hn
    obtain ⟨hp',_,hm'⟩ := h₀ m hm
    change f n = f m at he
    rw [he,hm'] at hn'
    exact Nat.eq_of_mul_eq_mul_left ha (by omega)
  · intro i hi
    obtain ⟨n,hn,h⟩ := mem_image.mp (mem_filter.mp hi).2
    exact ⟨n,hn,val_injective _ ((h₀ n hn).2.2.trans h)⟩
  · intro n hn
    obtain ⟨hp,hb,hv⟩ := h₀ n hn
    have e : ((b:ZMod (C*X))+f n).val + 1 = a*n+b := by
      rw [val_add,val_natCast,hv,Nat.mod_eq_of_lt (by omega : b<C*X), Nat.mod_eq_of_lt (by omega)]
      omega
    have en : ((f n).val+1)/a = n := by rw [hv,Nat.sub_add_cancel hp,Nat.mul_div_cancel_left _ ha]
    rw [Complex.ofReal_mul,en]
    unfold tape; rw [e]
    rfl

def mixed (L X a b l u : ℕ) (g : ℕ → ℝ) :=
  ∑ n ∈ Icc l u, (smooth L X (a*n+b)-rho L X)*g n

lemma swap_center {L C X a b l u : ℕ} (hc : 0 < C) (hx : C^L ≤ X)
    (hl : 1 ≤ l) (hu : u ≤ 2*X) (g : ℕ → ℝ) (hg : ∀ n, |g n| ≤ 1)
    {δ : ℝ} (hd : 0 < δ) (hm : |rho L X - mu L C X| ≤ δ/4) :
    |mixed L X a b l u g| ≤ |∑ n ∈ Icc l u, bigRow L C X (a*n+b)*g n| + δ/2*X := by
  have h (n : ℕ) (_ : n ∈ Icc l u) :
      |(smooth L X (a*n+b)-rho L X)*g n - bigRow L C X (a*n+b)*g n| ≤ δ/4 := by
    rw [big_eq hc hx,← sub_mul,sub_sub_sub_cancel_left,abs_mul,abs_sub_comm]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hg n)).trans hm
  have he : |mixed L X a b l u g - ∑ n ∈ Icc l u, bigRow L C X (a*n+b)*g n| ≤ δ/2*X := by
    rw [mixed,← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum h).trans
    rw [sum_const,nsmul_eq_mul,Nat.card_Icc]
    have hh : ((u+1-l:ℕ):ℝ) ≤ 2*X := by exact_mod_cast (show u+1-l ≤ 2*X by omega)
    linarith [mul_le_mul_of_nonneg_right hh hd.le]
  linarith [abs_sub_abs_le_abs_sub (mixed L X a b l u g)
    (∑ n ∈ Icc l u, bigRow L C X (a*n+b)*g n)]

end RosetteSieve
end
end

/-! ## Slopes -/
section
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace RosetteSieve
open ZMod
theorem common_offsets (L A : ℕ) {δ ε : ℝ} (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ a l u : ℕ, 0 < a → a ≤ A → 1 ≤ l → u ≤ 2*X →
    ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
    (#{b : Fin X | δ*X ≤ |mixed L X a b.val l u g|}:ℝ) ≤ ε*X := by
  let C := 2*A+1
  have hc : 0 < C := by unfold C; omega
  have hp : 0 < (C:ℝ) := by positivity
  let σ : Selection := lifted L C
  have hu : Tendsto (fun X : ℕ => C*X) atTop atTop :=
    tendsto_atTop_mono (fun X => Nat.le_mul_of_pos_left X hc) tendsto_id
  have hh := almost_every_shift (σ:=σ) (Nat.succ_pos L) (show 0 < δ/2/(C:ℝ) by positivity)
    (show 0 < ε/(C:ℝ) by positivity)
  filter_upwards [hu.eventually hh, close_mu (L:=L) hc (show 0 < δ/4 by positivity),
    eventually_ge_atTop (C^L),eventually_gt_atTop 0] with X hX hm hx hx' a l u ha ha' hl hU g hg
  let inst : NeZero (C*X) := ⟨(Nat.mul_pos hc hx').ne'⟩
  have hg' (i : ZMod (C*X)) : ‖embed (C*X) a l u g i‖ ≤ 1 := by
    unfold embed; split
    · rw [Complex.norm_real,Real.norm_eq_abs]; exact hg _
    · simp
  have h := hX _ hg'
  simp only [Nat.cast_mul,← mul_assoc,div_mul_cancel₀ _ hp.ne'] at h
  apply le_trans _ h
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun b : Fin X => (b.val:ZMod (C*X)))
  · intro b hb
    have hfit : a*u+b.val ≤ C*X := by
      unfold C; linarith [Nat.mul_le_mul ha' hU,b.isLt]
    have hb' := (mem_filter.mp hb).2
    have he := swap_center (a:=a) (b:=b.val) hc hx hl hU g hg hd hm
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    change _ ≤ ‖link (@tape (lifted L C) (L+1) (C*X) _) (embed (C*X) a l u g) b.val‖
    rw [embed_eq ha hl hfit, Complex.norm_real, Real.norm_eq_abs]
    linarith
  · intro i _ j _ heq
    have e := congrArg ZMod.val heq
    have hh := Nat.le_mul_of_pos_left X hc
    exact Fin.ext (by simpa only [val_natCast,Nat.mod_eq_of_lt (i.isLt.trans_le hh),
      Nat.mod_eq_of_lt (j.isLt.trans_le hh)] using e)
#print axioms common_offsets
end RosetteSieve
end
end

/-! ## Families -/
section
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace RosetteSieve
def affineError (L X l u : ℕ) {r : ℕ} (a : Fin r → ℕ) (b : Fin r → Fin X) (g : ℕ → ℝ) :=
  (∑ n ∈ Icc l u, (∏ i, smooth L X (a i*n+(b i).val))*g n) -
    (rho L X)^r * ∑ n ∈ Icc l u, g n
def other (L X : ℕ) {r : ℕ} (a : Fin r → ℕ) (b : Fin r → Fin X) (g : ℕ → ℝ) (n : ℕ) :=
  (∏ i, smooth L X (a i*n+(b i).val))*g n

lemma other_le (L X : ℕ) {r : ℕ} (a : Fin r → ℕ) (v : Fin r → Fin X)
    {g : ℕ → ℝ} (hg : ∀ n, |g n| ≤ 1) :
    ∀ n, |other L X a v g n| ≤ 1 := by
  intro n; simp only [other,smooth,prod_boole]; split <;> simp [hg]

lemma take_one (L X l u : ℕ) {r : ℕ} (a : Fin (r+1) → ℕ)
    (v : Fin r → Fin X) (b : Fin X) (g : ℕ → ℝ) :
    affineError L X l u a ((Fin.consEquiv (fun _ : Fin (r+1) => Fin X)) (b,v)) g =
    mixed L X (a 0) b.val l u (other L X (fun i => a i.succ) v g) +
      rho L X * affineError L X l u (fun i => a i.succ) v g := by
  unfold affineError mixed other
  simp only [Fin.consEquiv_apply,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
  simp_rw [sub_mul,sum_sub_distrib,← mul_sum, mul_assoc]
  rw [pow_succ]; ring

theorem weighted_families (L A r : ℕ) :
    ∀ δ ε : ℝ, 0 < δ → 0 < ε →
    ∀ᶠ X : ℕ in atTop, ∀ (a : Fin r → ℕ), (∀ i, 0 < a i ∧ a i ≤ A) →
    ∀ l u : ℕ, 1 ≤ l → u ≤ 2*X → ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
    (#{v : Fin r → Fin X | δ*X ≤ |affineError L X l u a v g|}:ℝ) ≤ ε*(X:ℝ)^r := by
  induction r with
  | zero =>
    intro δ ε hd he
    filter_upwards [eventually_gt_atTop 0] with X hx a ha l u hl hu g hg
    have hp : 0 < δ*X := by positivity
    simp [affineError,hp.not_ge,he.le]
  | succ r ih =>
    intro δ ε hd he
    filter_upwards [ih _ _ (half_pos hd) (half_pos he),
      common_offsets L A (half_pos hd) (half_pos he)] with X h₁ h₂ a ha l u hl hu g hg
    let E := Fin.consEquiv (fun _ : Fin (r+1) => Fin X)
    let a' := fun i : Fin r => a i.succ
    let hit := fun v : Fin (r+1) → Fin X => if δ*X ≤ |affineError L X l u a v g| then (1:ℝ) else 0
    let old := fun v : Fin r → Fin X => if δ/2*X ≤ |affineError L X l u a' v g| then (1:ℝ) else 0
    let fail := fun (v : Fin r → Fin X) (b : Fin X) =>
      δ/2*X ≤ |mixed L X (a 0) b.val l u (other L X a' v g)|
    have step (v : Fin r → Fin X) : ∑ b : Fin X, hit (E (b,v)) ≤ ε/2*X + (X:ℝ)*old v := by
      have hpt (b : Fin X) (_ : b ∈ univ) :
          hit (E (b,v)) ≤ (if fail v b then (1:ℝ) else 0) + old v := by
        unfold hit E fail old
        rw [take_one]
        change (if δ*X ≤ |mixed L X (a 0) b.val l u (other L X a' v g) +
            rho L X * affineError L X l u a' v g| then (1:ℝ) else 0) ≤ _
        have hx := abs_add_le (mixed L X (a 0) b.val l u (other L X a' v g))
          (rho L X*affineError L X l u a' v g)
        rw [abs_mul] at hx
        have hh := mul_le_of_le_one_left (abs_nonneg (affineError L X l u a' v g)) (rho_unit L X)
        split_ifs <;> linarith
      apply (sum_le_sum hpt).trans
      rw [sum_add_distrib,sum_boole,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      exact add_le_add (h₂ _ l u (ha 0).1 (ha 0).2 hl hu _ (other_le L X a' v hg)) le_rfl
    rw [← sum_boole]
    change (∑ v, hit v) ≤ _
    rw [← Fintype.sum_equiv E (fun x => hit (E x)) hit (fun _ => rfl),Fintype.sum_prod_type,sum_comm]
    apply (sum_le_sum fun v _ => step v).trans
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow,← mul_sum]
    have ho : (∑ v, old v) ≤ ε/2*(X:ℝ)^r := by
      unfold old; rw [sum_boole]; exact h₁ a' (fun i => ha i.succ) l u hl hu g hg
    rw [pow_succ]; linarith [mul_le_mul_of_nonneg_left ho (Nat.cast_nonneg (α:=ℝ) X)]
#print axioms weighted_families
end RosetteSieve
end
end

/-! ## Average -/
section
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace RosetteSieve
theorem almost_affine (L A r : ℕ) {δ ε : ℝ} (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ (a : Fin r → ℕ), (∀ i, 0 < a i ∧ a i ≤ A) →
    ∀ l u : ℕ, u ≤ 2*X →
    (#{v : Fin r → Fin X |
      δ*X ≤ |discrepancy univ a (fun i => (v i).val) L X l u|}:ℝ) ≤ ε*(X:ℝ)^r := by
  filter_upwards [weighted_families L A r _ _ (half_pos hd) he,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (4/δ)]
    with X ht hx a ha l u hu
  apply le_trans _ (ht a ha (max 1 l) u (le_max_left 1 l) hu (fun _ => 1) (by simp))
  apply Nat.cast_le.mpr
  apply card_le_card
  intro v hv
  have h := (mem_filter.mp hv).2
  let b : Fin r → ℕ := fun i => (v i).val
  have e : affineError L X (max 1 l) u a v (fun _ => 1) =
      discrepancy univ a b L X (max 1 l) u := by
    simp only [affineError,discrepancy,b,test,mul_one,sum_const,nsmul_eq_mul,
      card_univ,Fintype.card_fin]; ring
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  rw [e]
  change δ*X ≤ |discrepancy univ a b L X l u| at h
  have h₀ := (div_le_iff₀ hd).mp hx
  linarith [abs_sub_abs_le_abs_sub (discrepancy univ a b L X l u)
    (discrepancy univ a b L X (max 1 l) u),zero_cost univ a b L X l u]
#print axioms almost_affine
end RosetteSieve
end
end

#check RosetteSieve.almost_affine
#check RosetteSieve.Pair.adjacent_iff
#check RosetteSieve.h1_iff
