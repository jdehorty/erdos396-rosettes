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


/-! ## Defs -/
section
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace RosetteSieve
namespace Twin
open Core396
def word (S : Finset ℕ) (L X m : ℕ) := ∏ h ∈ S, smooth L X (m+h)
def base (S : Finset ℕ) (L X : ℕ) := (rho L X)^S.card
def err (S : Finset ℕ) (L X m : ℕ) := word S L X m - base S L X
def pairEx (S : Finset ℕ) (L X q r u : ℕ) :=
  (∑ t ∈ Icc 1 u, word S L X (q*t) * word S L X (r*t)) - u * base S L X ^ 2
def rows (S : Finset ℕ) (L X a b u : ℕ) :=
  (∑ n ∈ Icc 1 u, word S L X (a*n+b)) - u * base S L X
def Small (f : ℕ → ℝ) := ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop, |f X| ≤ ε*X
def Good (S : Finset ℕ) (L : ℕ) := ∀ a b : ℕ, 0 < a → ∀ u : ℕ → ℕ,
  (∀ᶠ X in atTop, u X ≤ 2*X) → Small (fun X => rows S L X a b (u X))

/-- Only an upper estimate, for two copies of the same set of positive offsets.
One may select a different prime set for each shape and each budget. -/
def TwinUpper : Prop :=
  ∀ L : ℕ, 2 ≤ L → ∀ S : Finset ℕ, (∀ h ∈ S, 0 < h) →
  ∀ A B : ℕ, 0 < A → ∀ R : ℝ, ∃ P : Finset ℕ, R < massP P ∧
    (∀ q ∈ P, q.Prime ∧ B < q) ∧ (∀ q ∈ P, ∀ r ∈ P, q % A = r % A) ∧
    ∀ q ∈ P, ∀ r ∈ P, q ≠ r → ∀ u : ℕ → ℕ, (∀ᶠ X in atTop, u X ≤ X) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ X in atTop, pairEx S L X q r (u X) ≤ ε*X

lemma small_iff (f : ℕ → ℝ) :
    Small f ↔ Tendsto (fun X : ℕ => f X / X) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  constructor
  · intro h ε he
    filter_upwards [h _ (half_pos he),eventually_gt_atTop 0] with X hx hp
    rw [Real.dist_eq,sub_zero,abs_div,Nat.abs_cast,div_lt_iff₀ (by positivity)]
    exact hx.trans_lt (mul_lt_mul_of_pos_right (half_lt_self he) (by positivity))
  · intro h ε he
    filter_upwards [h ε he,eventually_gt_atTop 0] with X hx hp
    rw [Real.dist_eq,sub_zero,abs_div,Nat.abs_cast,div_lt_iff₀ (by positivity)] at hx
    exact hx.le

lemma word_bin (S : Finset ℕ) (L X m : ℕ) : word S L X m = 0 ∨ word S L X m = 1 := by
  simp only [word,smooth,prod_boole]; split <;> simp
lemma base_range (S : Finset ℕ) (L X : ℕ) : 0 ≤ base S L X ∧ base S L X ≤ 1 := by
  have hp : 0 ≤ rho L X := div_nonneg (sum_nonneg fun _ _ => by unfold smooth; split <;> simp)
    (by positivity)
  exact ⟨pow_nonneg hp _,pow_le_one₀ hp ((le_abs_self _).trans (rho_unit L X))⟩
lemma err_unit (S : Finset ℕ) (L X m : ℕ) : |err S L X m| ≤ 1 := by
  obtain ⟨h,g⟩ := base_range S L X
  rw [err,abs_le]; rcases word_bin S L X m with hh|hh <;> constructor <;> linarith

lemma preserve {q X L : ℕ} (hp : 0 < q) (hx : q^L ≤ X) (n : ℕ) :
    smooth L X (q*n) = smooth L X n := by
  have h := spin_bit (σ:=allCircles) hp hx n
  rw [center_eq,center_eq] at h; linarith

lemma gather_weight (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (N : ℕ) (g : ℕ → ℝ) :
    (∑ n ∈ Icc 1 N, degree P n * g n) =
      ∑ t ∈ Icc 1 N, ∑ p ∈ P, if t ≤ N/p then g (p*t) else 0 := by
  simp only [degree,sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm, sum_comm (s:=Icc 1 N)]
  refine sum_congr rfl fun p hm => ?_
  have h := (hp p hm).pos
  rw [← sum_filter,← sum_filter]
  apply sum_bij' (fun n _ => n/p) (fun t _ => p*t)
  · intro n hn
    obtain ⟨h₁,hd⟩ := mem_filter.mp hn
    obtain ⟨hl,hu⟩ := mem_Icc.mp h₁
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hl hd) h,
      (Nat.div_le_self n p).trans hu⟩,Nat.div_le_div_right hu⟩
  · intro t ht
    obtain ⟨h₁,h₂⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos h (mem_Icc.mp h₁).1,
      by rw [mul_comm]; exact (Nat.le_div_iff_mul_le h).mp h₂⟩,dvd_mul_right _ _⟩
  · intro n hn; exact Nat.mul_div_cancel' (mem_filter.mp hn).2
  · intro t _; exact Nat.mul_div_cancel_left _ h
  · intro n hn; rw [Nat.mul_div_cancel' (mem_filter.mp hn).2]
end Twin
end RosetteSieve
end
end

/-! ## Gram -/
section
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace RosetteSieve
namespace Twin
open Core396
variable {L : ℕ} {S P : Finset ℕ}
def col (S : Finset ℕ) (L X N t q : ℕ) := if t ≤ N/q then err S L X (q*t) else 0
def fan (S P : Finset ℕ) (L X N t : ℕ) := ∑ q ∈ P, col S L X N t q

lemma pair_cut (S : Finset ℕ) (L X N q r : ℕ) :
    let u := min (N/q) (N/r)
    (∑ t ∈ Icc 1 N, col S L X N t q * col S L X N t r) =
      pairEx S L X q r u - base S L X * (rows S L X q 0 u + rows S L X r 0 u) := by
  let u := min (N/q) (N/r)
  have hf : (Icc 1 N).filter (fun t => t ≤ N/q ∧ t ≤ N/r) = Icc 1 u := by
    ext t; simp only [mem_filter,mem_Icc,u,le_min_iff]; have := Nat.div_le_self N q; omega
  have hh : (∑ t ∈ Icc 1 N, col S L X N t q * col S L X N t r) =
      ∑ t ∈ Icc 1 u, err S L X (q*t) * err S L X (r*t) := by
    rw [← hf,sum_filter]; apply sum_congr rfl
    intro t _
    by_cases h : t ≤ N/q <;> by_cases h' : t ≤ N/r <;> simp [col,h,h']
  rw [hh]
  dsimp only [pairEx,rows,Nat.add_zero]
  simp only [err,sub_mul,mul_sub,sum_sub_distrib,← sum_mul,← mul_sum,sum_const,nsmul_eq_mul,
    Nat.card_Icc,Nat.add_sub_cancel]
  unfold u; ring

lemma cov (hg : Good S L) {q r : ℕ} (hq : 0 < q) (hr : 0 < r)
    (hu : ∀ u : ℕ → ℕ, (∀ᶠ X in atTop, u X ≤ X) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ X in atTop, pairEx S L X q r (u X) ≤ ε*X)
    (N : ℕ → ℕ) (hN : ∀ᶠ X in atTop, N X/q ≤ X) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ X in atTop,
      (∑ t ∈ Icc 1 (N X), col S L X (N X) t q * col S L X (N X) t r) ≤ δ*X := by
  intro δ hd
  let w := fun X => min (N X/q) (N X/r)
  have hw : ∀ᶠ X in atTop, w X ≤ X := hN.mono fun _ h => le_trans (min_le_left ..) h
  have hw' : ∀ᶠ X in atTop, w X ≤ 2*X := hw.mono fun X h => by omega
  have ht : 0 < δ/3 := by positivity
  filter_upwards [hg q 0 hq w hw' _ ht,hg r 0 hr w hw' _ ht,hu w hw _ ht] with X h₁ h₂ h₃
  rw [pair_cut]
  have hb := base_range S L X
  have hh := mul_le_mul_of_nonneg_left (add_le_add (abs_le.mp h₁).1 (abs_le.mp h₂).1) hb.1
  unfold w at *
  linarith [mul_le_of_le_one_right (show 0 ≤ δ/3*X by positivity) hb.2]

lemma gram_bound (_hp : ∀ q ∈ P, q.Prime) {X N : ℕ} {δ : ℝ} (hd : 0 < δ)
    (hc : ∀ q ∈ P, ∀ r ∈ P, q ≠ r →
      (∑ t ∈ Icc 1 N, col S L X N t q * col S L X N t r) ≤ δ*X) :
    (∑ t ∈ Icc 1 N, (fan S P L X N t)^2) ≤
        massP P * N + P.card * (P.card * (δ*X)) := by
  let c := col S L X N
  have step (q : ℕ) (hq : q ∈ P) (r : ℕ) (hr : r ∈ P) :
      ∑ t ∈ Icc 1 N, c t q*c t r ≤ (if r=q then 1/(q:ℝ)*N else 0) + δ*X := by
    by_cases he : q=r
    · subst r
      have h (t : ℕ) (_ : t ∈ Icc 1 N) :
          c t q*c t q ≤ if t ≤ N/q then (1:ℝ) else 0 := by
        unfold c col; split
        · rw [← sq,← sq_abs]
          exact pow_le_one₀ (abs_nonneg _) (err_unit ..)
        · simp
      apply (sum_le_sum h).trans
      have hf : (Icc 1 N).filter (fun i => i ≤ N/q) = Icc 1 (N/q) := by
        ext; simp only [mem_filter,mem_Icc]; have := Nat.div_le_self N q; omega
      rw [← sum_filter,hf,sum_const,nsmul_eq_mul,mul_one,Nat.card_Icc,Nat.add_sub_cancel,
        ite_eq_left rfl,one_div,inv_mul_eq_div]
      exact Nat.cast_div_le.trans (le_add_of_nonneg_right (by positivity))
    rw [ite_eq_right (Ne.symm he),zero_add]
    exact hc _ hq _ hr he
  have h₂ (q : ℕ) (hq : q ∈ P) : ∑ r ∈ P, ∑ t ∈ Icc 1 N, c t q*c t r ≤
      1/(q:ℝ)*N + P.card * (δ*X) :=
    (sum_le_sum (step q hq)).trans_eq (by simp [sum_add_distrib,hq])
  have e (t : ℕ) : (fan S P L X N t)^2 = ∑ q ∈ P, ∑ r ∈ P, c t q*c t r := by
    unfold fan c; rw [sq,sum_mul]; simp_rw [mul_sum]
  simp_rw [e]
  rw [sum_comm]
  apply le_trans (b:=∑ q ∈ P, (1/(q:ℝ)*N + P.card*(δ*X)))
  · exact sum_le_sum fun q hq => by rw [sum_comm]; exact h₂ q hq
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_mul,massP]
end Twin
end RosetteSieve
end
end

/-! ## Pull -/
section
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace RosetteSieve
namespace Twin
open Core396
def lane (S : Finset ℕ) (L X A b n : ℕ) :=
  if b < n ∧ n%A=b%A then smooth L X n * err S L X n else (0:ℝ)

lemma lane_unit (S : Finset ℕ) (L X A b n : ℕ) : |lane S L X A b n| ≤ 1 := by
  have hh : |smooth L X n| ≤ 1 := by unfold smooth; split <;> simp
  unfold lane; split
  · rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (err_unit ..)).trans hh
  · simp

lemma lane_sum (S : Finset ℕ) (L X b u : ℕ) {A : ℕ} (ha : 0 < A) :
    ∑ n ∈ Icc 1 (A*u+b), lane S L X A b n =
      ∑ t ∈ Icc 1 u, smooth L X (A*t+b)*err S L X (A*t+b) := by
  unfold lane
  rw [← sum_filter]
  symm
  apply sum_bij (fun t _ => A*t+b)
  · intro t ht
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp ht
    have := Nat.mul_pos ha h₁
    have := Nat.mul_le_mul_left A h₂
    exact mem_filter.mpr ⟨mem_Icc.mpr (by omega),by omega,by simp [Nat.mul_add_mod_self_left]⟩
  · intro i _ j _ h
    exact Nat.eq_of_mul_eq_mul_left ha (Nat.add_right_cancel h)
  · intro n hn
    obtain ⟨h,g,k⟩ := mem_filter.mp hn
    have hd : A ∣ n-b := (Nat.modEq_iff_dvd' g.le).mp (show b ≡ n [MOD A] from k.symm)
    have he := Nat.mul_div_cancel' hd
    have hu := (mem_Icc.mp h).2
    refine ⟨(n-b)/A,mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hd) ha,?_⟩,by omega⟩
    exact Nat.le_of_mul_le_mul_left (by omega) ha
  · intros; rfl

lemma pull {S P : Finset ℕ} {L X N A b : ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ b < p) (hX : ∀ p ∈ P, p^L ≤ X)
    (he : ∀ p ∈ P, ∀ q ∈ P, p%A=q%A) :
    |∑ n ∈ Icc 1 N, degree P n * lane S L X A b n| ≤
       ∑ t ∈ Icc 1 N, |fan S P L X N t| := by
  rw [gather_weight P (fun p h => (hp p h).1)]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro t ht
  have ht' := (mem_Icc.mp ht).1
  by_cases h : ∃ p ∈ P, p*t%A = b%A
  · obtain ⟨p,hp',hb⟩ := h
    have point (q) (hq : q ∈ P) :
        (if t ≤ N/q then lane S L X A b (q*t) else 0) =
        smooth L X t * col S L X N t q := by
      have h₁ := hp q hq
      have h₂ := h₁.2.trans_le (Nat.le_mul_of_pos_right q ht')
      have hh : q*t%A = b%A :=
        (show q*t ≡ p*t [MOD A] from Nat.ModEq.mul_right t (he q hq p hp')).trans hb
      simp only [lane,ite_eq_left (And.intro h₂ hh),preserve h₁.1.pos (hX q hq) t,col]
      split <;> simp
    rw [sum_congr rfl point,← mul_sum,abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (by unfold smooth; split <;> simp)
  · push Not at h
    rw [sum_eq_zero,abs_zero]
    · exact abs_nonneg _
    intro q hq
    simp [lane,h q hq]

lemma amplify {S P : Finset ℕ} {L X N A b : ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ b < p) (hX : ∀ p ∈ P, p^L ≤ X)
    (he : ∀ p ∈ P, ∀ q ∈ P, p%A=q%A) (hn : 2*P.card ≤ N) {δ : ℝ} (hd : 0 < δ) :
    massP P * |∑ n ∈ Icc 1 N, lane S L X A b n| ≤
      (δ*(2*massP P)+1/δ)*N + ∑ t ∈ Icc 1 N, |fan S P L X N t| := by
  let f := lane S L X A b
  have hm : 0 ≤ massP P := sum_nonneg fun _ _ => by positivity
  conv_lhs => rw [← abs_of_nonneg hm,← abs_mul,mul_sum]
  have eq : ∑ n ∈ Icc 1 N, massP P*f n =
      (∑ n ∈ Icc 1 N, (massP P-degree P n)*f n) + ∑ n ∈ Icc 1 N, degree P n*f n := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun n _ => by ring
  rw [eq]
  apply (abs_add_le ..).trans
  apply add_le_add _ (pull hp hX he)
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans _ (tilt (fun p h => (hp p h).1) hn hd)
  exact sum_le_sum fun n _ => by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (lane_unit ..)
end Twin
end RosetteSieve
end
end

/-! ## Collapse -/
section
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace RosetteSieve
namespace Twin
open Core396
theorem collapse {S : Finset ℕ} {L : ℕ} (h : TwinUpper) (hl : 2 ≤ L)
    (hs : ∀ h ∈ S, 0 < h) (hg : Good S L) (A b : ℕ) (ha : 0 < A)
    (u : ℕ → ℕ) (hu : ∀ᶠ X in atTop, u X ≤ 2*X) :
    Small (fun X => ∑ t ∈ Icc 1 (u X), smooth L X (A*t+b)*err S L X (A*t+b)) := by
  let C := 2*A+b
  have hc : 0 < (C:ℝ) := Nat.cast_pos.mpr (by unfold C; omega)
  let N := fun X => A*u X+b
  have hN : ∀ᶠ X : ℕ in atTop, N X ≤ C*X := by
    filter_upwards [hu,eventually_gt_atTop 0] with X hx hp
    unfold C N
    linarith [Nat.mul_le_mul_left A hx, Nat.le_mul_of_pos_right b hp]
  intro ε he
  let δ := ε / (4*C)
  have hd : 0 < δ := by unfold δ; positivity
  have eδ : 4*δ*C = ε := by unfold δ; field_simp
  obtain ⟨P,hM,hp,hres,hpairs⟩ := h L hl S hs A C ha ((2*C/δ+δ)/(δ*C))
  have hm : 0 < massP P := lt_trans (by positivity) hM
  have hm' := (div_lt_iff₀ (by positivity)).mp hM
  have hp' (p) (h : p ∈ P) : p.Prime ∧ b < p := by
    have := (hp p h).2
    unfold C at this
    exact ⟨(hp p h).1,by omega⟩
  let η : ℝ := 1 / ((P.card:ℝ)^2+1)
  have hη : 0 < η := by unfold η; positivity
  have hη' : (P.card:ℝ)^2*η ≤ 1 := by
    unfold η; rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]; linarith
  have hpair : ∀ᶠ X in atTop, ∀ q ∈ P, ∀ r ∈ P, q ≠ r →
      (∑ t ∈ Icc 1 (N X), col S L X (N X) t q * col S L X (N X) t r) ≤ η*X := by
    refine (eventually_all_finset _).mpr fun q hq => (eventually_all_finset _).mpr fun r hr => ?_
    by_cases e : q=r
    · filter_upwards with X; exact fun he => (he e).elim
    have hq' := hp q hq
    have hn : ∀ᶠ X in atTop, N X/q ≤ X := by
      filter_upwards [hN] with X hx
      exact (Nat.div_le_div_right (hx.trans (Nat.mul_le_mul_right X hq'.2.le))).trans
        (Nat.mul_div_cancel_left _ hq'.1.pos).le
    exact (cov hg hq'.1.pos (hp r hr).1.pos (hpairs q hq r hr e) N hn η hη).mono fun _ h _ => h
  have hpow : ∀ᶠ X : ℕ in atTop, ∀ p ∈ P, p^L ≤ X :=
    (eventually_all_finset _).mpr fun p _ => eventually_ge_atTop _
  filter_upwards [hN,hpair,hpow,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop
    (2*P.card/ε)] with X hn hh hw hx
  rw [← lane_sum S L X b (u X) ha]
  change |∑ n ∈ Icc 1 (N X), lane S L X A b n| ≤ _
  by_cases hbig : 2*P.card ≤ N X
  · have hb : (N X:ℝ) ≤ C*(X:ℝ) := by exact_mod_cast hn
    have hsq := gram_bound (fun p h => (hp p h).1) hη hh
    have hc' := (mul_le_mul_of_nonneg_right hη' (Nat.cast_nonneg (α:=ℝ) X))
    have hpt (t : ℕ) (_ : t ∈ Icc 1 (N X)) :
        |fan S P L X (N X) t| ≤ δ*(fan S P L X (N X) t)^2+1/δ := by
      apply (mul_le_mul_iff_left₀ hd).mp
      rw [add_mul,div_mul_cancel₀ _ hd.ne', ← sq_abs]
      nlinarith [sq_nonneg (δ * |fan S P L X (N X) t| - 1),
        sq_nonneg (δ * |fan S P L X (N X) t|)]
    have hsum := sum_le_sum hpt
    rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel] at hsum
    apply (mul_le_mul_iff_right₀ hm).mp
    apply (amplify hp' hw hres hbig hd).trans
    have h₁ := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 3*δ*massP P+2/δ)
    have h₂ := mul_le_mul_of_nonneg_right hm'.le (Nat.cast_nonneg (α:=ℝ) X)
    have h₃ := mul_le_mul_of_nonneg_left (hsq.trans (show _ ≤ massP P * N X + X by linarith)) hd.le
    rw [← eδ]
    simp only [div_eq_mul_inv] at h₁ h₂ hsum ⊢
    linarith only [h₁,h₂,h₃,hsum]
  · have h' := sum_le_card_nsmul (Icc 1 (N X)) (fun n => |lane S L X A b n|) 1
      (fun _ _ => lane_unit ..)
    rw [nsmul_eq_mul,mul_one,Nat.card_Icc,Nat.add_sub_cancel] at h'
    apply (abs_sum_le_sum_abs ..).trans
    apply h'.trans
    have hb : (N X:ℝ) ≤ 2*P.card := by exact_mod_cast (le_of_not_ge hbig)
    linarith [(div_le_iff₀ he).mp hx]
end Twin
#print axioms Twin.collapse
end RosetteSieve
end
end

/-! ## Induct -/
section
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace RosetteSieve
namespace Twin
theorem one {L : ℕ} (hl : 2 ≤ L) {a : ℕ} (ha : 0 < a) (b : ℕ) (u : ℕ → ℕ)
    (hu : ∀ᶠ X in atTop, u X ≤ 2*X) :
    Small (fun X => (∑ n ∈ Icc 1 (u X), smooth L X (a*n+b)) - (u X:ℝ)*rho L X) := by
  have hh := single_site (s:={(0:ℕ)}) (a:=fun _ => a) (b:=fun _ => b)
    (by omega : 0 < L) (fun _ _ => ha) (by simp) (fun _ => 1) u hu
  apply (small_iff _).mpr
  simpa only [discrepancy,test,prod_singleton,card_singleton,Nat.card_Icc,
    Nat.add_sub_cancel,pow_one] using hh

theorem induction_step {S : Finset ℕ} {L : ℕ} (h : TwinUpper) (hl : 2 ≤ L)
    (hs : ∀ h ∈ S, 0 < h) (hg : Good S L) : Good (insert 0 S) L := by
  intro a b ha u hu ε he
  have hz : 0 ∉ S := fun h => Nat.lt_irrefl _ (hs _ h)
  have eq (X : ℕ) : rows (insert 0 S) L X a b (u X) =
      (∑ t ∈ Icc 1 (u X), smooth L X (a*t+b)*err S L X (a*t+b)) +
      base S L X * ((∑ t ∈ Icc 1 (u X), smooth L X (a*t+b)) - (u X:ℝ)*rho L X) := by
    have e (t : ℕ) : word (insert 0 S) L X t = smooth L X t * word S L X t := by
      simp [word,prod_insert hz]
    rw [rows]
    simp_rw [e,err,mul_sub,sum_sub_distrib,← sum_mul,base,card_insert_of_notMem hz,pow_succ]
    ring
  filter_upwards [collapse h hl hs hg a b ha u hu _ (half_pos he),
    one hl ha b u hu _ (half_pos he)] with X h₁ h₂
  rw [eq]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_of_nonneg (base_range S L X).1]
  exact (add_le_add h₁ ((mul_le_of_le_one_left (abs_nonneg _) (base_range S L X).2).trans
    h₂)).trans_eq (by ring)

theorem progression {L : ℕ} (h : TwinUpper) (hl : 2 ≤ L) (S : Finset ℕ) :
    Good S L := by
  suffices h' : ∀ n, ∀ T : Finset ℕ, T.card ≤ n → Good T L from h' _ S le_rfl
  intro n
  induction n with
  | zero =>
    intro T ht a b ha u hu ε he
    have hz := card_eq_zero.mp (Nat.eq_zero_of_le_zero ht)
    filter_upwards with X
    simp [hz,rows,word,base]; positivity
  | succ n ih =>
    intro T ht
    by_cases hT : T.Nonempty
    · let m := T.min' hT
      have hm : m ∈ T := T.min'_mem hT
      let R := T.erase m
      let U := R.image (fun z => z-m)
      have hmin (i : ℕ) (hi : i ∈ R) : m < i := lt_of_le_of_ne
        (T.min'_le i (mem_erase.mp hi).2) (Ne.symm (mem_erase.mp hi).1)
      have hsub : Set.InjOn (fun z => z-m) (R : Set ℕ) := by
        intro i hi j hj he
        have := hmin _ hi; have := hmin _ hj
        dsimp only at he; omega
      have hpos (x) (hx : x ∈ U) : 0 < x := by
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
        exact Nat.sub_pos_of_lt (hmin _ hi)
      have he : U.card+1 = T.card :=
        congrArg (·+1) (card_image_of_injOn hsub) |>.trans (card_erase_add_one hm)
      have h₀ := induction_step h hl hpos (ih U (by omega))
      intro a b ha u hu
      have ew (X t : ℕ) : word T L X t = word (insert 0 U) L X (t+m) := by
        unfold word
        rw [prod_insert (by exact fun hh => Nat.lt_irrefl _ (hpos 0 hh) : 0 ∉ U), Nat.add_zero,
          ← prod_erase_mul T _ hm, mul_comm]
        congr 1
        unfold U
        rw [prod_image hsub]
        exact prod_congr rfl fun i hi => by rw [show t+m+(i-m)=t+i by have := hmin i hi; omega]
      have eq (X) : rows T L X a b (u X) = rows (insert 0 U) L X a (b+m) (u X) := by
        unfold rows base
        simp_rw [ew, Nat.add_assoc, card_insert_of_notMem
          (show 0 ∉ U from fun hh => Nat.lt_irrefl _ (hpos 0 hh)),he]
      simp_rw [eq]
      exact h₀ _ _ ha u hu
    · rw [not_nonempty_iff_eq_empty.mp hT]
      exact ih ∅ (by simp)
end Twin
#print axioms Twin.progression
end RosetteSieve
end
end

/-! ## Finish -/
section
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace RosetteSieve
namespace Twin
open OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R1_H2_R2_H2_R1_H2_R2

lemma prefix_law {L : ℕ} (h : TwinUpper) (hl : 2 ≤ L) {ι : Type} {s : Finset ι}
    {a b : ι → ℕ} (ha : ∀ i ∈ s, 0 < a i)
    (hab : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → a i*b j ≠ a j*b i)
    (u : ℕ → ℕ) (hu : ∀ᶠ X in atTop, u X ≤ 2*X) :
    Small (fun X => discrepancy s a b L X 1 (u X)) := by
  let A := ∏ i ∈ s, a i
  let k := fun i => A/a i
  let r := fun i => k i * b i
  have hp : 0 < A := prod_pos ha
  have hk {i} (hi : i ∈ s) : k i * a i = A := Nat.div_mul_cancel (dvd_prod_of_mem a hi)
  have hk' {i} (hi : i ∈ s) : 0 < k i :=
    Nat.pos_of_mul_pos_right ((hk hi).symm ▸ hp : 0 < k i * a i)
  have hr : Set.InjOn r (s:Set ι) := by
    intro i hi j hj he
    by_contra hne
    apply hab i hi j hj hne
    apply Nat.eq_of_mul_eq_mul_left hp
    calc
      A * (a i * b j) = (a i*a j) * r j := by rw [← hk hj]; unfold r; ring
      _ = (a i*a j) * r i := by rw [he]
      _ = A * (a j * b i) := by rw [← hk hi]; unfold r; ring
  intro ε he
  filter_upwards [eventually_ge_atTop (A^L),
    progression h hl (s.image r) A 0 hp u hu ε he] with X hX hx
  have eq (n : ℕ) : test s a b L X n = word (s.image r) L X (A*n+0) := by
    rw [test,word,prod_image hr,Nat.add_zero]
    refine prod_congr rfl fun i hi => ?_
    have hle : k i ≤ A := Nat.div_le_self _ _
    rw [← preserve (hk' hi) ((Nat.pow_le_pow_left hle L).trans hX) (a i*n+b i),
      Nat.mul_add,← Nat.mul_assoc,hk hi]
  simp only [rows,base,card_image_of_injOn hr] at hx
  simpa only [discrepancy,eq,Nat.card_Icc,Nat.add_sub_cancel] using hx

lemma diff_windows {ι : Type} (s : Finset ι) (a b : ι → ℕ) (L X l u : ℕ) :
    discrepancy s a b L X (max 1 l) u =
      discrepancy s a b L X 1 u - discrepancy s a b L X 1 (min u (l-1)) := by
  have eq : Icc 1 u = Icc (max 1 l) u ∪ Icc 1 (min u (l-1)) := by
    ext; simp only [mem_union,mem_Icc]; omega
  have hd : Disjoint (Icc (max 1 l) u) (Icc 1 (min u (l-1))) := by
    rw [disjoint_left]
    intro i hi hj
    simp only [mem_Icc] at hi hj; omega
  unfold discrepancy
  rw [eq,sum_union hd,card_union_of_disjoint hd,Nat.cast_add]; ring

theorem solve (h : TwinUpper) : H1 := by
  intro L hl f ι s a b ha hab lo hi hu
  change Tendsto (fun X => discrepancy s a b L X (lo X) (hi X)/(X:ℝ)) atTop (𝓝 0)
  apply (small_iff _).mp
  intro ε he
  have ht : 0 < ε/3 := by positivity
  let v := fun X => min (hi X) (lo X-1)
  filter_upwards [prefix_law h hl ha hab hi hu _ ht, prefix_law h hl ha hab v
    (hu.mono fun X hx => le_trans (min_le_left ..) hx) _ ht,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (6/ε)] with X h₁ h₂ hx
  have hh := abs_sub_abs_le_abs_sub (discrepancy s a b L X (lo X) (hi X))
    (discrepancy s a b L X (max 1 (lo X)) (hi X))
  have hb := hh.trans (zero_cost ..)
  rw [diff_windows] at hb
  change |discrepancy s a b L X 1 (v X)| ≤ _ at h₂
  unfold v at h₂
  linarith [(div_le_iff₀ he).mp hx,abs_sub (discrepancy s a b L X 1 (hi X))
    (discrepancy s a b L X 1 (min (hi X) (lo X-1)))]

theorem long (h : TwinUpper) : LongWheelLaw := h1_iff.mp (solve h)
end Twin
#print axioms Twin.long
end RosetteSieve
end
end

/-! ## Converse -/
section
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace RosetteSieve
namespace Twin
open Core396 OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R1_H2_R2_H2_R1_H2_R2

theorem reservoir (A B : ℕ) (ha : 0 < A) (R : ℝ) :
    ∃ P : Finset ℕ, R < massP P ∧ (∀ q ∈ P, q.Prime ∧ B < q) ∧
      ∀ q ∈ P, ∀ r ∈ P, q%A = r%A := by
  obtain ⟨b,_,h⟩ := mass_large B (A*R)
  let T := primes (B^6) (b^6)
  have he : ∑ a ∈ range A, massP (T.filter (fun p => p%A=a)) = massP T :=
    sum_fiberwise_of_maps_to (fun p _ => mem_range.mpr (Nat.mod_lt p ha)) _
  have hs : ∃ a ∈ range A, R < massP (T.filter (fun p => p%A=a)) := by
    by_contra! hn
    have hh := sum_le_sum hn
    rw [he,sum_const,nsmul_eq_mul,card_range] at hh
    exact h.not_ge hh
  obtain ⟨a,_,hm⟩ := hs
  refine ⟨_,hm,?_,?_⟩
  · intro q hq
    obtain ⟨hh,hp⟩ := mem_filter.mp (mem_filter.mp hq).1
    exact ⟨hp,(Nat.le_self_pow (by decide : 6 ≠ 0) B).trans_lt (mem_Ioc.mp hh).1⟩
  · exact fun q hq r hr => (mem_filter.mp hq).2.trans (mem_filter.mp hr).2.symm

lemma twin_law (h : H1) {S : Finset ℕ} (hs : ∀ i ∈ S, 0 < i) {L q r : ℕ}
    (hl : 2 ≤ L) (hp : q.Prime) (hp' : r.Prime) (hn : q ≠ r)
    (hq : ∀ i ∈ S, i < q) (hr : ∀ i ∈ S, i < r)
    (u : ℕ → ℕ) (hu : ∀ᶠ X in atTop, u X ≤ X) :
    Small (fun X => pairEx S L X q r (u X)) := by
  let I := ({q,r}:Finset ℕ) ×ˢ S
  have ha (x : ℕ × ℕ) (hx : x ∈ I) : x.1.Prime ∧ ∀ i ∈ S, i < x.1 := by
    have hm : x.1=q ∨ x.1=r := by simpa using (mem_product.mp hx).1
    rcases hm with e|e
    · rw [e]; exact ⟨hp,hq⟩
    · rw [e]; exact ⟨hp',hr⟩
  have sep (x : ℕ × ℕ) (hx : x ∈ I) (y : ℕ × ℕ) (hy : y ∈ I) (hne : x ≠ y)
      (e : x.1*y.2 = y.1*x.2) : False := by
    obtain ⟨h₁,h₂⟩ := ha x hx
    have hh := (mem_product.mp hx).2
    have hd : x.1 ∣ y.1*x.2 := by rw [← e]; exact dvd_mul_right _ _
    have hdiv := (h₁.dvd_mul.mp hd).resolve_right (fun h =>
      (h₂ x.2 hh).not_ge (Nat.le_of_dvd (hs _ hh) h))
    have hf := (Nat.prime_dvd_prime_iff_eq h₁ (ha y hy).1).mp hdiv
    rw [← hf] at e
    exact hne (Prod.ext hf (Nat.eq_of_mul_eq_mul_left h₁.pos e).symm)
  have ht := h L hl (ℕ × ℕ) I Prod.fst Prod.snd (fun x hx => (ha x hx).1.pos)
    sep (fun _ => 1) u (hu.mono fun X hx => by omega)
  apply (small_iff _).mpr
  change Tendsto (fun X => discrepancy I Prod.fst Prod.snd L X 1 (u X)/X) atTop (𝓝 0) at ht
  simpa only [discrepancy,I,test,prod_product,prod_pair hn,Nat.card_Icc,Nat.add_sub_cancel,
    card_product,card_insert_of_notMem (show q ∉ ({r}:Finset ℕ) by simp [hn]),card_singleton,
    show 1+1= (2:ℕ) by rfl,Nat.mul_comm 2 S.card,pow_mul, pairEx,word,base] using ht

theorem equivalence : LongWheelLaw ↔ TwinUpper := by
  refine ⟨?_,long⟩
  intro law L hl S hs A B ha R
  obtain ⟨P,hm,hp,hc⟩ := reservoir A (max B (S.sup id)) ha R
  have hq (q : ℕ) (hq : q ∈ P) (i : ℕ) (hi : i ∈ S) : i < q :=
    ((le_sup (f:=id) hi).trans (le_max_right ..)).trans_lt (hp q hq).2
  refine ⟨P,hm,fun p h => ⟨(hp _ h).1,(le_max_left ..).trans_lt (hp _ h).2⟩,hc,?_⟩
  intro q h₁ r h₂ hne u hu ε he
  exact (twin_law (h1_iff.mpr law) hs hl (hp q h₁).1 (hp r h₂).1 hne
    (hq _ h₁) (hq _ h₂) u hu ε he).mono fun X h => (le_abs_self _).trans h
end Twin
#print axioms Twin.equivalence
end RosetteSieve
end
end

/-! ## Shear -/
section
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace RosetteSieve
namespace Twin

lemma move_bound (g : ℕ → ℝ) (h : ∀ n, 0 ≤ g n ∧ g n ≤ 1) (u v : ℕ) :
    |(∑ n ∈ Icc 1 u, g (n+v)) - ∑ n ∈ Icc 1 u, g n| ≤ v := by
  simp only [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  let f := fun n => g (1+n)
  have he := (sum_range_add f v u).symm.trans
    ((congrArg (fun m => ∑ n ∈ range m, f n) (Nat.add_comm v u)).trans (sum_range_add f u v))
  have hh (b : ℕ) : 0 ≤ ∑ n ∈ range v, f (b+n) ∧ (∑ n ∈ range v, f (b+n)) ≤ v := by
    refine ⟨sum_nonneg fun _ _ => (h _).1,?_⟩
    simpa using sum_le_sum (s:=range v) (fun n _ => (h (1+(b+n))).2)
  have hh' := hh 0
  simp only [zero_add] at hh'
  have hz : ∑ k ∈ range u, g (1+k+v) = ∑ k ∈ range u, f (v+k) :=
    sum_congr rfl fun k _ => by unfold f; rw [show 1+k+v=1+(v+k) by omega]
  rw [hz,abs_le]
  change -(v:ℝ) ≤ (∑ k ∈ range u, f (v+k)) - ∑ k ∈ range u, f k ∧ _
  have hu := hh u
  unfold f at *
  constructor <;> linarith

def line (q r h v : ℕ) : Fin 2 → ℕ := ![q*v+h,r*v+h]
def joint (L X q r h u v : ℕ) := discrepancy univ ![q,r] (line q r h v) L X 1 u

lemma common_move (L X q r h u v : ℕ) :
    |joint L X q r h u v - pairEx {h} L X q r u| ≤ v := by
  let f := fun n => smooth L X (q*n+h) * smooth L X (r*n+h)
  have hf (n) : 0 ≤ f n ∧ f n ≤ 1 := by
    unfold f smooth; split_ifs <;> norm_num
  have he (n) : test univ ![q,r] (line q r h v) L X n = f (n+v) := by
    simp [test,line,Fin.prod_univ_two,f,Nat.mul_add,Nat.add_assoc]
  simp only [joint,discrepancy,he,Nat.card_Icc,Nat.add_sub_cancel,card_univ,Fintype.card_fin,
    pairEx,base,card_singleton,pow_one,word,prod_singleton,sub_sub_sub_cancel_right]
  exact move_bound f hf u v

lemma inject_line {q r h h' v v' : ℕ} (hne : q ≠ r)
    (e : line q r h v = line q r h' v') : h = h' ∧ v = v' := by
  have ea := congrFun e 0
  have eb := congrFun e 1
  simp [line] at ea eb
  have hv : v = v' := by
    by_contra h
    rcases lt_or_gt_of_ne hne with h₁|h₁ <;> rcases lt_or_gt_of_ne h with h₂|h₂ <;>
      nlinarith
  subst v'
  exact ⟨by omega,rfl⟩
end Twin
#print axioms Twin.common_move
end RosetteSieve
end
end

/-! ## Typical -/
section
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace RosetteSieve
namespace Twin

def misses (L X q r u H : ℕ) (δ : ℝ) :=
  (range H).filter fun h => δ*X ≤ |pairEx {h} L X q r u|

lemma spread {L X q r u H V : ℕ} (hne : q ≠ r)
    (hu : H+max q r*V ≤ X) {δ : ℝ} (hv : (V:ℝ) ≤ δ/2*X) :
    #(misses L X q r u H δ) * (V+1) ≤
    #{b : Fin 2 → Fin X | δ/2*X ≤ |discrepancy univ ![q,r] (fun i => (b i).val) L X 1 u|} := by
  let D := (misses L X q r u H δ) ×ˢ range (V+1)
  have hl (w : ℕ × ℕ) (hw : w ∈ D) (i : Fin 2) : line q r w.1 w.2 i < X := by
    obtain ⟨hh,hv'⟩ := mem_product.mp hw
    have h₁ := mem_range.mp (mem_filter.mp hh).1
    have h₂ := Nat.le_of_lt_succ (mem_range.mp hv')
    have hm := Nat.mul_le_mul (le_max_left q r) h₂
    have hm' := Nat.mul_le_mul (le_max_right q r) h₂
    fin_cases i <;> simp [line] <;> omega
  let code := fun w : D => fun i => (⟨line q r w.val.1 w.val.2 i,hl _ w.property i⟩ : Fin X)
  have hc : D.attach.card = #(misses L X q r u H δ) * (V+1) := by simp [D]
  rw [← hc]
  apply card_le_card_of_injOn code
  · intro w _
    obtain ⟨hh,hv'⟩ := mem_product.mp w.property
    have h₁ := (mem_filter.mp hh).2
    have h₂ : (w.val.2:ℝ) ≤ V := Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hv'))
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    change δ/2*X ≤ |joint L X q r w.val.1 u w.val.2|
    have ht := common_move L X q r w.val.1 u w.val.2
    have hab := abs_sub_abs_le_abs_sub (pairEx {w.val.1} L X q r u)
      (joint L X q r w.val.1 u w.val.2)
    rw [abs_sub_comm] at ht
    linarith
  · intro a _ b _ e
    have he : line q r a.val.1 a.val.2 = line q r b.val.1 b.val.2 := by
      ext i; exact congrArg Fin.val (congrFun e i)
    exact Subtype.ext (Prod.ext (inject_line hne he).1 (inject_line hne he).2)

theorem shared_intercept {L q r : ℕ} (hq : 0 < q) (hr : 0 < r) (hne : q ≠ r)
    {δ ε : ℝ} (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ u ≤ X, (#(misses L X q r u X δ):ℝ) ≤ ε*X := by
  let A := max q r
  have ha : 0 < A := lt_of_lt_of_le hq (le_max_left ..)
  obtain ⟨K,hK⟩ := exists_nat_gt (2/δ + 2*A/ε)
  have hk : 0 < (K:ℝ) := lt_trans (by positivity) hK
  have hk' : 0 < K := Nat.cast_pos.mp hk
  have ha' : (A:ℝ) ≤ ε/2*K := by
    have hh : 2*A/ε < (K:ℝ) := by linarith [show (0:ℝ)<2/δ by positivity]
    linarith [(div_lt_iff₀ he).mp hh]
  have hd' : (1:ℝ) ≤ δ/2*K := by
    have hh : 2/δ < (K:ℝ) := by linarith [show (0:ℝ)<2*A/ε by positivity]
    linarith [(div_lt_iff₀ hd).mp hh]
  filter_upwards [almost_affine L A 2 (half_pos hd) (show 0 < ε/2/(K:ℝ) by positivity),
    eventually_gt_atTop 0] with X ht hX
  intro u hu
  let V := X/K
  let H := X-A*V
  have hv : (K:ℝ)*V ≤ X := by exact_mod_cast Nat.mul_div_le X K
  have h₁ : (V:ℝ) ≤ δ/2*X := by
    linarith [mul_le_mul_of_nonneg_left hv (half_pos hd).le,
      mul_le_mul_of_nonneg_right hd' (Nat.cast_nonneg (α:=ℝ) V)]
  have hb : (A:ℝ)*V ≤ ε/2*X := by
    linarith [mul_le_mul_of_nonneg_left hv (half_pos he).le,
      mul_le_mul_of_nonneg_right ha' (Nat.cast_nonneg (α:=ℝ) V)]
  have hi : (#(misses L X q r u H δ):ℝ) ≤ ε/2*X := by
    by_cases h : X < A*V
    · have hz : H=0 := Nat.sub_eq_zero_of_le h.le
      simp [hz,misses]; positivity
    have hs := spread (L:=L) (u:=u) hne (H:=H)
      (by change X-A*V+A*V ≤ X; omega) h₁
    have hg (i : Fin 2) : 0 < ![q,r] i ∧ ![q,r] i ≤ A := by
      fin_cases i <;> simp [A,hq,hr]
    have hh := (Nat.cast_le (α:=ℝ) |>.mpr hs).trans (ht _ hg 1 u (by omega))
    rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,div_mul_eq_mul_div,le_div_iff₀ hk] at hh
    have hx : (X:ℝ) < K*((V:ℝ)+1) := by exact_mod_cast Nat.lt_mul_div_succ X hk'
    apply (mul_le_mul_iff_left₀ (show 0 < (X:ℝ) by positivity)).mp
    linarith [mul_le_mul_of_nonneg_left hx.le (Nat.cast_nonneg (α:=ℝ) #(misses L X q r u H δ))]
  have hw : misses L X q r u X δ ⊆ misses L X q r u H δ ∪ Ico H X := by
    intro h hm
    obtain ⟨hh,ht⟩ := mem_filter.mp hm
    by_cases hc : h < H
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr hc,ht⟩)
    · exact mem_union_right _ (mem_Ico.mpr ⟨by omega,mem_range.mp hh⟩)
  have hh := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hw).trans (card_union_le _ _))
  rw [Nat.cast_add,Nat.card_Ico] at hh
  have ht' : ((X-H:ℕ):ℝ) ≤ (A:ℝ)*V := by exact_mod_cast (show X-H ≤ A*V by unfold H; omega)
  linarith
end Twin
#print axioms Twin.shared_intercept
end RosetteSieve
end
end

/-! ## Uniform -/
section
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace RosetteSieve
namespace Twin
def exceptions (L X q r : ℕ) (δ : ℝ) :=
  (range X).filter fun h => ∃ u ≤ X, δ*X ≤ |pairEx {h} L X q r u|

lemma change_end (L X q r h : ℕ) {a b : ℕ} (hab : a ≤ b) :
    |pairEx {h} L X q r b - pairEx {h} L X q r a| ≤ ((b-a:ℕ):ℝ) := by
  let f := fun t => word {h} L X (q*t) * word {h} L X (r*t)
  let c := base {h} L X ^ 2
  have hc : c ≤ 1 := pow_le_one₀ (base_range ..).1 (base_range ..).2
  have hp : 0 ≤ c := sq_nonneg _
  have hi (t) (_ : t ∈ Ioc a b) : |f t-c| ≤ 1 := by
    unfold f
    rcases word_bin {h} L X (q*t) with he|he <;> rcases word_bin {h} L X (r*t) with hg|hg <;>
      rw [he,hg,abs_le] <;> constructor <;> linarith
  have he : pairEx {h} L X q r b - pairEx {h} L X q r a =
      ∑ t ∈ Ioc a b, (f t-c) := by
    have hs := sum_Ioc_consecutive f (Nat.zero_le a) hab
    have eq (i : ℕ) : Ioc 0 i = Icc 1 i := by ext; simp; omega
    rw [eq,eq] at hs
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.cast_sub hab]
    change (∑ t ∈ Icc 1 b, f t) - b*c - ((∑ t ∈ Icc 1 a, f t) - a*c) = _
    rw [← hs]; ring
  rw [he]
  exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum hi).trans_eq (by simp))

lemma uniform_shared {L q r : ℕ} (hq : 0 < q) (hr : 0 < r) (hne : q ≠ r)
    {δ ε : ℝ} (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, (#(exceptions L X q r δ):ℝ) ≤ ε*X := by
  obtain ⟨K,hk⟩ := exists_nat_gt (2/δ)
  have hk' : 0 < (K:ℝ) := lt_trans (by positivity) hk
  have hK : 0 < K := Nat.cast_pos.mp hk'
  let η := ε/(K:ℝ)
  have hη : 0 < η := by unfold η; positivity
  filter_upwards [shared_intercept (L:=L) hq hr hne (half_pos hd) hη] with X ht
  let w := X/K+1
  have hw : 0 < w := Nat.succ_pos _
  let S := fun a => misses L X q r (min (a*w) X) X (δ/2)
  have sub : exceptions L X q r δ ⊆ (range K).biUnion S := by
    intro h hh
    obtain ⟨h₁,u,hu,h₂⟩ := mem_filter.mp hh
    let a := u/w
    have ha : a < K := (Nat.div_lt_iff_lt_mul hw).mpr (hu.trans_lt (Nat.lt_mul_div_succ X hK))
    have hle : a*w ≤ u := Nat.div_mul_le_self _ _
    have hlo := Nat.lt_mul_div_succ u hw
    have hdiff : u-a*w ≤ X/K := by
      change u < w*(a+1) at hlo
      rw [Nat.mul_add,mul_one,Nat.mul_comm w a] at hlo
      have : w = X/K+1 := rfl
      omega
    have hdiff' : ((u-a*w:ℕ):ℝ) ≤ δ/2*X := by
      apply (Nat.cast_le.mpr hdiff).trans
      apply Nat.cast_div_le.trans
      rw [div_le_iff₀ hk']
      linarith [mul_le_mul_of_nonneg_left ((div_lt_iff₀ hd).mp hk).le (Nat.cast_nonneg (α:=ℝ) X)]
    refine mem_biUnion.mpr ⟨a,mem_range.mpr ha,mem_filter.mpr ⟨h₁,?_⟩⟩
    rw [min_eq_left (hle.trans hu)]
    linarith [change_end L X q r h hle,
      abs_sub_abs_le_abs_sub (pairEx {h} L X q r u) (pairEx {h} L X q r (a*w))]
  have hh := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card sub).trans card_biUnion_le)
  rw [Nat.cast_sum] at hh
  apply hh.trans
  apply (sum_le_sum fun a (_ : a ∈ range K) => ht _ (min_le_right (a*w) X)).trans
  rw [sum_const,nsmul_eq_mul,card_range]
  unfold η; exact le_of_eq (by field_simp)

theorem simultaneous (L : ℕ) (P : Finset ℕ) (hp : ∀ q ∈ P, 0 < q)
    {δ ε : ℝ} (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop,
      (#{h ∈ range X | ∃ q ∈ P, ∃ r ∈ P, q ≠ r ∧
        ∃ u ≤ X, δ*X ≤ |pairEx {h} L X q r u|}:ℝ) ≤ ε*X := by
  let R := (P ×ˢ P).filter fun p => p.1 ≠ p.2
  let η := ε/(R.card+1:ℝ)
  have hh : ∀ᶠ X : ℕ in atTop, ∀ p ∈ R,
      (#(exceptions L X p.1 p.2 δ):ℝ) ≤ η*X := by
    apply (eventually_all_finset R).mpr
    intro p h
    obtain ⟨h₁,hn⟩ := mem_filter.mp h
    exact uniform_shared (hp _ (mem_product.mp h₁).1) (hp _ (mem_product.mp h₁).2) hn hd
      (show 0 < η by unfold η; positivity)
  filter_upwards [hh] with X hx
  have sub : (range X).filter (fun h => ∃ q ∈ P, ∃ r ∈ P, q ≠ r ∧
        ∃ u ≤ X, δ*X ≤ |pairEx {h} L X q r u|) ⊆ R.biUnion (fun p => exceptions L X p.1 p.2 δ) := by
    intro h hh
    obtain ⟨h₀,q,hq,r,hr,hne,hw⟩ := mem_filter.mp hh
    exact mem_biUnion.mpr ⟨(q,r),mem_filter.mpr ⟨mem_product.mpr ⟨hq,hr⟩,hne⟩,mem_filter.mpr ⟨h₀,hw⟩⟩
  have hi := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card sub).trans card_biUnion_le)
  rw [Nat.cast_sum] at hi
  apply hi.trans
  apply (sum_le_sum hx).trans
  rw [sum_const,nsmul_eq_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold η; rw [← mul_div_assoc,div_le_iff₀ (by positivity)]; linarith
end Twin
#print axioms Twin.simultaneous
end RosetteSieve
end
end

/-! ## Energy -/
section
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace RosetteSieve
namespace Twin
open Core396
def energy (S P : Finset ℕ) (L X N : ℕ) :=
  ∑ t ∈ Icc 1 N, (fan S P L X N t)^2

/-- Only subquadratic growth in reciprocal mass along a choice of pools.
No term-by-term bounds for individual prime pairs are assumed. -/
def PoolLaw : Prop :=
  ∀ L : ℕ, 2 ≤ L → ∀ S : Finset ℕ, (∀ h ∈ S, 0 < h) →
  ∀ A B : ℕ, 0 < A → ∀ N : ℕ → ℕ, (∀ᶠ X in atTop, N X ≤ B*X) →
    ∀ R δ : ℝ, 0 < δ → ∃ P : Finset ℕ, R < massP P ∧
      (∀ q ∈ P, q.Prime ∧ B < q) ∧ (∀ q ∈ P, ∀ r ∈ P, q%A=r%A) ∧
      ∀ᶠ X in atTop, energy S P L X (N X) ≤ δ * (massP P)^2 * X

theorem pooled_cancel {S : Finset ℕ} {L : ℕ} (h : PoolLaw) (hl : 2 ≤ L)
    (hs : ∀ h ∈ S, 0 < h) (A b : ℕ) (ha : 0 < A)
    (u : ℕ → ℕ) (hu : ∀ᶠ X in atTop, u X ≤ 2*X) :
    Small (fun X => ∑ t ∈ Icc 1 (u X), smooth L X (A*t+b)*err S L X (A*t+b)) := by
  let C := 2*A+b
  have hc : 0 < (C:ℝ) := Nat.cast_pos.mpr (by unfold C; omega)
  let N := fun X => A*u X+b
  have hN : ∀ᶠ X : ℕ in atTop, N X ≤ C*X := by
    filter_upwards [hu,eventually_gt_atTop 0] with X hx hp
    unfold C N; linarith [Nat.mul_le_mul_left A hx,Nat.le_mul_of_pos_right b hp]
  intro ε he
  let γ := ε / (8*C)
  have hd : 0 < γ := by unfold γ; positivity
  have eδ : 8*γ*C = ε := by unfold γ; field_simp
  obtain ⟨P,hM,hp,hres,hpool⟩ := h L hl S hs A C ha N hN (1/γ^2) (ε^2/(4*C)) (by positivity)
  have hm : 0 < massP P := lt_trans (by positivity) hM
  have hm' : 1/γ ≤ γ*massP P := by
    apply (div_le_iff₀ hd).mpr
    linarith [(div_lt_iff₀ (by positivity : 0 < γ^2)).mp hM]
  have hp' (p) (h : p ∈ P) : p.Prime ∧ b < p := by
    have := (hp p h).2
    unfold C at this
    exact ⟨(hp p h).1,by omega⟩
  have hpow : ∀ᶠ X : ℕ in atTop, ∀ p ∈ P, p^L ≤ X :=
    (eventually_all_finset _).mpr fun p _ => eventually_ge_atTop _
  filter_upwards [hN,hpool,hpow,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop
    (2*P.card/ε)] with X hn hh hw hx
  rw [← lane_sum S L X b (u X) ha]
  change |∑ n ∈ Icc 1 (N X), lane S L X A b n| ≤ _
  by_cases hbig : 2*P.card ≤ N X
  · have hb : (N X:ℝ) ≤ C*(X:ℝ) := by exact_mod_cast hn
    have hcs : (∑ t ∈ Icc 1 (N X), |fan S P L X (N X) t|)^2 ≤ N X * energy S P L X (N X) := by
      simpa only [one_mul,one_pow,sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,mul_one,
        sq_abs,energy] using sum_mul_sq_le_sq_mul_sq (Icc 1 (N X)) (fun _ => (1:ℝ))
          (fun t => |fan S P L X (N X) t|)
    have hsqrt : (∑ t ∈ Icc 1 (N X), |fan S P L X (N X) t|) ≤ ε/2*massP P*X := by
      apply le_of_sq_le_sq _ (by positivity)
      apply hcs.trans
      apply (mul_le_mul hb hh (show 0 ≤ energy S P L X (N X) from sum_nonneg (fun _ _ => sq_nonneg _))
        (by positivity)).trans
      exact le_of_eq (by field_simp; ring)
    apply (mul_le_mul_iff_right₀ hm).mp
    apply (amplify hp' hw hres hbig hd).trans
    have ht := mul_le_mul (add_le_add le_rfl hm') hb (Nat.cast_nonneg _) 
      (show 0 ≤ γ*(2*massP P)+γ*massP P by positivity)
    apply (add_le_add ht hsqrt).trans
    rw [← eδ]
    linarith [mul_nonneg (mul_nonneg (mul_nonneg hd.le hc.le) hm.le) (Nat.cast_nonneg (α:=ℝ) X)]
  · have h' := sum_le_card_nsmul (Icc 1 (N X)) (fun n => |lane S L X A b n|) 1
      (fun _ _ => lane_unit ..)
    rw [nsmul_eq_mul,mul_one,Nat.card_Icc,Nat.add_sub_cancel] at h'
    apply (abs_sum_le_sum_abs ..).trans
    apply h'.trans
    have hb : (N X:ℝ) ≤ 2*P.card := by exact_mod_cast (le_of_not_ge hbig)
    linarith [(div_le_iff₀ he).mp hx]
end Twin
#print axioms Twin.pooled_cancel
end RosetteSieve
end
end

/-! ## Bridge -/
section
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace RosetteSieve
namespace Twin
theorem pool_step {S : Finset ℕ} {L : ℕ} (h : PoolLaw) (hl : 2 ≤ L)
    (hs : ∀ h ∈ S, 0 < h) : Good (insert 0 S) L := by
  intro a b ha u hu ε he
  have hz : 0 ∉ S := fun h => Nat.lt_irrefl _ (hs _ h)
  have eq (X : ℕ) : rows (insert 0 S) L X a b (u X) =
      (∑ t ∈ Icc 1 (u X), smooth L X (a*t+b)*err S L X (a*t+b)) +
      base S L X * ((∑ t ∈ Icc 1 (u X), smooth L X (a*t+b)) - (u X:ℝ)*rho L X) := by
    have e (t : ℕ) : word (insert 0 S) L X t = smooth L X t * word S L X t := by
      simp [word,prod_insert hz]
    rw [rows]
    simp_rw [e,err,mul_sub,sum_sub_distrib,← sum_mul,base,card_insert_of_notMem hz,pow_succ]
    ring
  filter_upwards [pooled_cancel h hl hs a b ha u hu _ (half_pos he),
    one hl ha b u hu _ (half_pos he)] with X h₁ h₂
  rw [eq]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_of_nonneg (base_range S L X).1]
  exact (add_le_add h₁ ((mul_le_of_le_one_left (abs_nonneg _) (base_range S L X).2).trans
    h₂)).trans_eq (by ring)

theorem pool_prog {L : ℕ} (h : PoolLaw) (hl : 2 ≤ L) (S : Finset ℕ) :
    Good S L := by
  suffices h' : ∀ n, ∀ T : Finset ℕ, T.card ≤ n → Good T L from h' _ S le_rfl
  intro n
  induction n with
  | zero =>
    intro T ht a b ha u hu ε he
    have hz := card_eq_zero.mp (Nat.eq_zero_of_le_zero ht)
    filter_upwards with X
    simp [hz,rows,word,base]; positivity
  | succ n ih =>
    intro T ht
    by_cases hT : T.Nonempty
    · let m := T.min' hT
      have hm : m ∈ T := T.min'_mem hT
      let R := T.erase m
      let U := R.image (fun z => z-m)
      have hmin (i : ℕ) (hi : i ∈ R) : m < i := lt_of_le_of_ne
        (T.min'_le i (mem_erase.mp hi).2) (Ne.symm (mem_erase.mp hi).1)
      have hsub : Set.InjOn (fun z => z-m) (R : Set ℕ) := by
        intro i hi j hj he
        have := hmin _ hi; have := hmin _ hj
        dsimp only at he; omega
      have hpos (x) (hx : x ∈ U) : 0 < x := by
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
        exact Nat.sub_pos_of_lt (hmin _ hi)
      have he : U.card+1 = T.card :=
        congrArg (·+1) (card_image_of_injOn hsub) |>.trans (card_erase_add_one hm)
      have h₀ := pool_step h hl hpos
      intro a b ha u hu
      have ew (X t : ℕ) : word T L X t = word (insert 0 U) L X (t+m) := by
        unfold word
        rw [prod_insert (by exact fun hh => Nat.lt_irrefl _ (hpos 0 hh) : 0 ∉ U), Nat.add_zero,
          ← prod_erase_mul T _ hm, mul_comm]
        congr 1
        unfold U
        rw [prod_image hsub]
        exact prod_congr rfl fun i hi => by rw [show t+m+(i-m)=t+i by have := hmin i hi; omega]
      have eq (X) : rows T L X a b (u X) = rows (insert 0 U) L X a (b+m) (u X) := by
        unfold rows base
        simp_rw [ew, Nat.add_assoc, card_insert_of_notMem
          (show 0 ∉ U from fun hh => Nat.lt_irrefl _ (hpos 0 hh)),he]
      simp_rw [eq]
      exact h₀ _ _ ha u hu
    · rw [not_nonempty_iff_eq_empty.mp hT]
      exact ih ∅ (by simp)
end Twin
end RosetteSieve
end
end
section
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace RosetteSieve
namespace Twin
open OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R1_H2_R2_H2_R1_H2_R2

lemma pool_prefix {L : ℕ} (h : PoolLaw) (hl : 2 ≤ L) {ι : Type} {s : Finset ι}
    {a b : ι → ℕ} (ha : ∀ i ∈ s, 0 < a i)
    (hab : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → a i*b j ≠ a j*b i)
    (u : ℕ → ℕ) (hu : ∀ᶠ X in atTop, u X ≤ 2*X) :
    Small (fun X => discrepancy s a b L X 1 (u X)) := by
  let A := ∏ i ∈ s, a i
  let k := fun i => A/a i
  let r := fun i => k i * b i
  have hp : 0 < A := prod_pos ha
  have hk {i} (hi : i ∈ s) : k i * a i = A := Nat.div_mul_cancel (dvd_prod_of_mem a hi)
  have hk' {i} (hi : i ∈ s) : 0 < k i :=
    Nat.pos_of_mul_pos_right ((hk hi).symm ▸ hp : 0 < k i * a i)
  have hr : Set.InjOn r (s:Set ι) := by
    intro i hi j hj he
    by_contra hne
    apply hab i hi j hj hne
    apply Nat.eq_of_mul_eq_mul_left hp
    calc
      A * (a i * b j) = (a i*a j) * r j := by rw [← hk hj]; unfold r; ring
      _ = (a i*a j) * r i := by rw [he]
      _ = A * (a j * b i) := by rw [← hk hi]; unfold r; ring
  intro ε he
  filter_upwards [eventually_ge_atTop (A^L),
    pool_prog h hl (s.image r) A 0 hp u hu ε he] with X hX hx
  have eq (n : ℕ) : test s a b L X n = word (s.image r) L X (A*n+0) := by
    rw [test,word,prod_image hr,Nat.add_zero]
    refine prod_congr rfl fun i hi => ?_
    have hle : k i ≤ A := Nat.div_le_self _ _
    rw [← preserve (hk' hi) ((Nat.pow_le_pow_left hle L).trans hX) (a i*n+b i),
      Nat.mul_add,← Nat.mul_assoc,hk hi]
  simp only [rows,base,card_image_of_injOn hr] at hx
  simpa only [discrepancy,eq,Nat.card_Icc,Nat.add_sub_cancel] using hx

theorem pool_solve (h : PoolLaw) : H1 := by
  intro L hl f ι s a b ha hab lo hi hu
  change Tendsto (fun X => discrepancy s a b L X (lo X) (hi X)/(X:ℝ)) atTop (𝓝 0)
  apply (small_iff _).mp
  intro ε he
  have ht : 0 < ε/3 := by positivity
  let v := fun X => min (hi X) (lo X-1)
  filter_upwards [pool_prefix h hl ha hab hi hu _ ht, pool_prefix h hl ha hab v
    (hu.mono fun X hx => le_trans (min_le_left ..) hx) _ ht,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (6/ε)] with X h₁ h₂ hx
  have hh := abs_sub_abs_le_abs_sub (discrepancy s a b L X (lo X) (hi X))
    (discrepancy s a b L X (max 1 (lo X)) (hi X))
  have hb := hh.trans (zero_cost ..)
  rw [diff_windows] at hb
  change |discrepancy s a b L X 1 (v X)| ≤ _ at h₂
  unfold v at h₂
  linarith [(div_le_iff₀ he).mp hx,abs_sub (discrepancy s a b L X 1 (hi X))
    (discrepancy s a b L X 1 (min (hi X) (lo X-1)))]

theorem pool_long (h : PoolLaw) : LongWheelLaw := h1_iff.mp (pool_solve h)
end Twin
#print axioms Twin.pool_long
end RosetteSieve
end
end

/-! ## Nec -/
section
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace RosetteSieve
namespace Twin
open Core396
theorem pool_equivalence : LongWheelLaw ↔ PoolLaw := by
  refine ⟨?_,pool_long⟩
  intro law L hl S hs A B ha N hN R δ hd
  have h := equivalence.mp law
  have hg := progression h hl S
  obtain ⟨P,hM,hp,hres,hpairs⟩ := h L hl S hs A B ha (max R (((B:ℝ)+1)/δ+1))
  have he := (le_max_right ..).trans_lt hM
  have hm : 1 < massP P := by linarith [show (0:ℝ) < (B+1:ℝ)/δ by positivity]
  refine ⟨P,(le_max_left ..).trans_lt hM,hp,hres,?_⟩
  let η : ℝ := 1 / ((P.card:ℝ)^2+1)
  have hη : 0 < η := by unfold η; positivity
  have hη' : (P.card:ℝ)^2*η ≤ 1 := by
    unfold η; rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]; linarith
  have hpair : ∀ᶠ X in atTop, ∀ q ∈ P, ∀ r ∈ P, q ≠ r →
      (∑ t ∈ Icc 1 (N X), col S L X (N X) t q * col S L X (N X) t r) ≤ η*X := by
    refine (eventually_all_finset _).mpr fun q hq => (eventually_all_finset _).mpr fun r hr => ?_
    by_cases e : q=r
    · filter_upwards with X; exact fun he => (he e).elim
    have hq' := hp q hq
    have hn : ∀ᶠ X in atTop, N X/q ≤ X := by
      filter_upwards [hN] with X hx
      exact (Nat.div_le_div_right (hx.trans (Nat.mul_le_mul_right X hq'.2.le))).trans
        (Nat.mul_div_cancel_left _ hq'.1.pos).le
    exact (cov hg hq'.1.pos (hp r hr).1.pos (hpairs q hq r hr e) N hn η hη).mono fun _ h _ => h
  filter_upwards [hN,hpair] with X hn hh
  have hb : (N X:ℝ) ≤ B*(X:ℝ) := by exact_mod_cast hn
  have hm' : (B+1:ℝ) ≤ massP P*δ :=
    (div_le_iff₀ hd).mp (by linarith)
  apply (gram_bound (fun p h => (hp p h).1) hη hh).trans
  have h₁ := mul_le_mul_of_nonneg_left hm' (show 0 ≤ massP P by linarith)
  have h₂ := mul_le_mul_of_nonneg_left hb (show 0 ≤ massP P by linarith)
  linarith [mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α:=ℝ) X),
    mul_le_mul_of_nonneg_right hη' (Nat.cast_nonneg (α:=ℝ) X),
    mul_le_mul_of_nonneg_right hm.le (Nat.cast_nonneg (α:=ℝ) X)]
end Twin
#print axioms Twin.pool_equivalence
end RosetteSieve
end
end

/-! ## Wide -/
section
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace RosetteSieve
open ZMod
theorem wide (L A D : ℕ) {δ ε : ℝ} (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ a l u : ℕ, 0 < a → a ≤ A → 1 ≤ l → u ≤ 2*X →
    ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
    (#{b : Fin (D*X) | δ*X ≤ |mixed L X a b.val l u g|}:ℝ) ≤ ε*X := by
  let C := 2*A+D+1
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
  apply card_le_card_of_injOn (fun b : Fin (D*X) => (b.val:ZMod (C*X)))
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
    have hh : D*X ≤ C*X := Nat.mul_le_mul_right X (by unfold C; omega)
    exact Fin.ext (by simpa only [val_natCast,Nat.mod_eq_of_lt (i.isLt.trans_le hh),
      Nat.mod_eq_of_lt (j.isLt.trans_le hh)] using e)
#print axioms wide
end RosetteSieve
end
end

/-! ## Mixed -/
section
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace RosetteSieve
namespace Twin
def errAt (L X q r t : ℕ) (g : ℕ → ℝ) :=
  mixed L X 1 (q*t) 1 X (fun n => g (n+r*t))
def spike (L X q r : ℕ) (g : ℕ → ℝ) (δ : ℝ) :=
  (Icc 1 X).filter fun t => δ*X ≤ |errAt L X q r t g|

lemma hop (L X q r t v : ℕ) (g : ℕ → ℝ) (hg : ∀ n, |g n| ≤ 1) :
    |mixed L X 1 (q*t+v) 1 X (fun n => g (n+(r*t+v))) - errAt L X q r t g| ≤ 4*v := by
  let f := fun n => (smooth L X (n+q*t)-rho L X)*g (n+r*t)
  have hf (n) : |f n| ≤ 2 := by
    unfold f; rw [abs_mul]
    apply (mul_le_of_le_one_right (abs_nonneg _) (hg _)).trans
    exact (abs_sub ..).trans (by
      have hs : |smooth L X (n+q*t)| ≤ 1 := by unfold smooth; split <;> simp
      linarith [rho_unit L X])
  have h := move_bound (fun n => (f n+2)/4) (fun n => by
    have hh := abs_le.mp (hf n)
    constructor <;> linarith) X v
  simp only [← sum_div,sum_add_distrib] at h
  rw [← sub_div,add_sub_add_right_eq_sub,abs_div] at h
  have ht := (div_le_iff₀ (by positivity : (0:ℝ) < |(4:ℝ)|)).mp h
  rw [abs_of_pos (by norm_num : (0:ℝ)<4),mul_comm] at ht
  have e (a n : ℕ) : n+(a*t+v)=n+v+a*t := by omega
  unfold errAt mixed
  simp only [e,one_mul]
  exact ht

theorem typical_row (L q r : ℕ) (hne : q ≠ r) {δ ε : ℝ} (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) → (#(spike L X q r g δ):ℝ) ≤ ε*X := by
  let D := max q r + 2
  obtain ⟨K,hk⟩ := exists_nat_gt (8/δ)
  have hk' : 0 < (K:ℝ) := lt_trans (by positivity) hk
  have hK : 0 < K := Nat.cast_pos.mp hk'
  have hD : 0 < (D:ℝ) := Nat.cast_pos.mpr (by unfold D; omega)
  let η := ε/((D:ℝ)*K)
  have hη : 0 < η := by unfold η; positivity
  filter_upwards [wide L 1 D (half_pos hd) hη,eventually_gt_atTop 0] with X hw hX g hg
  let bad := fun y : Fin (D*X) => univ.filter fun x : Fin (D*X) =>
     δ/2*X ≤ |mixed L X 1 x.val 1 X (fun n => g (n+y.val))|
  have hb (y) : (#(bad y):ℝ) ≤ η*X := hw 1 1 X Nat.one_pos le_rfl le_rfl (by omega)
    (fun n => g (n+y.val)) (fun n => hg _)
  let V := X/K
  let T := spike L X q r g δ ×ˢ range (V+1)
  have hf (w : ℕ × ℕ) (h : w ∈ T) (a : ℕ) (ha : a ≤ max q r) : a*w.1+w.2 < D*X := by
    have h₁ := (mem_Icc.mp (mem_filter.mp (mem_product.mp h).1).1).2
    have h₂ := Nat.le_of_lt_succ (mem_range.mp (mem_product.mp h).2)
    have hv : V ≤ X := Nat.div_le_self _ _
    unfold D; linarith [Nat.mul_le_mul ha h₁]
  let code := fun w : T => ((⟨r*w.val.1+w.val.2,hf _ w.property _ (le_max_right ..)⟩ : Fin (D*X)),
    (⟨q*w.val.1+w.val.2,hf _ w.property _ (le_max_left ..)⟩ : Fin (D*X)))
  let E := (univ ×ˢ univ).filter fun w : Fin (D*X) × Fin (D*X) => w.2 ∈ bad w.1
  have hin : T.attach.card ≤ E.card := by
    apply card_le_card_of_injOn code
    · intro w _
      obtain ⟨h₁,h₂⟩ := mem_product.mp w.property
      have he₁ := (mem_filter.mp h₁).2
      have he₂ : (w.val.2:ℝ) ≤ X/(K:ℝ) :=
        (Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp h₂))).trans Nat.cast_div_le
      have hu : 4*(w.val.2:ℝ) ≤ δ/2*X := by
        have ht : (X:ℝ)/K ≤ δ/8*X := by
          rw [div_le_iff₀ hk']
          linarith [mul_le_mul_of_nonneg_left ((div_lt_iff₀ hd).mp hk).le (Nat.cast_nonneg (α:=ℝ) X)]
        linarith
      refine mem_filter.mpr ⟨by simp,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
      change δ/2*X ≤ |mixed L X 1 (q*w.val.1+w.val.2) 1 X (fun n => g (n+(r*w.val.1+w.val.2)))|
      have hm := hop L X q r w.val.1 w.val.2 g hg
      rw [abs_sub_comm] at hm
      linarith [abs_sub_abs_le_abs_sub (errAt L X q r w.val.1 g)
        (mixed L X 1 (q*w.val.1+w.val.2) 1 X (fun n => g (n+(r*w.val.1+w.val.2))))]
    · intro a _ b _ e
      have h₁ : r*a.val.1+a.val.2=r*b.val.1+b.val.2 := congrArg Fin.val (congrArg Prod.fst e)
      have h₂ : q*a.val.1+a.val.2=q*b.val.1+b.val.2 := congrArg Fin.val (congrArg Prod.snd e)
      have hh : line q r a.val.2 a.val.1 = line q r b.val.2 b.val.1 := by
        ext i; fin_cases i <;> simp [line,h₁,h₂]
      exact Subtype.ext (Prod.ext (inject_line hne hh).2 (inject_line hne hh).1)
  have hh : E.card = ∑ y, #(bad y) := by
    unfold E; rw [card_filter,sum_product]; simp
  rw [card_attach,card_product,card_range,hh] at hin
  have ht := Nat.cast_le (α:=ℝ) |>.mpr hin
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sum] at ht
  have hs := ht.trans (sum_le_sum fun y _ => hb y)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul] at hs
  apply (mul_le_mul_iff_left₀ (show 0 < (X:ℝ) by positivity)).mp
  have hlt : (X:ℝ) < K*((V:ℝ)+1) := by exact_mod_cast Nat.lt_mul_div_succ X hK
  apply (mul_le_mul_of_nonneg_left hlt.le (Nat.cast_nonneg _)).trans
  have hη' : η*(D*K)=ε := div_mul_cancel₀ _ (by positivity)
  linarith [mul_le_mul_of_nonneg_right hs hk'.le, congrArg (fun z : ℝ => z*X*X) hη']
end Twin
#print axioms Twin.typical_row
end RosetteSieve
end
end

/-! ## Means -/
section
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace RosetteSieve
namespace Twin
def valAt (L X q t n : ℕ) := smooth L X (n+q*t)
def avg (X : ℕ) (f : ℕ → ℝ) := (∑ n ∈ Icc 1 X, f n)/(X:ℝ)
def m1 (L X q t : ℕ) := avg X (valAt L X q t)
def m2 (L X q r t : ℕ) := avg X (fun n => valAt L X q t n * valAt L X r t n)
lemma smooth_one (L X n : ℕ) : |smooth L X n| ≤ 1 := by unfold smooth; split <;> simp
lemma avg_unit {X : ℕ} {f : ℕ → ℝ} (h : ∀ n, |f n| ≤ 1) : |avg X f| ≤ 1 := by
  rw [avg,abs_div,Nat.abs_cast]
  apply div_le_one_of_le₀ _ (by positivity)
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun n _ => h n).trans_eq (by simp))

lemma mean_error (L q r : ℕ) (hne : q ≠ r) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
      (∑ t ∈ Icc 1 X, |errAt L X q r t g / (X:ℝ)|) ≤ ε*X := by
  filter_upwards [typical_row L q r hne (half_pos he) (show 0 < ε/4 by positivity),
    eventually_gt_atTop 0] with X hh hx g hg
  have he' (t) (ht : t ∈ Icc 1 X) : |errAt L X q r t g/(X:ℝ)| ≤
      (ε/2 + if t ∈ spike L X q r g (ε/2) then 2 else 0) := by
    rw [abs_div,Nat.abs_cast]
    split
    · have hp (n) (_ : n ∈ Icc 1 X) :
          |(smooth L X (1*n+q*t)-rho L X)*g (n+r*t)| ≤ 2 := by
        rw [abs_mul]
        apply (mul_le_of_le_one_right (abs_nonneg _) (hg _)).trans
        exact (abs_sub ..).trans (by linarith [smooth_one L X (1*n+q*t),rho_unit L X])
      have hw := (abs_sum_le_sum_abs ..).trans (sum_le_sum hp)
      rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel] at hw
      rw [div_le_iff₀ (by positivity)]; unfold errAt mixed
      linarith [mul_pos he (Nat.cast_pos.mpr hx : 0 < (X:ℝ))]
    · rename_i hn
      have h : |errAt L X q r t g| < ε/2*X :=
        lt_of_not_ge (fun h => hn (mem_filter.mpr ⟨ht,h⟩))
      rw [add_zero]; exact (div_le_iff₀ (by positivity)).mpr h.le
  apply (sum_le_sum he').trans
  have hh' : (Icc 1 X).filter (fun t => t ∈ spike L X q r g (ε/2)) = spike L X q r g (ε/2) := by
    ext; simp only [spike,mem_filter]; tauto
  rw [sum_add_distrib,← sum_filter,hh',sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    Nat.card_Icc,Nat.add_sub_cancel]
  linarith [hh g hg]

lemma first_bound (L q : ℕ) (hq : 0 < q) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, (∑ t ∈ Icc 1 X, |m1 L X q t - rho L X|) ≤ ε*X := by
  filter_upwards [mean_error L q 0 hq.ne' he,eventually_gt_atTop 0] with X h hx
  have hh := h (fun _ => 1) (by simp)
  have e (t : ℕ) : errAt L X q 0 t (fun _ => 1)/(X:ℝ) = m1 L X q t - rho L X := by
    simp only [errAt,mixed,one_mul,mul_one,sum_sub_distrib,sum_const,nsmul_eq_mul,Nat.card_Icc,
      Nat.add_sub_cancel,m1,avg,valAt,sub_div,mul_div_cancel_left₀ _ (by positivity : (X:ℝ) ≠ 0)]
  simpa only [e] using hh

lemma second_bound (L q r : ℕ) (hr : 0 < r) (hne : q ≠ r) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, (∑ t ∈ Icc 1 X, |m2 L X q r t - rho L X ^ 2|) ≤ ε*X := by
  filter_upwards [mean_error L q r hne (half_pos he),first_bound L r hr (half_pos he)]
    with X h₁ h₂
  have h := h₁ (smooth L X) (smooth_one L X)
  have he' (t : ℕ) (_ : t ∈ Icc 1 X) :
      |m2 L X q r t - rho L X^2| ≤ |errAt L X q r t (smooth L X)/(X:ℝ)| +
        |m1 L X r t - rho L X| := by
    have e : m2 L X q r t - rho L X^2 =
        errAt L X q r t (smooth L X)/(X:ℝ) + rho L X*(m1 L X r t-rho L X) := by
      simp only [m1,m2,avg,valAt,errAt,mixed,one_mul,sub_mul,sum_sub_distrib,← mul_sum]; ring
    rw [e]
    apply (abs_add_le ..).trans
    rw [abs_mul]
    exact add_le_add le_rfl (mul_le_of_le_one_left (abs_nonneg _) (rho_unit L X))
  apply (sum_le_sum he').trans
  rw [sum_add_distrib]; linarith
end Twin
#print axioms Twin.second_bound
end RosetteSieve
end
end

/-! ## Shape -/
section
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace RosetteSieve
namespace Twin

abbrev Shape (k X : ℕ) := Fin k → ↥(Icc 1 X)
def sampleWord {k X : ℕ} (v : Shape k X) (L m : ℕ) :=
  ∏ i, smooth L X ((v i).val+m)
def z {k X : ℕ} (v : Shape k X) (L m : ℕ) := sampleWord v L m - rho L X^k

lemma shape_count (k X) : Fintype.card (Shape k X) = X^k := by
  simp [Shape]

lemma tensor (k X : ℕ) (g : ℕ → ℝ) (hx : 0 < X) :
    (∑ v : Shape k X, ∏ i, g (v i).val) = (X:ℝ)^k * (avg X g)^k := by
  have e := Fintype.prod_sum (κ:=fun _ : Fin k => ↥(Icc 1 X))
    (fun (_ : Fin k) (a : ↥(Icc 1 X)) => g a.val)
  rw [← e,prod_const,card_univ,Fintype.card_fin,← mul_pow,avg,
    mul_div_cancel₀ _ (by positivity : (X:ℝ) ≠ 0)]
  exact congrArg (fun x : ℝ => x^k) (Finset.sum_finset_coe g (Icc 1 X))

def jointError (k L X q r t : ℕ) := m2 L X q r t^k - rho L X^k *
  (m1 L X q t^k + m1 L X r t^k) + (rho L X^k)^2

theorem joint_sum (k L X q r t : ℕ) (hx : 0 < X) :
    (∑ v : Shape k X, z v L (q*t) * z v L (r*t)) = (X:ℝ)^k * jointError k L X q r t := by
  have e (a : ℕ) : ∑ v : Shape k X, sampleWord v L (a*t) = (X:ℝ)^k * (m1 L X a t)^k :=
    tensor k X (valAt L X a t) hx
  have f : (∑ v : Shape k X, sampleWord v L (q*t) * sampleWord v L (r*t)) =
      (X:ℝ)^k * (m2 L X q r t)^k := by
    simp only [sampleWord,← prod_mul_distrib]
    exact tensor k X (fun n => valAt L X q t n * valAt L X r t n) hx
  simp only [z,sub_mul,mul_sub,sum_sub_distrib,← sum_mul,← mul_sum,sum_const,nsmul_eq_mul,
    card_univ,shape_count,Nat.cast_pow,f,e,jointError]
  ring

lemma power_move {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (k : ℕ) :
    |x^k-y^k| ≤ k*|x-y| := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show x^(k+1)-y^(k+1) = (x^k-y^k)*x+y^k*(x-y) by ring,Nat.cast_succ,add_mul,one_mul]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul,abs_pow y]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hx).trans ih)
      (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hy))

theorem joint_bound (k L q r : ℕ) (hq : 0 < q) (hr : 0 < r) (hne : q ≠ r)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X in atTop, (∑ t ∈ Icc 1 X, |jointError k L X q r t|) ≤ ε*X := by
  let η := ε/(3*(k+1:ℝ))
  have hp : 0 < η := by unfold η; positivity
  filter_upwards [first_bound L q hq hp,first_bound L r hr hp,
    second_bound L q r hr hne hp] with X ha hb hc
  have hu : |rho L X ^ k| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (rho_unit L X)
  have hh (t : ℕ) (_ : t ∈ Icc 1 X) :
      |jointError k L X q r t| ≤ k * (|m2 L X q r t-rho L X^2| +
        |m1 L X q t-rho L X| + |m1 L X r t-rho L X|) := by
    have h₁ (a) : |m1 L X a t| ≤ 1 := avg_unit (fun _ => smooth_one ..)
    have h₂ : |m2 L X q r t| ≤ 1 := by
      apply avg_unit
      intro n; rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (smooth_one ..)).trans (smooth_one ..)
    have h₃ : |rho L X^2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (rho_unit ..)
    have e : jointError k L X q r t = (m2 L X q r t^k-(rho L X^2)^k) -
        rho L X^k*((m1 L X q t^k-rho L X^k)+(m1 L X r t^k-rho L X^k)) := by
      unfold jointError; rw [← pow_mul, Nat.mul_comm k 2,pow_mul]; ring
    rw [e]
    apply (abs_sub ..).trans
    rw [abs_mul,add_assoc (|m2 L X q r t-rho L X^2|),mul_add,mul_add (k:ℝ) (|m1 L X q t-rho L X|)]
    exact add_le_add (power_move h₂ h₃ k)
      ((mul_le_of_le_one_left (abs_nonneg _) hu).trans ((abs_add_le ..).trans
        (add_le_add (power_move (h₁ q) (rho_unit ..) k) (power_move (h₁ r) (rho_unit ..) k))))
  apply (sum_le_sum hh).trans
  rw [← mul_sum,sum_add_distrib,sum_add_distrib]
  have ht : η * (3*(k+1:ℝ)) = ε := div_mul_cancel₀ _ (by positivity)
  apply (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hc ha) hb) (Nat.cast_nonneg _)).trans
  linarith [congrArg (fun y : ℝ => y*X) ht, mul_nonneg hp.le (Nat.cast_nonneg (α:=ℝ) X)]
end Twin
#print axioms Twin.joint_bound
end RosetteSieve
end
end

/-! ## PoolMean -/
section
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace RosetteSieve
namespace Twin
open Core396

def arm {k X : ℕ} (v : Shape k X) (L N t q : ℕ) :=
  if t ≤ N/q then z v L (q*t) else 0
def jointPower {k X : ℕ} (v : Shape k X) (L N : ℕ) (P : Finset ℕ) :=
     ∑ t ∈ Icc 1 N, (∑ q ∈ P, arm v L N t q)^2

theorem diagonal (k L X N q : ℕ) :
    ∑ t ∈ Icc 1 N, ∑ v : Shape k X, arm v L N t q * arm v L N t q ≤
      1/(q:ℝ) * N * X^k := by
  have h (t : ℕ) (_ : t ∈ Icc 1 N) :
      (∑ v : Shape k X, arm v L N t q * arm v L N t q) ≤
        if t ≤ N/q then (X:ℝ)^k else 0 := by
    split
    · rename_i ht
      have h₁ (v : Shape k X) (_ : v ∈ univ) : arm v L N t q * arm v L N t q ≤ 1 := by
        have hp : 0 ≤ rho L X := div_nonneg (sum_nonneg fun _ _ => by unfold smooth; split <;> simp)
          (by positivity)
        have hu := pow_le_one₀ (n:=k) hp ((le_abs_self _).trans (rho_unit ..))
        have h₀ := pow_nonneg hp k
        rw [arm,ite_eq_left ht,z,sampleWord]
        simp only [smooth,prod_boole]
        split <;> nlinarith
      simpa only [sum_const,card_univ,shape_count,nsmul_eq_mul,mul_one,Nat.cast_pow]
        using sum_le_sum h₁
    · rename_i ht; simp [arm,ht]
  apply (sum_le_sum h).trans
  have hf : (Icc 1 N).filter (fun t => t ≤ N/q) = Icc 1 (N/q) := by
    ext; simp only [mem_filter,mem_Icc]; have := Nat.div_le_self N q; omega
  rw [← sum_filter,hf,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,one_div,inv_mul_eq_div]
  exact mul_le_mul_of_nonneg_right Nat.cast_div_le (by positivity)

theorem pool_mean (k L B : ℕ) (P : Finset ℕ) (hp : ∀ q ∈ P, B < q)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ N ≤ B*X, (∑ v : Shape k X, jointPower v L N P) ≤
       (massP P * N + P.card * (P.card * (ε*X))) * X^k := by
  have hpair : ∀ᶠ X in atTop, ∀ q ∈ P, ∀ r ∈ P, q ≠ r →
      (∑ t ∈ Icc 1 X, |jointError k L X q r t|) ≤ ε*X := by
    refine (eventually_all_finset _).mpr fun q hq => (eventually_all_finset _).mpr fun r hr => ?_
    by_cases h : q = r
    · filter_upwards with X; exact fun hn => (hn h).elim
    exact (joint_bound k L q r (Nat.zero_lt_of_lt (hp q hq)) (Nat.zero_lt_of_lt (hp r hr)) h he).mono
      fun _ hh _ => hh
  filter_upwards [hpair,eventually_gt_atTop 0] with X hx hX N hn
  let entry := fun q r => ∑ t ∈ Icc 1 N, ∑ v : Shape k X, arm v L N t q * arm v L N t r
  have step (q : ℕ) (hq : q ∈ P) (r : ℕ) (hr : r ∈ P) :
      entry q r ≤ ((if r=q then 1/(q:ℝ)*N else 0)+ε*X)*X^k := by
    by_cases e : q=r
    · subst r
      rw [ite_eq_left rfl]
      exact (diagonal k L X N q).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (by positivity)) (by positivity))
    rw [ite_eq_right (Ne.symm e),zero_add]
    let T := (Icc 1 N).filter fun t => t ≤ N/q ∧ t ≤ N/r
    have hh : T ⊆ Icc 1 X := by
      intro t ht
      obtain ⟨ht,htq,_⟩ := mem_filter.mp ht
      have hu : N/q ≤ X := (Nat.div_le_div_right
        (hn.trans (Nat.mul_le_mul_right X (hp q hq).le))).trans
        (Nat.mul_div_cancel_left _ (Nat.zero_lt_of_lt (hp q hq))).le
      exact mem_Icc.mpr ⟨(mem_Icc.mp ht).1,htq.trans hu⟩
    have hsum : entry q r = ∑ t ∈ T, (X:ℝ)^k * jointError k L X q r t := by
      unfold entry T; rw [sum_filter]
      apply sum_congr rfl
      intro t _
      by_cases h₁ : t ≤ N/q <;> by_cases h₂ : t ≤ N/r <;>
        simp [arm,h₁,h₂,joint_sum k L X q r t hX]
    rw [hsum,← mul_sum,mul_comm (ε*X)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply le_trans _ (hx q hq r hr e)
    apply le_trans (sum_le_sum (s:=T) (fun t _ => le_abs_self (jointError k L X q r t)))
    exact sum_le_sum_of_subset_of_nonneg hh fun _ _ _ => abs_nonneg _
  have h₂ (q : ℕ) (hq : q ∈ P) : ∑ r ∈ P, entry q r ≤
      (1/(q:ℝ)*N + P.card * (ε*X))*X^k := by
    apply (sum_le_sum (step q hq)).trans
    rw [← sum_mul,sum_add_distrib]
    simp [hq]
  have eq : (∑ v : Shape k X, jointPower v L N P) = ∑ q ∈ P, ∑ r ∈ P, entry q r := by
    have h (t : ℕ) (v : Shape k X) :
        (∑ q ∈ P, arm v L N t q)^2 = ∑ q ∈ P, ∑ r ∈ P, arm v L N t q * arm v L N t r := by
      rw [sq,sum_mul]; simp_rw [mul_sum]
    unfold jointPower entry
    simp_rw [h]
    rw [sum_comm]
    simp_rw [sum_comm (s:=univ) (t:=P),sum_comm (s:=Icc 1 N) (t:=P)]
  rw [eq]
  apply (sum_le_sum h₂).trans
  rw [← sum_mul,sum_add_distrib,sum_const,nsmul_eq_mul,← sum_mul,massP]
end Twin
#print axioms Twin.pool_mean
end RosetteSieve
end
end

/-! ## Most -/
section
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace RosetteSieve
namespace Twin
open Core396
def offsetsOf {k X : ℕ} (v : Shape k X) := univ.image (fun i => (v i).val)

theorem exact_power {k X : ℕ} (v : Shape k X) (hv : Function.Injective v) (L N : ℕ)
    (P : Finset ℕ) :
    energy (offsetsOf v) P L X N = jointPower v L N P := by
  have hf : Function.Injective (fun i => (v i).val) :=
    fun i j e => hv (Subtype.ext e)
  have h (m : ℕ) : word (offsetsOf v) L X m = sampleWord v L m := by
    rw [word,offsetsOf,prod_image hf.injOn]
    exact prod_congr rfl fun i _ => by rw [Nat.add_comm m]
  have he : base (offsetsOf v) L X = rho L X ^ k := by
    rw [base,offsetsOf,card_image_of_injective _ hf,card_univ,Fintype.card_fin]
  simp only [energy,jointPower,fan,arm,col,err,h,he,z]

/-- The same fixed finite prime pool serves every endpoint at a given scale.
The exception set of shapes is allowed to depend on that endpoint. -/
theorem almost_pool (k L A B : ℕ) (ha : 0 < A) (R : ℝ) {δ ε : ℝ} (hd : 0 < δ) (he : 0 < ε) :
    ∃ P : Finset ℕ, R < massP P ∧
      (∀ q ∈ P, q.Prime ∧ B < q) ∧ (∀ q ∈ P, ∀ r ∈ P, q%A = r%A) ∧
      ∀ᶠ X : ℕ in atTop, ∀ N ≤ B*X,
       (#{v : Shape k X | Function.Injective v ∧
          δ*(massP P)^2*X < energy (offsetsOf v) P L X N}:ℝ) ≤ ε*(X:ℝ)^k := by
  obtain ⟨P,hM,hp,hr⟩ := reservoir A B ha (max R ((B+1:ℝ)/(ε*δ)+1))
  refine ⟨P,(le_max_left ..).trans_lt hM,hp,hr,?_⟩
  have hh := (le_max_right ..).trans_lt hM
  have hm : 1 < massP P := lt_of_le_of_lt (le_add_of_nonneg_left (by positivity)) hh
  have hm' : 0 < massP P := zero_lt_one.trans hm
  have hb : (B+1:ℝ) ≤ massP P*(ε*δ) := (div_le_iff₀ (by positivity)).mp (by linarith)
  let η : ℝ := 1/((P.card:ℝ)^2+1)
  have hη : 0 < η := by unfold η; positivity
  have ht : (P.card:ℝ)^2*η ≤ 1 := by
    unfold η; rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]; linarith
  filter_upwards [pool_mean k L B P (fun q h => (hp q h).2) hη,eventually_gt_atTop 0]
    with X hx hX N hn
  let S := univ.filter fun v : Shape k X => Function.Injective v ∧
          δ*(massP P)^2*X < energy (offsetsOf v) P L X N
  have h₁ : (S.card:ℝ)*(δ*(massP P)^2*X) ≤ ∑ v : Shape k X, jointPower v L N P := by
    rw [← nsmul_eq_mul,← sum_const]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ S)
      (fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _))
    apply sum_le_sum
    intro v hv
    obtain ⟨hi,he'⟩ := (mem_filter.mp hv).2
    rw [exact_power v hi] at he'; exact he'.le
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < δ*(massP P)^2*X)).mp
  apply (h₁.trans (hx _ hn)).trans
  have he₁ : massP P * N + P.card * (P.card * (η*X)) ≤ ε * (δ*(massP P)^2*X) := by
    have hh' : (N:ℝ) ≤ B*X := by exact_mod_cast hn
    linarith [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) X),
      mul_le_mul_of_nonneg_right hb (show 0 ≤ massP P * X by positivity),
      mul_le_mul_of_nonneg_left hh' hm'.le,mul_le_mul_of_nonneg_right hm.le (Nat.cast_nonneg (α:=ℝ) X)]
  exact (mul_le_mul_of_nonneg_right he₁ (by positivity : 0 ≤ (X:ℝ)^k)).trans_eq (by ring)
end Twin
#print axioms Twin.almost_pool
#print Twin.PoolLaw
#check Twin.pool_equivalence
#check Twin.almost_pool
end RosetteSieve
end
end

/-! ## Packing -/

/-! # A Number Rosette lower bound for the smooth fraction
Justin Dehorty's Number Rosette construction, developed with OpenAI Codex.
The lower bound is a consequence of an elementary disjoint packing and Mathlib's
Chebyshev estimates. The statement is intentionally only eventual in the cutoff.
Earlier smoothness lower bounds use the same general idea of taking products of
primes from a short range. This argument places the factors in disjoint ranges
so the represented integer uniquely determines them. -/

/- # Harmonic weight in a prime band
A log interval at a fixed depth is subdivided into factors of sixteen.
The only distribution inputs are Mathlib's elementary Chebyshev bounds. -/
open Filter Finset Real Chebyshev
noncomputable section
namespace RosettePacking

variable {a b c t : ℝ}

lemma two_bounds : 1/2 ≤ log 2 ∧ log 2 ≤ 1 := by
  constructor
  · linarith [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

theorem lower : ∀ᶠ x : ℝ in atTop, x/4 ≤ theta x := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).bound
    (by norm_num : (0:ℝ) < 1/32)
  filter_upwards [h,eventually_ge_atTop 16] with x h₀ hx
  have h₁ : 1 ≤ x := by linarith
  have h₂ : 0 < x := by linarith
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (log_nonneg h₁),
      abs_of_pos (rpow_pos_of_pos h₂ _),← sqrt_eq_rpow] at h₀
  have h₃ := log_le_log (by positivity : 0 < x+2) (show x+2 ≤ 2*x by linarith)
  rw [log_mul (by norm_num) h₂.ne'] at h₃
  have h₄ := mul_le_mul_of_nonneg_left h₀ (sqrt_nonneg x)
  have h₅ := mul_le_mul_of_nonneg_left two_bounds.1 (sub_nonneg.mpr h₁)
  have h₆ : √x ≤ x := by nlinarith [sq_sqrt h₂.le]
  linarith only [h₀,h₃,h₄,h₅,h₆,hx,two_bounds.2,sq_sqrt h₂.le,theta_ge' h₁]

def primesTo (b : ℝ) := (Ioc 0 ⌊exp b⌋₊).filter Nat.Prime
def ringPrimes (a b : ℝ) := primesTo b \ primesTo a
def weight (a b : ℝ) := ∑ p ∈ ringPrimes a b, log p / (p:ℝ)
def mass (a b : ℝ) := ∑ p ∈ ringPrimes a b, (p:ℝ)⁻¹

lemma mem_to {p : ℕ} : p ∈ primesTo b ↔ p.Prime ∧ log p ≤ b := by
  rw [primesTo,mem_filter,mem_Ioc,Nat.le_floor_iff (exp_pos _).le]
  refine ⟨fun h => ⟨h.2,(log_le_iff_le_exp (Nat.cast_pos.mpr h.1.1)).mpr h.1.2⟩,?_⟩
  exact fun h => ⟨⟨h.1.pos,(log_le_iff_le_exp (Nat.cast_pos.mpr h.1.pos)).mp h.2⟩,h.1⟩

lemma mem_ring {p : ℕ} : p ∈ ringPrimes a b ↔ p.Prime ∧ a < log p ∧ log p ≤ b := by
  rw [ringPrimes,Finset.mem_sdiff,mem_to,mem_to]
  constructor
  · exact fun h => ⟨h.1.1,lt_of_not_ge fun he => h.2 ⟨h.1.1,he⟩,h.1.2⟩
  exact fun h => ⟨⟨h.1,h.2.2⟩,fun he => h.2.1.not_ge he.2⟩

lemma increase (h : a ≤ b) : primesTo a ⊆ primesTo b := by
  intro p hp
  exact mem_to.mpr ⟨(mem_to.mp hp).1,(mem_to.mp hp).2.trans h⟩

lemma split (ha : a ≤ b) (hb : b ≤ c) : weight a c = weight a b + weight b c := by
  unfold weight ringPrimes
  rw [sum_sdiff_eq_sub (increase (ha.trans hb)),sum_sdiff_eq_sub (increase ha),
    sum_sdiff_eq_sub (increase hb)]
  ring

lemma weight_pos (a b : ℝ) : 0 ≤ weight a b :=
  sum_nonneg fun p _ => div_nonneg (log_natCast_nonneg p) (by positivity)

lemma shell (ha : exp (a + log 16)/4 ≤ theta (exp (a + log 16))) :
    1/8 ≤ weight a (a+log 16) := by
  let b := a + log 16
  have hab : a ≤ b := le_add_of_nonneg_right (log_nonneg (by norm_num))
  have hθ : theta (exp b) - theta (exp a) ≤ exp b * weight a b := by
    change (∑ p ∈ primesTo b, log p) - (∑ p ∈ primesTo a, log p) ≤ _
    rw [← sum_sdiff_eq_sub (increase hab), weight, mul_sum]
    refine sum_le_sum fun p hp => ?_
    obtain ⟨hpr,_,hp'⟩ := mem_ring.mp (show p ∈ ringPrimes a b from hp)
    have h₁ : 0 < (p:ℝ) := by exact_mod_cast hpr.pos
    have h₂ := (log_le_iff_le_exp h₁).mp hp'
    rw [← mul_div_assoc,le_div_iff₀ h₁,mul_comm]
    exact mul_le_mul_of_nonneg_right h₂ (log_natCast_nonneg p)
  have h4 : log 4 ≤ 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow]; norm_num; linarith [two_bounds.2]
  have hu := (theta_le_log4_mul_x (exp_pos a).le).trans
    (mul_le_mul_of_nonneg_right h4 (exp_pos a).le)
  apply le_of_mul_le_mul_left _ (exp_pos b)
  have he : exp b = exp a * 16 := by unfold b; rw [exp_add,exp_log (by norm_num)]
  change exp b / 4 ≤ theta (exp b) at ha
  change exp b * (1/8) ≤ exp b * weight a b
  linarith only [he,hu,hθ,ha]

theorem band_weight : ∃ a₀ : ℝ, 8 ≤ a₀ ∧ ∀ a t : ℝ, a₀ ≤ a → 8 ≤ t →
    t/64 ≤ weight a (a+t) := by
  obtain ⟨a₀,ha₀⟩ := eventually_atTop.1 (tendsto_exp_atTop.eventually lower)
  refine ⟨max a₀ 8,le_max_right ..,?_⟩
  intro a t ha ht
  have h16 : 0 < log 16 := log_pos (by norm_num)
  have h16' : log 16 ≤ 4 := by
    rw [show (16:ℝ)=2^4 by norm_num,log_pow]; norm_num; linarith [two_bounds.2]
  have h (n : ℕ) : (n:ℝ)/8 ≤ weight a (a+n*log 16) := by
    induction n with
    | zero => simpa using weight_pos a a
    | succ n ih =>
      have h₁ : a ≤ a+n*log 16 := by have := Nat.cast_nonneg (α:=ℝ) n; nlinarith
      have h₂ : a+n*log 16 ≤ a+n*log 16+log 16 := by linarith
      have h₃ := shell (a:=a+n*log 16)
        (ha₀ _ ((le_max_left _ _).trans (ha.trans (h₁.trans h₂))))
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,split h₁ h₂]
      linarith
  let n := ⌊t/log 16⌋₊
  have h₁ : (n:ℝ)*log 16 ≤ t := (le_div_iff₀ h16).mp (Nat.floor_le (by positivity))
  have h₂ : t < (n+1:ℝ)*log 16 := (div_lt_iff₀ h16).mp (Nat.lt_floor_add_one _)
  have h₃ := h n
  rw [split (b:=a+n*log 16) (le_add_of_nonneg_right (by positivity)) (by linarith)]
  linarith only [h₂,ht,h₃,weight_pos (a+n*log 16) (a+t),
    mul_le_mul_of_nonneg_left h16' (by positivity : 0 ≤ (n:ℝ)+1)]

lemma mass_lower (h : t/64 ≤ weight a (a+t)) (ht : 0 < t)
    {D : ℝ} (hD : 0 < D) (ha : a+t ≤ D*t) :
    1/(64*D) ≤ mass a (a+t) := by
  have hb : weight a (a+t) ≤ D*t*mass a (a+t) := by
    rw [weight,mass,mul_sum]
    refine sum_le_sum fun p hp => ?_
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right ((mem_ring.mp hp).2.2.trans ha) (by positivity)
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ ht
  linarith only [h,hb]

end RosettePacking
#print axioms RosettePacking.band_weight

end

/- # A disjoint family of product divisors

If X has logarithm (L+1)t, take L disjoint bands of primes with
logarithm strictly above t and L-th powers at most X. Choose one prime
per band. Every remaining cofactor is smaller than every chosen prime,
so the represented integer recovers all its choices uniquely.
-/
open Real Finset
noncomputable section
namespace RosettePacking

abbrev Picks {L : ℕ} (S : Fin L → Finset ℕ) := ∀ i, ↥(S i)
variable {L X : ℕ} {t : ℝ} {S : Fin L → Finset ℕ}

def block (v : Picks S) := ∏ i, (v i : ℕ)
def smooth (X L : ℕ) : Finset ℕ :=
  (Icc 1 X).filter fun m => ∀ p ∈ m.primeFactors, p^L ≤ X

structure Slots (X L : ℕ) (t : ℝ) (S : Fin L → Finset ℕ) : Prop where
  xpos : 0 < X
  length : 0 < L
  pos : 0 < t
  budget : log X = ((L:ℝ)+1)*t
  bounds : ∀ i, ∀ p ∈ S i, Nat.Prime p ∧ t < log p ∧ (L:ℝ)*log p ≤ log X
  unique : ∀ i j, ∀ p ∈ S i, p ∈ S j → i = j

lemma factor_mass (S : Fin L → Finset ℕ) :
    (∑ v : Picks S, (block v : ℝ)⁻¹) =
    ∏ i, ∑ p ∈ S i, (p:ℝ)⁻¹ := by
  have he (i : Fin L) : ∑ p ∈ S i, (p:ℝ)⁻¹ =
      ∑ p : ↥(S i), ((p:ℕ):ℝ)⁻¹ := by
    rw [← sum_attach,attach_eq_univ]
  simp_rw [he]
  rw [Fintype.prod_sum]
  simp only [block,Nat.cast_prod,prod_inv_distrib]

namespace Slots
variable (r : Slots X L t S)
include r

lemma block_pos (v : Picks S) : 0 < block v :=
  prod_pos (fun i _ => (r.bounds i _ (v i).property).1.pos)

lemma block_log (v : Picks S) :
    log (block v) = ∑ i, log (v i:ℕ) := by
  rw [block,Nat.cast_prod,log_prod (fun i _ =>
    Nat.cast_ne_zero.mpr (r.bounds i _ (v i).property).1.ne_zero)]

theorem sizes (v : Picks S) : (L:ℝ)*t ≤ log (block v) ∧ block v ≤ X := by
  have hl : 0 < (L:ℝ) := by exact_mod_cast r.length
  have hX := r.xpos
  constructor
  · rw [r.block_log]
    simpa using sum_le_sum (s:=univ) (f:=fun _ : Fin L => t)
      (fun i _ => (r.bounds i _ (v i).property).2.1.le)
  have hup : log (block v) ≤ log X := by
    apply le_of_mul_le_mul_left _ hl
    rw [r.block_log,mul_sum]
    simpa using sum_le_sum (s:=univ) (fun i _ => (r.bounds i _ (v i).property).2.2)
  exact Nat.cast_le.mp ((log_le_log_iff (Nat.cast_pos.mpr (r.block_pos v)) (by positivity)).mp hup)

lemma remaining (v : Picks S) {a : ℕ} (ha : a ∈ Icc 1 (X/block v)) :
    log a ≤ t ∧ block v * a ≤ X := by
  obtain ⟨hp,he⟩ := mem_Icc.mp ha
  have hd := r.block_pos v
  have hm : block v * a ≤ X := by
    rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp he
  have h := log_le_log (Nat.cast_pos.mpr (Nat.mul_pos hd hp)) (Nat.cast_le.mpr hm)
  rw [Nat.cast_mul,log_mul (by positivity) (by positivity)] at h
  exact ⟨by linarith only [h,(r.sizes v).1,r.budget],hm⟩

lemma identifies (v : Picks S) {a p : ℕ} (ha : a ∈ Icc 1 (X/block v))
    (hp : p.Prime) (hd : p ∣ block v*a) :
    log p ≤ t ∨ ∃ i, p = (v i:ℕ) := by
  rcases hp.dvd_mul.mp hd with hb|hb
  · obtain ⟨i,_,h⟩ := (hp.prime.dvd_finsetProd_iff (fun i => (v i:ℕ))).mp hb
    exact Or.inr ⟨i,(Nat.prime_dvd_prime_iff_eq hp (r.bounds i _ (v i).property).1).mp h⟩
  exact Or.inl ((log_le_log (Nat.cast_pos.mpr hp.pos)
    (Nat.cast_le.mpr (Nat.le_of_dvd (mem_Icc.mp ha).1 hb))).trans (r.remaining v ha).1)

theorem valid (v : Picks S) {a : ℕ} (ha : a ∈ Icc 1 (X/block v)) :
    block v * a ∈ smooth X L := by
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos (r.block_pos v) (mem_Icc.mp ha).1,
    (r.remaining v ha).2⟩,?_⟩
  intro p hp
  obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hp
  have hlog : (L:ℝ)*log p ≤ log X := by
    rcases r.identifies v ha hpr hd with h|⟨i,rfl⟩
    · linarith only [r.budget,r.pos,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) L)]
    exact (r.bounds i _ (v i).property).2.2
  rw [← log_pow] at hlog
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hpr.pos
  exact_mod_cast (log_le_log_iff (by positivity) (Nat.cast_pos.mpr r.xpos)).mp hlog

theorem decode {v u : Picks S} {a b : ℕ} (_ha : a ∈ Icc 1 (X/block v))
    (hb : b ∈ Icc 1 (X/block u)) (h : block v*a=block u*b) :
    v = u ∧ a = b := by
  have he : v = u := by
    funext i
    have hpr := r.bounds i _ (v i).property
    have hd : (v i:ℕ) ∣ block u*b := by
      rw [← h]
      exact dvd_mul_of_dvd_left (dvd_prod_of_mem (fun j => (v j:ℕ)) (mem_univ i)) _
    obtain ⟨j,hj⟩ := (r.identifies u hb hpr.1 hd).resolve_left hpr.2.1.not_ge
    have hm : (v i:ℕ) ∈ S j := hj.symm ▸ (u j).property
    obtain rfl := r.unique i j _ (v i).property hm
    exact Subtype.ext hj
  subst u
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left (r.block_pos v) h⟩

theorem count : ∑ v : Picks S, X / block v ≤ (smooth X L).card := by
  let Z := (univ : Finset (Picks S)).sigma fun v => Icc 1 (X/block v)
  let f := fun z : (Σ _ : Picks S, ℕ) => block z.1*z.2
  have hf : Set.MapsTo f (Z : Set (Σ _ : Picks S, ℕ)) (smooth X L) :=
    fun z hz => r.valid z.1 (mem_sigma.mp hz).2
  have hi : Set.InjOn f (Z : Set (Σ _ : Picks S, ℕ)) := by
    rintro ⟨v,a⟩ ha ⟨u,b⟩ hb h
    obtain ⟨rfl,rfl⟩ := r.decode (v:=v) (u:=u) (a:=a) (b:=b)
      (mem_sigma.mp ha).2 (mem_sigma.mp hb).2 h
    rfl
  have he : Z.card = ∑ v : Picks S, X/block v := by
    simp [Z,card_sigma,Nat.card_Icc]
  rw [← he]
  exact card_le_card_of_injOn f hf hi

theorem lower_fraction :
    (∏ i, ∑ p ∈ S i, (p:ℝ)⁻¹) / 2 ≤ (smooth X L).card / (X:ℝ) := by
  have hX := r.xpos
  rw [← factor_mass,div_le_div_iff₀ (by norm_num) (by positivity),sum_mul,mul_comm _ (2:ℝ)]
  have h : ((∑ v : Picks S, X/block v : ℕ):ℝ) ≤ (smooth X L).card := Nat.cast_le.mpr r.count
  rw [Nat.cast_sum] at h
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2))
  rw [mul_sum]
  refine sum_le_sum fun v _ => ?_
  have hd := r.block_pos v
  have hv : X ≤ 2*(X/block v)*block v := by
    have h₁ := Nat.mod_lt X hd
    have h₂ := Nat.mod_add_div X (block v)
    have h₃ := Nat.le_mul_of_pos_right (block v) (Nat.div_pos (r.sizes v).2 hd)
    rw [mul_assoc,Nat.mul_comm (X/block v)]; omega
  rw [inv_mul_eq_div,div_le_iff₀ (by positivity)]
  exact_mod_cast hv

end Slots
end RosettePacking
#print axioms RosettePacking.Slots.lower_fraction

end

/- # A positive proportion from elementary circle packing
The simple choice of constants is designed to require only the two
elementary Chebyshev inequalities, with no density limit or GRH input.
-/
open Real Finset Filter
noncomputable section
namespace RosettePacking
variable {L X : ℕ} {t : ℝ}

def start (t : ℝ) (i : Fin L) := ((L:ℝ)^2+(i.val:ℝ))*t
def choice (L : ℕ) (t : ℝ) (i : Fin L) := ringPrimes (start t i) (start t i+t)
def width (L : ℕ) := (L:ℝ)*(L+1)
def floorMass (L : ℕ) := 1/(64 * width L)
def positiveConstant (L : ℕ) := floorMass L ^ L / 2

lemma width_pos (hL : 0 < L) : 0 < width L := by unfold width; positivity
lemma floor_pos (hL : 0 < L) : 0 < floorMass L := by
  have h := width_pos hL
  unfold floorMass; positivity
theorem positive_const (hL : 0 < L) : 0 < positiveConstant L := by
  have h := floor_pos hL
  unfold positiveConstant; positivity

theorem band_top (ht : 0 < t) (i : Fin L) : start t i+t ≤ width L*t := by
  have hi : (i:ℕ)+1 ≤ L := i.isLt
  have hi' : (i.val:ℝ)+1 ≤ L := by exact_mod_cast hi
  unfold start width
  linarith only [mul_le_mul_of_nonneg_right hi' ht.le]

lemma ordered (ht : 0 < t) {i j : Fin L} (h : i < j) : start t i+t ≤ start t j := by
  have h₁ : (i:ℕ)+1 ≤ (j:ℕ) := h
  have h₂ : (i.val:ℝ)+1 ≤ (j.val:ℝ) := by exact_mod_cast h₁
  unfold start
  linarith only [mul_le_mul_of_nonneg_right h₂ ht.le]

theorem represent (hL : 0 < L) (hX : 0 < X) (ht : 0 < t)
    (hx : log X = ((L:ℝ)+1)*((L:ℝ)^2*t)) :
    Slots X L ((L:ℝ)^2*t) (choice L t) := by
  refine ⟨hX,hL,by positivity,hx,?_,?_⟩
  · intro i p hp
    obtain ⟨hpr,hl,hu⟩ := mem_ring.mp hp
    refine ⟨hpr,lt_of_le_of_lt ?_ hl,?_⟩
    · unfold start
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg _)) ht.le
    apply (mul_le_mul_of_nonneg_left (hu.trans (band_top ht i)) (Nat.cast_nonneg (α:=ℝ) L)).trans_eq
    rw [hx,width]; ring
  intro i j p hi hj
  obtain ⟨_,hi₁,hi₂⟩ := mem_ring.mp hi
  obtain ⟨_,hj₁,hj₂⟩ := mem_ring.mp hj
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim (hj₁.not_ge (hi₂.trans (ordered ht h)))
  · exact h
  exact False.elim (hi₁.not_ge (hj₂.trans (ordered ht h)))

lemma constant_lower {ι : Type} (s : Finset ι) {r : ℝ} {f : ι → ℝ} (hr : 0 < r)
    (hf : ∀ i, r ≤ f i) : r^s.card ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi,pow_succ',prod_insert hi]
    exact mul_le_mul (hf i) ih (by positivity) (hr.le.trans (hf i))

theorem lower_bound (hL : 0 < L) :
    ∀ᶠ X : ℕ in atTop, positiveConstant L ≤ (smooth X L).card / (X:ℝ) := by
  have h₀ : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hl := zero_lt_one.trans_le h₀
  obtain ⟨a₀,ha,hband⟩ := band_weight
  let C := (L:ℝ)^2*(L+1)
  have hC : 0 < C := by unfold C; positivity
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
      (a₀*C)] with X hX hx
  let t := log X / C
  have h₁ : a₀ ≤ t := (le_div_iff₀ hC).mpr hx
  have ht : 0 < t := by linarith
  have h₂ : log X = ((L:ℝ)+1)*((L:ℝ)^2*t) := by
    rw [show ((L:ℝ)+1)*((L:ℝ)^2*t) = C*t by unfold C; ring]
    exact (mul_div_cancel₀ _ hC.ne').symm
  have hh := (represent hL hX ht h₂).lower_fraction
  apply le_trans _ hh
  unfold positiveConstant
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine le_trans (b:=floorMass L ^ (univ : Finset (Fin L)).card) (by simp) ?_
  apply constant_lower _ (floor_pos hL)
  intro i
  have hi : a₀ ≤ start t i := by
    apply h₁.trans
    unfold start
    apply le_mul_of_one_le_left ht.le
    exact le_add_of_le_of_nonneg (one_le_pow₀ h₀) (Nat.cast_nonneg _)
  exact mass_lower (hband _ _ hi (ha.trans h₁)) ht (width_pos hL) (band_top ht i)

end RosettePacking
#print axioms RosettePacking.lower_bound

end

open Filter Finset
theorem RosettePacking.smooth_lower (L : ℕ) (hL : 0 < L) :
    ∀ᶠ X : ℕ in atTop, ((1 : ℝ)/(64*(L*(L+1:ℝ))))^L/2 ≤
      (((Icc 1 X).filter (fun m => ∀ p ∈ m.primeFactors, p^L ≤ X)).card:ℝ)/X :=
  RosettePacking.lower_bound hL

#print axioms RosettePacking.smooth_lower

/-! ## Floor -/
section
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace RosetteSieve
namespace Twin
open Core396
theorem lower_rho :
    ∀ᶠ X in atTop, RosettePacking.positiveConstant 2 ≤ rho 2 X := by
  filter_upwards [RosettePacking.lower_bound (L:=2) (by decide)] with X hx
  have h : (RosettePacking.smooth X 2).card =
      #((Icc 1 X).filter (fun m => 0 < m ∧ ∀ p ∈ m.primeFactors, p^2 ≤ X)) := by
    congr 1
    ext m
    simp only [RosettePacking.smooth,mem_filter,mem_Icc]
    have : 1 ≤ m ↔ 0 < m := Iff.rfl
    tauto
  rw [h,card_filter,Nat.cast_sum] at hx
  simpa only [rho,smooth,Nat.cast_ite,Nat.cast_one,Nat.cast_zero] using hx

theorem upper_rho : ∀ᶠ X in atTop, (1:ℝ)/256 ≤ 1-rho 2 X := by
  obtain ⟨a₀,ha₀,he⟩ := RosettePacking.band_weight
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop
      (2*a₀)] with X hx ht
  let z := log X/2
  have ha : a₀ ≤ z := by change 2*a₀ ≤ log X at ht; unfold z; linarith
  have hz : 0 < z := by linarith
  have hm := RosettePacking.mass_lower (he z z ha (ha₀.trans ha)) hz
    (by norm_num : (0:ℝ) < 2) (by linarith)
  let P := RosettePacking.ringPrimes z (z+z)
  have sub : P ⊆ Pair.vetoes X := by
    intro p hp
    obtain ⟨hpr,h₁,h₂⟩ := RosettePacking.mem_ring.mp hp
    have hp₀ := Nat.cast_pos (α:=ℝ) |>.mpr hpr.pos
    have hx₀ := Nat.cast_pos (α:=ℝ) |>.mpr hx
    have ha : (p:ℝ) ≤ X := (log_le_log_iff hp₀ hx₀).mp (by unfold z at h₂; linarith)
    have hb : (X:ℝ) < (p:ℝ)^2 := (log_lt_log_iff hx₀ (by positivity)).mp (by
      rw [log_pow]; norm_num; unfold z at h₁; linarith)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.pos,by exact_mod_cast ha⟩,hpr,by exact_mod_cast hb⟩
  have h (p) (hp : p ∈ P) : (p:ℝ)⁻¹ * X ≤ 2*((X/p:ℕ):ℝ) := by
    obtain ⟨hl,hu⟩ := mem_Icc.mp (mem_filter.mp (sub hp)).1
    have hi : X < p*(X/p+1) := Nat.lt_mul_div_succ X hl
    have hf := Nat.mul_le_mul_left p (Nat.div_pos hu hl)
    rw [inv_mul_eq_div,div_le_iff₀ (by positivity)]
    exact_mod_cast (show X ≤ 2*(X/p)*p by nlinarith)
  have hu := sum_le_sum h
  rw [← sum_mul,← mul_sum] at hu
  have hh : (∑ p ∈ P, ((X/p:ℕ):ℝ)) ≤ Pair.B X :=
    sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
  unfold RosettePacking.mass at hm
  change 1/(64*2:ℝ) ≤ ∑ p ∈ P, (p:ℝ)⁻¹ at hm
  apply (mul_le_mul_iff_left₀ (Nat.cast_pos (α:=ℝ) |>.mpr hx)).mp
  linarith [mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α:=ℝ) X),Pair.rho_mul hx]

theorem excluded_zero (q r : ℕ) (hq : 0 < q) (hr : 0 < r) :
    ∀ᶠ X in atTop,
      (RosettePacking.positiveConstant 2 / 256)*X ≤ pairEx {0} 2 X q r X := by
  filter_upwards [lower_rho,upper_rho,eventually_ge_atTop (q^2),eventually_ge_atTop (r^2)]
    with X hlo hhi h₁ h₂
  have he (t : ℕ) : word {0} 2 X (q*t)*word {0} 2 X (r*t) = smooth 2 X t := by
    simp only [word,prod_singleton,Nat.add_zero,preserve hq h₁,preserve hr h₂]
    unfold smooth; split <;> simp
  have hpos := RosettePacking.positive_const (L:=2) (by decide)
  rw [pairEx,sum_congr rfl (fun t _ => he t),base,card_singleton,pow_one]
  have h₃ : ∑ n ∈ Icc 1 X, smooth 2 X n = rho 2 X*X := by
    have hx := (show 0 < q^2 by positivity).trans_le h₁
    rw [rho,div_mul_cancel₀ _ (by positivity : (X:ℝ) ≠ 0)]
  rw [h₃]
  linarith [mul_le_mul_of_nonneg_right (mul_le_mul hlo hhi (by positivity) (hpos.trans_le hlo).le)
    (Nat.cast_nonneg (α:=ℝ) X)]
end Twin
#print axioms Twin.excluded_zero
end RosetteSieve
end
end

/-! ## Resonance -/
section
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace RosetteSieve
namespace Twin
open Core396
def gapFloor : ℝ := min (RosettePacking.positiveConstant 2) (1/256)
theorem gapFloor_pos : 0 < gapFloor :=
  lt_min (RosettePacking.positive_const (by decide)) (by norm_num)

/-- The excluded zero offset keeps a macroscopic fraction of the full quadratic scale. -/
theorem zero_power (P : Finset ℕ) (hp : ∀ q ∈ P, 0 < q) :
    ∀ᶠ X in atTop, (gapFloor/2)^2 * (massP P)^2 * X ≤ energy {0} P 2 X X := by
  filter_upwards [lower_rho,upper_rho,eventually_gt_atTop 0,
    (eventually_all_finset P).mpr (fun q _ => eventually_ge_atTop (q^2))] with X h₀ h₁ hx hs
  let count := fun t : ℕ => (∑ q ∈ P, if t ≤ X/q then (1:ℝ) else 0)
  have ht (t : ℕ) : fan {0} P 2 X X t = count t * (smooth 2 X t - rho 2 X) := by
    rw [fan,show count t = _ from rfl]
    unfold count
    rw [sum_mul]
    refine sum_congr rfl fun q hq => ?_
    simp only [col,err,word,prod_singleton,base,card_singleton,pow_one,Nat.add_zero,
      preserve (hp q hq) (hs q hq) t,ite_mul,one_mul,zero_mul]
  have he (t : ℕ) : gapFloor * count t ≤ |fan {0} P 2 X X t| := by
    have hn : 0 ≤ count t := sum_nonneg (fun _ _ => by split <;> norm_num)
    rw [ht,abs_mul,abs_of_nonneg hn,mul_comm]
    apply mul_le_mul_of_nonneg_left _ hn
    unfold smooth
    split
    · exact ((min_le_right ..).trans h₁).trans (le_abs_self _)
    · rw [zero_sub,abs_neg]; exact ((min_le_left ..).trans h₀).trans (le_abs_self _)
  have hq (q : ℕ) (h : q ∈ P) : 1/(q:ℝ)*X ≤
      2*(∑ t ∈ Icc 1 X, if t ≤ X/q then (1:ℝ) else 0) := by
    have hf : (Icc 1 X).filter (fun t => t ≤ X/q) = Icc 1 (X/q) := by
      ext; simp only [mem_filter,mem_Icc]; have := Nat.div_le_self X q; omega
    have hq := hp q h
    have hqX := (Nat.le_self_pow (by decide : 2 ≠ 0) q).trans (hs q h)
    rw [← sum_filter,hf,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,mul_one,
      one_div,inv_mul_eq_div,div_le_iff₀ (by positivity)]
    have hi : X < q*(X/q+1) := Nat.lt_mul_div_succ X hq
    have hf' := Nat.mul_le_mul_left q (Nat.div_pos hqX hq)
    exact_mod_cast (show X ≤ 2*(X/q)*q by nlinarith)
  have hm := sum_le_sum hq
  rw [← sum_mul,← mul_sum,sum_comm (s:=P) (t:=Icc 1 X)] at hm
  have hu := sum_le_sum (s:=Icc 1 X) (fun t _ => he t)
  rw [← mul_sum] at hu
  have hh : gapFloor/2 * massP P * X ≤ ∑ t ∈ Icc 1 X, |fan {0} P 2 X X t| := by
    apply le_trans _ hu
    unfold count massP
    linarith [mul_le_mul_of_nonneg_left hm gapFloor_pos.le]
  have hc := sum_mul_sq_le_sq_mul_sq (Icc 1 X) (fun _ => (1:ℝ)) (fun t => |fan {0} P 2 X X t|)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,
    mul_one,sq_abs] at hc
  have hm' : 0 ≤ massP P := sum_nonneg (fun _ _ => by positivity)
  have hgp := gapFloor_pos
  have hf := (pow_le_pow_left₀ (by positivity) hh 2).trans hc
  apply (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hx : (0:ℝ) < X)).mp
  unfold energy
  linarith
end Twin
#print axioms Twin.zero_power
end RosetteSieve
end
end

#print RosetteSieve.Twin.TwinUpper
#check RosetteSieve.Twin.equivalence
#check RosetteSieve.Twin.simultaneous

/-! ## Fixed positive offsets and the large prime pair test
Private Number Rosette follow-up. See README.md for scope and attribution. -/
/-! ### Edge -/
section
open Finset Filter Real RosetteSieve RosetteSieve.Twin Core396
open scoped Classical Topology
noncomputable section
namespace ShiftOne
def loss (L X m : ℕ) := 1 - smooth L X m
def common (q r h t : ℕ) := Nat.gcd (q*t+h) (r*t+h)
def step (q r h t : ℕ) := ((q-r)*h)/common q r h t
def left (q r h t : ℕ) := r*((q*t+h)/common q r h t)

theorem determinant {q r h t d : ℕ} (hr : r ≤ q)
    (ha : d ∣ q*t+h) (hb : d ∣ r*t+h) : d ∣ (q-r)*h := by
  have e : q*(r*t+h) = r*(q*t+h)+(q-r)*h := by
    have := Nat.sub_add_cancel hr
    rw [Nat.sub_mul]; have he := Nat.mul_le_mul_right h hr
    rw [show q*(r*t+h)=r*(q*t)+q*h by ring, Nat.mul_add r (q*t) h]
    omega
  have g := Nat.dvd_sub (dvd_mul_of_dvd_right hb q) (dvd_mul_of_dvd_right ha r)
  rwa [e,Nat.add_sub_cancel_left] at g

theorem edge {q r h : ℕ} (hr : r < q) (hh : 0 < h) (t : ℕ) :
    let c := common q r h t
    let z := (q*t+h)/c
    let w := (r*t+h)/c
    c ∣ (q-r)*h ∧ 0 < step q r h t ∧ z.Coprime w ∧
      left q r h t + step q r h t = q*w := by
  let c := common q r h t
  have hc : 0 < c := Nat.gcd_pos_of_pos_left _ (by omega : 0 < q*t+h)
  have ha : c ∣ q*t+h := Nat.gcd_dvd_left _ _
  have hb : c ∣ r*t+h := Nat.gcd_dvd_right _ _
  have hd := determinant hr.le ha hb
  have ht := Nat.mul_pos (Nat.sub_pos_of_lt hr) hh
  refine ⟨hd,Nat.div_pos (Nat.le_of_dvd ht hd) hc,Nat.coprime_div_gcd_div_gcd hc,?_⟩
  apply Nat.eq_of_mul_eq_mul_left hc
  change c*(r*((q*t+h)/c)+((q-r)*h)/c) = c*(q*((r*t+h)/c))
  rw [Nat.mul_add,Nat.mul_left_comm c r, Nat.mul_left_comm c q,
    Nat.mul_div_cancel' ha,Nat.mul_div_cancel' hb,Nat.mul_div_cancel' hd,
    Nat.sub_mul,show r*(q*t+h)=r*(q*t)+r*h by ring,
    show q*(r*t+h)=r*(q*t)+q*h by ring]
  have := Nat.mul_le_mul_right h hr.le; omega

theorem carry_edge {q r h X L : ℕ} (hr : r < q) (hr₀ : 0 < r) (hh : 0 < h)
    (hq : q^L ≤ X) (hd : ((q-r)*h)^L ≤ X) (t : ℕ) :
    smooth L X (q*t+h) = smooth L X (left q r h t) ∧
    smooth L X (r*t+h) = smooth L X (left q r h t+step q r h t) := by
  let c := common q r h t
  obtain ⟨hc,_,_,he⟩ := edge hr hh t
  have hp : 0 < c := Nat.gcd_pos_of_pos_left _ (by omega : 0 < q*t+h)
  have hi : c^L ≤ X := (Nat.pow_le_pow_left
    (Nat.le_of_dvd (Nat.mul_pos (Nat.sub_pos_of_lt hr) hh) hc) L).trans hd
  rw [he,left,preserve hr₀ ((Nat.pow_le_pow_left hr.le L).trans hq),
    preserve (hr₀.trans hr) hq]
  constructor
  · have e := preserve hp hi ((q*t+h)/c)
    rw [Nat.mul_div_cancel' (show c ∣ q*t+h from Nat.gcd_dvd_left ..)] at e
    exact e
  · have e := preserve hp hi ((r*t+h)/c)
    rw [Nat.mul_div_cancel' (show c ∣ r*t+h from Nat.gcd_dvd_right ..)] at e
    exact e

theorem edge_inj {q r h : ℕ} (hr : r < q) (hr₀ : 0 < r) (hh : 0 < h) :
    Function.Injective (fun t => (step q r h t, left q r h t)) := by
  intro t u e
  obtain ⟨hs,hl⟩ := Prod.mk.inj e
  have ha := (edge hr hh t).1
  have hb := (edge hr hh u).1
  have h₁ := Nat.mul_div_cancel' ha
  have h₂ := Nat.mul_div_cancel' hb
  unfold step at hs
  rw [hs] at h₁
  have hc := Nat.eq_of_mul_eq_mul_right (edge hr hh u).2.1 (h₁.trans h₂.symm)
  unfold left at hl
  rw [hc] at hl
  have hv := congrArg (common q r h u * ·) (Nat.eq_of_mul_eq_mul_left hr₀ hl)
  rw [Nat.mul_div_cancel' (show common q r h u ∣ q*t+h from hc ▸
    (show common q r h t ∣ q*t+h from Nat.gcd_dvd_left ..)),
    Nat.mul_div_cancel' (show common q r h u ∣ q*u+h from Nat.gcd_dvd_left ..)] at hv
  exact Nat.eq_of_mul_eq_mul_left (hr₀.trans hr) (Nat.add_right_cancel hv)
#print axioms carry_edge
#print axioms edge_inj
end ShiftOne
end
end

/-! ### Labels -/
section
open Finset Filter Real RosetteSieve RosetteSieve.Twin Core396
open scoped Classical Topology
noncomputable section
namespace ShiftOne
def forbiddenAt (L X m : ℕ) := m.primeFactors.filter (fun p => X < p^L)
def label (L X m : ℕ) := (forbiddenAt L X m).sup id

lemma label_iff {L X n : ℕ} (h : 0 < n) :
    smooth L X n = if label L X n = 0 then 1 else 0 := by
  have he : label L X n = 0 ↔ ∀ p ∈ n.primeFactors, p^L ≤ X := by
    constructor
    · intro hg p hp
      by_contra! hn
      have hh : p ≤ label L X n := le_sup (f:=id) (show p ∈ forbiddenAt L X n from
        mem_filter.mpr ⟨hp,hn⟩)
      exact (Nat.pos_of_mem_primeFactors hp).not_ge (hg ▸ hh)
    · intro he
      have hg : forbiddenAt L X n = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp =>
        (mem_filter.mp hp).2.not_ge (he _ (mem_filter.mp hp).1)
      rw [label,hg,sup_empty]; rfl
  simp only [smooth,h,true_and,he]

lemma label_facts {L X n : ℕ} (h : label L X n ≠ 0) :
    (label L X n).Prime ∧ label L X n ∣ n ∧ X < label L X n ^ L := by
  have hn : (forbiddenAt L X n).Nonempty := by
    by_contra! hh
    apply h
    rw [label,hh,sup_empty]; rfl
  obtain ⟨p,hp,he⟩ := exists_mem_eq_sup _ hn id
  rw [label,he]
  exact ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1,
    Nat.dvd_of_mem_primeFactors (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩

lemma label_spin {L X q : ℕ} (hq : 0 < q) (h : q^L ≤ X) (m : ℕ) (hm : 0 < m) :
    label L X (q*m) = label L X m := by
  have e : forbiddenAt L X (q*m) = forbiddenAt L X m := by
    ext p
    simp only [forbiddenAt,Nat.primeFactors_mul hq.ne' hm.ne',mem_filter,mem_union]
    exact ⟨fun hh => ⟨hh.1.resolve_left (fun hd => hh.2.not_ge
      ((Nat.pow_le_pow_left (Nat.le_of_mem_primeFactors hd) L).trans h)),hh.2⟩,
        fun hh => ⟨Or.inr hh.1,hh.2⟩⟩
  rw [label,label,e]

theorem excludes {q r h k t L X : ℕ}
    (hn : q*k ≠ r*h) (h₁ : (q*k)^L ≤ X) (h₂ : (r*h)^L ≤ X)
    (ha : label L X (q*t+h) ≠ 0) :
    label L X (q*t+h) ≠ label L X (r*t+k) := by
  intro he
  have a := label_facts ha
  have b := label_facts (he ▸ ha : label L X (r*t+k) ≠ 0)
  rw [← he] at b
  let p := label L X (q*t+h)
  have hx : q*k < p := lt_of_not_ge fun g => a.2.2.not_ge ((Nat.pow_le_pow_left g L).trans h₁)
  have hy : r*h < p := lt_of_not_ge fun g => a.2.2.not_ge ((Nat.pow_le_pow_left g L).trans h₂)
  have hv : q * (r*t+k) ≡ r * (q*t+h) [MOD p] :=
    (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right b.2.1 q)).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right a.2.1 r)).symm
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_left_comm r q] at hv
  exact hn ((Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) hv).eq_of_lt_of_lt hx hy)

lemma unique_input {X q r h k t u : ℕ}
    (ht : t ≤ X) (hu : u ≤ X) (hq : 0 < q) (hr : 0 < r)
    (ha : q^2 ≤ X) (hb : r^2 ≤ X) (hh : q*k ≠ r*h)
    (h₁ : (q*k)^2 ≤ X) (h₂ : (r*h)^2 ≤ X)
    (hp : label 2 X (q*t+h) ≠ 0) (hs : label 2 X (r*t+k) ≠ 0)
    (he : label 2 X (q*t+h) = label 2 X (q*u+h))
    (hf : label 2 X (r*t+k) = label 2 X (r*u+k)) : t = u := by
  let p := label 2 X (q*t+h)
  let s := label 2 X (r*t+k)
  have hps : p ≠ s := excludes hh h₁ h₂ hp
  obtain ⟨p₁,p₂,p₃⟩ := label_facts hp
  obtain ⟨s₁,s₂,s₃⟩ := label_facts hs
  have ha' : q < p := lt_of_not_ge fun e => p₃.not_ge ((Nat.pow_le_pow_left e 2).trans ha)
  have hb' : r < s := lt_of_not_ge fun e => s₃.not_ge ((Nat.pow_le_pow_left e 2).trans hb)
  have hm : t ≡ u [MOD p] := by
    apply Nat.ModEq.cancel_left_of_coprime (p₁.coprime_iff_not_dvd.mpr
      (fun hd => ha'.not_ge (Nat.le_of_dvd hq hd)))
    apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl h)
    apply (Nat.modEq_zero_iff_dvd.mpr p₂).trans
    symm; rw [he]; exact Nat.modEq_zero_iff_dvd.mpr (label_facts (he ▸ hp)).2.1
  have hn : t ≡ u [MOD s] := by
    apply Nat.ModEq.cancel_left_of_coprime (s₁.coprime_iff_not_dvd.mpr
      (fun hd => hb'.not_ge (Nat.le_of_dvd hr hd)))
    apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl k)
    apply (Nat.modEq_zero_iff_dvd.mpr s₂).trans
    symm; rw [hf]; exact Nat.modEq_zero_iff_dvd.mpr (label_facts (hf ▸ hs)).2.1
  have hx : X < p*s := by
    change X < p^2 at p₃
    change X < s^2 at s₃
    rcases le_total p s with g|g
    · exact p₃.trans_le (by rw [sq]; exact Nat.mul_le_mul_left _ g)
    · exact s₃.trans_le (by rw [sq]; exact Nat.mul_le_mul_right _ g)
  exact ((Nat.modEq_and_modEq_iff_modEq_mul ((Nat.coprime_primes p₁ s₁).mpr hps)).mp
    ⟨hm,hn⟩).eq_of_lt_of_lt (ht.trans_lt hx) (hu.trans_lt hx)
#print axioms excludes
#print axioms unique_input
end ShiftOne
end
end

/-! ### Seats -/
section
open Finset Filter Real RosetteSieve RosetteSieve.Twin Core396
open scoped Classical Topology
noncomputable section
namespace ShiftOne
def cap (N q r : ℕ) := min (N/q) (N/r)
def bothFail (L X N h q r : ℕ) := (Icc 1 (cap N q r)).filter fun t =>
  label L X (q*t+h) ≠ 0 ∧ label L X (r*t+h) ≠ 0
def tags (L X h q r t : ℕ) := (label L X (q*t+h),label L X (r*t+h))
def occupied (L X N h q r : ℕ) := (bothFail L X N h q r).image (tags L X h q r)

lemma occupancy {X N h q r : ℕ} (hh : 0 < h) (hq : 0 < q) (hr : 0 < r) (he : q ≠ r)
    (ha : (q*h)^2 ≤ X) (hb : (r*h)^2 ≤ X) (hc : cap N q r ≤ X) :
    #(occupied 2 X N h q r) = #(bothFail 2 X N h q r) := by
  apply card_image_of_injOn
  intro t ht u hu e
  obtain ⟨h₁,hp,hs⟩ := mem_filter.mp ht
  have hq' := (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right q hh) _).trans ha
  have hr' := (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right r hh) _).trans hb
  exact unique_input ((mem_Icc.mp h₁).2.trans hc) ((mem_Icc.mp (mem_filter.mp hu).1).2.trans hc)
    hq hr hq' hr' (fun h => he (Nat.mul_right_cancel hh h)) ha hb hp hs (Prod.mk.inj e).1 (Prod.mk.inj e).2

theorem fixed_one_distinct {X N q r : ℕ} (he : q ≠ r) (ha : q^2 ≤ X) (hb : r^2 ≤ X)
    {v} (hv : v ∈ occupied 2 X N 1 q r) :
    v.1.Prime ∧ v.2.Prime ∧ v.1 ≠ v.2 ∧ X < v.1*v.2 := by
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hv
  obtain ⟨_,h₁,h₂⟩ := mem_filter.mp ht
  obtain ⟨ha',_,hx⟩ := label_facts h₁
  obtain ⟨hb',_,hy⟩ := label_facts h₂
  dsimp only [tags]
  refine ⟨ha',hb',excludes (by simpa) (by simpa) (by simpa) h₁,?_⟩
  rcases le_total (label 2 X (q*t+1)) (label 2 X (r*t+1)) with g|g
  · exact hx.trans_le (by rw [sq]; exact Nat.mul_le_mul_left _ g)
  · exact hy.trans_le (by rw [sq]; exact Nat.mul_le_mul_right _ g)

def cov (L X N h q r : ℕ) : ℝ :=
  ∑ t ∈ Icc 1 N, col {h} L X N t q * col {h} L X N t r

lemma cov_cut (L X N h q r : ℕ) : cov L X N h q r =
    ∑ t ∈ Icc 1 (cap N q r), (smooth L X (q*t+h)-rho L X)*(smooth L X (r*t+h)-rho L X) := by
  have hf : (Icc 1 N).filter (fun t => t ≤ N/q ∧ t ≤ N/r) = Icc 1 (cap N q r) := by
    ext; simp only [mem_filter,mem_Icc,cap,le_min_iff]; have := Nat.div_le_self N q; omega
  rw [cov,← hf,sum_filter]
  apply sum_congr rfl; intro t _
  by_cases e : t ≤ N/q <;> by_cases f : t ≤ N/r <;> simp [col,e,f,err,word,base]

theorem edge_sum {q r h X L : ℕ} (hr : r < q) (hr₀ : 0 < r) (hh : 0 < h)
    (hq : q^L ≤ X) (hd : ((q-r)*h)^L ≤ X) (N : ℕ) :
    cov L X N h q r =
      ∑ e ∈ (Icc 1 (cap N q r)).image (fun t => (step q r h t, left q r h t)),
        (smooth L X e.2-rho L X)*(smooth L X (e.2+e.1)-rho L X) := by
  rw [cov_cut,sum_image (edge_inj hr hr₀ hh).injOn]
  apply sum_congr rfl
  intro t _
  obtain ⟨e,f⟩ := carry_edge hr hr₀ hh hq hd t
  rw [e,f]

def main (X N q r : ℕ) : ℝ :=
  (#(occupied 2 X N 1 q r):ℝ) - (cap N q r:ℝ)*(1-rho 2 X)^2

theorem exact_deviation {X N q r : ℕ} (hq : 0 < q) (hr : 0 < r) (he : q ≠ r)
    (ha : q^2 ≤ X) (hb : r^2 ≤ X) (hc : cap N q r ≤ X) :
    cov 2 X N 1 q r = main X N q r + (1-rho 2 X)*
       (rows {1} 2 X q 0 (cap N q r) + rows {1} 2 X r 0 (cap N q r)) := by
  have e (t : ℕ) (_ : t ∈ Icc 1 (cap N q r)) :
      (smooth 2 X (q*t+1)-rho 2 X)*(smooth 2 X (r*t+1)-rho 2 X) =
      (if label 2 X (q*t+1) ≠ 0 ∧ label 2 X (r*t+1) ≠ 0 then (1:ℝ) else 0) -
      (1-rho 2 X)^2 + (1-rho 2 X)*
        ((smooth 2 X (q*t+1)-rho 2 X)+(smooth 2 X (r*t+1)-rho 2 X)) := by
    rw [label_iff (by omega : 0 < q*t+1),label_iff (by omega : 0 < r*t+1)]
    by_cases h₁ : label 2 X (q*t+1) = 0 <;> by_cases h₂ : label 2 X (r*t+1) = 0 <;>
      simp [h₁,h₂] <;> ring
  rw [cov_cut,sum_congr rfl e,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_add_distrib,
    sum_sub_distrib,sum_sub_distrib,main,occupancy Nat.one_pos hq hr he
      (by simpa) (by simpa) hc,bothFail,card_filter,Nat.cast_sum]
  simp only [rows,word,base,Nat.add_zero,prod_singleton,card_singleton,pow_one,
    sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,Nat.cast_ite,Nat.cast_zero,Nat.cast_one]
#print axioms fixed_one_distinct
#print axioms edge_sum
#print axioms exact_deviation
end ShiftOne
end
end

/-! ### Accounting -/
section
open Finset Filter Real RosetteSieve RosetteSieve.Twin Core396
open scoped Classical Topology
noncomputable section
namespace ShiftOne
def selfCost (L X N h : ℕ) (P : Finset ℕ) := ∑ q ∈ P, cov L X N h q q
def outside (P : Finset ℕ) (f : ℕ → ℕ → ℝ) :=
  ∑ q ∈ P, ∑ r ∈ P.erase q, f q r
def excessCount (X N : ℕ) (P : Finset ℕ) := outside P (main X N)

lemma self_nonneg (L X N h : ℕ) (P : Finset ℕ) : 0 ≤ selfCost L X N h P :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_self_nonneg _

theorem self_bound (L X N h : ℕ) (P : Finset ℕ) : selfCost L X N h P ≤ massP P * N := by
  rw [selfCost,massP,sum_mul]
  refine sum_le_sum fun q _ => ?_
  rw [cov_cut,cap,min_self, one_div,inv_mul_eq_div]
  have he (t : ℕ) (_ : t ∈ Icc 1 (N/q)) :
      (smooth L X (q*t+h)-rho L X)*(smooth L X (q*t+h)-rho L X) ≤ 1 := by
    have hh := err_unit {h} L X (q*t)
    simp only [err,word,prod_singleton,base,card_singleton,pow_one] at hh
    rw [← sq,← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) hh
  exact (sum_le_sum he).trans (by simpa using (Nat.cast_div_le (α:=ℝ) (m:=N) (n:=q)))

theorem split_energy (L X N h : ℕ) (P : Finset ℕ) :
    energy {h} P L X N = selfCost L X N h P + outside P (cov L X N h) := by
  have he (t) : fan {h} P L X N t ^ 2 =
      ∑ q ∈ P, ∑ r ∈ P, col {h} L X N t q * col {h} L X N t r := by
    rw [fan,sq,sum_mul]; simp_rw [mul_sum]
  unfold energy
  simp_rw [he]
  rw [sum_comm,selfCost,outside,← sum_add_distrib]
  apply sum_congr rfl
  intro q hq
  rw [sum_comm]
  exact (add_sum_erase P (cov L X N h q) hq).symm

lemma finite_small {ι : Type} (T : Finset ι) (f : ι → ℕ → ℝ)
    (hs : ∀ i ∈ T, Small (f i)) : Small (fun X => ∑ i ∈ T, f i X) := by
  induction T using Finset.induction_on with
  | empty => intro ε he; filter_upwards with X; simp; positivity
  | @insert a T ha ih =>
    intro ε he
    filter_upwards [hs a (mem_insert_self _ _) _ (half_pos he),
      ih (fun i hi => hs i (mem_insert_of_mem hi)) _ (half_pos he)] with X hx hy
    rw [sum_insert ha]
    exact (abs_add_le ..).trans ((add_le_add hx hy).trans_eq (by ring))

lemma row_small {q : ℕ} (hq : 0 < q) (u : ℕ → ℕ) (hu : ∀ᶠ X in atTop, u X ≤ X) :
    Small (fun X => rows {1} 2 X q 0 (u X)) := by
  simpa only [rows,word,base,prod_singleton,card_singleton,pow_one,Nat.add_zero] using
    one (L:=2) le_rfl hq 1 u (hu.mono fun X h => by omega)

theorem clean {B : ℕ} {N : ℕ → ℕ} (hn : ∀ᶠ X in atTop, N X ≤ B*X)
    {P : Finset ℕ} (hp : ∀ q ∈ P, B < q) :
    Small (fun X => energy {1} P 2 X (N X) - selfCost 2 X (N X) 1 P - excessCount X (N X) P) := by
  simp only [split_energy,add_sub_cancel_left,excessCount,outside,← sum_sub_distrib]
  apply finite_small P
  intro q hq
  apply finite_small (P.erase q)
  intro r hr
  have hq' := Nat.zero_lt_of_lt (hp _ hq)
  have hr' := Nat.zero_lt_of_lt (hp _ (mem_erase.mp hr).2)
  let u := fun X => cap (N X) q r
  have hu : ∀ᶠ X in atTop, u X ≤ X := by
    filter_upwards [hn] with X hx
    exact (min_le_left ..).trans ((Nat.div_le_div_right
      (hx.trans (Nat.mul_le_mul_right X (hp q hq).le))).trans (Nat.mul_div_cancel_left _ hq').le)
  intro ε he
  filter_upwards [hu,eventually_ge_atTop (q^2),eventually_ge_atTop (r^2),
    row_small hq' u hu _ (half_pos he),row_small hr' u hu _ (half_pos he)] with X hc ha hb h₁ h₂
  rw [exact_deviation hq' hr' (Ne.symm (mem_erase.mp hr).1) ha hb hc,add_sub_cancel_left,abs_mul]
  have hh : |1-rho 2 X| ≤ 1 := by
    have h := base_range {1} 2 X
    simp only [base,card_singleton,pow_one] at h
    rw [abs_le]; constructor <;> linarith
  apply (mul_le_of_le_one_left (abs_nonneg _) hh).trans
  exact (abs_add_le ..).trans ((add_le_add h₁ h₂).trans_eq (by ring))
#print axioms clean
end ShiftOne
end
end

/-! ### Band -/
section
open Finset Filter Real RosetteSieve RosetteSieve.Twin Core396
open scoped Classical Topology
noncomputable section
namespace ShiftOne
open Chebyshev
def band (L n m : ℕ) := (range (m+1)).filter fun p => p.Prime ∧ n < p^L ∧ p^L ≤ m
lemma prime_cost (L C : ℕ) (hl : 0 < L) (_hc : 0 < C) {η : ℝ} (he : 0 < η) :
    ∀ᶠ n in atTop, ∀ m ≤ C*n, massP (band L n m) ≤ η := by
  have hlog := log_pos (by norm_num : (1:ℝ)<4)
  obtain ⟨T,hT⟩ := eventually_atTop.mp
    ((tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop
      ((C:ℝ)*log 4/η))
  filter_upwards [eventually_ge_atTop (T^L)] with n hn m hm
  let P := band L n m
  by_cases hh : P.Nonempty
  · let y := P.max' hh
    have hy : y ∈ P := max'_mem _ _
    have hy₀ := (mem_filter.mp hy).2.1.pos
    have hyp : (0:ℝ)<y := by exact_mod_cast hy₀
    have hs : ∑ p ∈ P, log p ≤ log 4 * y := by
      apply le_trans _ (theta_le_log4_mul_x (Nat.cast_nonneg y))
      rw [theta_eq_sum_primesLE_log]
      exact sum_le_sum_of_subset_of_nonneg (fun p hp => Nat.mem_primesLE.mpr
        ⟨le_max' _ _ hp,(mem_filter.mp hp).2.1⟩) (fun p _ _ => log_natCast_nonneg p)
    have step (p : ℕ) (hp : p ∈ P) : (1/(p:ℝ))*(log 4*y) ≤ η*log p := by
      obtain ⟨_,hpr,hpn,_⟩ := mem_filter.mp hp
      have h₁ : y ≤ C*p := by
        rw [← Nat.pow_le_pow_iff_left hl.ne',mul_pow]
        exact (mem_filter.mp hy).2.2.2.trans (hm.trans (Nat.mul_le_mul
          (Nat.le_self_pow hl.ne' _) hpn.le))
      have h₂ : (y:ℝ) ≤ C*p := by exact_mod_cast h₁
      have h₃ : (C:ℝ)*log 4 ≤ log p*η := (div_le_iff₀ he).mp
        (hT p ((Nat.pow_le_pow_iff_left hl.ne').mp (hn.trans hpn.le)))
      rw [one_div,inv_mul_eq_div,div_le_iff₀ (Nat.cast_pos.mpr hpr.pos)]
      linarith [mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg (α:=ℝ) p),
        mul_le_mul_of_nonneg_left h₂ hlog.le]
    have ht := sum_le_sum step
    rw [← sum_mul,← mul_sum] at ht
    exact (mul_le_mul_iff_left₀ (mul_pos hlog hyp)).mp (ht.trans (mul_le_mul_of_nonneg_left hs he.le))
  · change massP P ≤ η
    rw [not_nonempty_iff_eq_empty.mp hh,massP,sum_empty]; exact he.le

lemma rare_band {L n m : ℕ} (hl : 0 < L) (hn : n ≤ m) (T : ℕ) :
    ∑ t ∈ Icc 1 T, |smooth L n t - smooth L m t| ≤ massP (band L n m)*T := by
  let P := band L n m
  have pos (t : ℕ) : 0 ≤ degree P t := sum_nonneg fun _ _ => by split <;> simp
  have step (t : ℕ) (ht : t ∈ Icc 1 T) : |smooth L n t - smooth L m t| ≤ degree P t := by
    have h := (mem_Icc.mp ht).1
    unfold smooth
    split
    · rename_i he
      rw [ite_eq_left (And.intro he.1 (fun p hp => (he.2 p hp).trans hn)),sub_self,abs_zero]
      exact pos t
    · rename_i he
      split
      · rename_i hg
        push Not at he
        obtain ⟨p,hp,hpn⟩ := he h
        have hh := hg.2 p hp
        have hq : p ∈ P := mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
          ((Nat.le_self_pow hl.ne' p).trans hh)), Nat.prime_of_mem_primeFactors hp,hpn,hh⟩
        have ht := single_le_sum (s:=P) (f:=fun p => if p ∣ t then (1:ℝ) else 0)
          (fun _ _ => by split <;> simp) hq
        rw [ite_eq_left (Nat.dvd_of_mem_primeFactors hp)] at ht
        simpa [degree,P] using ht
      · rw [sub_self,abs_zero]; exact pos t
  apply (sum_le_sum step).trans
  unfold degree massP
  rw [sum_comm,sum_mul]
  apply sum_le_sum
  intro p _
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,one_div,inv_mul_eq_div]
  exact divs_le _ _
#print axioms prime_cost
end ShiftOne
end
end

/-! ### Motion -/
section
open Finset Filter Real RosetteSieve RosetteSieve.Twin Core396
open scoped Classical Topology
noncomputable section
namespace ShiftOne
def changeSum (L X Y T : ℕ) := ∑ t ∈ Icc 1 T, |smooth L X t - smooth L Y t|

lemma moving_bits (L B : ℕ) (hl : 0 < L) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ N ≤ B*X, changeSum L X N (N+1) ≤ ε * X := by
  obtain ⟨C,hC⟩ := exists_nat_gt (2/ε)
  have hp : 0 < (C:ℝ) := lt_trans (by positivity) hC
  have hc := (Nat.cast_pos (α:=ℝ)).mp hp
  obtain ⟨T,hT⟩ := eventually_atTop.mp (prime_cost L (C+B) hl (by omega)
    (show 0 < ε/(B+1:ℝ) by positivity))
  filter_upwards [eventually_ge_atTop (C*(T+1)),eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (2/ε)] with X hx hx' hε N hn
  by_cases h : X ≤ C*N
  · have ht : T+1 ≤ N := Nat.le_of_mul_le_mul_left (hx.trans h) hc
    have ht' := (Nat.le_mul_of_pos_left (T+1) hc).trans hx
    have hu : (N:ℝ)+1 ≤ (B+1:ℝ)*X := by
      exact_mod_cast (show N+1 ≤ (B+1)*X by linarith)
    have f : changeSum L X N (N+1) ≤ ε/(B+1:ℝ)*(N+1:ℕ) := by
      rcases le_total X N with hl'|hl'
      · exact (rare_band hl hl' _).trans (mul_le_mul_of_nonneg_right
          (hT X (by omega) N (by nlinarith)) (by positivity))
      · unfold changeSum
        simp_rw [abs_sub_comm (smooth L X _)]
        exact (rare_band hl hl' _).trans (mul_le_mul_of_nonneg_right
          (hT N (by omega) X (by nlinarith)) (by positivity))
    rw [Nat.cast_add,Nat.cast_one] at f
    exact f.trans ((mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ ε/(B+1:ℝ))).trans_eq
      (by field_simp))
  · have h₁ : changeSum L X N (N+1) ≤ (N:ℝ)+1 := by
      have e (n : ℕ) (_ : n ∈ Icc 1 (N+1)) : |smooth L X n - smooth L N n| ≤ 1 := by
        unfold smooth; split_ifs <;> norm_num
      simpa [changeSum] using sum_le_sum e
    have hh : (C:ℝ)*N ≤ X := by exact_mod_cast (le_of_not_ge h)
    linarith [mul_le_mul_of_nonneg_right ((div_lt_iff₀ he).mp hC).le (Nat.cast_nonneg (α:=ℝ) N),
      mul_le_mul_of_nonneg_left hh he.le,(div_le_iff₀ he).mp hε]

local instance : Selection := allCircles
lemma prefix_bias (L B : ℕ) (hl : 0 < L) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ N ≤ B*X,
       |(∑ t ∈ Icc 1 N, smooth L X t) - N*rho L X| ≤ ε * X := by
  let C := B+1
  have hc : 0 < C := Nat.succ_pos B
  have ht : Tendsto (cut L) atTop atTop :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const (Nat.cast_pos.mpr hl)
  filter_upwards [eventually_ge_atTop C,ht.eventually_ge_atTop 1,
    ht.eventually_ge_atTop (C * (cost L * (6*|log C|+5))/ε)] with X hx hX hδ N hn
  have hx' : 0 < X := by omega
  have hu : N ≤ C*X := hn.trans (Nat.mul_le_mul_right X (Nat.le_succ _))
  have h := RosetteSieve.slice hl hx' hX (frame_at hl hc hx hX).1 Nat.one_pos
    (by rw [one_pow]; exact hx') Nat.one_pos hu (fun i hi => by omega)
  simp only [center_eq,one_mul,sum_sub_distrib,sum_const,nsmul_eq_mul,card_range] at h
  rw [← Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range,Nat.add_sub_cancel]
  apply h.trans
  rw [fee,Nat.cast_mul,log_mul (by positivity) (by positivity),add_sub_cancel_right,
    div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp hδ) (Nat.cast_nonneg (α:=ℝ) X)]

lemma moving_mean (L B : ℕ) (hl : 0 < L) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ N ≤ B*X, N*|rho L X-rho L N| ≤ ε * X := by
  filter_upwards [moving_bits L B hl (half_pos he),prefix_bias L B hl (half_pos he)]
    with X hx hb N hn
  by_cases hp : N = 0
  · simp [hp]; positivity
  have he' : (N:ℝ)*rho L N = ∑ t ∈ Icc 1 N, smooth L N t := by
    rw [rho,mul_div_cancel₀ _ (by positivity : (N:ℝ) ≠ 0)]
  have hh : |(∑ t ∈ Icc 1 N, smooth L X t) - ∑ t ∈ Icc 1 N, smooth L N t| ≤ ε/2*X := by
    rw [← sum_sub_distrib]
    apply (abs_sum_le_sum_abs ..).trans
    exact (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.le_succ _))
      (fun _ _ _ => abs_nonneg _)).trans (hx N hn)
  rw [← Nat.abs_cast (R:=ℝ) N,← abs_mul,mul_sub,he']
  have hg := hb N hn
  rw [abs_sub_comm] at hg
  exact (abs_sub_le _ _ _).trans ((add_le_add hg hh).trans_eq (by ring))
#print axioms moving_mean
end ShiftOne
end
end

/-! ### Stable -/
section
open Finset Filter Real RosetteSieve RosetteSieve.Twin Core396
open scoped Classical Topology
noncomputable section
namespace ShiftOne
lemma longer (L B H : ℕ) (hl : 0 < L) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ N ≤ B*X, changeSum L X N (N+H) ≤ ε * X := by
  filter_upwards [moving_bits L B hl (half_pos he),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (H/(ε/2:ℝ))]
    with X hX ht N hn
  have hc := hX N hn
  let g := fun n => |smooth L X n - smooth L N n|
  have hs : Icc 1 (N+H) ⊆ Icc 1 (N+1) ∪ Ioc N (N+H) := by
    intro n h; simp only [mem_Icc,mem_Ioc,mem_union] at *; omega
  have hh : ∑ t ∈ Ioc N (N+H), g t ≤ H := by
    have h (t : ℕ) (_ : t ∈ Ioc N (N+H)) : g t ≤ 1 := by
      unfold g smooth; split_ifs <;> norm_num
    simpa using sum_le_sum h
  apply le_trans (sum_le_sum_of_subset_of_nonneg hs (f:=g) (fun _ _ _ => abs_nonneg _))
  apply le_trans (le_add_of_nonneg_right (show 0 ≤ ∑ t ∈ Icc 1 (N+1) ∩ Ioc N (N+H), g t from
    sum_nonneg fun _ _ => abs_nonneg _))
  rw [sum_union_inter]
  apply (add_le_add hc hh).trans
  linarith [(div_le_iff₀ (half_pos he)).mp ht]

lemma word_motion (S : Finset ℕ) (L X N m : ℕ) :
    |err S L X m-err S L N m| ≤
      ∑ h ∈ S, (|smooth L X (m+h)-smooth L N (m+h)|+|rho L X-rho L N|) := by
  have prod (f g : ℕ → ℝ) (hf : ∀ h, |f h| ≤ 1) (hg : ∀ h, |g h| ≤ 1) :
      |(∏ h ∈ S, f h) - (∏ h ∈ S, g h)| ≤ ∑ h ∈ S, |f h - g h| := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      have hw : |∏ h ∈ S, g h| ≤ 1 := by
        rw [abs_prod]
        exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => hg _)
      rw [prod_insert ha,prod_insert ha,sum_insert ha]
      let x := ∏ h ∈ S, f h
      let y := ∏ h ∈ S, g h
      rw [show f a*x-g a*y=(f a-g a)*y+f a*(x-y) by ring]
      apply (abs_add_le ..).trans
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hw)
        ((mul_le_of_le_one_left (abs_nonneg _) (hf a)).trans ih)
  rw [err,err,sub_sub_sub_comm,sum_add_distrib]
  apply (abs_sub ..).trans
  refine add_le_add (prod _ _ (fun _ => smooth_one ..) (fun _ => smooth_one ..)) ?_
  simpa only [base,prod_const] using prod (fun _ => rho L X) (fun _ => rho L N)
    (fun _ => rho_unit ..) (fun _ => rho_unit ..)

lemma col_motion (S : Finset ℕ) {L B q : ℕ} (hl : 0 < L) (hq : 0 < q)
    (N : ℕ → ℕ) (hn : ∀ᶠ X in atTop, N X ≤ B*X) :
    Small (fun X => ∑ t ∈ Icc 1 (N X), |col S L X (N X) t q-col S L (N X) (N X) t q|) := by
  have hs (h : ℕ) (_ : h ∈ S) : Small (fun X =>
      ∑ t ∈ Icc 1 (N X/q), (|smooth L X (q*t+h)-smooth L (N X) (q*t+h)| +
        |rho L X-rho L (N X)|)) := by
    intro ε he
    filter_upwards [hn,longer L B h hl (half_pos he), moving_mean L B hl (half_pos he)] with X hN hg hm
    rw [abs_of_nonneg (sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)),
      sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
    apply le_trans (b:=ε/2*X + ε/2*X) _ (by linarith)
    refine add_le_add (le_trans ?_ (hg _ hN)) ((mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.div_le_self _ _)) (abs_nonneg _)).trans (hm _ hN))
    refine sum_le_sum_of_injOn (g:=fun m => |smooth L X m - smooth L (N X) m|) (fun t => q*t+h) ?_ ?_ (fun _ _ => le_rfl) (fun _ _ _ => abs_nonneg _)
    · exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left hq (Nat.add_right_cancel e)
    · intro n h'
      obtain ⟨t,ht,rfl⟩ := mem_image.mp h'
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp ht
      rw [Nat.le_div_iff_mul_le hq,mul_comm] at h₂
      have := Nat.mul_pos hq h₁
      exact mem_Icc.mpr (by omega)
  intro ε he
  filter_upwards [finite_small S _ hs ε he] with X hx
  rw [abs_of_nonneg (sum_nonneg fun _ _ => abs_nonneg _)]
  apply le_trans _ ((le_abs_self _).trans hx)
  rw [sum_comm]
  have e : (Icc 1 (N X)).filter (fun t => t ≤ N X/q) = Icc 1 (N X/q) := by
    ext; simp only [mem_filter,mem_Icc]; have := Nat.div_le_self (N X) q; omega
  rw [← e,sum_filter]
  exact sum_le_sum (fun t _ => by
    unfold col; split
    · exact word_motion S L X (N X) (q*t)
    · simp)

end ShiftOne
end
end

/-! ### Energy -/
section
open Finset Filter Real RosetteSieve RosetteSieve.Twin Core396
open scoped Classical Topology
noncomputable section
namespace ShiftOne
lemma fan_bound (S P : Finset ℕ) (L X N t : ℕ) : |fan S P L X N t| ≤ P.card := by
  apply (abs_sum_le_sum_abs ..).trans
  have h (q : ℕ) (_ : q ∈ P) : |col S L X N t q| ≤ 1 := by
    unfold col; split
    · exact err_unit .. 
    · simp
  simpa using sum_le_sum h

theorem energy_motion (S : Finset ℕ) {L B : ℕ} (hl : 0 < L) {P : Finset ℕ}
    (hp : ∀ q ∈ P, 0 < q) (N : ℕ → ℕ) (hn : ∀ᶠ X in atTop, N X ≤ B*X) :
    Small (fun X => energy S P L X (N X) - energy S P L (N X) (N X)) := by
  let F := fun q X => ∑ t ∈ Icc 1 (N X), |col S L X (N X) t q-col S L (N X) (N X) t q|
  have h := finite_small P F (fun q hq => col_motion S hl (hp q hq) N hn)
  intro ε he
  let C := 2*P.card+1
  have hc : 0 < (C:ℝ) := by unfold C; positivity
  filter_upwards [h _ (div_pos he hc)] with X hx
  unfold energy
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  have hs (t : ℕ) (_ : t ∈ Icc 1 (N X)) :
      |fan S P L X (N X) t^2 - fan S P L (N X) (N X) t^2| ≤
      ∑ q ∈ P, (C:ℝ)*|col S L X (N X) t q-col S L (N X) (N X) t q| := by
    rw [sq_sub_sq,abs_mul,← mul_sum]
    apply mul_le_mul _ _ (abs_nonneg _) hc.le
    · apply (abs_add_le ..).trans
      apply (add_le_add (fan_bound ..) (fan_bound ..)).trans
      unfold C; push_cast; linarith
    · unfold fan; rw [← sum_sub_distrib]; exact abs_sum_le_sum_abs ..
  apply (sum_le_sum hs).trans
  rw [sum_comm]
  simp_rw [← mul_sum]
  change C * (∑ q ∈ P, F q X) ≤ _
  apply (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hx) hc.le).trans
  exact le_of_eq (by field_simp)

def Fixed (S : Finset ℕ) (L : ℕ) :=
  ∀ A B : ℕ, 0 < A → ∀ N : ℕ → ℕ, (∀ᶠ X in atTop, N X ≤ B*X) →
    ∀ R δ : ℝ, 0 < δ → ∃ P : Finset ℕ, R < massP P ∧
      (∀ q ∈ P, q.Prime ∧ B < q) ∧ (∀ q ∈ P, ∀ r ∈ P, q%A=r%A) ∧
      ∀ᶠ X in atTop, energy S P L X (N X) ≤ δ * (massP P)^2 * X

def Full (S : Finset ℕ) (L : ℕ) :=
  ∀ A B : ℕ, 0 < A → ∀ R δ : ℝ, 0 < δ → ∃ P : Finset ℕ, R < massP P ∧
      (∀ q ∈ P, q.Prime ∧ B < q) ∧ (∀ q ∈ P, ∀ r ∈ P, q%A=r%A) ∧
      ∀ᶠ X in atTop, energy S P L X X ≤ δ * (massP P)^2 * X

theorem reduce_endpoints (S : Finset ℕ) {L : ℕ} (hl : 0 < L) : Fixed S L ↔ Full S L := by
  constructor
  · intro h A B ha R δ hd
    obtain ⟨P,hM,hp,hr,hN⟩ := h A (B+1) ha id (Eventually.of_forall fun X =>
      Nat.le_mul_of_pos_left X (Nat.succ_pos B)) R δ hd
    exact ⟨P,hM,fun q hq => ⟨(hp q hq).1,by have := (hp q hq).2; omega⟩,hr,hN⟩
  intro h A B ha N hn R δ hd
  let η := δ/(2*(B+1:ℝ))
  obtain ⟨P,hM,hp,hr,hY⟩ := h A B ha (max R 0) η (by unfold η; positivity)
  have hm : 0 < massP P := (le_max_right ..).trans_lt hM
  refine ⟨P,(le_max_left ..).trans_lt hM,hp,hr,?_⟩
  obtain ⟨T,hT⟩ := eventually_atTop.mp hY
  have h₁ := energy_motion S hl (fun q hq => (hp q hq).1.pos) N hn
  let a := δ*(massP P)^2/2
  have h₀ : 0 < a := by unfold a; positivity
  filter_upwards [h₁ a h₀, hn,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop
    (T*(P.card:ℝ)^2/a)] with X hx hX hsmall
  have e : energy S P L (N X) (N X) ≤ a*X := by
    by_cases hh : T ≤ N X
    · apply (hT _ hh).trans
      have hm' : (N X:ℝ) ≤ (B+1:ℝ)*X := by
        exact_mod_cast (hX.trans (Nat.mul_le_mul_right X (Nat.le_succ B)))
      apply (mul_le_mul_of_nonneg_left hm' (by unfold η; positivity :
          0 ≤ η * massP P ^ 2)).trans
      unfold a η; exact le_of_eq (by field_simp)
    apply le_trans _ ((div_le_iff₀ h₀).mp hsmall |>.trans_eq (mul_comm _ _))
    unfold energy
    apply (sum_le_card_nsmul _ _ ((P.card:ℝ)^2) (fun t _ => by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (fan_bound ..) _)).trans
    rw [nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_of_not_ge hh)) (by positivity)
  unfold a at e hx
  linarith [(abs_le.mp hx).2]
#print axioms energy_motion
#print axioms reduce_endpoints
end ShiftOne
end
end

/-! ### Raw -/
section
open Finset Filter Real RosetteSieve RosetteSieve.Twin Core396
open scoped Classical Topology
noncomputable section
namespace ShiftOne
def large (X : ℕ) := (Icc 1 (X+1)).filter fun p => p.Prime ∧ X < p^2
def physical (X q r : ℕ) := ((large X) ×ˢ (large X)).filter fun v =>
  v.1 ≠ v.2 ∧ ∃ t ∈ Icc 1 (cap X q r), v.1 ∣ q*t+1 ∧ v.2 ∣ r*t+1

theorem only_label {X n p : ℕ} (hn : n ∈ Icc 1 (X+1)) (hp : p ∈ large X)
    (hd : p ∣ n) : label 2 X n = p := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hn
  obtain ⟨_,hpr,hx⟩ := mem_filter.mp hp
  have hle : p ≤ label 2 X n := le_sup (f:=id) (show p ∈ forbiddenAt 2 X n from
    mem_filter.mpr ⟨hpr.mem_primeFactors hd (by omega),hx⟩)
  by_contra he
  obtain ⟨hq,hg,_⟩ := label_facts (by have := hpr.pos; omega : label 2 X n ≠ 0)
  have hprod := (Nat.le_of_dvd hl (((Nat.coprime_primes hq hpr).mpr he).mul_dvd_of_dvd_of_dvd hg hd)).trans hu
  have ht : p+1 ≤ label 2 X n := by omega
  nlinarith [hpr.pos, Nat.mul_le_mul_right p ht]

lemma row_window {q r t X : ℕ} (ht : t ∈ Icc 1 (cap X q r)) :
    q*t+1 ∈ Icc 1 (X+1) ∧ r*t+1 ∈ Icc 1 (X+1) := by
  have hu := (mem_Icc.mp ht).2
  obtain ⟨h,g⟩ := le_min_iff.mp hu
  have htq := (Nat.mul_le_mul_left q h).trans (Nat.mul_div_le X q)
  have htr := (Nat.mul_le_mul_left r g).trans (Nat.mul_div_le X r)
  simp only [mem_Icc]; omega

theorem seats_eq {X q r : ℕ} (he : q ≠ r) (ha : q^2 ≤ X) (hb : r^2 ≤ X) :
    occupied 2 X X 1 q r = physical X q r := by
  ext v
  constructor
  · intro h
    have hh := fixed_one_distinct he ha hb h
    obtain ⟨t,ht,rfl⟩ := mem_image.mp h
    obtain ⟨ht,hp,hs⟩ := mem_filter.mp ht
    obtain ⟨h₁,h₂⟩ := row_window ht
    have mk {m} (hm : m ∈ Icc 1 (X+1)) (hg : label 2 X m ≠ 0) :
        label 2 X m ∈ large X := by
      obtain ⟨hpr,hd,hx⟩ := label_facts hg
      obtain ⟨hl,hu⟩ := mem_Icc.mp hm
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.pos,(Nat.le_of_dvd hl hd).trans hu⟩,hpr,hx⟩
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mk h₁ hp,mk h₂ hs⟩,hh.2.2.1,
      t,ht,(label_facts hp).2.1,(label_facts hs).2.1⟩
  · intro h
    obtain ⟨h₀,_,t,ht,hp,hs⟩ := mem_filter.mp h
    obtain ⟨hf,hg⟩ := mem_product.mp h₀
    obtain ⟨h₁,h₂⟩ := row_window ht
    have e := only_label h₁ hf hp
    have f := only_label h₂ hg hs
    exact mem_image.mpr ⟨t,mem_filter.mpr ⟨ht, e.symm ▸ (mem_filter.mp hf).2.1.ne_zero,
      f.symm ▸ (mem_filter.mp hg).2.1.ne_zero⟩,Prod.ext e f⟩

def raw (X : ℕ) (P : Finset ℕ) :=
  outside P (fun q r => (#(physical X q r):ℝ) - (cap X q r:ℝ)*(Pair.B X/(X:ℝ))^2)

lemma raw_eq {X : ℕ} (hx : 0 < X) {P : Finset ℕ} (hp : ∀ q ∈ P, q^2 ≤ X) :
    raw X P = excessCount X X P := by
  unfold raw excessCount outside
  have hr : Pair.B X / (X:ℝ) = 1-rho 2 X :=
    (div_eq_iff (by positivity : (X:ℝ) ≠ 0)).mpr (by linarith [Pair.rho_mul hx])
  apply sum_congr rfl
  intro q hq
  apply sum_congr rfl
  intro r hr'
  rw [main,seats_eq (Ne.symm (mem_erase.mp hr').1) (hp q hq) (hp r (mem_erase.mp hr').2),hr]
#print axioms seats_eq
#print axioms raw_eq
end ShiftOne
end
end

/-! ### Result -/
section
open Finset Filter Real RosetteSieve RosetteSieve.Twin Core396
open scoped Classical Topology
noncomputable section
namespace ShiftOne
/-- No smoothness predicates in the remaining inequality. -/
def SeatUpper : Prop := ∀ A B : ℕ, 0 < A → ∀ R δ : ℝ, 0 < δ →
  ∃ P : Finset ℕ, R < massP P ∧ (∀ q ∈ P, q.Prime ∧ B < q) ∧
    (∀ q ∈ P, ∀ r ∈ P, q%A=r%A) ∧
    ∀ᶠ X : ℕ in atTop, raw X P ≤ δ * (massP P)^2 * X

theorem raw_bound {P : Finset ℕ} (hp : ∀ q ∈ P, q.Prime) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop,
      raw X P - ε*X ≤ energy {1} P 2 X X ∧
      energy {1} P 2 X X ≤ raw X P + (massP P + ε)*X := by
  have h : Small (fun X => energy {1} P 2 X X - selfCost 2 X X 1 P - excessCount X X P) :=
    clean (N:=id) (B:=1) (Eventually.of_forall fun X => by simp)
      (fun q hq => (hp q hq).one_lt)
  filter_upwards [h ε he,eventually_gt_atTop 0,
    (eventually_all_finset P).mpr (fun q _ => eventually_ge_atTop (q^2))] with X hx hX hq
  rw [raw_eq hX hq]
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  constructor
  · linarith [self_nonneg 2 X X 1 P]
  · linarith [self_bound 2 X X 1 P]

theorem lower_side {P : Finset ℕ} (hp : ∀ q ∈ P, q.Prime) {δ : ℝ} (hd : 0 < δ)
    (hM : 2/δ ≤ massP P) :
    ∀ᶠ X : ℕ in atTop, -(δ * (massP P)^2 * X) ≤ raw X P := by
  have hm : 0 < massP P := lt_of_lt_of_le (by positivity) hM
  filter_upwards [raw_bound hp hm] with X hx
  have hn : 0 ≤ energy {1} P 2 X X := sum_nonneg fun _ _ => sq_nonneg _
  linarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ hd).mp hM)
    (show 0 ≤ massP P * X by positivity),hx.2]

theorem fixed_iff : Fixed {1} 2 ↔ SeatUpper := by
  rw [reduce_endpoints _ (by decide : 0 < 2)]
  constructor
  · intro h A B ha R δ hd
    obtain ⟨P,hM,hp,hr,hx⟩ := h A B ha (max R 0) _ (half_pos hd)
    have hm : 0 < massP P := (le_max_right ..).trans_lt hM
    refine ⟨P,(le_max_left ..).trans_lt hM,hp,hr,?_⟩
    filter_upwards [raw_bound (fun q hq => (hp q hq).1)
      (by positivity : 0 < δ/2*massP P^2), hx] with X hb hg
    linarith [hb.1]
  · intro h A B ha R δ hd
    obtain ⟨P,hM,hp,hr,hx⟩ := h A B ha (max R (4/δ)) _ (half_pos hd)
    have hh : 4/δ < massP P := (le_max_right ..).trans_lt hM
    have hm : 0 < massP P := lt_trans (by positivity) hh
    refine ⟨P,(le_max_left ..).trans_lt hM,hp,hr,?_⟩
    filter_upwards [raw_bound (fun q hq => (hp q hq).1) hm,hx] with X hb hg
    linarith [hb.2,mul_le_mul_of_nonneg_right ((div_lt_iff₀ hd).mp hh).le
      (show 0 ≤ massP P * X by positivity)]

theorem long_full : LongWheelLaw ↔
    ∀ L : ℕ, 2 ≤ L → ∀ S : Finset ℕ, (∀ h ∈ S, 0 < h) → Full S L := by
  rw [pool_equivalence]
  constructor
  · intro law L hl S hs
    exact (reduce_endpoints S (by omega : 0 < L)).mp (law L hl S hs)
  · intro law L hl S hs
    exact (reduce_endpoints S (by omega : 0 < L)).mpr (law L hl S hs)

theorem necessary (h : LongWheelLaw) : SeatUpper := by
  apply fixed_iff.mp
  exact pool_equivalence.mp h 2 le_rfl {1} (by simp)

#print axioms raw_bound
#print axioms lower_side
#print axioms fixed_iff
#print axioms long_full
#print axioms necessary
end ShiftOne
end
end

/-! ### Zoom -/
section
open Finset Filter Real RosetteSieve RosetteSieve.Twin Core396
open scoped Classical Topology
noncomputable section
namespace ShiftOne
def scale (S : Finset ℕ) (d : ℕ) := S.image (fun i => d*i)

theorem scale_word (S : Finset ℕ) {L X d : ℕ} (hd : 0 < d) (hx : d^L ≤ X) (n : ℕ) :
    err (scale S d) L X (d*n) = err S L X n := by
  have hinj : Function.Injective (fun i => d*i) := fun _ _ e => Nat.eq_of_mul_eq_mul_left hd e
  rw [err,err,word,word,base,base,scale,prod_image hinj.injOn,card_image_of_injective _ hinj]
  simp_rw [← Nat.mul_add,preserve hd hx]

theorem scale_energy (S P : Finset ℕ) {L X d : ℕ} (hd : 0 < d) (hx : d^L ≤ X) (N : ℕ) :
    energy S P L X N ≤ energy (scale S d) P L X (d*N) := by
  unfold energy
  apply sum_le_sum_of_injOn (fun t => d*t)
  · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hd h
  · intro m hm
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hm
    exact mem_Icc.mpr ⟨Nat.mul_pos hd (mem_Icc.mp ht).1,Nat.mul_le_mul_left _ (mem_Icc.mp ht).2⟩
  · intro t ht
    have h (q : ℕ) (_ : q ∈ P) :
        col S L X N t q = col (scale S d) L X (d*N) (d*t) q := by
      have he : d*t ≤ d*N/q ↔ t ≤ N/q := by
        by_cases hq : q = 0
        · subst q
          have := Nat.mul_pos hd (mem_Icc.mp ht).1
          have := (mem_Icc.mp ht).1
          simp only [Nat.div_zero]; omega
        rw [Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hq),
          Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hq),Nat.mul_assoc,mul_le_mul_iff_right₀ hd]
      simp only [col,Nat.mul_left_comm q d,scale_word S hd hx,he]
    rw [fan,fan,sum_congr rfl h]
  · exact fun _ _ _ => sq_nonneg _

theorem pull_scale (S : Finset ℕ) {L d : ℕ} (hd : 0 < d)
    (hg : Fixed (scale S d) L) : Fixed S L := by
  intro A B ha N hn R δ he
  have hN : ∀ᶠ X in atTop, d*N X ≤ d*B*X := by
    filter_upwards [hn] with X hx
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left d hx
  obtain ⟨P,hm,hp,hr,h⟩ := hg A (d*B) ha (fun X => d*N X) hN R δ he
  refine ⟨P,hm,fun q hq => ⟨(hp q hq).1,(Nat.le_mul_of_pos_left _ hd).trans_lt
     (hp q hq).2⟩,hr,?_⟩
  filter_upwards [h,eventually_ge_atTop (d^L)] with X hx hs
  exact (scale_energy S P hd hs _).trans hx

theorem one_from_any {h L : ℕ} (hh : 0 < h) (hf : Fixed {h} L) : Fixed {1} L :=
  pull_scale _ hh (by simpa [scale] using hf)

theorem ray_test : LongWheelLaw ↔
    ∀ L : ℕ, 2 ≤ L → ∀ S : Finset ℕ, (∀ h ∈ S, 0 < h) →
       ∃ d : ℕ, 0 < d ∧ Full (scale S d) L := by
  rw [long_full]
  constructor
  · intro law L hl S hs; exact ⟨1,Nat.one_pos,by simpa [scale] using law L hl S hs⟩
  · intro law L hl S hs
    obtain ⟨d,hd,h⟩ := law L hl S hs
    have hl' : 0 < L := by omega
    exact (reduce_endpoints _ hl').mp (pull_scale S hd ((reduce_endpoints _ hl').mpr h))
#print axioms scale_energy
#print axioms one_from_any
#print axioms ray_test
end ShiftOne
end
end

#print ShiftOne.SeatUpper
#check ShiftOne.fixed_iff
#check ShiftOne.lower_side
#check ShiftOne.one_from_any
#check ShiftOne.ray_test
