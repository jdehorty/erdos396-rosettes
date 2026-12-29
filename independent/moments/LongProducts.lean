import FarMoments
import ShortProduct

/-! ### RealCenter -/
section
open Finset Filter Real RosetteSieve RosetteSieve.Twin Core396
open scoped Classical Topology
noncomputable section
namespace ShiftOne
def regular (q r : ℕ) (v : ℕ × ℕ) : Prop :=
  v.1.Coprime q ∧ v.2.Coprime r ∧ v.1.Coprime v.2

lemma regular_main (q r K : ℕ) (v : ℕ × ℕ) (hv : 0 < sizeOfPair v)
    (h : regular q r v) : periodMain q r K v = (K:ℝ) / sizeOfPair v := by
  have hd : 0 < v.1 := Nat.pos_of_ne_zero (fun e => by simp [sizeOfPair,e] at hv)
  have he : 0 < v.2 := Nat.pos_of_ne_zero (fun e => by simp [sizeOfPair,e] at hv)
  obtain ⟨a,ha⟩ := periodic_hit hd h.1 (q+1)
  obtain ⟨b,hb⟩ := periodic_hit he h.2.1 (r+1)
  obtain ⟨z,hz,hy⟩ := Nat.chineseRemainder h.2.2 (a+1) (b+1)
  let i := sizeOfPair v * z - z
  have hi : sizeOfPair v ∣ z+i := by
    unfold i
    rw [Nat.add_sub_of_le (Nat.le_mul_of_pos_left z hv)]
    exact dvd_mul_right .. 
  have hh : ∃ i, simultaneous q r v i := by
    refine ⟨i,?_⟩
    rw [simultaneous,show q*(i+1)+1=q+1+q*i by ring,show r*(i+1)+1=r+1+r*i by ring,
      ha,hb,show a+i+1=a+1+i by omega,show b+i+1=b+1+i by omega]
    exact ⟨((hz.add_right i).dvd_iff (dvd_refl _)).mp ((dvd_mul_right ..).trans hi),
      ((hy.add_right i).dvd_iff (dvd_refl _)).mp ((dvd_mul_left ..).trans hi)⟩
  rw [periodMain,ite_eq_left hh,h.2.2.lcm_eq_mul,sizeOfPair]

def empirical (X K : ℕ) (v : ℕ × ℕ) := (K:ℝ) * freq X v.1 * freq X v.2

lemma freq_err {X p : ℕ} (hx : 0 < X) (hp : 0 < p) :
    0 ≤ 1/(p:ℝ) - freq X p ∧ 1/(p:ℝ) - freq X p ≤ 1/(X:ℝ) := by
  have h := round_cost hp X
  have hh : 0 < (X:ℝ) := by positivity
  rw [freq,sub_nonneg,div_le_iff₀ hh,one_div,inv_mul_eq_div]
  refine ⟨h.1,?_⟩
  rw [sub_le_iff_le_add,← add_div,le_div_iff₀ hh,inv_mul_eq_div]
  linarith [h.2]
end ShiftOne
end
end

/-! ### Both -/
section
open Finset Filter Real RosetteSieve RosetteSieve.Twin Core396
open scoped Classical Topology
noncomputable section
namespace ShiftOne
lemma empirical_err {X K : ℕ} (hx : 0 < X) (hk : K ≤ X) (v : ℕ × ℕ)
    (hv : 0 < sizeOfPair v) :
    |(K:ℝ)/sizeOfPair v - empirical X K v| ≤ 2 := by
  have hd : 0 < v.1 := Nat.pos_of_ne_zero (fun e => by simp [sizeOfPair,e] at hv)
  have he : 0 < v.2 := Nat.pos_of_ne_zero (fun e => by simp [sizeOfPair,e] at hv)
  have hm : (K:ℝ) * (1/(X:ℝ)) ≤ 1 := by
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),one_mul]; exact_mod_cast hk
  have h₁ := freq_err hx hd
  have h₂ := freq_err hx he
  have hd' : 1/(v.1:ℝ) ≤ 1 := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
    (by exact_mod_cast hd) |>.trans (by norm_num)
  have he' : 1/(v.2:ℝ) ≤ 1 := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
    (by exact_mod_cast he) |>.trans (by norm_num)
  have hd0 : 0 ≤ freq X v.1 := by unfold freq; positivity
  have hu := (sub_nonneg.mp h₁.1).trans hd'
  have hK := Nat.cast_nonneg (α:=ℝ) K
  have h₃ := mul_le_of_le_one_right (mul_nonneg hK h₁.1) he'
  have h₄ := mul_le_of_le_one_right (mul_nonneg hK h₂.1) hu
  rw [show (K:ℝ)/sizeOfPair v - empirical X K v =
      K*(1/(v.1:ℝ)-freq X v.1)*(1/(v.2:ℝ)) + K*(1/(v.2:ℝ)-freq X v.2)*freq X v.1 by
        rw [sizeOfPair,Nat.cast_mul,empirical]; ring]
  rw [abs_of_nonneg (add_nonneg (mul_nonneg (mul_nonneg hK h₁.1) (by positivity))
    (mul_nonneg (mul_nonneg hK h₂.1) hd0))]
  linarith [mul_le_mul_of_nonneg_left h₁.2 hK,mul_le_mul_of_nonneg_left h₂.2 hK]

def deltaAt (X q r K : ℕ) (v : ℕ × ℕ) :=
  (∑ i ∈ range K, visit q r i v) - empirical X K v

lemma delta_bound {X K : ℕ} (hx : 0 < X) (hk : K ≤ X) (q r : ℕ)
    (v : ℕ × ℕ) (hv : 0 < sizeOfPair v) (h : regular q r v) :
    |deltaAt X q r K v| ≤ 3 := by
  have he := period_bound q r K v hv
  rw [remainder,regular_main q r K v hv h] at he
  unfold deltaAt visit
  exact (abs_sub_le _ ((K:ℝ)/sizeOfPair v) _).trans
    ((add_le_add he (empirical_err hx hk v hv)).trans_eq (by norm_num))
end ShiftOne
end
end

/-! ### Empirical -/
section
open Finset Filter Real RosetteSieve RosetteSieve.Twin Core396
open scoped Classical Topology
noncomputable section
namespace ShiftOne
lemma spin_mul (X : ℕ) (S : Finset ℕ) (bs : List Bool)
    (v : ℕ × ℕ) (c : ℝ) (f : ℕ × ℕ → ℝ) :
    spin X S (fun w => c * f w) bs v = c * spin X S f bs v := by
  induction bs generalizing v with
  | nil => simp [spin]
  | cons b bs ih =>
    rw [spin,spin,mul_sum]
    apply sum_congr rfl; intro p _
    rw [ih]; ring

def twoHits (i j : ℕ) (v : ℕ × ℕ) := pulse v.1 (i+1) * pulse v.2 (j+1)

lemma spin_two {X : ℕ} {S : Finset ℕ} (hs : S ⊆ X.primesLE)
    (i j : ℕ) (bs : List Bool) (v : ℕ × ℕ) :
    spin X S (twoHits i j) bs v =
    (bs.map fun b => light X S (if b then i+1 else j+1)).prod * twoHits i j v := by
  induction bs generalizing v with
  | nil => simp [spin]
  | cons b bs ih =>
    rw [spin,List.map_cons,List.prod_cons,light,sum_mul,sum_mul]
    apply sum_congr rfl; intro p hp
    have h (d n : ℕ) : pulse (if p ∣ d then d else d*p) n = pulse p n * pulse d n := by
      unfold pulse
      by_cases h : p ∣ n <;> simp [insert_dvd (Nat.mem_primesLE.mp (hs hp)).2,h]
    have e : twoHits i j (insertP b p v) = pulse p (if b then i+1 else j+1) * twoHits i j v := by
      cases b <;> simp only [twoHits,insertP,component,appendPrime,Bool.false_eq_true,
        ite_true,ite_false,apply_ite Prod.fst,apply_ite Prod.snd,ite_self,h] <;> ring
    rw [ih,e]; ring

def marginal (X : ℕ) (S : Finset ℕ) (k : ℕ) :=
  (∑ i ∈ range X, (light X S (i+1))^k) / X

lemma spin_empirical {X : ℕ} {S : Finset ℕ} (hs : S ⊆ X.primesLE)
    (j k K : ℕ) : spin X S (empirical X K) (wordOf j k) (1,1) =
    (K:ℝ)*marginal X S j*marginal X S k := by
  have h (p : ℕ) : ∑ i ∈ range X, pulse p (i+1) = (↑(X/p):ℝ) := by
    simp [pulse,sum_boole,Nat.card_multiples]
  have e : empirical X K = fun v =>
      ((K:ℝ)/X^2) * ∑ i ∈ range X, ∑ l ∈ range X, twoHits i l v := by
    funext v
    simp only [twoHits,← mul_sum,← sum_mul,h,empirical,freq]; ring
  rw [e,spin_mul,spin_sum]
  simp only [spin_sum,spin_two hs,wordOf,List.map_append,List.prod_append,List.map_replicate,
    List.prod_replicate,ite_true,Bool.false_eq_true,ite_false]
  simp [twoHits,pulse,← mul_sum,← sum_mul,marginal]
  ring
end ShiftOne
end
end

/-! ### Residual -/
section
open Finset Filter Real RosetteSieve RosetteSieve.Twin Core396
open scoped Classical Topology
noncomputable section
namespace ShiftOne
def hardPart (X q r K : ℕ) (v : ℕ × ℕ) : ℝ :=
  if sizeOfPair v ≤ X ∧ regular q r v then 0 else deltaAt X q r K v

def excessPower (X : ℕ) (S : Finset ℕ) (j k q r K : ℕ) :=
  rowPowers X S j k q r K - (K:ℝ)*marginal X S j*marginal X S k

theorem empirical_split {X K : ℕ} (hx : 0 < X) (hk : K ≤ X)
    {S : Finset ℕ} (hs : S ⊆ X.primesLE) (j k q r : ℕ) (hj : 0 < j+k) :
    |excessPower X S j k q r K - spin X S (hardPart X q r K) (wordOf j k) (1,1)| ≤
      3 * ((2:ℝ)^(j+k-1) * (log 4 * (X:ℝ) / budget X)) := by
  have he : excessPower X S j k q r K = spin X S (deltaAt X q r K) (wordOf j k) (1,1) := by
    unfold deltaAt excessPower
    rw [spin_sub,spin_empirical hs,spin_sum]
    congr 1
    unfold rowPowers
    apply sum_congr rfl; intro i _
    rw [spin_visit hs]
    simp [wordOf,site,List.prod_replicate,visit,simultaneous]
  let f := fun v => (deltaAt X q r K v - hardPart X q r K v)/3
  have hf : ∀ w, 0 < sizeOfPair w → |f w| ≤ unitCut X w := by
    intro w hw
    by_cases h : sizeOfPair w ≤ X ∧ regular q r w
    · simp only [f,hardPart,ite_eq_left h,sub_zero,unitCut,ite_eq_left h.1,abs_div]
      norm_num
      linarith [delta_bound hx hk q r w hw h.2]
    · simpa [f,hardPart,h] using unit_nn X w
  have hg : (fun w => deltaAt X q r K w - hardPart X q r K w) = fun w => 3 * f w := by
    funext w; unfold f; ring
  rw [he,← spin_sub,hg,spin_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hl : (wordOf j k).length = j+k := by simp [wordOf]
  cases hw : wordOf j k with
  | nil => rw [hw,List.length_nil] at hl; omega
  | cons b bs =>
    rw [hw,List.length_cons] at hl
    rw [show j+k-1 = bs.length by omega]
    exact spin_root hx hs _ hf b bs

#print axioms empirical_split
end ShiftOne
end
end

/-! ### Support -/
section
open Finset Filter Real RosetteSieve RosetteSieve.Twin Core396
open scoped Classical Topology
noncomputable section
namespace ShiftOne
def supported (S : Finset ℕ) (v : ℕ × ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ sizeOfPair v → p ∈ S

lemma spin_mono {X : ℕ} {S : Finset ℕ} (hs : S ⊆ X.primesLE)
    {f g : ℕ × ℕ → ℝ} (h : ∀ v, supported S v → f v ≤ g v)
    (bs : List Bool) (v : ℕ × ℕ) (hv : supported S v) :
    spin X S f bs v ≤ spin X S g bs v := by
  induction bs generalizing v with
  | nil => exact h v hv
  | cons b bs ih =>
    rw [spin,spin]
    apply sum_le_sum; intro p hp
    apply mul_le_mul_of_nonneg_left _ (div_nonneg (log_natCast_nonneg _) (budget_pos X).le)
    apply ih
    unfold insertP; split
    · exact hv
    · intro s hpr hd
      rw [size_step] at hd
      rcases hpr.dvd_mul.mp hd with h₁|h₁
      · rcases (Nat.dvd_prime (Nat.mem_primesLE.mp (hs hp)).2).mp h₁ with hh|hh
        · exact (hpr.ne_one hh).elim
        · exact hh.symm ▸ hp
      · exact hv s hpr h₁

lemma root_support (S : Finset ℕ) : supported S (1,1) := by
  intro p h hp; exact (h.not_dvd_one hp).elim

lemma shared {q r Y : ℕ} (hq : 0 < q) (hr : 0 < r) (hq' : q ≤ Y) (hr' : r ≤ Y)
    {S : Finset ℕ} (ht : ∀ p ∈ S, Y < p)
    {v : ℕ × ℕ} (hv : supported S v) (h : ¬ regular q r v) :
    ∃ p ∈ S, p ∣ v.1 ∧ p ∣ v.2 := by
  by_contra! he
  apply h
  refine ⟨Nat.coprime_of_dvd ?_,Nat.coprime_of_dvd ?_,Nat.coprime_of_dvd ?_⟩
  · intro p hp hd hf
    exact (ht p (hv p hp (dvd_mul_of_dvd_left hd v.2))).not_ge ((Nat.le_of_dvd hq hf).trans hq')
  · intro p hp hd hf
    exact (ht p (hv p hp (dvd_mul_of_dvd_right hd v.1))).not_ge ((Nat.le_of_dvd hr hf).trans hr')
  · intro p hp hd
    exact he p (hv p hp (dvd_mul_of_dvd_left hd v.2)) hd

lemma no_joint {q r Y p : ℕ} (hne : q ≠ r) (hq' : q ≤ Y) (hr' : r ≤ Y) (hp : Y < p)
    {v : ℕ × ℕ} (hd : p ∣ v.1) (he : p ∣ v.2) (i : ℕ) :
    ¬ simultaneous q r v i := by
  rintro ⟨hm,hn⟩
  have hu := dvd_mul_of_dvd_right (hd.trans hm) r
  have hw := dvd_mul_of_dvd_right (he.trans hn) q
  rcases lt_or_gt_of_ne hne with h|h
  · have ht := Nat.dvd_sub hu hw
    rw [show r*(q*(i+1)+1)=q*(r*(i+1)+1)+(r-q) by
      linarith [Nat.sub_add_cancel h.le],Nat.add_sub_cancel_left] at ht
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) ht; omega
  · have ht := Nat.dvd_sub hw hu
    rw [show q*(r*(i+1)+1)=r*(q*(i+1)+1)+(q-r) by
      linarith [Nat.sub_add_cancel h.le],Nat.add_sub_cancel_left] at ht
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) ht; omega
end ShiftOne
end
end

/-! ### Union -/
section
open Finset Filter Real RosetteSieve RosetteSieve.Twin Core396
open scoped Classical Topology
noncomputable section
namespace ShiftOne
lemma light_unit {X : ℕ} {S : Finset ℕ} (hs : S ⊆ X.primesLE)
    {i : ℕ} (hi : i ∈ range X) : 0 ≤ light X S (i+1) ∧ light X S (i+1) ≤ 1 := by
  have hb := budget_pos X
  unfold light pulse
  constructor
  · apply sum_nonneg; intro p _
    exact mul_nonneg (div_nonneg (log_natCast_nonneg _) hb.le) (by split <;> norm_num)
  · simp only [mul_ite,mul_one,mul_zero]
    have h := factor_load (Nat.succ_pos i) (Nat.succ_le_of_lt (mem_range.mp hi))
    apply le_trans _ (div_le_one_of_le₀ (h.trans
      (le_add_of_nonneg_right (log_pos (by norm_num : (1:ℝ)<4)).le : log X ≤ budget X)) hb.le)
    simp only [sum_div,ite_div,zero_div]
    exact sum_le_sum_of_subset_of_nonneg hs fun p _ _ => by
      split; exact div_nonneg (log_natCast_nonneg _) hb.le; exact le_rfl

def overlapCount (S : Finset ℕ) (i l : ℕ) :=
  ∑ p ∈ S, pulse p (i+1) * pulse p (l+1)

lemma overlapCount_nn (S : Finset ℕ) (i l : ℕ) : 0 ≤ overlapCount S i l := by
  apply sum_nonneg; intro p _
  unfold pulse; split_ifs <;> norm_num

lemma overlapCount_mass (X : ℕ) (S : Finset ℕ) :
    (∑ i ∈ range X, ∑ l ∈ range X, overlapCount S i l) =
    ∑ p ∈ S, (↑(X/p):ℝ)^2 := by
  have h (p : ℕ) : ∑ i ∈ range X, pulse p (i+1) = (↑(X/p):ℝ) := by
    simp [pulse,sum_boole,Nat.card_multiples]
  unfold overlapCount
  conv_lhs =>
    arg 2; ext i; rw [sum_comm]
  rw [sum_comm]
  simp only [← mul_sum,← sum_mul,h,sq]

def major (X K : ℕ) (S : Finset ℕ) (v : ℕ × ℕ) :=
  ((K:ℝ)/X^2) * ∑ i ∈ range X, ∑ l ∈ range X, overlapCount S i l * twoHits i l v

lemma major_cost {X : ℕ} {S : Finset ℕ} (hs : S ⊆ X.primesLE) (K j k : ℕ) :
    spin X S (major X K S) (wordOf j k) (1,1) ≤
      ((K:ℝ)/X^2) * ∑ p ∈ S, (↑(X/p):ℝ)^2 := by
  unfold major
  rw [spin_mul,spin_sum,← overlapCount_mass]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sum_le_sum; intro i hi
  rw [spin_sum]
  apply sum_le_sum; intro l hl
  rw [spin_mul,spin_two hs]
  simp only [wordOf,List.map_append,List.prod_append,List.map_replicate,List.prod_replicate,
    ite_true,Bool.false_eq_true,ite_false]
  have ht : twoHits i l (1,1) = 1 := by simp [twoHits,pulse]
  rw [ht,mul_one]
  obtain ⟨a,b⟩ := light_unit hs hi
  obtain ⟨c,d⟩ := light_unit hs hl
  exact mul_le_of_le_one_right (overlapCount_nn ..)
    ((mul_le_of_le_one_right (pow_nonneg a _) (pow_le_one₀ c d)).trans (pow_le_one₀ a b))
end ShiftOne
end
end

/-! ### OnlyLong -/
section
open Finset Filter Real RosetteSieve RosetteSieve.Twin Core396
open scoped Classical Topology
noncomputable section
namespace ShiftOne
def longDelta (X q r K : ℕ) (v : ℕ × ℕ) :=
  if X < sizeOfPair v ∧ regular q r v then deltaAt X q r K v else 0

lemma compare_masks {q r Y : ℕ} (hq : 0 < q) (hr : 0 < r) (hne : q ≠ r)
    (hq' : q ≤ Y) (hr' : r ≤ Y) {S : Finset ℕ} (ht : ∀ p ∈ S, Y < p)
    (X K : ℕ) (v : ℕ × ℕ) (hv : supported S v) :
    0 ≤ longDelta X q r K v - hardPart X q r K v ∧
    longDelta X q r K v - hardPart X q r K v ≤ major X K S v := by
  have hg : 0 ≤ major X K S v := by
    apply mul_nonneg (by positivity)
    apply sum_nonneg; intro i _
    apply sum_nonneg; intro l _
    apply mul_nonneg (overlapCount_nn ..)
    unfold twoHits pulse; split_ifs <;> norm_num
  by_cases h : regular q r v
  · rcases le_or_gt (sizeOfPair v) X with hu|hu
    · simp [longDelta,hardPart,h,hu,hu.not_gt,hg]
    · simp [longDelta,hardPart,h,hu,hu.not_ge,hg]
  obtain ⟨p,hp,hd,he⟩ := shared hq hr hq' hr' ht hv h
  have hn := no_joint hne hq' hr' (ht _ hp) hd he
  simp only [longDelta,hardPart,h,and_false,ite_false,deltaAt,visit,hn,sum_const_zero,
    sub_neg_eq_add,zero_sub,zero_add]
  refine ⟨by unfold empirical freq; positivity,?_⟩
  have ha (p : ℕ) : ∑ i ∈ range X, pulse p (i+1) = (↑(X/p):ℝ) := by
    simp [pulse,sum_boole,Nat.card_multiples]
  have hw : empirical X K v =
      ((K:ℝ)/X^2) * ∑ i ∈ range X, ∑ l ∈ range X, twoHits i l v := by
    simp only [twoHits,← mul_sum,← sum_mul,ha,empirical,freq]; ring
  rw [hw,major]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sum_le_sum; intro i _
  apply sum_le_sum; intro l _
  by_cases hi : v.1 ∣ i+1
  · by_cases hl : v.2 ∣ l+1
    · have h₁ := single_le_sum (f:=fun s => pulse s (i+1) * pulse s (l+1))
        (fun s _ => by unfold pulse; split_ifs <;> norm_num) hp
      simp only [pulse,hd.trans hi,he.trans hl,ite_true,one_mul] at h₁
      simpa [overlapCount,twoHits,pulse,hi,hl] using h₁
    · simp [twoHits,pulse,hl]
  · simp [twoHits,pulse,hi]
end ShiftOne
end
end

/-! ### Telescope -/
section
open Finset Filter Real RosetteSieve RosetteSieve.Twin Core396
open scoped Classical Topology
noncomputable section
namespace ShiftOne
lemma square_tail {X Y : ℕ} (hy : 0 < Y) (hx : Y ≤ X)
    {S : Finset ℕ} (hs : S ⊆ X.primesLE) (ht : ∀ p ∈ S, Y < p) (K : ℕ) :
    ((K:ℝ)/X^2) * (∑ p ∈ S, (↑(X/p):ℝ)^2) ≤ K / (Y:ℝ) := by
  let f := fun i : ℕ => -(K:ℝ) / (↑(i-1):ℝ)
  have hu : S ⊆ Ico (Y+1) (X+1) := fun p hp =>
    mem_Ico.mpr ⟨ht p hp,Nat.lt_succ_of_le (Nat.mem_primesLE.mp (hs hp)).1⟩
  have hx' := hy.trans_le hx
  rw [mul_sum]
  apply le_trans (sum_le_sum_of_subset_of_nonneg hu (fun p _ _ => by positivity))
  apply le_trans _ (show (∑ i ∈ Ico (Y+1) (X+1), (f (i+1)-f i)) ≤ (K:ℝ)/Y by
    rw [sum_Ico_sub f (Nat.succ_le_succ hx)]
    simp only [f,neg_div,sub_neg_eq_add]
    exact add_le_of_nonpos_left (neg_nonpos.mpr (by positivity)))
  apply sum_le_sum; intro i hi
  have hi' : 1 < i := by have := (mem_Ico.mp hi).1; omega
  have h1 : (1:ℝ) < i := by exact_mod_cast hi'
  have h2 : 0 < (i:ℝ)-1 := by linarith
  simp only [f,Nat.add_sub_cancel,Nat.cast_sub hi'.le,Nat.cast_one]
  apply le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) Nat.cast_div_le 2) (by positivity))
  have h3 : 0 < (i:ℝ) := by linarith
  field_simp
  nlinarith [Nat.cast_nonneg (α:=ℝ) K]
end ShiftOne
end
end

/-! ### Finish -/
section
open Finset Filter Real RosetteSieve RosetteSieve.Twin Core396
open scoped Classical Topology
noncomputable section
namespace ShiftOne
def longPower (X : ℕ) (S : Finset ℕ) (j k q r K : ℕ) :=
  spin X S (longDelta X q r K) (wordOf j k) (1,1)

theorem only_long_products {X K Y q r : ℕ} (hq : 0 < q) (hr : 0 < r) (hne : q ≠ r)
    (hq' : q ≤ Y) (hr' : r ≤ Y) (hy : Y ≤ X) (hk : K ≤ X)
    {S : Finset ℕ} (hs : S ⊆ X.primesLE) (ht : ∀ p ∈ S, Y < p)
    (j k : ℕ) (hj : 0 < j+k) :
    |excessPower X S j k q r K - longPower X S j k q r K| ≤
      3 * ((2:ℝ)^(j+k-1) * (log 4 * (X:ℝ) / budget X)) + K / (Y:ℝ) := by
  have hY := hq.trans_le hq'
  have hx := hY.trans_le hy
  have h := compare_masks hq hr hne hq' hr' ht X K
  have lo := spin_mono hs (fun v hv => sub_nonneg.mp (h v hv).1)
    (wordOf j k) (1,1) (root_support S)
  have hi := (spin_mono hs (fun v hv => (h v hv).2)
    (wordOf j k) (1,1) (root_support S)).trans
      ((major_cost hs K j k).trans (square_tail hY hy hs ht K))
  rw [spin_sub] at hi
  unfold longPower
  apply (abs_sub_le _ (spin X S (hardPart X q r K) (wordOf j k) (1,1)) _).trans
  apply add_le_add (empirical_split hx hk hs j k q r hj)
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr lo)]
  exact hi

#print axioms only_long_products
end ShiftOne
end
end

/-! ### Truncated -/
section
open Finset Filter Real RosetteSieve RosetteSieve.Twin Core396
open scoped Classical Topology
noncomputable section
namespace ShiftOne
lemma spin_zero_short {X W : ℕ} {S : Finset ℕ} (hs : ∀ p ∈ S, p ≤ W)
    (hw : 0 < W) (q r K : ℕ) (bs : List Bool) (v : ℕ × ℕ)
    (hv : sizeOfPair v * W^bs.length ≤ X) :
    spin X S (longDelta X q r K) bs v = 0 := by
  induction bs generalizing v with
  | nil =>
    simp only [List.length_nil,pow_zero,mul_one] at hv
    simp [spin,longDelta,hv.not_gt]
  | cons b bs ih =>
    rw [spin]
    apply sum_eq_zero; intro p hp
    have h : sizeOfPair (insertP b p v) ≤ W * sizeOfPair v := by
      unfold insertP; split
      · exact Nat.le_mul_of_pos_left _ hw
      · rw [size_step]; exact Nat.mul_le_mul_right _ (hs p hp)
    have ht := Nat.mul_le_mul_right (W^bs.length) h
    rw [List.length_cons,pow_succ] at hv
    rw [ih _ (ht.trans (by convert hv using 1; ring)),mul_zero]

theorem truncated_powers {X K Y W q r : ℕ} (hq : 0 < q) (hr : 0 < r) (hne : q ≠ r)
    (hq' : q ≤ Y) (hr' : r ≤ Y) (hy : Y ≤ X) (hk : K ≤ X)
    {S : Finset ℕ} (hs : S ⊆ X.primesLE) (ht : ∀ p ∈ S, Y < p)
    (hw : 0 < W) (hu : ∀ p ∈ S, p ≤ W) (j k : ℕ) (hj : 0 < j+k)
    (hpow : W^(j+k) ≤ X) :
    |excessPower X S j k q r K| ≤
      3 * ((2:ℝ)^(j+k-1) * (log 4 * (X:ℝ) / budget X)) + K / (Y:ℝ) := by
  have hh := only_long_products hq hr hne hq' hr' hy hk hs ht j k hj
  rw [longPower,spin_zero_short hu hw _ _ _ _ _ (by simpa [wordOf,sizeOfPair] using hpow),
    sub_zero] at hh
  exact hh

#print axioms truncated_powers
end ShiftOne
end
end
