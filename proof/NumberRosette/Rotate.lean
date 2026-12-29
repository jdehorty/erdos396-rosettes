module

public import NumberRosette.Slices
public import Chowla.Mellin.Target

@[expose] public section

/-! # A uniform bound with simultaneous periodic and logarithmic rotations -/
open Finset Real Chowla.Mellin Chowla.PrimeTwist.Spectrum
noncomputable section
namespace RosetteSieve

variable {L N M q b K : ℕ} {t z : ℝ}

lemma turn {u v : ℝ} (h : u ≤ v) (t : ℝ) :
    ‖osc t v - osc t u‖ ≤ (v-u) * |t| := by
  have he : osc t v - osc t u = (osc t (v-u)-1)*osc t u := by
    rw [sub_mul,one_mul,← osc_add,sub_add_cancel]
  rw [he,norm_mul,norm_osc,mul_one]
  have hh := Real.norm_exp_I_mul_ofReal_sub_one_le (x:=(v-u)*t)
  rwa [norm_eq_abs,abs_mul,abs_of_nonneg (sub_nonneg.mpr h)] at hh

theorem variation {B : ℝ} (_hB : 0 ≤ B) (g : ℕ → ℂ) (p : ℕ → ℝ)
    (hp : Monotone p) (t : ℝ) (h : ∀ k ≤ K, ‖∑ i ∈ range k, g i‖ ≤ B) :
    ‖∑ i ∈ range K, g i * osc t (p i)‖ ≤
      B * (1 + (p (K-1)-p 0)*|t|) := by
  have hr := sum_range_by_parts (fun i => osc t (p i)) g K
  simp only [smul_eq_mul] at hr
  have he : ∑ i ∈ range K, g i * osc t (p i) = ∑ i ∈ range K, osc t (p i) * g i :=
    sum_congr rfl fun _ _ => mul_comm _ _
  rw [he,hr]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_osc,one_mul]
  apply le_trans (add_le_add (h _ le_rfl) (norm_sum_le _ _))
  have hc : ∑ i ∈ range (K-1), ((p (i+1)-p i)*|t|)*B =
      (p (K-1)-p 0)*|t| *B := by rw [← sum_mul,← sum_mul,sum_range_sub]
  refine (add_le_add le_rfl (sum_le_sum (g:=fun i => ((p (i+1)-p i)*|t|)*B) ?_)).trans ?_
  case refine_2 => rw [hc]; exact le_of_eq (by ring)
  intro i hi
  rw [norm_mul]
  have e := hp (Nat.le_succ i)
  have hi' := mem_range.mp hi
  exact mul_le_mul (turn e t) (h (i+1) (by omega)) (norm_nonneg _)
    (mul_nonneg (sub_nonneg.mpr e) (abs_nonneg _))

variable [σ : Selection]

def twisted (L N : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ) (n : ℕ) :=
  (centeredBit L N n : ℂ)*χ n*osc t (log n)

theorem rotate (hl : 0 < L) (hn : 0 < N) (hc : 1 ≤ cut L N) (hm : Near L N M)
    (hq : 0 < q) (hq' : q^L ≤ N) (χ : DirichletCharacter ℂ q)
    (hb : 0 < b) (hml : b ≤ M) (hu : M ≤ 16*b) (t : ℝ) :
    ‖∑ n ∈ Icc b M, twisted L N χ t n‖ ≤ (q:ℝ) * fee L N M * (1+16*|t|) := by
  have he : Icc b M = Ico b (M+1) := by ext; simp
  rw [he,sum_Ico_eq_sum_range]
  let K := M+1-b
  let g := fun i : ℕ => (centeredBit L N (b+i) : ℂ)*χ (b+i:ℕ)
  let p := fun i : ℕ => log (b+i : ℕ)
  have hpos : (0:ℝ) < b := Nat.cast_pos.mpr hb
  have hmon : Monotone p := fun i j h => log_le_log (by positivity)
    (Nat.cast_le.mpr (Nat.add_le_add_left h _))
  have he' : b+(K-1) = M := by unfold K; omega
  have hvar : p (K-1)-p 0 ≤ 16 := by
    have htop : log M ≤ log (16*(b:ℝ)) := log_le_log (by have := hm.1; positivity)
      (by exact_mod_cast hu)
    rw [log_mul (by norm_num) hpos.ne'] at htop
    unfold p
    rw [he',Nat.add_zero]
    linarith [log_le_self (show (0:ℝ) ≤ 16 by norm_num)]
  have hB := mul_nonneg (Nat.cast_nonneg (α:=ℝ) q) (fee_nonneg hc M)
  apply le_trans (variation (K:=K) hB g p hmon t ?_)
  · exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right hvar (abs_nonneg _))) hB
  intro k hk
  exact periodic hl hn hc hm hq hq' χ hb (fun i hi => by unfold K at hk; omega)

omit σ in
theorem block_bounds (hz : 1 ≤ z) :
    0 < ⌈z/4⌉₊ ∧ ⌈z/4⌉₊ ≤ ⌊4*z⌋₊ ∧ ⌊4*z⌋₊ ≤ 16*⌈z/4⌉₊ ∧
    z ≤ (⌊4*z⌋₊:ℝ) ∧ (⌊4*z⌋₊:ℝ) ≤ 4*z := by
  have h₁ := Nat.le_ceil (z/4)
  have h₂ := Nat.lt_floor_add_one (4*z)
  have h₃ := Nat.floor_le (show 0 ≤ 4*z by linarith)
  exact ⟨Nat.ceil_pos.mpr (by linarith),Nat.ceil_le.mpr (by linarith),
    by exact_mod_cast (show (⌊4*z⌋₊:ℝ) ≤ 16*⌈z/4⌉₊ by linarith),by linarith,h₃⟩

theorem block_turn (hl : 0 < L) (hn : 0 < N) (hc : 1 ≤ cut L N)
    (hz : 1 ≤ z) (hm : Near L N ⌊4*z⌋₊)
    (hq : 0 < q) (hq' : q^L ≤ N) (χ : DirichletCharacter ℂ q) (t : ℝ) :
    ‖∑ n ∈ block z 4, twisted L N χ t n‖ ≤
      (q:ℝ) * fee L N ⌊4*z⌋₊ * (1+16*|t|) := by
  obtain ⟨hb,hml,hu,_⟩ := block_bounds hz
  exact rotate hl hn hc hm hq hq' χ hb hml hu t

end RosetteSieve
#print axioms RosetteSieve.block_turn
