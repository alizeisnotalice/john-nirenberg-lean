module

public import JohnNirenberg.Resample

@[expose] public section

/-! Projection of one interval indicator to a coordinate and to its two halves. -/
noncomputable section
namespace JohnNirenberg.Three.Tensor
open Masks Set
variable {n : ℕ} {p : ℝ}

def refinePos (p : ℝ) (b : Bool) := 2*p - digit b
def Aligned (n : ℕ) (p : ℝ) : Prop := ∃ z : ℤ, (3:ℝ)^n * p = z
def leftOf (p : ℝ) (x : Axis n) : ℝ := if (x.val:ℝ) < 3^n * p then 1 else 0
def V (p : ℝ) := p*(1-p)
def tent (p : ℝ) := min p (1-p)

lemma refine_false (p : ℝ) : refinePos p false = 2*p := by norm_num [refinePos, digit, bitIndex]
lemma refine_true (p : ℝ) : refinePos p true = 2*p-1 := by norm_num [refinePos, digit, bitIndex]

lemma Aligned.next (h : Aligned n p) (b : Bool) : Aligned n (refinePos p b) := by
  obtain ⟨z,hz⟩ := h
  refine ⟨2*z - 3^n * (digit b:ℤ), ?_⟩
  unfold refinePos
  push_cast
  linear_combination 2 * hz

lemma leftOf_down (h : Aligned n p) (b : Bool) (a : Axis n) :
    leftOf p (down b a) = leftOf (refinePos p b) a := by
  obtain ⟨z,hz⟩ := h
  have he : (3:ℝ)^n * refinePos p b = 2*(z:ℝ) - 3^n * digit b := by
    unfold refinePos
    linear_combination 2 * hz
  rw [leftOf, leftOf, hz, he]
  have hi : ((down b a).val:ℝ) < z ↔ (a.val:ℝ) < 2*z - 3^n * digit b := by
    have hh : ((down b a).val:ℤ) < z ↔ (a.val:ℤ) < 2*z - 3^n * (digit b:ℤ) := by
      have hl := down_bounds b a
      have H : (3:ℤ)^n * digit b = (↑(3^n * digit b : ℕ):ℤ) := by push_cast; rfl
      rw [H]
      omega
    exact_mod_cast hh
  simp only [hi]

lemma leftOf_low (h : p ≤ 0) (a : Axis n) : leftOf p a = 0 := by
  rw [leftOf, ite_eq_right (not_lt.mpr ((mul_nonpos_of_nonneg_of_nonpos
    (by positivity) h).trans (by positivity)))]

lemma leftOf_high (h : 1 ≤ p) (a : Axis n) : leftOf p a = 1 := by
  have ha : (a.val:ℝ) < 3^n := by exact_mod_cast a.isLt
  rw [leftOf, ite_eq_left (ha.trans_le (le_mul_of_one_le_right (by positivity) h))]

lemma leftOf_diff (h : p ∉ Ioo (0:ℝ) 1) (a b : Axis n) : leftOf p a - leftOf p b = 0 := by
  rw [mem_Ioo, not_and_or] at h
  rcases h with h|h
  · rw [leftOf_low (le_of_not_gt h), leftOf_low (le_of_not_gt h), sub_self]
  · rw [leftOf_high (le_of_not_gt h), leftOf_high (le_of_not_gt h), sub_self]

lemma sum_cut (N k : ℕ) (h : k ≤ N) : (∑ i : Fin N, if i.val < k then (1:ℝ) else 0) = k := by
  have he : (Finset.range N).filter (fun i => i < k) = Finset.range k := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < k then (1:ℝ) else 0),
    ← Finset.sum_filter, he]
  simp

lemma avg_leftOf (h : Aligned n p) (hp : p ∈ Icc (0:ℝ) 1) :
    (axis n).avg (leftOf p) = p := by
  obtain ⟨z,hz⟩ := h
  have h₀ : 0 ≤ z := by
    have hh := (mul_nonneg (by positivity : (0:ℝ) ≤ 3^n) hp.1).trans_eq hz
    exact_mod_cast hh
  have hk : (3:ℝ)^n * p = z.toNat := hz.trans (by exact_mod_cast (Int.toNat_of_nonneg h₀).symm)
  have hk' : z.toNat ≤ 3^n := by
    have hh := hk.ge.trans (mul_le_of_le_one_right (by positivity) hp.2)
    exact_mod_cast hh
  simp only [Law.avg, axis, leftOf, hk, Nat.cast_lt, ← Finset.mul_sum, sum_cut _ _ hk']
  rw [← hk]
  field_simp

lemma var_leftOf (h : Aligned n p) (hp : p ∈ Icc (0:ℝ) 1) :
    (axis n).variance (leftOf p) = V p := by
  have he : (fun a : Axis n => leftOf p a ^ 2) = leftOf p := by
    funext a
    unfold leftOf
    split <;> norm_num
  rw [Law.variance, he, avg_leftOf h hp, V]
  ring

lemma diff_halves (h : Aligned n p) (hp : p ∈ Icc (0:ℝ) 1) :
    (axis n).avg (leftOf (refinePos p false)) - (axis n).avg (leftOf (refinePos p true)) =
      2 * tent p := by
  have hl := h.next false
  have hr := h.next true
  rw [refine_false] at hl ⊢
  rw [refine_true] at hr ⊢
  have := hp.1
  have := hp.2
  rcases le_total p (1/2) with he|he
  · rw [avg_leftOf hl ⟨by linarith,by linarith⟩, tent, min_eq_left (by linarith)]
    simp only [show (leftOf (2*p-1) : Axis n → ℝ) = fun _ => 0 from
      funext (leftOf_low (by linarith)), Law.avg_const, sub_zero]
  · rw [avg_leftOf hr ⟨by linarith,by linarith⟩, tent, min_eq_right (by linarith)]
    rw [show (leftOf (2*p) : Axis n → ℝ) = fun _ => 1 from funext (leftOf_high (by linarith)),
      Law.avg_const]
    ring

end JohnNirenberg.Three.Tensor
