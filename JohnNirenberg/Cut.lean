module

public import JohnNirenberg.Row

@[expose] public section

/-! The cuts at insertion are boundaries of the nested middle thirds.
Going through a middle letter deletes exactly one level of the cuts. -/
noncomputable section
namespace JohnNirenberg.Three.Tensor
open Masks Set
variable {n d : ℕ}

def cut (e : Bool) (j : ℕ) :=
  if e then (1:ℝ)/2 + offset (1/2) j else (1:ℝ)/2 - offset (1/2) j

def side (e : Bool) (j : ℕ) (a : Axis n) :=
  if e then 1 - leftOf (cut e j) a else leftOf (cut e j) a

lemma cut_first (e : Bool) : 3 * cut e 0 = if e then 2 else 1 := by
  cases e <;> norm_num [cut,offset]

lemma cut_succ (e : Bool) (j : ℕ) : 3 * cut e (j+1) = 1 + cut e j := by
  unfold cut offset
  rw [pow_succ _ (j+1)]
  split <;> ring

lemma cut_mem (e : Bool) (j : ℕ) : 1 ≤ 3 * cut e j ∧ 3 * cut e j ≤ 2 := by
  induction j with
  | zero => rw [cut_first]; split <;> norm_num
  | succ j ih => rw [cut_succ]; constructor <;> linarith

lemma cut_interior (e : Bool) (j : ℕ) : cut e j ∈ Ioo (0:ℝ) 1 := by
  have := cut_mem e j
  constructor <;> linarith

lemma cut_align (e : Bool) (j : ℕ) (h : j < n) : Aligned n (cut e j) := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero =>
      refine ⟨(3:ℤ)^n * (if e then 2 else 1), ?_⟩
      rw [pow_succ, mul_assoc, cut_first]
      cases e <;> simp
    | succ j =>
      obtain ⟨z,hz⟩ := ih j (by omega)
      refine ⟨3^n + z, ?_⟩
      rw [pow_succ, mul_assoc, cut_succ, mul_add, hz]
      push_cast
      ring

lemma matrix_cons (a : Mask d) (w : Path d n) (i : Fin d) :
    ((matrix d (n+1) (Fin.cons a w) i).val:ℝ) =
      (matrix d n w i).val + (3:ℝ)^n * (triIndex (a i)).val := by
  change ((rank (n+1) (fun t => (Fin.cons a w : Path d (n+1)) t i)).val:ℝ) = _
  rw [rank_cons]
  have ht : Fin.tail (fun t => (Fin.cons a w : Path d (n+1)) t i) = fun t => w t i := by
    funext j
    simp [Fin.tail]
  rw [ht]
  simp [matrix]

variable {a : Mask d} {i : Fin d} (w : Path d n)

lemma side_middle_zero (h : a i = none) (e : Bool) :
    side e 0 (matrix d (n+1) (Fin.cons a w) i) = 0 := by
  have hl : ((matrix d n w i).val:ℝ) < 3^n := by exact_mod_cast (matrix d n w i).isLt
  have h₀ : (0:ℝ) ≤ (matrix d n w i).val := by positivity
  simp only [side, leftOf, matrix_cons, h, pow_succ, mul_assoc, cut_first,
    show (triIndex none).val = 1 from rfl, Nat.cast_one, mul_one]
  cases e <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
    split <;> first | norm_num; done | linarith

lemma side_middle_succ (h : a i = none) (e : Bool) (j : ℕ) :
    side e (j+1) (matrix d (n+1) (Fin.cons a w) i) = side e j (matrix d n w i) := by
  simp only [side, leftOf, matrix_cons, h, pow_succ, mul_assoc, cut_succ,
    show (triIndex none).val = 1 from rfl, Nat.cast_one, mul_one, mul_add]
  rw [add_comm _ ((3:ℝ)^n)]
  simp only [add_lt_add_iff_left]

lemma side_visible {b : Bool} (h : a i = some b) (e : Bool) (j : ℕ) :
    side e j (matrix d (n+1) (Fin.cons a w) i) = if e = b then 1 else 0 := by
  have hl : ((matrix d n w i).val:ℝ) < 3^n := by exact_mod_cast (matrix d n w i).isLt
  have h₀ : (0:ℝ) ≤ (matrix d n w i).val := by positivity
  have h₁ := mul_le_mul_of_nonneg_left (cut_mem e j).1 (by positivity : (0:ℝ) ≤ 3^n)
  have h₂ := mul_le_mul_of_nonneg_left (cut_mem e j).2 (by positivity : (0:ℝ) ≤ 3^n)
  simp only [side, leftOf, matrix_cons, h, pow_succ, mul_assoc]
  cases b <;> cases e <;> norm_num [triIndex] <;>
    first | linarith | split <;> first | norm_num; done | linarith

end JohnNirenberg.Three.Tensor
