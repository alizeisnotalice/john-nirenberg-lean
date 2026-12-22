module

public import JohnNirenberg.JumpCredit

@[expose] public section

/-! Counting nearby ancestor midpoints in a single coordinate. All coordinates
are expressed in units of the current side length. -/
noncomputable section
namespace JohnNirenberg.Three.Tensor

def flag (r c : ℝ) : ℝ := if -r < c ∧ c < 1+r then 1 else 0
def onLeft (c : ℝ) : ℝ := if -1 < c ∧ c ≤ 0 then 1 else 0
def onRight (c : ℝ) : ℝ := if 1 ≤ c ∧ c < 2 then 1 else 0
def Outside (c : ℝ) := c ≤ 0 ∨ 1 ≤ c

variable {k : ℕ} {c : Fin k → ℝ}

structure Sparse (c : Fin k → ℝ) : Prop where
  outside : ∀ j, Outside (c j)
  left : ∑ j, onLeft (c j) ≤ 1
  right : ∑ j, onRight (c j) ≤ 1
  two : ∑ j, flag 2 (c j) ≤ 3
  four : ∑ j, flag 4 (c j) ≤ 4
  eight : ∑ j, flag 8 (c j) ≤ 5

def push (c : Fin k → ℝ) (b : Bool) : Fin (k+1) → ℝ :=
  Fin.cons (refinePos (1/2) b) (fun j => refinePos (c j) b)

lemma flag_nonneg (r c : ℝ) : 0 ≤ flag r c := by unfold flag; split <;> norm_num
lemma flag_one (r c : ℝ) : flag r c ≤ 1 := by unfold flag; split <;> norm_num

lemma flag_child (r c : ℝ) (b : Bool) :
    flag (2*r) (refinePos c b) ≤ flag r c := by
  unfold flag
  split
  next h =>
    have hh : -r < c ∧ c < 1+r := by
      cases b <;> simp only [refine_false,refine_true] at h
        <;> constructor <;> linarith
    rw [ite_eq_left hh]
  next _ => split <;> norm_num

lemma Sparse.one (h : Sparse c) : ∑ j, flag 1 (c j) ≤ 2 := by
  apply le_trans (b := ∑ j, (onLeft (c j) + onRight (c j)))
  · apply Finset.sum_le_sum
    intro j _
    have ho := h.outside j
    unfold Outside at ho
    unfold flag onLeft onRight
    split_ifs <;> grind
  rw [Finset.sum_add_distrib]
  linarith [h.left,h.right]

lemma grow_count {r a : ℝ} (h : ∑ j, flag r (c j) ≤ a) (b : Bool) :
    ∑ j, flag (2*r) (push c b j) ≤ 1+a := by
  rw [Fin.sum_univ_succ]
  simp only [push, Fin.cons_zero, Fin.cons_succ]
  exact add_le_add (flag_one _ _)
    ((Finset.sum_le_sum (fun j _ => flag_child r (c j) b)).trans h)

lemma Sparse.child (h : Sparse c) (b : Bool) : Sparse (push c b) := by
  constructor
  · intro j
    cases j using Fin.cases with
    | zero => cases b <;> norm_num [push,refine_false,refine_true,Outside]
    | succ j =>
      have ho := h.outside j
      simp only [push, Fin.cons_succ]
      unfold Outside at ho ⊢
      cases b <;> simp only [refine_false,refine_true] <;> rcases ho with ho|ho
      · left; linarith
      · right; linarith
      · left; linarith
      · right; linarith
  · rw [Fin.sum_univ_succ]
    cases b
    · simp only [push, Fin.cons_zero, Fin.cons_succ, refine_false]
      rw [show onLeft (2*(1/2)) = 0 by norm_num [onLeft], zero_add]
      apply le_trans _ h.left
      apply Finset.sum_le_sum
      intro j _
      unfold onLeft
      split_ifs <;> grind
    · have he (j : Fin k) : onLeft (2*c j-1) = 0 := by
        unfold onLeft
        have ho := h.outside j
        unfold Outside at ho
        rw [ite_eq_right (by intro he; rcases ho with ho|ho <;> linarith)]
      simp only [push, Fin.cons_zero, Fin.cons_succ, refine_true, he, Finset.sum_const_zero]
      norm_num [onLeft]
  · rw [Fin.sum_univ_succ]
    cases b
    · have he (j : Fin k) : onRight (2*c j) = 0 := by
        unfold onRight
        have ho := h.outside j
        unfold Outside at ho
        rw [ite_eq_right (by intro he; rcases ho with ho|ho <;> linarith)]
      simp only [push, Fin.cons_zero, Fin.cons_succ, refine_false, he, Finset.sum_const_zero]
      norm_num [onRight]
    · simp only [push, Fin.cons_zero, Fin.cons_succ, refine_true]
      rw [show onRight (2*(1/2)-1) = 0 by norm_num [onRight], zero_add]
      apply le_trans _ h.right
      apply Finset.sum_le_sum
      intro j _
      unfold onRight
      split_ifs <;> grind
  · convert grow_count h.one b using 1 <;> norm_num
  · convert grow_count h.two b using 1 <;> norm_num
  · convert grow_count h.four b using 1 <;> norm_num

end JohnNirenberg.Three.Tensor
