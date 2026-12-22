module

public import JohnNirenberg.Expansion
public import JohnNirenberg.Rows

@[expose] public section

/-! The centered parent function on the grid, with the signed jumps given
by the actual slices from the parent energy. -/
noncomputable section
namespace JohnNirenberg.Three.Tensor
open Masks Set Function
variable {d n : ℕ} (u : Sign d → ℝ)

def rootVal (n : ℕ) (x : GridPoint d n) :=
  G u n ((matrix d n).symm x) - (paths d n).avg (G u n)

def signed (e : Bool) (s : ℝ) := if e then -s else s

def increment (w : Path d n) (i : Fin d) (e : Bool) (j : ℕ) :=
  slice u (Masks.hidden d) w i e j - slice u (Masks.hidden d) w i e (j+1)

def rootJump (i : Fin d) (q : Index n) (x : GridPoint d n) :=
  signed q.1 (increment u ((matrix d n).symm x) i q.1 q.2.val)

lemma root_ignore (i : Fin d) (q : Index n) : Ignores i (rootJump u i q) := by
  intro x a
  simp only [rootJump, increment, slice, hold_update]

lemma root_expand (x : GridPoint d n) (i : Fin d) (a : Axis n) :
    G u n ((matrix d n).symm (update x i a)) =
    slice u (Masks.hidden d) ((matrix d n).symm x) i false n +
    ∑ e : Bool, ∑ j ∈ Finset.range n,
      side e j a * increment u ((matrix d n).symm x) i e j := by
  rw [G, expansion (gap u) gain (Masks.hidden d) _ i]
  simp only [sideSum, layer, hold_update, Equiv.apply_symm_apply, update_self, increment, slice]

lemma root_diff (i : Fin d) (x : GridPoint d n) (a b : Axis n) :
    rootVal u n (update x i a) - rootVal u n (update x i b) =
      ∑ q : Index n, (leftOf (pos (1/2) (1/2) q) a -
        leftOf (pos (1/2) (1/2) q) b) * rootJump u i q x := by
  unfold rootVal
  rw [sub_sub_sub_cancel_right, root_expand, root_expand, add_sub_add_left_eq_sub,
    ← Finset.sum_sub_distrib, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro e _
  rw [← Finset.sum_sub_distrib, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  change side e j.val a * _ - side e j.val b * _ =
    (leftOf (cut e j.val) a - leftOf (cut e j.val) b) *
    signed e (increment u ((matrix d n).symm x) i e j.val)
  unfold side signed
  split <;> ring

def root (n : ℕ) : Row d n where
  value := rootVal u n
  center _ := 1/2
  radius := 1/2
  positive := by norm_num
  wt _ := 1
  one _ := le_rfl
  near _ _ := rfl
  jump := rootJump u
  ignore := root_ignore u
  align _ q := cut_align q.1 q.2.val q.2.isLt
  diff := root_diff u

lemma root_mean (n : ℕ) : (grid d n).avg (root u n).value = 0 := by
  change (grid d n).avg (rootVal u n) = _
  unfold rootVal
  rw [Law.avg_sub, path_avg (G u n), Law.avg_const, sub_self]

lemma root_value (P : Cube d) (n : ℕ) {x : Point d} (hx : x ∈ P.carrier) :
    (root u n).value (label P n x) = W P u n x := by
  rw [W, centered, indicator_of_mem hx]
  simp only [root, rootVal, label, Equiv.symm_apply_apply]

lemma root_square (i : Fin d) (e : Bool) (j : Fin n) (x : GridPoint d n) :
    rootJump u i (e,j) x ^ 2 =
    jumpSq u (Masks.hidden d) ((matrix d n).symm x) i e j.val := by
  cases e <;> simp only [rootJump, signed, increment, jumpSq, Bool.false_eq_true,
    ite_false, ite_true, neg_sq]

end JohnNirenberg.Three.Tensor
