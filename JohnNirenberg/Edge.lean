module

public import JohnNirenberg.Slice

@[expose] public section

/-! A single signed coordinate in the weighted jump energy. The probability
one third is absorbed exactly by conditioning on the missing letter. -/
noncomputable section
namespace JohnNirenberg.Three
open Masks Function
variable {d n : ℕ}

def edgeSum (u : Sign d → ℝ) (m : Mask d) (w : Path d n) (i : Fin d) (e : Bool) :=
  ∑ j ∈ Finset.range n, (1/3:ℝ)^(j+1) * jumpSq u m w i e j

def edge (u : Sign d → ℝ) (n : ℕ) (m : Mask d) (i : Fin d) (e : Bool) :=
  (paths d n).avg (fun w => edgeSum u m w i e)

lemma edge_zero (u : Sign d → ℝ) (m : Mask d) (i : Fin d) (e : Bool) : edge u 0 m i e = 0 := by
  simp [edge, edgeSum, Law.avg_const]

lemma edge_one (u : Sign d → ℝ) (m : Mask d) (i : Fin d) (e : Bool) : edge u 1 m i e = 0 := by
  simp [edge, edgeSum, jumpSq, slice, total, Law.avg_const]

lemma edge_known {m : Mask d} {i : Fin d} (hm : m i ≠ none) (u : Sign d → ℝ) (e : Bool) :
    edge u n m i e = 0 := by
  simp [edge, edgeSum, jump_known hm, Law.avg_const]

lemma edgeSum_cons (u : Sign d → ℝ) (m a : Mask d) (w : Path d n) (i : Fin d) (e : Bool) :
    edgeSum u m (Fin.cons a w) i e ≤ damp (gap u m)^2 * (1/3 *
      (change u (merge m (update a i none)) i e + edgeSum u (merge m (update a i none)) w i e)) := by
  rw [edgeSum, Finset.sum_range_succ', edgeSum, mul_add, Finset.mul_sum, mul_add, Finset.mul_sum,
    add_comm]
  apply add_le_add
  · have h := jump_first u m a w i e
    norm_num
    linarith
  · exact Finset.sum_le_sum fun j _ => by rw [jump_later, pow_succ _ (j+1)]; exact le_of_eq (by ring)

lemma missing_avg (X : Mask d → ℝ) (i : Fin d) (h : ∀ m : Mask d, m i ≠ none → X m = 0)
    (m : Mask d) :
    1/3 * (ternary d).avg (fun a => X (merge m (update a i none))) = observe reveal X m := by
  let Y := fun a => X (merge m a)
  have he (e : Bool) : pin Y i (some e) = 0 := by
    have hh : (fun a => Y (update a i (some e))) = fun _ => 0 :=
      funext fun a => h _ (merge_visible m a i e)
    rw [pin, hh, Law.avg_const]
  change 1/3 * pin Y i none = (ternary d).avg Y
  rw [← avg_pin _ i, letter_sum, he, he]
  ring

theorem edge_step (u : Sign d → ℝ) (n : ℕ) (m : Mask d) (i : Fin d) (e : Bool) :
    edge u (n+1) m i e ≤ damp (gap u m)^2 *
      observe reveal (fun a => change u a i e + edge u n a i e) m := by
  let X := fun a => change u a i e + edge u n a i e
  have h (a : Mask d) (ha : a i ≠ none) : X a = 0 := by
    simp [X, change, force_known ha, edge_known ha]
  have hh (a : Mask d) :
      (paths d n).avg (fun w => edgeSum u m (Fin.cons a w) i e) ≤
        damp (gap u m)^2 * (1/3 * X (merge m (update a i none))) := by
    apply le_trans ((paths d n).avg_mono (fun w => edgeSum_cons u m a w i e))
    rw [Law.avg_smul, Law.avg_smul, Law.avg_add, Law.avg_const]
    exact le_rfl
  rw [edge, paths, Law.tensor_cons]
  apply le_trans ((ternary d).avg_mono hh)
  rw [Law.avg_smul, Law.avg_smul, missing_avg X i h]

end JohnNirenberg.Three
