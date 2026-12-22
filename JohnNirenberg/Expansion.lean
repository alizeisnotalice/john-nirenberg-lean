module

public import JohnNirenberg.Cut

@[expose] public section

/-! Exact slice expansion on one coordinate. When a letter is visible the
corresponding sum telescopes. A missing letter passes to a shorter word. -/
noncomputable section
namespace JohnNirenberg.Three.Tensor
open Masks Function
variable {n d : ℕ}

def layer (z : Mask d → ℝ) (F : ℝ → ℝ) (m : Mask d) (w : Path d n) (i : Fin d)
    (e : Bool) (j : ℕ) := F (total z n m (hold w i e j))

def sideSum (z : Mask d → ℝ) (F : ℝ → ℝ) (m : Mask d) (w : Path d n) (i : Fin d)
    (e : Bool) :=
  ∑ j ∈ Finset.range n, side e j (matrix d n w i) *
    (layer z F m w i e j - layer z F m w i e (j+1))

lemma hold_end (w : Path d n) (i : Fin d) (e : Bool) :
    hold w i e n = hold w i false n := by
  funext t
  simp only [hold, ite_eq_right (not_le.mpr t.isLt)]

variable (z : Mask d → ℝ) (F : ℝ → ℝ) (m : Mask d) {a : Mask d}
  (w : Path d n) {i : Fin d}

lemma first_visible {b : Bool} (h : a i = some b) :
    layer z F m (Fin.cons a w) i b 0 = F (total z (n+1) m (Fin.cons a w)) := by
  have hv := merge_visible m a i b
  have he : update a i (some b) = a := h ▸ update_eq_self i a
  rw [he] at hv
  rw [layer, hold_zero, total_cons, he, total_known hv, total_cons]

lemma sum_visible {b : Bool} (h : a i = some b) (e : Bool) :
    sideSum z F m (Fin.cons a w) i e =
      if e = b then F (total z (n+1) m (Fin.cons a w)) -
        layer z F m (Fin.cons a w) i false (n+1) else 0 := by
  by_cases he : e = b
  · subst e
    simp only [sideSum, side_visible w h, ite_true, one_mul]
    rw [Finset.sum_range_sub' (layer z F m (Fin.cons a w) i b), first_visible z F m w h]
    unfold layer
    rw [hold_end _ _ b]
  · simp only [sideSum, side_visible w h, ite_eq_right he, zero_mul, Finset.sum_const_zero]

lemma layer_middle (h : a i = none) (e : Bool) (j : ℕ) :
    layer z F m (Fin.cons a w) i e (j+1) =
      layer z (fun x => F (z m + x)) (merge m a) w i e j := by
  have he : update a i none = a := h ▸ update_eq_self i a
  rw [layer, hold_succ, total_cons, he]
  rfl

lemma sum_middle (h : a i = none) (e : Bool) :
    sideSum z F m (Fin.cons a w) i e =
      sideSum z (fun x => F (z m + x)) (merge m a) w i e := by
  rw [sideSum, Finset.sum_range_succ', side_middle_zero w h, zero_mul, add_zero]
  simp only [sideSum, side_middle_succ w h, layer_middle z F m w h]

lemma expansion (i : Fin d) :
    F (total z n m w) = layer z F m w i false n + ∑ e, sideSum z F m w i e := by
  induction n generalizing F m with
  | zero => simp [sideSum,layer,total]
  | succ n ih =>
    rw [← Fin.cons_self_tail w]
    generalize w 0 = a
    generalize Fin.tail w = v
    cases h : a i with
    | none =>
      simp_rw [layer_middle z F m v h, sum_middle z F m v h, total_cons]
      exact ih (fun x => F (z m + x)) (merge m a) v
    | some b =>
      simp_rw [sum_visible z F m v h]
      rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
      ring

lemma hold_update (x : GridPoint d n) (i : Fin d) (a : Axis n) (e : Bool) (j : ℕ) :
    hold ((matrix d n).symm (update x i a)) i e j = hold ((matrix d n).symm x) i e j := by
  funext t l
  by_cases h : l = i
  · subst l
    simp [hold]
  · simp [hold, update_of_ne h, matrix]

end JohnNirenberg.Three.Tensor
