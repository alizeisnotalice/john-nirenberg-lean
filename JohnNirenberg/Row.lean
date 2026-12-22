module

public import JohnNirenberg.Reciprocal

@[expose] public section

/-! A row is one ancestor viewed in the current unit cube. Its coordinate
jumps have geometrically spaced distances from its center. -/
noncomputable section
namespace JohnNirenberg.Three.Tensor
open Set Masks Function
variable {d n : ℕ}

abbrev Index (n : ℕ) := Bool × Fin n

def offset (r : ℝ) (j : ℕ) := r * (1/3:ℝ)^(j+1)
def pos (c r : ℝ) (q : Index n) :=
  if q.1 then c + offset r q.2.val else c - offset r q.2.val

lemma offset_pos {r : ℝ} (h : 0 < r) (j : ℕ) : 0 < offset r j := by
  unfold offset
  positivity

lemma offset_ratio {r : ℝ} (h : 0 < r) {j k : ℕ} (hjk : j < k) :
    3 * offset r k ≤ offset r j := by
  have he : (1/3:ℝ)^(k+1) ≤ (1/3:ℝ)^(j+1+1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  rw [pow_succ _ (j+1)] at he
  unfold offset
  linarith only [mul_le_mul_of_nonneg_left he h.le]

lemma pos_next (c r : ℝ) (q : Index n) (b : Bool) :
    pos (refinePos c b) (2*r) q = refinePos (pos c r q) b := by
  unfold pos offset refinePos
  split <;> ring

lemma pos_abs {r : ℝ} (h : 0 < r) (c : ℝ) (q : Index n) :
    |pos c r q - c| = offset r q.2.val := by
  unfold pos
  split
  · rw [add_sub_cancel_left, abs_of_pos (offset_pos h _)]
  · rw [sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_pos (offset_pos h _)]

lemma far_unique {c r : ℝ} (hc : ¬Near c) (hr : 0 < r) {a b : Index n}
    (ha : pos c r a ∈ Ioo (0:ℝ) 1) (hb : pos c r b ∈ Ioo (0:ℝ) 1) : a = b := by
  obtain ⟨e,j⟩ := a
  obtain ⟨f,k⟩ := b
  simp only [pos, mem_Ioo, Near, not_and_or, not_lt] at ha hb hc
  have hj := offset_pos hr j.val
  have hk := offset_pos hr k.val
  have hef : e = f := by
    cases e <;> cases f <;> simp_all only [Bool.false_eq_true, ite_false, ite_true] <;>
      rcases hc with h|h <;> exfalso <;> linarith
  subst f
  suffices j.val = k.val from congrArg (Prod.mk e) (Fin.ext this)
  rcases lt_trichotomy j.val k.val with h|h|h
  · have := offset_ratio hr h
    cases e <;> simp only [Bool.false_eq_true, ite_false, ite_true] at ha hb <;>
      rcases hc with h|h <;> exfalso <;> linarith
  · exact h
  · have := offset_ratio hr h
    cases e <;> simp only [Bool.false_eq_true, ite_false, ite_true] at ha hb <;>
      rcases hc with h|h <;> exfalso <;> linarith

structure Row (d n : ℕ) where
  value : GridPoint d n → ℝ
  center : Fin d → ℝ
  radius : ℝ
  positive : 0 < radius
  wt : Fin d → ℝ
  one : ∀ i, 1 ≤ wt i
  near : ∀ i, Near (center i) → wt i = 1
  jump : Fin d → Index n → GridPoint d n → ℝ
  ignore : ∀ i q, Ignores i (jump i q)
  align : ∀ i (q : Index n), Aligned n (pos (center i) radius q)
  diff : ∀ i x a b, value (update x i a) - value (update x i b) =
    ∑ q : Index n, (leftOf (pos (center i) radius q) a -
      leftOf (pos (center i) radius q) b) * jump i q x

namespace Row
variable (R : Row d n)
def atPos (i : Fin d) (q : Index n) := pos (R.center i) R.radius q

def child (v : Sign d) : Row d n where
  value x := R.value (descend v x)
  center i := refinePos (R.center i) (v i)
  radius := 2*R.radius
  positive := mul_pos zero_lt_two R.positive
  wt i := weightNext (R.center i) (R.wt i) (v i)
  one i := weightNext_one (R.one i) _ _
  near i h := by rw [weightNext, ite_eq_left h]
  jump i q x := R.jump i q (descend v x)
  ignore i q := (R.ignore i q).desc v
  align i q := by rw [pos_next]; exact (R.align i q).next (v i)
  diff i x a b := by
    rw [descend_update, descend_update, R.diff]
    simp_rw [pos_next, leftOf_down (R.align i _)]

lemma child_pos (v : Sign d) (i : Fin d) (q : Index n) :
    (R.child v).atPos i q = refinePos (R.atPos i q) (v i) :=
  pos_next _ _ _ _

end Row
end JohnNirenberg.Three.Tensor
