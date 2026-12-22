module

public import JohnNirenberg.CenterCount

@[expose] public section

/-! Reciprocal weight bound. At most five strict ancestors stay near the
current interval. Every other reciprocal contracts by a factor 1/√2. -/
noncomputable section
namespace JohnNirenberg.Three.Tensor
variable {k : ℕ} {c w : Fin k → ℝ}

def pushWeights (c w : Fin k → ℝ) (b : Bool) : Fin (k+1) → ℝ :=
  Fin.cons (weightNext (1/2) 1 b) (fun j => weightNext (c j) (w j) b)

structure Ready (c w : Fin k → ℝ) : Prop where
  sparse : Sparse c
  one : ∀ j, 1 ≤ w j
  near : ∀ j, Near (c j) → w j = 1
  sum : 1 + ∑ j, 1 / w j ≤ K

lemma flag_eight (c : ℝ) : flag 8 c = if Near c then 1 else 0 := by
  norm_num [flag, Near]

lemma reciprocal_step {c w : ℝ} (hn : Near c → w = 1) (b : Bool) :
    τ * (1 / weightNext c w b) = 1 / w + (τ-1)*flag 8 (refinePos c b) := by
  rw [weightNext, flag_eight]
  split
  next h => rw [hn (near_prev h)]; ring
  next _ =>
    rw [one_div, mul_inv, ← mul_assoc, mul_inv_cancel₀ τ_pos.ne']
    ring

lemma Ready.child (h : Ready c w) (b : Bool) : Ready (push c b) (pushWeights c w b) := by
  refine ⟨h.sparse.child b, ?_, ?_, ?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact weightNext_one le_rfl _ _
    | succ j => exact weightNext_one (h.one j) _ _
  · intro i
    cases i using Fin.cases <;> simp only [push,pushWeights,Fin.cons_zero,Fin.cons_succ,
      weightNext] <;> intro hj <;> rw [ite_eq_left hj]
  · have he : τ * (∑ j, 1 / pushWeights c w b j) =
        (1 + ∑ j, 1 / w j) + (τ-1)*(∑ j, flag 8 (push c b j)) := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ (f := fun i => flag 8 (push c b i))]
      simp only [pushWeights, push, Fin.cons_zero, Fin.cons_succ, mul_add, Finset.mul_sum]
      rw [reciprocal_step (fun _ => rfl)]
      simp_rw [reciprocal_step (h.near _)]
      rw [Finset.sum_add_distrib]
      ring
    apply (mul_le_mul_iff_right₀ τ_pos).mp
    have h₁ := h.sum
    have h₂ := mul_le_mul_of_nonneg_left (h.sparse.child b).eight (sub_nonneg.mpr τ_one)
    rw [mul_add, he]
    have hk : K = 7+τ := rfl
    rw [hk] at h₁ ⊢
    linarith only [h₁,h₂,τ_sq]

lemma ready_empty (c w : Fin 0 → ℝ) : Ready c w := by
  constructor
  · constructor <;> simp
  · simp
  · simp
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, K, add_zero]
    linarith [Real.sqrt_nonneg 2]

end JohnNirenberg.Three.Tensor
