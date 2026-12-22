module

public import JohnNirenberg.JumpBudget

@[expose] public section

/-! Local payment for one jump. A jump on a boundary has zero residual.
The near-to-far transition uses the exact constant 5/128. -/
noncomputable section
namespace JohnNirenberg.Three.Tensor
open Set Masks

def Near (c : ℝ) : Prop := -8 < c ∧ c < 9
instance (c : ℝ) : Decidable (Near c) := by unfold Near; infer_instance

def weightNext (c w : ℝ) (b : Bool) :=
  if Near (refinePos c b) then 1 else τ*w

def credit (c w p : ℝ) :=
  if p ∈ Ioo (0:ℝ) 1 then
    if Near c then η*|p-c| else farBudget w p
  else 0

def nextCredit (c w p : ℝ) (b : Bool) :=
  credit (refinePos c b) (weightNext c w b) (refinePos p b)

def active (p t : ℝ) := if p ∈ Ioo (0:ℝ) 1 then t else 0

variable {c w p : ℝ}

lemma near_prev {b : Bool} (h : Near (refinePos c b)) : Near c := by
  cases b <;> simp only [Near, refine_false, refine_true] at h ⊢ <;> constructor <;> linarith

lemma weightNext_one (hw : 1 ≤ w) (c : ℝ) (b : Bool) : 1 ≤ weightNext c w b := by
  unfold weightNext
  split
  · exact le_rfl
  · exact one_le_mul_of_one_le_of_one_le τ_one hw

lemma credit_nonneg (hw : 1 ≤ w) (c p : ℝ) : 0 ≤ credit c w p := by
  unfold credit
  split
  next h =>
    split
    · exact mul_nonneg η_pos.le (abs_nonneg _)
    · exact far_nonneg hw (Ioo_subset_Icc_self h)
  · exact le_rfl

lemma far_distance (hc : ¬Near c) (p : ℝ) : 8 + tent p ≤ |p-c| := by
  unfold Near at hc
  rcases not_and_or.mp hc with h|h
  · linarith [le_abs_self (p-c), min_le_left p (1-p), show tent p = min p (1-p) by rfl]
  · linarith [neg_le_abs (p-c), min_le_right p (1-p), show tent p = min p (1-p) by rfl]

lemma first_credit (c p : ℝ) :
    credit c (if Near c then 1 else τ) p ≤ η*|p-c| := by
  unfold credit
  split
  next h =>
    by_cases hc : Near c
    · simp only [ite_eq_left hc, le_refl]
    · simp only [ite_eq_right hc]
      exact (entry (Ioo_subset_Icc_self h)).trans
        (mul_le_mul_of_nonneg_left (far_distance hc p) η_pos.le)
  · exact mul_nonneg η_pos.le (abs_nonneg _)

lemma next_near (c p : ℝ) (b : Bool) : nextCredit c 1 p b ≤ 2 * (η*|p-c|) := by
  unfold nextCredit weightNext
  rw [mul_one]
  apply (first_credit _ _).trans
  rw [refinePos, refinePos, show 2*p - digit b - (2*c - digit b) = 2*(p-c) by ring,
    abs_mul, abs_of_pos zero_lt_two]
  exact le_of_eq (by ring)

lemma inactive_child (c w : ℝ) {b : Bool} (h : refinePos p b ∉ Ioo (0:ℝ) 1) :
    nextCredit c w p b = 0 := by rw [nextCredit, credit, ite_eq_right h]

lemma next_far (hw : 1 ≤ w) (hc : ¬Near c) {b : Bool}
    (h : refinePos p b ∈ Icc (0:ℝ) 1) :
    nextCredit c w p b ≤ farBudget (τ*w) (refinePos p b) := by
  have hf : ¬ Near (refinePos c b) := fun he => hc (near_prev he)
  unfold nextCredit credit weightNext
  simp only [ite_eq_right hf]
  split
  · exact le_rfl
  · exact far_nonneg (one_le_mul_of_one_le_of_one_le τ_one hw) h

lemma credit_terminal (hw : 1 ≤ w) (hn : Near c → w = 1) (p : ℝ) :
    (w-1)*active p (V p) ≤ credit c w p := by
  by_cases h : Near c
  · simp only [hn h, sub_self, zero_mul]
    exact credit_nonneg le_rfl _ _
  rw [credit, active]
  split
  · exact far_terminal hw p
  · simp

lemma credit_step (hw : 1 ≤ w) (hn : Near c → w = 1) (p : ℝ) :
    (w-1)*active p (tent p^2) + fair.avg (nextCredit c w p) ≤ credit c w p := by
  rw [fair_avg]
  by_cases hp : p ∈ Ioo (0:ℝ) 1
  · have h₀ := hp.1
    have h₁ := hp.2
    simp only [active, credit, ite_eq_left hp]
    by_cases hc : Near c
    · rw [hn hc, ite_eq_left hc, sub_self, zero_mul, zero_add]
      rcases le_total p (1/2) with h|h
      · rw [inactive_child c 1 (b := true) (by rw [refine_true,mem_Ioo]; intro hh; linarith)]
        linarith [next_near c p false]
      · rw [inactive_child c 1 (b := false) (by rw [refine_false,mem_Ioo]; intro hh; linarith)]
        linarith [next_near c p true]
    · rw [ite_eq_right hc]
      rcases le_total p (1/2) with h|h
      · rw [inactive_child c w (b := true) (by rw [refine_true,mem_Ioo]; intro hh; linarith)]
        have hh := next_far hw hc (p := p) (b := false)
          (by rw [refine_false]; constructor <;> linarith)
        rw [refine_false] at hh
        linarith only [hh, far_left hw h]
      · rw [inactive_child c w (b := false) (by rw [refine_false,mem_Ioo]; intro hh; linarith)]
        have hh := next_far hw hc (p := p) (b := true)
          (by rw [refine_true]; constructor <;> linarith)
        rw [refine_true] at hh
        linarith only [hh, far_right hw h]
  · have h (b : Bool) : refinePos p b ∉ Ioo (0:ℝ) 1 := by
      intro he
      apply hp
      cases b <;> simp only [refine_false,refine_true,mem_Ioo] at he ⊢ <;> constructor <;> linarith
    simp [active, credit, hp, inactive_child c w (h false), inactive_child c w (h true)]

end JohnNirenberg.Three.Tensor
