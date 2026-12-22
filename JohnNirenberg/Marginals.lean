module

public import JohnNirenberg.Observation

@[expose] public section

/-! Conditional averages on the uniform ternary product. Pinning one coordinate
does not require reducing the dimension of the ambient mask. -/
noncomputable section
namespace JohnNirenberg.Masks
open Function
variable {d : ℕ} {X : Mask d → ℝ}

def ternary (d : ℕ) := (letter reveal).tensor d
def pin (X : Mask d → ℝ) (i : Fin d) (a : Option Bool) :=
  (ternary d).avg (fun m => X (update m i a))

lemma letter_mass (a : Option Bool) : (letter reveal).mass a = 1/3 := by
  cases a <;> norm_num [letter, reveal]

lemma ternary_mass (m : Mask d) : (ternary d).mass m = (1/3:ℝ)^d := by
  simp [ternary, Law.tensor, letter_mass]

lemma letter_sum (f : Option Bool → ℝ) :
    (letter reveal).avg f = (f (some true) + f (some false) + f none) / 3 := by
  rw [letter_avg]
  unfold reveal
  dsimp only
  ring

lemma ternary_pos (m : Mask d) : 0 < (ternary d).mass m := by rw [ternary_mass]; positivity

lemma ternary_zero (h : ∀ m, 0 ≤ X m) (he : (ternary d).avg X = 0) (m : Mask d) :
    X m = 0 := by
  have hh : (ternary d).mass m * X m ≤ (ternary d).avg X :=
    Finset.single_le_sum (f := fun n => (ternary d).mass n * X n)
      (fun n _ => mul_nonneg (Law.nonneg _ _) (h n)) (Finset.mem_univ _)
  exact le_antisymm (nonpos_of_mul_nonpos_right (hh.trans_eq he) (ternary_pos m)) (h m)

def swapLetter (i : Fin d) (z : Option Bool × Mask d) : Option Bool × Mask d :=
  (z.2 i, update z.2 i z.1)

lemma swap_invol (i : Fin d) : Involutive (swapLetter i) := by
  rintro ⟨a,m⟩
  simp [swapLetter]

lemma avg_pin (X : Mask d → ℝ) (i : Fin d) : (letter reveal).avg (pin X i) = (ternary d).avg X := by
  let P := (letter reveal).prod (ternary d)
  let e : Option Bool × Mask d ≃ Option Bool × Mask d :=
    ⟨swapLetter i, swapLetter i, swap_invol i, swap_invol i⟩
  have h : P.avg (fun z => X (update z.2 i z.1)) = P.avg (fun z => X z.2) := by
    apply Fintype.sum_equiv e
    intro z
    simp only [P, Law.prod, letter_mass, ternary_mass]
    rfl
  have he : P.avg (fun z => X z.2) = (ternary d).avg X := by
    simp only [P, Law.avg_prod, Law.avg_const]
  exact (Law.avg_prod (letter reveal) (ternary d)
    (fun z => X (update z.2 i z.1))).symm.trans (h.trans he)

lemma pin_nonneg (h : ∀ m, 0 ≤ X m) (i : Fin d) (a : Option Bool) : 0 ≤ pin X i a :=
  Law.avg_nonneg _ fun _ => h _

lemma pin_pos (h : ∀ m, 0 ≤ X m) {m : Mask d} (hm : 0 < X m) (i : Fin d) :
    0 < pin X i (m i) := by
  have hu : (ternary d).mass m * X (update m i (m i)) ≤ pin X i (m i) :=
    Finset.single_le_sum (f := fun n => (ternary d).mass n * X (update n i (m i)))
      (fun n _ => mul_nonneg (Law.nonneg _ _) (h _)) (Finset.mem_univ _)
  rw [update_eq_self] at hu
  exact (mul_pos (ternary_pos _) hm).trans_le hu

lemma avg_pin_mul (X : Mask d → ℝ) (i : Fin d) (f : Option Bool → ℝ) :
    (ternary d).avg (fun m => X m * f (m i)) =
      (letter reveal).avg (fun a => pin X i a * f a) := by
  rw [← avg_pin _ i]
  apply Law.avg_congr
  intro a
  unfold pin
  simp only [update_self, Law.avg, ← mul_assoc, Finset.sum_mul]

lemma avg_product (f : Fin d → Option Bool → ℝ) :
    (ternary d).avg (fun m => ∏ i, f i (m i)) = ∏ i, (letter reveal).avg (f i) := by
  unfold ternary Law.avg Law.tensor
  simp only [Fintype.prod_sum (fun i a => (letter reveal).mass a * f i a),
    Finset.prod_mul_distrib]

lemma avg_sum (f : Fin d → Mask d → ℝ) :
    (ternary d).avg (fun m => ∑ i, f i m) = ∑ i, (ternary d).avg (f i) := by
  simp only [Law.avg, Finset.mul_sum]
  rw [Finset.sum_comm]

end JohnNirenberg.Masks
