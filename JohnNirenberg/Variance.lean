module

public import JohnNirenberg.Walsh

@[expose] public section

/-! Averages and variances on a product of arbitrary finite laws. -/
noncomputable section
namespace JohnNirenberg.Law
open Function
variable {α β : Type} [Fintype α] [Fintype β] {d : ℕ} (P : Law α)

def variance (X : α → ℝ) := P.avg (fun a => X a ^ 2) - (P.avg X)^2

lemma avg_sum (f : β → α → ℝ) :
    P.avg (fun a => ∑ j, f j a) = ∑ j, P.avg (f j) := by
  simp only [avg, Finset.mul_sum]
  rw [Finset.sum_comm]

lemma avg_mul_const (X : α → ℝ) (c : ℝ) :
    P.avg (fun a => X a * c) = P.avg X * c := by
  simp only [avg, Finset.sum_mul, mul_assoc]

lemma variance_eq (X : α → ℝ) :
    P.variance X = P.avg (fun a => (X a - P.avg X)^2) := by
  simp only [variance, sub_sq, avg_add, avg_sub, avg_const, avg_mul_const, avg_smul]
  ring

lemma variance_nonneg (X : α → ℝ) : 0 ≤ P.variance X := by
  rw [variance_eq]
  exact P.avg_nonneg fun _ => sq_nonneg _

lemma avg_sq_le (X : α → ℝ) : (P.avg X)^2 ≤ P.avg (fun a => X a ^ 2) :=
  sub_nonneg.mp (P.variance_nonneg X)

lemma variance_const (c : ℝ) : P.variance (fun _ => c) = 0 := by
  simp [variance, avg_const]

lemma var_avg_le (S : Law β) (F : α → β → ℝ) :
    P.variance (fun a => S.avg (F a)) ≤ S.avg (fun b => P.variance (fun a => F a b)) := by
  rw [variance_eq, avg_comm]
  simp_rw [variance_eq]
  conv_rhs => rw [avg_comm S]
  apply P.avg_mono
  intro a
  rw [← S.avg_sub]
  exact S.avg_sq_le _

def smooth (i : Fin d) (F : (Fin d → α) → ℝ) (x : Fin d → α) :=
  P.avg (fun a => F (update x i a))

def part (i : Fin d) (F : (Fin d → α) → ℝ) :=
  (P.tensor d).avg (fun x => P.variance (fun a => F (update x i a)))

lemma exchange (i : Fin d) (x : Fin d → α) (a : α) :
    (P.tensor d).mass (update x i a) * P.mass (x i) = (P.tensor d).mass x * P.mass a := by
  have he : (∏ j ∈ Finset.univ.erase i, P.mass (update x i a j)) =
      ∏ j ∈ Finset.univ.erase i, P.mass (x j) :=
    Finset.prod_congr rfl fun j hj => by rw [update_of_ne (Finset.ne_of_mem_erase hj)]
  simp only [tensor]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
    ← Finset.prod_erase_mul Finset.univ (fun j => P.mass (x j)) (Finset.mem_univ i),
    he, update_self]
  ring

lemma avg_smooth (i : Fin d) (F : (Fin d → α) → ℝ) :
    (P.tensor d).avg (P.smooth i F) = (P.tensor d).avg F := by
  let swap := fun z : (Fin d → α) × α => (update z.1 i z.2, z.1 i)
  have hi : Involutive swap := by rintro ⟨x,a⟩; simp [swap]
  let e : (Fin d → α) × α ≃ (Fin d → α) × α := ⟨swap, swap, hi, hi⟩
  let Q := (P.tensor d).prod P
  have he : Q.avg (fun z => F (update z.1 i z.2)) = Q.avg (fun z => F z.1) := by
    apply Fintype.sum_equiv e
    intro z
    exact congrArg (fun x => x * F (update z.1 i z.2)) (P.exchange i z.1 z.2).symm
  simp only [Q, avg_prod, avg_const] at he
  exact he

lemma variance_split (i : Fin d) (F : (Fin d → α) → ℝ) :
    (P.tensor d).variance F = (P.tensor d).variance (P.smooth i F) + P.part i F := by
  have he := P.avg_smooth i (fun x => F x ^ 2)
  unfold part variance
  rw [avg_sub, P.avg_smooth]
  unfold smooth at he ⊢
  rw [he]
  ring

lemma part_nonneg (i : Fin d) (F : (Fin d → α) → ℝ) : 0 ≤ P.part i F :=
  (P.tensor d).avg_nonneg fun _ => P.variance_nonneg _

lemma part_smooth {i j : Fin d} (h : i ≠ j) (F : (Fin d → α) → ℝ) :
    P.part j (P.smooth i F) ≤ P.part j F := by
  let V := fun x => P.variance (fun a => F (update x j a))
  change _ ≤ (P.tensor d).avg V
  rw [← P.avg_smooth i V]
  apply Law.avg_mono
  intro x
  simp only [smooth, V, update_comm h.symm]
  exact P.var_avg_le P (fun a b => F (update (update x i b) j a))

lemma smooth_sum (i : Fin d) (F : β → (Fin d → α) → ℝ) :
    P.smooth i (fun x => ∑ j, F j x) = fun x => ∑ j, P.smooth i (F j) x :=
  funext fun x => P.avg_sum (fun j a => F j (update x i a))

lemma tensor_nonempty (P : Law α) : Nonempty α := by
  by_contra! h
  have he := P.total
  simp at he

end JohnNirenberg.Law
