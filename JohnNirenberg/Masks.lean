module

public import JohnNirenberg.FiniteLaw
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-! Independent finite products of laws, signs and retained signs.
The masked average is defined by filling the missing signs with fresh bits. -/
noncomputable section
open Set
namespace JohnNirenberg
namespace Law
variable {α : Type} [Fintype α] (P : Law α)

def tensor (n : ℕ) : Law (Fin n → α) where
  mass x := ∏ i, P.mass (x i)
  nonneg x := Finset.prod_nonneg (fun _ _ => P.nonneg _)
  total := by
    rw [← Fintype.prod_sum (fun (_ : Fin n) (a : α) => P.mass a)]
    simp [P.total]

lemma tensor_zero (X : (Fin 0 → α) → ℝ) :
    (P.tensor 0).avg X = X Fin.elim0 := by
  have he : X = fun _ => X Fin.elim0 := funext fun _ => congrArg X (Subsingleton.elim _ _)
  exact (congrArg (P.tensor 0).avg he).trans ((P.tensor 0).avg_const _)

lemma tensor_positive (hp : ∀ i, 0 < P.mass i) (n : ℕ) (v : Fin n → α) :
    0 < (P.tensor n).mass v := Finset.prod_pos (s := Finset.univ) fun i _ => hp (v i)

lemma tensor_cons {n : ℕ} (X : (Fin (n+1) → α) → ℝ) :
    (P.tensor (n+1)).avg X =
      P.avg (fun a => (P.tensor n).avg fun v => X (Fin.cons a v)) := by
  let e : α × (Fin n → α) ≃ (Fin (n+1) → α) := Fin.consEquiv (fun _ => α)
  refine Eq.trans ?_ (P.avg_prod (P.tensor n) (fun z => X (e z)))
  unfold avg
  symm
  apply Fintype.sum_equiv e
  intro z
  simp only [prod, tensor, e, Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]

end Law

namespace Masks

abbrev Sign (d : ℕ) := Fin d → Bool
abbrev Mask (d : ℕ) := Fin d → Option Bool

def fair : Law Bool where
  mass _ := 1/2
  nonneg _ := by norm_num
  total := by norm_num [Fintype.sum_bool]

def letter (s : Icc (0:ℝ) 1) : Law (Option Bool) where
  mass a := if a.isSome then s.val/2 else 1-s.val
  nonneg a := by split; exact div_nonneg s.property.1 zero_le_two; exact sub_nonneg.mpr s.property.2
  total := by simp [Fintype.sum_option]; ring

def quarter : Icc (0:ℝ) 1 := ⟨1/4, by constructor <;> norm_num⟩
lemma quarter_pos (d : ℕ) (m : Mask d) : 0 < ((letter quarter).tensor d).mass m := by
  apply Law.tensor_positive
  intro a
  cases a <;> norm_num [letter, quarter]

variable {d : ℕ}

def density (u : Sign d → ℝ) : ℝ := (fair.tensor d).avg u
def fill (m : Mask d) (v : Sign d) : Sign d := fun i => (m i).getD (v i)
def project (u : Sign d → ℝ) (m : Mask d) : ℝ :=
  (fair.tensor d).avg fun v => u (fill m v)

def branch (u : Sign (d+1) → ℝ) (b : Bool) : Sign d → ℝ := fun v => u (Fin.cons b v)

lemma fair_cons (u : Sign (d+1) → ℝ) :
    density u = (density (branch u true) + density (branch u false))/2 := by
  unfold density
  rw [Law.tensor_cons]
  simp only [Law.avg, Fintype.sum_bool, fair, branch]
  ring

lemma fill_cons (a : Option Bool) (m : Mask d) (b : Bool) (v : Sign d) :
    fill (Fin.cons a m) (Fin.cons b v) = Fin.cons (a.getD b) (fill m v) := by
  funext i
  cases i using Fin.cases <;> simp [fill]

lemma project_cons (u : Sign (d+1) → ℝ) (a : Option Bool) (m : Mask d) :
    project u (Fin.cons a m) =
      (project (branch u (a.getD true)) m + project (branch u (a.getD false)) m)/2 := by
  unfold project
  rw [Law.tensor_cons]
  simp only [Law.avg, Fintype.sum_bool, fill_cons, fair, branch]
  ring

lemma project_visible (u : Sign (d+1) → ℝ) (b : Bool) (m : Mask d) :
    project u (Fin.cons (some b) m) = project (branch u b) m := by
  rw [project_cons]
  simp only [Option.getD_some]
  ring

lemma project_hidden (u : Sign (d+1) → ℝ) (m : Mask d) :
    project u (Fin.cons none m) =
      (project (branch u true) m + project (branch u false) m)/2 := project_cons u none m

lemma letter_avg (s : Icc (0:ℝ) 1) (g : Option Bool → ℝ) :
    (letter s).avg g =
      (1-s.val)*g none + s.val/2 * (g (some true) + g (some false)) := by
  simp [Law.avg, letter, Fintype.sum_option]
  ring

lemma project_nonneg {u : Sign d → ℝ} (h : ∀ v, 0 ≤ u v) (m : Mask d) :
    0 ≤ project u m := Law.avg_nonneg _ fun v => h (fill m v)

lemma project_avg (s : Icc (0:ℝ) 1) (u : Sign d → ℝ) :
    ((letter s).tensor d).avg (project u) = density u := by
  induction d with
  | zero =>
    unfold density project
    rw [Law.tensor_zero, Law.tensor_zero, Law.tensor_zero]
    exact congrArg u (Subsingleton.elim _ _)
  | succ n ih =>
    rw [Law.tensor_cons, letter_avg, fair_cons]
    simp_rw [project_hidden, project_visible]
    rw [Law.avg_div, Law.avg_add, ih, ih]
    ring

end Masks
end JohnNirenberg
