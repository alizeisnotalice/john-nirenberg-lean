module

public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Finite probability spaces for Boolean restrictions and the mask law. -/
noncomputable section
open Set
namespace JohnNirenberg

structure Law (ι : Type) [Fintype ι] where
  mass : ι → ℝ
  nonneg : ∀ i, 0 ≤ mass i
  total : ∑ i, mass i = 1

namespace Law

variable {ι κ : Type} [Fintype ι] [Fintype κ] (P : Law ι)
def avg (X : ι → ℝ) : ℝ := ∑ i, P.mass i * X i

lemma avg_const (a : ℝ) : P.avg (fun _ => a) = a := by
  rw [avg, ← Finset.sum_mul, P.total, one_mul]

lemma avg_nonneg {X : ι → ℝ} (h : ∀ i, 0 ≤ X i) : 0 ≤ P.avg X :=
  Finset.sum_nonneg fun i _ => mul_nonneg (P.nonneg i) (h i)

lemma avg_mono {X Y : ι → ℝ} (h : ∀ i, X i ≤ Y i) : P.avg X ≤ P.avg Y :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (P.nonneg i)

lemma avg_add (X Y : ι → ℝ) : P.avg (fun i => X i + Y i) = P.avg X + P.avg Y := by
  simp only [avg, mul_add, Finset.sum_add_distrib]

lemma avg_sub (X Y : ι → ℝ) : P.avg (fun i => X i - Y i) = P.avg X - P.avg Y := by
  simp only [avg, mul_sub, Finset.sum_sub_distrib]

lemma avg_smul (a : ℝ) (X : ι → ℝ) : P.avg (fun i => a * X i) = a * P.avg X := by
  rw [avg, avg, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma avg_div (X : ι → ℝ) (a : ℝ) : P.avg (fun i => X i / a) = P.avg X / a := by
  simp only [avg, div_eq_mul_inv, ← mul_assoc, Finset.sum_mul]

lemma avg_congr {X Y : ι → ℝ} (h : ∀ i, X i = Y i) : P.avg X = P.avg Y :=
  congrArg P.avg (funext h)

lemma avg_concave {r : ℝ} (h₀ : 0 ≤ r) (h₁ : r ≤ 1) {X : ι → ℝ} (h : ∀ i, 0 ≤ X i) :
    P.avg (fun i => X i ^ r) ≤ P.avg X ^ r := by
  have he := (Real.concaveOn_rpow h₀ h₁).le_map_sum (t := Finset.univ) (w := P.mass)
    (p := X) (fun i _ => P.nonneg i) P.total (fun i _ => h i)
  simpa only [avg,smul_eq_mul] using he

lemma avg_convex {r : ℝ} (h₁ : 1 ≤ r) {X : ι → ℝ} (h : ∀ i, 0 ≤ X i) :
    P.avg X ^ r ≤ P.avg (fun i => X i ^ r) := by
  have he := (convexOn_rpow h₁).map_sum_le (t := Finset.univ) (w := P.mass)
    (p := X) (fun i _ => P.nonneg i) P.total (fun i _ => h i)
  simpa only [avg,smul_eq_mul] using he

lemma avg_deriv {X : ℝ → ι → ℝ} {Y : ι → ℝ} {t : ℝ}
    (h : ∀ i, HasDerivAt (fun u => X u i) (Y i) t) :
    HasDerivAt (fun u => P.avg (X u)) (P.avg Y) t :=
  HasDerivAt.fun_sum (u := Finset.univ) (A := fun i u => P.mass i * X u i)
    (fun i _ => (h i).const_mul _)

def prod (S : Law κ) : Law (ι × κ) where
  mass ij := P.mass ij.1 * S.mass ij.2
  nonneg ij := mul_nonneg (P.nonneg _) (S.nonneg _)
  total := by simp only [Fintype.sum_prod_type, ← Finset.mul_sum, S.total, mul_one, P.total]

theorem avg_prod (S : Law κ) (f : ι × κ → ℝ) :
    (P.prod S).avg f = P.avg (fun i => S.avg (fun j => f (i,j))) := by
  simp only [avg, prod, Fintype.sum_prod_type, mul_assoc, Finset.mul_sum]

def gap (p : ℝ) (X : ι → ℝ) : ℝ := P.avg (fun i => X i ^ p) - P.avg X ^ p

lemma gap_smul {p c : ℝ} (hc : 0 ≤ c) {X : ι → ℝ} (h : ∀ i, 0 ≤ X i) :
    P.gap p (fun i => c * X i) = c ^ p * P.gap p X := by
  unfold gap
  rw [P.avg_smul, Real.mul_rpow hc (P.avg_nonneg h)]
  simp_rw [Real.mul_rpow hc (h _), P.avg_smul, mul_sub]

end Law
end JohnNirenberg
