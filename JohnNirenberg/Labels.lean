module

public import JohnNirenberg.ParentBounds
public import JohnNirenberg.VarianceSum

@[expose] public section

/-! One finite uniform label per coordinate. The same number of labels suffices
after any sequence of dyadic restrictions. -/
noncomputable section
namespace JohnNirenberg.Three.Tensor
open Masks MeasureTheory
abbrev Axis (n : ℕ) := Fin (3^n)
abbrev GridPoint (d n : ℕ) := Fin d → Axis n
abbrev Letters (n : ℕ) := Fin n → Option Bool

variable {d n : ℕ}

def rank : (n : ℕ) → Letters n ≃ Axis n
  | 0 => Equiv.ofUnique (Letters 0) (Fin 1)
  | n+1 => (Fin.consEquiv (fun _ => Option Bool)).symm.trans
    ((Equiv.prodCongr triIndex (rank n)).trans
      (finProdFinEquiv.trans (finCongr (pow_succ' 3 n).symm)))

lemma rank_cons (v : Letters (n+1)) :
    (rank (n+1) v).val = (rank n (Fin.tail v)).val + 3^n * (triIndex (v 0)).val := by
  rw [rank]
  rfl

lemma rank_zero (v : Letters 0) : (rank 0 v).val = 0 := by
  have h := (rank 0 v).isLt
  change (rank 0 v).val < 1 at h
  omega

def matrix (d n : ℕ) : Path d n ≃ GridPoint d n where
  toFun w i := rank n (fun j => w j i)
  invFun x j i := (rank n).symm (x i) j
  left_inv w := by funext j i; simp
  right_inv x := by funext i; simp

def axis (n : ℕ) : Law (Axis n) where
  mass _ := 1/(3:ℝ)^n
  nonneg _ := by positivity
  total := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat]
    field_simp

def grid (d n : ℕ) := (axis n).tensor d

lemma eq_mass (w : Path d n) :
    (paths d n).mass w = (grid d n).mass (matrix d n w) := by
  have h : (paths d n).mass w = ((1/3:ℝ)^d)^n := by
    simp only [paths, Law.tensor, letter_mass, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  rw [h]
  simp only [grid, axis, Law.tensor, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, div_pow, one_pow, ← pow_mul, Nat.mul_comm d n]

lemma label_avg (F : GridPoint d n → ℝ) :
    (paths d n).avg (fun w => F (matrix d n w)) = (grid d n).avg F :=
  Fintype.sum_equiv (matrix d n) _ _ fun w => by rw [eq_mass]

lemma path_avg (F : Path d n → ℝ) :
    (grid d n).avg (fun x => F ((matrix d n).symm x)) = (paths d n).avg F := by
  rw [← label_avg]
  simp only [Equiv.symm_apply_apply]

def label (U : Cube d) (n : ℕ) (x : Point d) := matrix d n (word U n x)

lemma label_integrable (U : Cube d) (F : GridPoint d n → ℝ) :
    IntegrableOn (fun x => F (label U n x)) U.carrier volume :=
  integrable_word U (fun w => F (matrix d n w))

lemma mean_label (U : Cube d) (F : GridPoint d n → ℝ) :
    mean U (fun x => F (label U n x)) = (grid d n).avg F :=
  (mean_word U (fun w => F (matrix d n w))).trans (label_avg F)

def digit (b : Bool) := (bitIndex b).val

lemma digit_lt (b : Bool) : digit b < 2 := (bitIndex b).isLt

def down (b : Bool) (x : Axis n) : Axis n :=
  ⟨(x.val + 3^n * digit b) / 2, by
    have h := x.isLt
    cases b <;> norm_num [digit, bitIndex] <;> omega⟩

def descend (v : Sign d) (x : GridPoint d n) : GridPoint d n := fun i => down (v i) (x i)

lemma descend_cons (b : Bool) (v : Sign d) (a : Axis n) (x : GridPoint d n) :
    descend (Fin.cons b v) (Fin.cons a x) = Fin.cons (down b a) (descend v x) := by
  funext i
  cases i using Fin.cases <;> simp [descend]

end JohnNirenberg.Three.Tensor
