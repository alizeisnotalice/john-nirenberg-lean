module

public import JohnNirenberg.FiniteLaw
public import Mathlib.Analysis.MeanInequalities

@[expose] public section

/-! Minkowski's inequality with the probability weights inside the sum. -/
noncomputable section
namespace JohnNirenberg.Law
variable {ι κ : Type} [Fintype ι] [Fintype κ] (P : Law ι)

def lp (r : ℝ) (X : ι → ℝ) := (P.avg (fun i => X i ^ r)) ^ (1/r)

variable {r : ℝ} {X Y : ι → ℝ}

lemma lp_add (hr : 1 ≤ r) (hx : ∀ i, 0 ≤ X i) (hy : ∀ i, 0 ≤ Y i) :
    P.lp r (fun i => X i + Y i) ≤ P.lp r X + P.lp r Y := by
  let a := fun i => (P.mass i)^(1/r)
  have ha (i : ι) : 0 ≤ a i := Real.rpow_nonneg (P.nonneg _) _
  have hp : 0 < r := zero_lt_one.trans_le hr
  have he (Z : ι → ℝ) (hz : ∀ i, 0 ≤ Z i) :
      (∑ i, (a i * Z i)^r) ^ (1/r) = P.lp r Z := by
    apply congrArg (fun w : ℝ => w ^ (1/r))
    apply Finset.sum_congr rfl
    intro i _
    rw [Real.mul_rpow (ha i) (hz i)]
    simp only [a, one_div, Real.rpow_inv_rpow (P.nonneg i) hp.ne']
  rw [← he X hx, ← he Y hy, ← he (fun i => X i+Y i) (fun i => add_nonneg (hx i) (hy i))]
  simp only [mul_add]
  exact Real.Lp_add_le_of_nonneg _ hr (fun i _ => mul_nonneg (ha i) (hx i))
    (fun i _ => mul_nonneg (ha i) (hy i))

lemma lp_smul {a : ℝ} (hr : 0 < r) (ha : 0 ≤ a) (hx : ∀ i, 0 ≤ X i) :
    P.lp r (fun i => a * X i) = a * P.lp r X := by
  unfold lp
  have he : (fun i => (a*X i)^r) = fun i => a^r * X i^r :=
    funext fun i => Real.mul_rpow ha (hx i)
  rw [he, avg_smul, Real.mul_rpow (Real.rpow_nonneg ha _)
    (P.avg_nonneg (fun i => Real.rpow_nonneg (hx i) _)), one_div, Real.rpow_rpow_inv ha hr.ne']

lemma lp_avg (S : Law κ) (hr : 1 ≤ r) {Z : ι → κ → ℝ} (hz : ∀ i j, 0 ≤ Z i j) :
    P.lp r (fun i => S.avg (Z i)) ≤ S.avg (fun j => P.lp r (fun i => Z i j)) := by
  have hp : 0 < r := zero_lt_one.trans_le hr
  have he (t : Finset κ) :
      P.lp r (fun i => ∑ j ∈ t, S.mass j * Z i j) ≤
        ∑ j ∈ t, S.mass j * P.lp r (fun i => Z i j) := by
    classical
    induction t using Finset.induction_on with
    | empty =>
      simp [lp, avg_const, Real.zero_rpow hp.ne', Real.zero_rpow (inv_ne_zero hp.ne')]
    | @insert a t ha ih =>
      simp only [Finset.sum_insert ha]
      apply (P.lp_add hr (fun i => mul_nonneg (S.nonneg a) (hz i a))
        (fun i => Finset.sum_nonneg (fun j _ => mul_nonneg (S.nonneg j) (hz i j)))).trans
      rw [P.lp_smul hp (S.nonneg a) (fun i => hz i a)]
      exact add_le_add le_rfl ih
  exact he Finset.univ

lemma lp_le_iff_of_nonneg {a : ℝ} (hp : 0 < r) (hx : ∀ i, 0 ≤ X i) (ha : 0 ≤ a) :
    P.lp r X ≤ a ↔ P.avg (fun i => X i ^ r) ≤ a^r := by
  have h := P.avg_nonneg (fun i => Real.rpow_nonneg (hx i) r)
  unfold lp
  rw [one_div, ← Real.rpow_le_rpow_iff (Real.rpow_nonneg h _) ha hp, Real.rpow_inv_rpow h hp.ne']

end JohnNirenberg.Law
