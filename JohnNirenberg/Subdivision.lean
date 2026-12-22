module

public import JohnNirenberg.Cubes
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Equal subdivisions at any positive arity. The cells used for integration
are closed cubes. Their open interiors give a disjoint partition up to a null set. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal Function
namespace JohnNirenberg

abbrev Digit (d k : ℕ) := Fin d → Fin k

namespace Cube
variable {d : ℕ} (Q : Cube d)

def core : Set (Point d) :=
  univ.pi (fun i => Ioo (Q.center i - Q.radius) (Q.center i + Q.radius))

theorem core_measurable : MeasurableSet Q.core := MeasurableSet.univ_pi fun _ => measurableSet_Ioo

theorem core_subset : Q.core ⊆ Q.carrier := by
  rw [Q.box]
  exact fun _ hx i hi => ⟨(hx i hi).1.le, (hx i hi).2.le⟩

theorem core_ae : Q.core =ᵐ[volume] Q.carrier := by
  apply ae_eq_of_subset_of_measure_ge Q.core_subset _ Q.core_measurable.nullMeasurableSet Q.finite
  rw [core, Real.volume_pi_Ioo, Q.volume_eq]
  simp only [show ∀ a : ℝ, a + Q.radius - (a - Q.radius) = 2 * Q.radius from fun a => by ring,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_pow
      (mul_pos zero_lt_two Q.pos).le]
  exact le_rfl

variable {k : ℕ} [NeZero k]

def child (i : Digit d k) : Cube d where
  center j := Q.center j - Q.radius + (2 * (i j).val + 1) * (Q.radius / k)
  radius := Q.radius / k
  pos := div_pos Q.pos (Nat.cast_pos.mpr (NeZero.pos k))

lemma child_radius (i : Digit d k) : (Q.child i).radius = Q.radius / k := rfl

theorem child_subset (i : Digit d k) : (Q.child i).carrier ⊆ Q.carrier := by
  rw [box, box]
  intro x hx j hj
  have hxj := hx j hj
  have hp : 0 < Q.radius / k := (Q.child i).pos
  have ha : 0 ≤ ((i j).val : ℝ) := by positivity
  have hb : ((i j).val : ℝ) + 1 ≤ k := by exact_mod_cast (i j).isLt
  have ht : (k : ℝ) * (Q.radius / k) = Q.radius := by
    exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne k))
  simp only [child, mem_Icc] at hxj ⊢
  constructor
  · nlinarith [mul_nonneg ha hp.le]
  · nlinarith [mul_le_mul_of_nonneg_right hb hp.le]

private theorem index_order {i i' : Digit d k} {x : Point d}
    (h : x ∈ (Q.child i).core) (h' : x ∈ (Q.child i').core) (j : Fin d) :
    (i j).val ≤ (i' j).val := by
  by_contra! he
  have hu : ((i' j).val : ℝ) + 1 ≤ (i j).val := by exact_mod_cast he
  have hl := (h j (mem_univ _)).1
  have hr := (h' j (mem_univ _)).2
  have hpos : 0 < Q.radius / k := (Q.child i).pos
  simp only [child] at hl hr
  nlinarith [mul_le_mul_of_nonneg_right hu hpos.le]

theorem child_disjoint :
    Pairwise (Disjoint on fun i : Digit d k => (Q.child i).core) := by
  intro i i' hi
  apply Set.disjoint_left.mpr
  intro x hx hx'
  exact hi (funext fun j => Fin.ext
    (le_antisymm (Q.index_order hx hx' j) (Q.index_order hx' hx j)))

theorem child_sum_volume (k : ℕ) [NeZero k] :
    ∑ i : Digit d k, volume.real (Q.child i).carrier = volume.real Q.carrier := by
  simp only [real_eq, child_radius, Finset.sum_const, Finset.card_univ, Digit,
    Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, ← mul_pow]
  congr 1
  have ht : (k : ℝ) * (Q.radius / k) = Q.radius := mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne k))
  linear_combination 2 * ht

theorem child_union_ae (k : ℕ) [NeZero k] :
    (⋃ i : Digit d k, (Q.child i).core) =ᵐ[volume] Q.carrier := by
  have hs : (⋃ i : Digit d k, (Q.child i).core) ⊆ Q.carrier :=
    iUnion_subset fun i => (Q.child i).core_subset.trans (Q.child_subset i)
  have hm : ∀ i : Digit d k, MeasurableSet (Q.child i).core := fun i => (Q.child i).core_measurable
  have hf : ∀ i : Digit d k, volume (Q.child i).core ≠ ∞ :=
    fun i => measure_ne_top_of_subset (Q.child i).core_subset (Q.child i).finite
  apply ae_eq_of_subset_of_measure_ge hs _ (MeasurableSet.iUnion hm).nullMeasurableSet Q.finite
  apply (ENNReal.toReal_le_toReal Q.finite (measure_ne_top_of_subset hs Q.finite)).mp
  change volume.real Q.carrier ≤ volume.real (⋃ i : Digit d k, (Q.child i).core)
  rw [measureReal_iUnion_fintype Q.child_disjoint hm hf, ← Q.child_sum_volume k]
  exact Finset.sum_le_sum fun i _ => (measureReal_congr (Q.child i).core_ae).ge

theorem child_sum_integral (k : ℕ) [NeZero k] {g : Point d → ℝ}
    (hg : IntegrableOn g Q.carrier volume) :
    ∑ i : Digit d k, (∫ x in (Q.child i).carrier, g x ∂volume) =
      ∫ x in Q.carrier, g x ∂volume := by
  have hm : ∀ i : Digit d k, MeasurableSet (Q.child i).core := fun i => (Q.child i).core_measurable
  have hg' : ∀ i : Digit d k, IntegrableOn g (Q.child i).core volume :=
    fun i => hg.mono_set ((Q.child i).core_subset.trans (Q.child_subset i))
  rw [← setIntegral_congr_set (f := g) (Q.child_union_ae k),
    integral_iUnion_fintype hm Q.child_disjoint hg']
  exact Finset.sum_congr rfl fun i _ => setIntegral_congr_set (Q.child i).core_ae.symm

end Cube
end JohnNirenberg
