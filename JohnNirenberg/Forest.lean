module

public import JohnNirenberg.Packing

@[expose] public section

/-! The finite family of parents used in (20)–(24), including all ancestors
up to the first crossing. No choice of an infinite stopping family is needed. -/
noncomputable section
open MeasureTheory Set
namespace JohnNirenberg.Three
open JohnNirenberg.Dyadic

variable {d : ℕ} {Q : Cube d} {f : Point d → ℝ}

def selected (f : Point d → ℝ) (s : ℝ) (U : Cube d) : ℝ :=
  ∑ i : Digit d 2, if s - L < mean (U.child i) f then volume.real (U.child i).carrier else 0

lemma selected_nonneg (f : Point d → ℝ) (s : ℝ) (U : Cube d) : 0 ≤ selected f s U := by
  apply Finset.sum_nonneg
  intro i _
  split
  · exact (U.child i).real_pos.le
  · exact le_rfl

lemma low_parent {s : ℝ} {U : Cube d} (hu : mean U f ≤ s - shift 21) :
    mean U f ≤ s - L := by
  have hh : L ≤ shift 21 := by norm_num [L, shift]
  linarith

lemma selected_bound (hf : Normalized Q f) {s : ℝ} {U : Cube d}
    (hU : U.carrier ⊆ Q.carrier) (hu : mean U f ≤ s - shift 21) :
    selected f s U / volume.real U.carrier ≤ δ 21 := by
  have hgap : mean U f ≤ (s - L) - (2 : ℝ)^20 := by
    norm_num [shift, L] at hu ⊢
    linarith
  have h₁ := hit_gap (hf.integrable.mono_set hU) (hf.bound U hU) 1 (by norm_num) hgap
  have he : hit f (s - L) 1 U = selected f s U := by
    simp [hit, selected, not_lt.mpr (low_parent hu)]
  rw [he] at h₁
  apply (div_le_iff₀ U.real_pos).mpr
  apply h₁.trans
  norm_num [δ, div_eq_mul_inv]
  linarith

/-- The selection is determined before the summand is chosen. -/
def tree (f : Point d → ℝ) (s : ℝ) (a : Cube d → ℝ) : ℕ → Cube d → ℝ
  | 0, _ => 0
  | n+1, U => if s - shift 21 < mean U f then 0 else
      a U + ∑ i : Digit d 2, tree f s a n (U.child i)

theorem bigMass_eq_tree (f : Point d → ℝ) (s : ℝ) (n : ℕ) (U : Cube d)
    (hu : mean U f ≤ s - shift 21) :
    BigMass U f s n = tree f s (selected f s) n U := by
  unfold BigMass
  induction n generalizing U with
  | zero => simp [jump, tree, not_lt.mpr hu]
  | succ n ih =>
    rw [jump, tree]
    simp only [ite_eq_right (not_lt.mpr hu), selected, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hc : s - shift 21 < mean (U.child i) f
    · rw [jump_high _ _ _ _ _ hc]
      cases n <;> simp [tree, hc]
    · have hl := le_of_not_gt hc
      rw [ite_eq_right (not_lt.mpr (low_parent hl)), zero_add]
      exact ih _ hl

lemma tree_le {s : ℝ} {a a' : Cube d → ℝ}
    (h : ∀ U : Cube d, U.carrier ⊆ Q.carrier → mean U f ≤ s - shift 21 → a U ≤ a' U) (n : ℕ) :
    tree f s a n Q ≤ tree f s a' n Q := by
  induction n generalizing Q with
  | zero => simp [tree]
  | succ n ih =>
    conv_lhs => rw [tree]
    conv_rhs => rw [tree]
    split
    · exact le_rfl
    · rename_i hl
      exact add_le_add (h Q Subset.rfl (le_of_not_gt hl)) (Finset.sum_le_sum fun i _ =>
        ih (fun U hU hu => h U (hU.trans (Q.child_subset i)) hu))

lemma tree_linear (f : Point d → ℝ) (s : ℝ) (a a' : Cube d → ℝ) (r t : ℝ) (n : ℕ) (U : Cube d) :
    tree f s (fun P => r * a P + t * a' P) n U =
      r * tree f s a n U + t * tree f s a' n U := by
  induction n generalizing U with
  | zero => simp [tree]
  | succ n ih =>
    simp only [tree]
    split
    · ring
    · simp only [ih, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring

def sumWeights (f : Point d → ℝ) (s : ℝ) (w : Cube d → Point d → ℝ) (n : ℕ) (U : Cube d)
    (x : Point d) : ℝ := tree f s (fun P => w P x) n U

lemma integrate_tree {w : Cube d → Point d → ℝ} {s : ℝ}
    (hw : ∀ U : Cube d, U.carrier ⊆ Q.carrier → mean U f ≤ s - shift 21 →
      IntegrableOn (w U) Q.carrier volume)
    (n : ℕ) (U : Cube d) (hU : U.carrier ⊆ Q.carrier) :
    IntegrableOn (sumWeights f s w n U) Q.carrier volume ∧
    (∫ x in Q.carrier, sumWeights f s w n U x ∂volume) =
      tree f s (fun P => ∫ x in Q.carrier, w P x ∂volume) n U := by
  induction n generalizing U with
  | zero =>
    have hz : sumWeights f s w 0 U = fun _ => 0 := by funext x; rfl
    rw [hz]
    exact ⟨integrableOn_const Q.finite, by simp [tree]⟩
  | succ n ih =>
    by_cases h : s - shift 21 < mean U f
    · have hz : sumWeights f s w (n+1) U = fun _ => 0 := by
        funext x; simp [sumWeights, tree, h]
      rw [hz]
      exact ⟨integrableOn_const Q.finite, by simp [tree,h]⟩
    have hp := hw U hU (le_of_not_gt h)
    have hi (i : Digit d 2) := ih (U.child i) ((U.child_subset i).trans hU)
    have he : sumWeights f s w (n+1) U = fun x =>
        w U x + ∑ i : Digit d 2, sumWeights f s w n (U.child i) x := by
      funext x
      simp only [sumWeights, tree, ite_eq_right h]
    have hsum : Integrable (fun x => ∑ i : Digit d 2, sumWeights f s w n (U.child i) x)
        (volume.restrict Q.carrier) :=
      integrable_finsetSum _ (fun i _ => (hi i).1)
    rw [he]
    refine ⟨Integrable.add hp hsum, ?_⟩
    rw [integral_add hp hsum, integral_finsetSum _ (fun i _ => (hi i).1), tree, ite_eq_right h]
    exact congrArg (fun z => (∫ x in Q.carrier, w U x ∂volume) + z)
      (Finset.sum_congr rfl fun i _ => (hi i).2)

end JohnNirenberg.Three
