module

public import JohnNirenberg.Subdivision
public import JohnNirenberg.OneSided
public import Mathlib.Tactic.GCongr

@[expose] public section

/-! Finite dyadic trees. All estimates hold for every truncation depth. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace JohnNirenberg.Dyadic
variable {d : ℕ}

def reached (f : Point d → ℝ) (s : ℝ) : ℕ → Cube d → Set (Point d)
  | 0, Q => if s < mean Q f then Q.carrier else ∅
  | n+1, Q => if s < mean Q f then Q.carrier else
      ⋃ i : Digit d 2, reached f s n (Q.child i)

/-- Sum of volumes at the first strict crossing. -/
def hit (f : Point d → ℝ) (s : ℝ) : ℕ → Cube d → ℝ
  | 0, Q => if s < mean Q f then volume.real Q.carrier else 0
  | n+1, Q => if s < mean Q f then volume.real Q.carrier else
      ∑ i : Digit d 2, hit f s n (Q.child i)

/-- The part of a first crossing of u with overshoot beyond v. -/
def jump (f : Point d → ℝ) (u v : ℝ) : ℕ → Cube d → ℝ
  | 0, Q => if u < mean Q f ∧ v < mean Q f then volume.real Q.carrier else 0
  | n+1, Q => if u < mean Q f then
      (if v < mean Q f then volume.real Q.carrier else 0)
    else ∑ i : Digit d 2, jump f u v n (Q.child i)

variable (f : Point d → ℝ) (s : ℝ)

lemma reached_subset (n : ℕ) (Q : Cube d) : reached f s n Q ⊆ Q.carrier := by
  induction n generalizing Q with
  | zero => simp only [reached]; split <;> simp
  | succ n ih =>
    rw [reached]
    split
    · exact Subset.rfl
    · exact iUnion_subset fun i => (ih _).trans (Q.child_subset i)

lemma reached_mono (Q : Cube d) : Monotone (fun n => reached f s n Q) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing Q with
  | zero => simp only [reached]; split <;> simp
  | succ n ih =>
    conv_lhs => rw [reached]
    conv_rhs => rw [reached]
    split
    · exact Subset.rfl
    · exact iUnion_mono fun i => ih (Q.child i)

lemma reached_le (n : ℕ) (Q : Cube d) : volume.real (reached f s n Q) ≤ hit f s n Q := by
  induction n generalizing Q with
  | zero => simp only [reached, hit]; split <;> simp
  | succ n ih =>
    rw [reached, hit]
    split
    · exact le_rfl
    · have hu := measureReal_biUnion_finset_le (μ := volume) Finset.univ
          (fun i : Digit d 2 => reached f s n (Q.child i))
      simp only [Finset.mem_univ, iUnion_true] at hu
      exact hu.trans (Finset.sum_le_sum fun i _ => ih _)

lemma hit_le (n : ℕ) (Q : Cube d) : hit f s n Q ≤ volume.real Q.carrier := by
  induction n generalizing Q with
  | zero => rw [hit]; split; exact le_rfl; exact Q.real_pos.le
  | succ n ih =>
    rw [hit]
    split
    · exact le_rfl
    · exact (Finset.sum_le_sum (s := Finset.univ) (fun i _ => ih (Q.child i))).trans
        (Q.child_sum_volume 2).le

lemma hit_nonneg (n : ℕ) (Q : Cube d) : 0 ≤ hit f s n Q :=
  measureReal_nonneg.trans (reached_le f s n Q)

lemma hit_of_gt (n : ℕ) (Q : Cube d) (hs : s < mean Q f) :
    hit f s n Q = volume.real Q.carrier := by
  cases n <;> simp [hit, hs]

def maximal (Q : Cube d) (f : Point d → ℝ) (s : ℝ) : ℝ :=
  ⨆ n : ℕ, hit f s n Q / volume.real Q.carrier

lemma le_maximal (n : ℕ) (Q : Cube d) : hit f s n Q / volume.real Q.carrier ≤ maximal Q f s := by
  unfold maximal
  refine le_ciSup (f := fun m : ℕ => hit f s m Q / volume.real Q.carrier) ?_ n
  refine ⟨1, ?_⟩
  rintro _ ⟨m, rfl⟩
  exact (div_le_one Q.real_pos).mpr (hit_le f s m Q)

variable {f s} {Q : Cube d}

/-- A common excess function controls every disjoint first-crossing family. -/
theorem hit_excess (hf : IntegrableOn f Q.carrier volume) (s c : ℝ) (n : ℕ) :
    (s - c) * hit f s n Q ≤ ∫ x in Q.carrier, excess f c x ∂volume := by
  have high (h : s < mean Q f) :
      (s - c) * volume.real Q.carrier ≤ ∫ x in Q.carrier, excess f c x ∂volume :=
    (mul_le_mul_of_nonneg_right (sub_le_sub h.le (le_refl c)) Q.real_pos.le).trans
      (mean_gap_le_excess hf c)
  induction n generalizing Q with
  | zero =>
    rw [hit]
    split
    · exact high ‹_›
    · rw [mul_zero]; exact integral_nonneg fun x => excess_nonneg f c x
  | succ n ih =>
    rw [hit]
    split
    · exact high ‹_›
    · rw [Finset.mul_sum, ← Q.child_sum_integral 2 (integrable_excess hf c)]
      exact Finset.sum_le_sum fun i _ => ih (hf.mono_set (Q.child_subset i))
        (fun h => (mul_le_mul_of_nonneg_right (sub_le_sub h.le (le_refl c))
          (Q.child i).real_pos.le).trans (mean_gap_le_excess (hf.mono_set (Q.child_subset i)) c))

theorem hit_gap (hf : IntegrableOn f Q.carrier volume) (ho : oscillation Q f ≤ 1)
    (n : ℕ) {a : ℝ} (ha : 0 < a) (hs : mean Q f ≤ s - a) :
    hit f s n Q ≤ volume.real Q.carrier / (2 * a) := by
  have h₁ := (hit_excess hf s (mean Q f) n).trans (half_deviation hf ho)
  have h₂ : a * hit f s n Q ≤ volume.real Q.carrier / 2 :=
    (mul_le_mul_of_nonneg_right (by linarith : a ≤ s - mean Q f)
      (hit_nonneg f s n Q)).trans h₁
  apply (le_div_iff₀ (by positivity : 0 < 2 * a)).mpr
  linarith

theorem maximal_initial (hf : Normalized Q f) (s : ℝ) (hs : 0 < s) :
    maximal Q f s ≤ 1 / (2 * s) := by
  apply ciSup_le
  intro n
  have hh := hit_gap hf.integrable (hf.bound Q Subset.rfl) n hs
    (s := s) (by rw [hf.centered, sub_self])
  rw [div_le_iff₀ Q.real_pos]
  convert hh using 1
  ring

end JohnNirenberg.Dyadic
