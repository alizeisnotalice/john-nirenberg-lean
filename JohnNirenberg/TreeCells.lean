module

public import JohnNirenberg.InsertionCost

@[expose] public section

/-! Restriction of a finite stopping sum to an open child. The closed
carriers of its siblings are disjoint from that open child. -/
noncomputable section
namespace JohnNirenberg.Three.Tensor
open Masks MeasureTheory Set
variable {d n k : ℕ} {x : Point d} {U : Cube d}

lemma unique_cell {l : ℕ} [NeZero l] {i j : Digit d l} (hi : x ∈ (U.child i).core)
    (hj : x ∈ (U.child j).carrier) : j = i := by
  rw [Cube.box] at hj
  funext t
  apply Fin.ext
  have hp : 0 < U.radius / l := (U.child i).pos
  have ha := hi t (mem_univ _)
  have hb := hj t (mem_univ _)
  simp only [Cube.child, mem_Ioo, mem_Icc] at ha hb
  rcases lt_trichotomy (j t).val (i t).val with h|h|h
  · have hh : ((j t).val:ℝ) + 1 ≤ (i t).val := by exact_mod_cast h
    nlinarith [mul_le_mul_of_nonneg_right hh hp.le]
  · exact h
  · have hh : ((i t).val:ℝ) + 1 ≤ (j t).val := by exact_mod_cast h
    nlinarith [mul_le_mul_of_nonneg_right hh hp.le]

variable (f : Point d → ℝ) (s : ℝ)

lemma vanishes (n m : ℕ) (hx : x ∉ U.carrier) :
    sumWeights f s (weight f s n) m U x = 0 := by
  unfold sumWeights
  induction m generalizing U with
  | zero => rfl
  | succ m ih =>
    rw [tree]
    split
    · rfl
    · rw [weight, W, centered, indicator_of_notMem hx, zero_add]
      exact Finset.sum_eq_zero fun j _ => ih (fun h => hx (U.child_subset j h))

lemma subtree (n m : ℕ) (h : ¬s - shift 21 < mean U f) (v : Sign d)
    (hx : x ∈ (half U v).core) :
    sumWeights f s (weight f s n) (m+1) U x =
      weight f s n U x + sumWeights f s (weight f s n) m (half U v) x := by
  unfold sumWeights
  rw [tree, ite_eq_right h, Finset.sum_eq_single (halves d v)]
  · rfl
  · intro j _ hj
    exact vanishes f s n m (fun hx' => hj (unique_cell hx hx'))
  · simp

def joined (m : ℕ) (U : Cube d) (A : Rows d n k) (x : Point d) :=
  (A.values (label U n x) + sumWeights f s (weight f s n) m U x)^2

def addParent (U : Cube d) (A : Rows d n k) :=
  A.insert (root (pick U f s) n)

lemma joined_child (m : ℕ) (A : Rows d n k) (h : ¬s - shift 21 < mean U f) (v : Sign d) :
    EqOn (joined f s m (half U v) ((addParent f s U A).restrict v))
      (joined f s (m+1) U A) (half U v).core := by
  intro x hx
  have hx' := U.core_subset (U.core_child _ hx)
  rw [joined, joined, subtree f s n m h v hx, addParent, Rows.value_restrict,
    ← label_half v hx n, Rows.value_insert, root_value _ _ _ hx', weight]
  ring

lemma half_bill (U : Cube d) (g : Sign d → ℝ) :
    ∑ v, g v * volume.real (half U v).carrier =
    (fair.tensor d).avg g * volume.real U.carrier := by
  rw [Law.avg, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro v _
  have he : (fair.tensor d).mass v = (1/(2:ℝ))^d := by simp [fair, Law.tensor]
  rw [half, Cube.child_real, he]
  push_cast
  ring

lemma half_integral (U : Cube d) {g : Point d → ℝ} (h : IntegrableOn g U.carrier volume) :
    (∫ x in U.carrier, g x ∂volume) =
      ∑ v : Sign d, ∫ x in (half U v).carrier, g x ∂volume := by
  rw [← U.child_sum_integral 2 h]
  symm
  exact Fintype.sum_equiv (halves d) _ _ fun _ => rfl

end JohnNirenberg.Three.Tensor
