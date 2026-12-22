module

public import JohnNirenberg.CellMean
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! Coordinate conventions for dyadic halves and ternary observations.
False is the lower half. None is the middle third. -/
noncomputable section
namespace JohnNirenberg.Three
open MeasureTheory Set Masks
variable {d : ℕ}

def bitIndex : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun i := decide (i = 1)
  left_inv b := by cases b <;> decide
  right_inv i := by fin_cases i <;> decide

def triIndex : Option Bool ≃ Fin 3 where
  toFun
    | none => 1
    | some true => 2
    | some false => 0
  invFun i := if i = 1 then none else some (decide (i = 2))
  left_inv a := by cases a with
    | none => decide
    | some b => cases b <;> decide
  right_inv i := by fin_cases i <;> decide

def halves (d : ℕ) : Sign d ≃ Digit d 2 := Equiv.piCongrRight (fun _ => bitIndex)
def thirds (d : ℕ) : Mask d ≃ Digit d 3 := Equiv.piCongrRight (fun _ => triIndex)
def half (P : Cube d) (v : Sign d) := P.child (halves d v)
def tile (P : Cube d) (m : Mask d) := P.child (thirds d m)

def bits (P : Cube d) (x : Point d) : Sign d := fun i => decide (P.center i < x i)

def read (P : Cube d) (x : Point d) : Mask d := fun i =>
  if x i < P.center i - P.radius/3 then some false
  else if P.center i + P.radius/3 ≤ x i then some true else none

def word (P : Cube d) : (n : ℕ) → Point d → Path d n
  | 0, _ => Fin.elim0
  | n+1, x => Fin.cons (read P x) (word (tile P (read P x)) n x)

lemma bits_half (P : Cube d) (v : Sign d) {x : Point d} (hx : x ∈ (half P v).core) :
    bits P x = v := by
  funext i
  have h : x i ∈ Ioo
      (P.center i - P.radius + (2 * ((bitIndex (v i)).val:ℝ) + 1)*(P.radius/2) - P.radius/2)
      (P.center i - P.radius + (2 * ((bitIndex (v i)).val:ℝ) + 1)*(P.radius/2) + P.radius/2) := by
    have he := hx i (mem_univ _)
    simpa [half, halves, Cube.child] using he
  unfold bits
  cases e : v i <;> rw [e] at h <;> norm_num [bitIndex] at h ⊢ <;> linarith

lemma tile_interval (P : Cube d) (m : Mask d) {x : Point d} (hx : x ∈ (tile P m).core)
    (i : Fin d) :
    x i ∈ Ioo
      (P.center i - P.radius + (2 * ((triIndex (m i)).val:ℝ) + 1)*(P.radius/3) - P.radius/3)
      (P.center i - P.radius + (2 * ((triIndex (m i)).val:ℝ) + 1)*(P.radius/3) + P.radius/3) := by
  simpa [tile, thirds, Cube.child] using hx i (mem_univ _)

lemma read_tile (P : Cube d) (m : Mask d) {x : Point d} (hx : x ∈ (tile P m).core) :
    read P x = m := by
  funext i
  have h := tile_interval P m hx i
  have hp := P.pos
  unfold read
  cases e : m i with
  | none =>
    rw [e] at h
    norm_num [triIndex] at h
    rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]
  | some b =>
    rw [e] at h
    cases b <;> norm_num [triIndex] at h
    · rw [ite_eq_left (by linarith)]
    · rw [ite_eq_right (by linarith), ite_eq_left (by linarith)]

lemma word_tile (P : Cube d) (m : Mask d) {x : Point d} (hx : x ∈ (tile P m).core) (n : ℕ) :
    word P (n+1) x = Fin.cons m (word (tile P m) n x) := by
  rw [word, read_tile P m hx]

lemma bits_tile (P : Cube d) (m : Mask d) {x : Point d} (hx : x ∈ (tile P m).core) :
    bits P x = fill m (bits (tile P m) x) := by
  funext i
  have h := tile_interval P m hx i
  have hp := P.pos
  change decide (P.center i < x i) =
    (m i).getD (decide ((tile P m).center i < x i))
  cases e : m i with
  | none =>
    have he : (tile P m).center i = P.center i := by
      simp [tile, thirds, Cube.child, e, triIndex]
      ring
    rw [he]
    rfl
  | some b =>
    rw [e] at h
    cases b <;> norm_num [triIndex] at h ⊢ <;> linarith

def State (P U : Cube d) (m : Mask d) : Prop :=
  ∀ x ∈ U.core, bits P x = fill m (bits U x)

lemma initial (P : Cube d) : State P P (Masks.hidden d) := fun _ _ => rfl

lemma State.next {P U : Cube d} {m : Mask d} (h : State P U m) (a : Mask d) :
    State P (tile U a) (merge m a) := by
  intro x hx
  rw [h x (U.core_child _ hx), bits_tile U a hx]
  funext i
  simp only [fill, merge]
  cases m i <;> rfl

lemma mean_half {U : Cube d} {g : Point d → ℝ} (hg : IntegrableOn g U.carrier volume) :
    mean U g = (fair.tensor d).avg (fun v => mean (half U v) g) := by
  apply mean_partition hg (halves d)
  intro a
  simp [fair, Law.tensor]

lemma mean_tile {U : Cube d} {g : Point d → ℝ} (hg : IntegrableOn g U.carrier volume) :
    mean U g = (ternary d).avg (fun m => mean (tile U m) g) := by
  apply mean_partition hg (thirds d)
  intro a
  rw [ternary_mass]
  norm_num

end JohnNirenberg.Three
