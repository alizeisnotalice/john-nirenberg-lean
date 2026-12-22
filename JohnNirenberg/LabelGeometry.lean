module

public import JohnNirenberg.Labels

@[expose] public section

/-! Exact descent of labels under dyadic restriction. The half-open convention
at interior ternary boundaries makes this hold pointwise on each open child. -/
noncomputable section
namespace JohnNirenberg.Three.Tensor
open Masks Set
variable {d n : ℕ} {U : Cube d} {x : Point d}

def loc (U : Cube d) (x : Point d) (i : Fin d) := (x i - U.center i + U.radius) / (2*U.radius)

lemma loc_mem (hx : x ∈ U.core) (i : Fin d) : loc U x i ∈ Ico (0:ℝ) 1 := by
  have hi := hx i (mem_univ _)
  have hp := U.pos
  rw [loc, mem_Ico, div_lt_iff₀ (by positivity)]
  constructor
  · exact div_nonneg (by linarith [hi.1]) (by positivity)
  · linarith [hi.2]

lemma loc_child {k : ℕ} [NeZero k] (U : Cube d) (a : Digit d k) (x : Point d) (i : Fin d) :
    loc (U.child a) x i = (k:ℝ)*loc U x i - (a i).val := by
  have hk : 0 < (k:ℝ) := Nat.cast_pos.mpr (NeZero.pos k)
  have hp := U.pos
  unfold loc Cube.child
  field_simp
  ring

lemma loc_read (hx : ∀ i, loc U x i ∈ Ico (0:ℝ) 1) (i : Fin d) :
    loc (tile U (read U x)) x i ∈ Ico (0:ℝ) 1 := by
  have he := hx i
  have hp := U.pos
  rw [tile, loc_child]
  change (↑(3:ℕ):ℝ) * loc U x i - (triIndex (read U x i)).val ∈ _
  simp only [loc, mem_Ico, le_div_iff₀ (by positivity : 0 < 2*U.radius),
    div_lt_iff₀ (by positivity : 0 < 2*U.radius)] at he
  unfold read
  split
  · norm_num [triIndex, loc]
    constructor <;> field_simp <;> linarith
  · split <;> norm_num [triIndex, loc] <;> constructor <;> field_simp <;> linarith

lemma label_spec (hx : ∀ i, loc U x i ∈ Ico (0:ℝ) 1) (n : ℕ) (i : Fin d) :
    (3:ℝ)^n * loc U x i ∈ Ico ((label U n x i).val:ℝ) ((label U n x i).val + 1) := by
  induction n generalizing U with
  | zero =>
    simp only [label, matrix, Equiv.coe_fn_mk, rank_zero, Nat.cast_zero, pow_zero, one_mul, zero_add]
    exact hx i
  | succ n ih =>
    let a := read U x
    have h := ih (loc_read hx)
    have he : (label U (n+1) x i).val =
        (label (tile U a) n x i).val + 3^n * (triIndex (a i)).val := by
      change (rank (n+1) (fun j => word U (n+1) x j i)).val = _
      rw [rank_cons]
      have ht : Fin.tail (fun j => word U (n+1) x j i) =
          fun j => word (tile U a) n x j i := by
        funext j
        simp [word, a, Fin.tail]
      rw [ht]
      simp [label, matrix, word, a]
    have hh : loc (tile U (read U x)) x i =
        3 * loc U x i - (triIndex (a i)).val := by
      rw [tile, loc_child]
      norm_num [thirds, a]
    rw [hh] at h
    rw [he, pow_succ, mem_Ico]
    push_cast
    unfold a
    constructor <;> linarith [h.1,h.2]

lemma down_bounds (b : Bool) (a : Axis n) :
    2*(down b a).val ≤ a.val+3^n*digit b ∧ a.val+3^n*digit b < 2*(down b a).val+2 := by
  unfold down
  dsimp only
  omega

lemma label_half (v : Sign d) (hx : x ∈ (half U v).core) (n : ℕ) :
    label U n x = descend v (label (half U v) n x) := by
  funext i
  let a := label (half U v) n x i
  let b := label U n x i
  have h := label_spec (loc_mem (U.core_child _ hx)) n i
  have h' := label_spec (loc_mem hx) n i
  have he : loc (half U v) x i = 2*loc U x i - digit (v i) := by
    rw [half, loc_child]
    norm_num [halves,digit]
  rw [he] at h'
  have h₁ : 2*b.val ≤ a.val + 3^n*digit (v i) := by
    have hh : (↑(2*b.val):ℝ) < ↑(a.val + 3^n*digit (v i) + 1) := by
      unfold a b
      push_cast
      linarith [h.1,h'.2]
    exact Nat.le_of_lt_succ (by exact_mod_cast hh)
  have h₂ : a.val + 3^n*digit (v i) < 2*b.val + 2 := by
    have hh : (↑(a.val + 3^n*digit (v i)):ℝ) < ↑(2*b.val + 2) := by
      unfold a b
      push_cast
      linarith [h.2,h'.1]
    exact_mod_cast hh
  change b = down (v i) a
  apply Fin.ext
  have := down_bounds (v i) a
  omega

end JohnNirenberg.Three.Tensor
