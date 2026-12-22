module

public import JohnNirenberg.Rows.R9_9
public import JohnNirenberg.Rows.R8_9
public import JohnNirenberg.Rows.R8_5
public import JohnNirenberg.Rows.R7_5
public import JohnNirenberg.Rows.R7_3
public import JohnNirenberg.Rows.R6_3
public import JohnNirenberg.Rows.R6_2
public import JohnNirenberg.Rows.R5_2
public import JohnNirenberg.Rows.R5_1
public import JohnNirenberg.Rows.R0_1
public import JohnNirenberg.Rows.R0_0

@[expose] public section

/-! All nonzero endpoints in the proof of (5c). -/
open Set
namespace JohnNirenberg.Mesh

def admissible (i d : ℕ) : Prop :=
  (i = 9 ∧ d = 9) ∨
  (i = 8 ∧ d = 9) ∨
  (i = 8 ∧ d = 5) ∨
  (i = 7 ∧ d = 5) ∨
  (i = 7 ∧ d = 3) ∨
  (i = 6 ∧ d = 3) ∨
  (i = 6 ∧ d = 2) ∨
  (i = 5 ∧ d = 2) ∨
  (i = 5 ∧ d = 1) ∨
  (i = 0 ∧ d = 1) ∨
  (i = 0 ∧ d = 0)

theorem all_rows {i d : ℕ} (h : admissible i d) : Row i d := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact row_9_9
  · exact row_8_9
  · exact row_8_5
  · exact row_7_5
  · exact row_7_3
  · exact row_6_3
  · exact row_6_2
  · exact row_5_2
  · exact row_5_1
  · exact row_0_1
  · exact row_0_0

theorem residual_neg {i d : ℕ} (hrow : admissible i d) {h : ℝ} (hh : h ∈ Ioc (0:ℝ) 1) :
    residual (i/10) (density d) h < -(1/2^14) := row_sound (all_rows hrow) hh

end JohnNirenberg.Mesh
