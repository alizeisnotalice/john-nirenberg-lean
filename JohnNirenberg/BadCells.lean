module

public import JohnNirenberg.CellTests

@[expose] public section

/-! The first-bad-cell argument as a finite induction. At a bad cell all later
terms are paid for at once. Else the children inherit the same deficit. -/
noncomputable section
namespace JohnNirenberg.Three
open MeasureTheory Set Masks

variable {d : ℕ} {Q P U : Cube d} {f g : Point d → ℝ} {s : ℝ} {i : ℕ} {m : Mask d}

def tested (U : Cube d) (g : Point d → ℝ) (z : Mask d → ℝ) (n : ℕ) (m : Mask d) :=
  mean U (fun x => total z n m (word U n x) * g x)

lemma tested_succ (hg : IntegrableOn g U.carrier volume) (z : Mask d → ℝ)
    (n : ℕ) (m : Mask d) :
    tested U g z (n+1) m = z m * mean U g +
      (ternary d).avg (fun a => tested (tile U a) g z n (merge m a)) := by
  rw [tested, mean_tile (integrable_word_mul hg (total z (n+1) m)), mean_tile hg,
    ← Law.avg_smul, ← Law.avg_add]
  apply Law.avg_congr
  intro a
  have ha := hg.mono_set (tile_subset U a)
  have hb := integrable_word_mul ha (total z n (merge m a))
  rw [tested, ← mean_mul, ← mean_add (Integrable.const_mul ha _) hb]
  apply mean_congr
  intro x hx
  simp only [word_tile U a hx, total_cons, add_mul]

lemma tested_le (hg : IntegrableOn g U.carrier volume) (h₁ : ∀ x, g x ≤ 1)
    {z : Mask d → ℝ} (hz : ∀ a, 0 ≤ z a) (n : ℕ) (m : Mask d) :
    tested U g z n m ≤ acc n z m := by
  rw [tested, ← mean_acc U]
  exact mean_mono (integrable_word_mul hg (total z n m)) (integrable_word U _)
    fun x => mul_le_of_le_one_right (total_nonneg hz _ _) (h₁ x)

lemma current_miss (hf : Normalized Q f) (hP : P.carrier ⊆ Q.carrier)
    (hU : U.carrier ⊆ P.carrier) (hgood : δ i ≤ project (pick P f s) m → height s i + L ≤ mean U f) :
    kept (pick P f s) (δ i) m * mean U (miss f s i) ≤ gap (pick P f s) m / (2*L) := by
  rw [kept]
  split
  next h =>
    have h₁ := miss_small hf (hU.trans hP) (hgood h)
    apply (mul_le_mul_of_nonneg_left h₁ (gap_nonneg _ _)).trans
    exact le_of_eq (by ring)
  next _ => rw [zero_mul]; exact div_nonneg (gap_nonneg _ _) (mul_pos zero_lt_two L_pos).le

theorem tested_miss (hf : Normalized Q f) (hP : P.carrier ⊆ Q.carrier)
    (hU : U.carrier ⊆ P.carrier) (h : State P U m) (hi : 1 ≤ i) (s : ℝ) (n : ℕ) :
    tested U (miss f s i) (kept (pick P f s) (δ i)) n m ≤
      mean U (deficit P f s) / L + acc n (gap (pick P f s)) m / (2*L) := by
  have hg := int_miss (hf.integrable.mono_set (hU.trans hP)) s i
  have hd := mean_nonneg U (deficit_nonneg P f s)
  have hu := pick_boolean P f s
  induction n generalizing U m with
  | zero =>
    have hz : tested U (miss f s i) (kept (pick P f s) (δ i)) 0 m = 0 := by
      simp only [tested, total, zero_mul, mean_const]
    rw [hz, acc, zero_div, add_zero]
    exact div_nonneg hd L_pos.le
  | succ n ih =>
    by_cases hb : δ i ≤ project (pick P f s) m ∧ mean U f ≤ height s i+L
    · apply le_add_of_le_of_nonneg
      · apply (tested_le hg (fun _ => (miss_unit _ _ _ _).2) (kept_nonneg _ _) _ _).trans
        apply (acc_mono _ (kept_le _ _) m).trans
        apply (acc_density hu _ _).trans
        rw [le_div_iff₀ L_pos, mul_comm]
        exact bad_cell hf hP hU h hi hb.1 hb.2
      · exact div_nonneg (acc_nonneg _ (gap_nonneg _) _) (mul_pos zero_lt_two L_pos).le
    have hcur := current_miss hf hP hU (m := m) (i := i) (s := s)
      (fun ha => le_of_not_ge (fun hh => hb ⟨ha,hh⟩))
    have hnext := (ternary d).avg_mono (fun a => ih ((tile_subset U a).trans hU) (h.next a)
      (hg.mono_set (tile_subset U a)) (mean_nonneg _ (deficit_nonneg _ _ _)))
    rw [Law.avg_add, Law.avg_div, Law.avg_div, ← mean_tile ((int_deficit hf hP s).mono_set hU)] at hnext
    rw [tested_succ hg, acc]
    apply (add_le_add hcur hnext).trans
    unfold observe ternary
    exact le_of_eq (by ring)

end JohnNirenberg.Three
