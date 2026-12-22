module

public import JohnNirenberg.Assembly
public import JohnNirenberg.ParentEnergy

@[expose] public section

/-! Normalized means on finite cell partitions. Statements on open interiors
transfer to the closed carriers on which BMO is defined. -/
noncomputable section
namespace JohnNirenberg
open MeasureTheory Set
variable {d k : ℕ} [NeZero k] {U : Cube d} {f g : Point d → ℝ}

lemma Cube.core_child (U : Cube d) (i : Digit d k) : (U.child i).core ⊆ U.core := by
  intro x hx j hj
  have hxj := hx j hj
  have hp : 0 < U.radius / k := (U.child i).pos
  have ha : 0 ≤ ((i j).val : ℝ) := by positivity
  have hb : ((i j).val : ℝ) + 1 ≤ k := by exact_mod_cast (i j).isLt
  have ht : (k : ℝ) * (U.radius / k) = U.radius :=
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne k))
  simp only [Cube.child, mem_Ioo] at hxj ⊢
  constructor
  · nlinarith [mul_nonneg ha hp.le]
  · nlinarith [mul_le_mul_of_nonneg_right hb hp.le]

lemma core_integrable (hf : IntegrableOn f U.carrier volume) (h : EqOn f g U.core) :
    IntegrableOn g U.carrier volume :=
  (integrableOn_congr_set_ae U.core_ae).mp ((hf.mono_set U.core_subset).congr_fun h U.core_measurable)

lemma mean_congr (h : EqOn f g U.core) : mean U f = mean U g := by
  rw [mean_eq, mean_eq, ← setIntegral_congr_set U.core_ae,
    ← setIntegral_congr_set (f := g) U.core_ae, setIntegral_congr_fun U.core_measurable h]

lemma mean_const (U : Cube d) (a : ℝ) : mean U (fun _ => a) = a := by
  rw [mean_eq, setIntegral_const, smul_eq_mul, mul_comm, mul_div_cancel_right₀ _ U.real_pos.ne']

lemma mean_mul (U : Cube d) (a : ℝ) (f : Point d → ℝ) :
    mean U (fun x => a * f x) = a * mean U f := by
  rw [mean_eq, mean_eq, integral_const_mul, mul_div_assoc]

lemma mean_add (hf : IntegrableOn f U.carrier volume) (hg : IntegrableOn g U.carrier volume) :
    mean U (fun x => f x + g x) = mean U f + mean U g := by
  rw [mean_eq, mean_eq, mean_eq, integral_add hf hg, add_div]

lemma mean_sub (hf : IntegrableOn f U.carrier volume) (hg : IntegrableOn g U.carrier volume) :
    mean U (fun x => f x - g x) = mean U f - mean U g := by
  rw [mean_eq, mean_eq, mean_eq, integral_sub hf hg, sub_div]

lemma mean_mono (hf : IntegrableOn f U.carrier volume) (hg : IntegrableOn g U.carrier volume)
    (h : ∀ x, f x ≤ g x) : mean U f ≤ mean U g := by
  rw [mean_eq, mean_eq]
  exact div_le_div_of_nonneg_right (integral_mono hf hg h) U.real_pos.le

lemma mean_nonneg (U : Cube d) (h : ∀ x, 0 ≤ f x) : 0 ≤ mean U f := by
  rw [mean_eq]
  exact div_nonneg (integral_nonneg h) U.real_pos.le

lemma Cube.child_real (U : Cube d) (i : Digit d k) :
    volume.real (U.child i).carrier = (1/(k:ℝ))^d * volume.real U.carrier := by
  rw [Cube.real_eq, Cube.real_eq, Cube.child_radius, ← mul_pow]
  congr 1
  ring

variable {α : Type} [Fintype α]

omit [Fintype α] in
lemma Cube.full_integrable (U : Cube d) (e : α ≃ Digit d k)
    (h : ∀ a, IntegrableOn f (U.child (e a)).carrier volume) :
    IntegrableOn f U.carrier volume := by
  rw [← integrableOn_congr_set_ae (U.child_union_ae k), integrableOn_finite_iUnion]
  intro i
  obtain ⟨a,rfl⟩ := e.surjective i
  exact (h a).mono_set (Cube.core_subset _)

lemma mean_partition (hf : IntegrableOn f U.carrier volume) (e : α ≃ Digit d k)
    (P : Law α) (he : ∀ a, P.mass a = (1/(k:ℝ))^d) :
    mean U f = P.avg (fun a => mean (U.child (e a)) f) := by
  apply (mul_right_cancel₀ U.real_pos.ne')
  rw [← integral_eq_mean, ← U.child_sum_integral k hf, Law.avg, Finset.sum_mul]
  symm
  apply Fintype.sum_equiv e
  intro a
  rw [integral_eq_mean, Cube.child_real, he]
  ring

end JohnNirenberg
