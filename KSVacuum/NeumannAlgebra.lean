import KSVacuum.NeumannEigen

/-!
# The cosine span is closed under products

Multiplication by one coordinate mode shifts a single frequency up and down.
The sine endpoint condition is preserved by both shifts.
-/

noncomputable section
open MeasureTheory Set Finset Real
namespace KSVacuum.Neumann

variable {I : Type}

namespace Box
variable (B : Box I)

def factor (i : I) (a : ℝ) : Fn I :=
  ⟨fun x => cos (a * (x i - B.lo i)), by fun_prop⟩

@[simp] theorem factor_apply (i : I) (a : ℝ) (x : I → ℝ) :
    B.factor i a x = cos (a * (x i - B.lo i)) := rfl

variable [Fintype I]

def waves : Submodule ℝ (Fn I) := Submodule.span ℝ {f | ∃ w, B.Admissible w ∧ B.mode w 0 = f}

theorem mode_mem {w : I → ℝ} (h : B.Admissible w) : B.mode w 0 ∈ B.waves :=
  Submodule.subset_span ⟨w,h,rfl⟩

theorem one_mem : 1 ∈ B.waves := by
  have h : B.Admissible 0 := by intro i; simp
  have e : B.mode 0 0 = 1 := by ext; simp [mode_zero]
  exact e ▸ B.mode_mem h

theorem mode_product (w : I → ℝ) : B.mode w 0 = ∏ i, B.factor i (w i) := by
  ext x
  simp [mode_zero, prod_apply]

variable [DecidableEq I]

theorem shift (i : I) (a : ℝ) (w : I → ℝ) (x : I → ℝ) :
    B.mode (Function.update w i a) 0 x =
      B.factor i a x * ∏ j ∈ univ.erase i, B.factor j (w j) x := by
  rw [mode_product, prod_apply, ← mul_prod_erase _ _ (mem_univ i), Function.update_self]
  refine congrArg (B.factor i a x * ·) (prod_congr rfl fun j hj => ?_)
  rw [Function.update_of_ne (mem_erase.mp hj).1]

theorem product_shift (i : I) (a : ℝ) (w : I → ℝ) :
    B.factor i a * B.mode w 0 = (1/2 : ℝ) • (B.mode (Function.update w i (w i + a)) 0 +
      B.mode (Function.update w i (w i - a)) 0) := by
  ext x
  rw [mul_apply, smul_apply, add_apply, smul_eq_mul, B.shift, B.shift]
  have e := B.shift i (w i) w x
  rw [Function.update_eq_self] at e
  rw [e]
  simp only [factor_apply, add_mul, sub_mul, cos_add, cos_sub]
  ring

omit [Fintype I] in
theorem change_frequency (i : I) (a : ℝ) {w : I → ℝ} (h : B.Admissible w)
    (ha : sin (a * (B.hi i - B.lo i)) = 0) : B.Admissible (Function.update w i a) := by
  intro j
  by_cases e : j = i
  · subst j; rwa [Function.update_self]
  rw [Function.update_of_ne e]
  exact h j

theorem factor_mul (i : I) (a : ℝ) (ha : sin (a * (B.hi i - B.lo i)) = 0)
    {f : Fn I} (hf : f ∈ B.waves) : B.factor i a * f ∈ B.waves := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨w, hw, rfl⟩ := hg
    rw [B.product_shift]
    apply B.waves.smul_mem
    apply B.waves.add_mem
    · exact B.mode_mem (B.change_frequency i _ hw (by simp [add_mul, sin_add, hw i, ha]))
    · exact B.mode_mem (B.change_frequency i _ hw (by simp [sub_mul, sin_sub, hw i, ha]))
  | zero => rw [mul_zero]; exact B.waves.zero_mem
  | add _ _ _ _ h k => rw [mul_add]; exact B.waves.add_mem h k
  | smul _ _ _ h => rw [mul_smul_comm]; exact B.waves.smul_mem _ h

theorem waves_mul {f g : Fn I} (hf : f ∈ B.waves) (hg : g ∈ B.waves) :
    f * g ∈ B.waves := by
  induction hf using Submodule.span_induction with
  | mem k hk =>
    obtain ⟨w, hw, rfl⟩ := hk
    rw [mode_product]
    suffices ∀ s : Finset I, (∏ i ∈ s, B.factor i (w i)) * g ∈ B.waves from this _
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using hg
    | @insert i s hi ih =>
      rw [prod_insert hi, mul_assoc]
      exact B.factor_mul i (w i) (hw i) ih
  | zero => rw [zero_mul]; exact B.waves.zero_mem
  | add _ _ _ _ h k => rw [add_mul]; exact B.waves.add_mem h k
  | smul _ _ _ h => rw [smul_mul_assoc]; exact B.waves.smul_mem _ h

end Box

end KSVacuum.Neumann
