import KSVacuum.TemporalDiagonal

/-!
# Exponentially summable Fourier symbols and their pointwise limits

An upper bound is enough, without choosing canonical coefficients.
-/

noncomputable section
open Finset Real Filter Topology
namespace KSVacuum.CircleLog
open Uneven.Slab

variable {T U n : ℕ} {α b c a M s t : ℝ} {f g : ℝ → ℂ}

theorem char_mul (j k : ℤ) (t : ℝ) :
    character j t * character k t = character (j+k) t := by
  unfold character wave
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

inductive Weighted (α : ℝ) : ℝ → (ℝ → ℂ) → Prop where
  | term (j : ℤ) (z : ℂ) : Weighted α (exp (α*|(j:ℝ)|)*‖z‖) (fun t => character j t * z)
  | add {a b : ℝ} {f g : ℝ → ℂ} : Weighted α a f → Weighted α b g → Weighted α (a+b) (fun t => f t+g t)
  | mono {a b : ℝ} {f : ℝ → ℂ} : Weighted α a f → a ≤ b → Weighted α b f
  | limit {F : ℕ → ℝ → ℂ} {f : ℝ → ℂ} {a : ℝ} (h : ∀ n, Weighted α a (F n))
      (l : ∀ t, Tendsto (fun n => F n t) atTop (𝓝 (f t))) : Weighted α a f

namespace Weighted

theorem nonneg (h : Weighted α b f) : 0 ≤ b := by
  induction h with
  | term => positivity
  | add _ _ x y => exact add_nonneg x y
  | mono _ e x => exact x.trans e
  | limit _ _ ih => exact ih 0

theorem const (α : ℝ) (z : ℂ) : Weighted α ‖z‖ (fun _ => z) := by
  simpa [character,wave] using term (α:=α) 0 z

theorem sum {I : Type} (s : Finset I) {b : I → ℝ} {f : I → ℝ → ℂ}
    (h : ∀ i ∈ s, Weighted α (b i) (f i)) :
    Weighted α (∑ i ∈ s, b i) (fun t => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const α 0
  | @insert i s e ih =>
    simp only [sum_insert e]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem shift (ha : 0 ≤ α) (h : Weighted α b f) (j : ℤ) (z : ℂ) :
    Weighted α (exp (α*|(j:ℝ)|)*‖z‖*b) (fun t => character j t * z * f t) := by
  induction h with
  | term k w =>
    have e (t : ℝ) : character j t * z * (character k t * w) = character (j+k) t * (z*w) := by
      rw [← char_mul]
      ring
    simp_rw [e]
    apply (term _ _).mono
    rw [norm_mul,Int.cast_add,mul_mul_mul_comm (exp _),← exp_add,← mul_add]
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (abs_add_le _ _) ha)) (by positivity)
  | add _ _ x y => simp only [mul_add]; exact x.add y
  | mono _ e x => exact x.mono (mul_le_mul_of_nonneg_left e (by positivity))
  | limit _ l ih => exact limit ih (fun t => tendsto_const_nhds.mul (l t))

theorem mul (ha : 0 ≤ α) (h : Weighted α b f) (q : Weighted α c g) :
    Weighted α (b*c) (fun t => f t*g t) := by
  induction h with
  | term j z => exact q.shift ha j z
  | add _ _ x y => simp only [add_mul]; exact x.add y
  | mono _ e x => exact x.mono (mul_le_mul_of_nonneg_right e q.nonneg)
  | limit _ l ih => exact limit ih (fun t => (l t).mul tendsto_const_nhds)

end Weighted
end KSVacuum.CircleLog
