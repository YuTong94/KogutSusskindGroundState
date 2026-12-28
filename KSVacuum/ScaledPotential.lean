import KSVacuum.GaussianParts

/-!
# Uniform absolute moments throughout the interpolation
-/

noncomputable section
open Finset Real MeasureTheory
namespace KSVacuum.Perturbed

variable {I : Type} [Fintype I] [DecidableEq I]
variable {z L R a : ℝ} {V : (I → ℝ) → ℝ} {x : I → ℝ} {s : Finset I} {i : I}
variable {S T : Set (I → ℝ)}

variable {v : ℝ}

omit [Fintype I] in
theorem Potential.scale (h : Potential L V) (b : v ∈ Set.Icc (0:ℝ) 1) :
    Potential L (fun x => v * V x) := by
  have u := b.1
  obtain ⟨B,e⟩ := h.lower
  refine ⟨h.pos,continuous_const.mul h.cont,⟨v*B,fun x =>
    mul_le_mul_of_nonneg_left (e x) u⟩,?_⟩
  intro x i t
  rw [← mul_sub]
  exact (mul_le_mul_of_nonneg_left (h.change x i t) u).trans
    (mul_le_of_le_one_left (mul_nonneg h.pos (abs_nonneg _)) b.2)

theorem Potential.powers (h : Potential L V) (b : v ∈ Set.Icc (0:ℝ) 1)
    (hz : 0 < z) (hu : z ≤ 1) (i : I) (n : ℕ) :
    Integrable (evaluated z V (fun x => |x i|^n) v) ∧
      moment z V (fun x => |x i|^n) v ≤
        2*n.factorial*exp (1/2+L)*(√z)^n * mass z V v := by
  have e := (free_univ i).moments (h.scale b) hz hu n
  simp only [Set.indicator_univ] at e
  have t (x : I → ℝ) : evaluated z V (fun y => |y i|^n) v x =
      weight z (fun y => v*V y) x * |x i|^n := mul_comm ..
  rw [mass_eq,moment,show evaluated z V (fun y => |y i|^n) v =
    (fun x => weight z (fun y => v*V y) x * |x i|^n) from funext t]
  exact e

end KSVacuum.Perturbed
