import KSVacuum.WeakMaxwellDensity

/-!
# Linear selections and exact translations for a nonnegative quadratic remainder
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.TreeChart.Twisted

variable {X Y : Type} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]

def QuadraticLine (R : X → ℝ) : Prop := ∀ x y t,
  R (x + (t:ℝ) • y) = R x + t * (R (x+y) - R x - R y) + t^2 * R y

variable {R : X → ℝ} (e : QuadraticLine R)

include e

theorem QuadraticLine.zero : R 0 = 0 := by
  have h := e 0 0 2
  simp only [smul_zero,add_zero] at h
  linarith

theorem QuadraticLine.scale (x : X) (t : ℝ) : R (t • x) = t^2 * R x := by
  simpa only [zero_add,e.zero,sub_zero,sub_self,mul_zero] using e 0 x t

variable (p : ∀ x, 0 ≤ R x)
include p

theorem QuadraticLine.translate {y : X} (a : R y = 0) (x : X) : R (x+y) = R x := by
  by_contra h
  have r := sub_ne_zero.mpr h
  have z := p (x + (-(R x + 1) / (R (x+y) - R x)) • y)
  rw [e x y,a,sub_zero,div_mul_cancel₀ _ r] at z
  linarith

omit e p in
def QuadraticLine.nullSpace (e : QuadraticLine R) (p : ∀ x, 0 ≤ R x) : Submodule ℝ X where
  carrier := {x | R x = 0}
  zero_mem' := e.zero
  add_mem' := fun a b => (e.translate p b _).trans a
  smul_mem' := fun t x a => (e.scale x t).trans (by rw [show R x = 0 from a,mul_zero])

theorem QuadraticLine.select (L : X →ₗ[ℝ] Y) (s : ∀ y, ∃ x, L x = y ∧ R x = 0) :
    ∃ f : Y →ₗ[ℝ] X, ∀ y, L (f y) = y ∧ R (f y) = 0 := by
  let Z := e.nullSpace p
  have sur : Function.Surjective (L.comp Z.subtype) := by
    intro y
    obtain ⟨x,r,h⟩ := s y
    exact ⟨⟨x,h⟩,r⟩
  obtain ⟨f,r⟩ := (L.comp Z.subtype).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr sur)
  exact ⟨Z.subtype.comp f,fun y => ⟨DFunLike.congr_fun r y,(f y).property⟩⟩

end KSVacuum.Haar.Forest.Rect.TreeChart.Twisted
