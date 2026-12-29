import KSVacuum.VarianceDifferential

/-!
# Orthogonal changes of free coordinates preserve traces and scalar products
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance

open Hessian.Coordinates
variable {I : Type} [Fintype I] {T : (I → ℝ) →L[ℝ] (I → ℝ)}

/-- A real orthogonal change on the free scalar array. Its ambient norm in Lean
is the maximum norm, so we specify preservation of the Euclidean square explicitly. -/
def Orthogonal (T : (I → ℝ) →L[ℝ] (I → ℝ)) : Prop :=
  ∀ x, ∑ i, (T x i)^2 = ∑ i, (x i)^2

def pullVector (T : (I → ℝ) →L[ℝ] (I → ℝ)) (x : I → ℝ) (k : I) :=
  ∑ i, x i * T (axis k) i

namespace Orthogonal
variable (h : Orthogonal T)
include h

theorem pair (x y : I → ℝ) : ∑ i, T x i * T y i = ∑ i, x i * y i := by
  have q (u v : I → ℝ) :
      ∑ i, ((u + v) i)^2 = (∑ i, (u i)^2) + 2 * (∑ i, u i * v i) + ∑ i, (v i)^2 := by
    rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [Pi.add_apply]
    ring
  have p := h (x+y)
  rw [map_add,q,q,h x,h y] at p
  linarith only [p]

theorem left_inverse (x : I → ℝ) : pullVector T (T x) = x := by
  ext k
  rw [pullVector,h.pair]
  simp [axis_at]

theorem surjective : Function.Surjective T := by
  have u : Function.Injective T.toLinearMap :=
    (show Function.LeftInverse (pullVector T) T from h.left_inverse).injective
  exact (LinearMap.injective_iff_surjective.mp u)

theorem right_inverse (x : I → ℝ) : T (pullVector T x) = x := by
  obtain ⟨y,rfl⟩ := h.surjective x
  rw [h.left_inverse]

theorem dual_pair (x y : I → ℝ) :
    ∑ i, pullVector T x i * pullVector T y i = ∑ i, x i * y i := by
  rw [← h.pair,h.right_inverse,h.right_inverse]

theorem diagonal (A : I → I → ℝ) :
    ∑ k, ∑ i, T (axis k) i * (∑ j, A i j * T (axis k) j) = ∑ i, A i i := by
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  let L := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) i).comp T
  change (∑ k, L (axis k) * pullVector T (A i) k) = A i i
  rw [linear_sum]
  change T (pullVector T (A i)) i = A i i
  rw [h.right_inverse]

end Orthogonal

end KSVacuum.Perturbed.Variance
