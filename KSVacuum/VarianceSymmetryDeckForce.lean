import KSVacuum.VarianceSymmetryMultiplicity
import KSVacuum.CoverKernelDeck
import KSVacuum.CoverKernelRepeatWell

/-!
# A deck-invariant energy with exact scaling has the repeated force
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

variable {k N M T n m l N' M' T' n' m' l' : ℕ}
variable {P : Mesh k N M T n m l} {Q : Mesh k N' M' T' n' m' l'}

namespace MeshTiling
variable (h : MeshTiling P Q)

variable [NeZero N] [NeZero M] [NeZero T] [NeZero n] [NeZero m] [NeZero l]
variable [NeZero N'] [NeZero M'] [NeZero T'] [NeZero n'] [NeZero m'] [NeZero l']
open Hessian.Coordinates Hessian.Cover
variable {f : (P.Scalar → ℝ) → ℝ} {g : (Q.Scalar → ℝ) → ℝ} {x : P.Scalar → ℝ}
  (dx : DifferentiableAt ℝ f x) (dy : DifferentiableAt ℝ g (x ∘ h.scalar))
  (deck : ∀ z hz y, g (y ∘ h.deck z hz) = g y)
  (scale : ∀ y, g (y ∘ h.scalar) = h.degree * f y)

include dy deck in
theorem force_equal {i j : Q.Scalar} (t : h.scalar i = h.scalar j) :
    force g (x ∘ h.scalar) i = force g (x ∘ h.scalar) j := by
  obtain ⟨z,hz,e⟩ := h.deck_transitive t
  let C := Hessian.Cover.copy (h.deck z hz)
  have a : C (x ∘ h.scalar) = x ∘ h.scalar :=
    funext fun r => congrArg x (h.deck_scalar hz r)
  have b : C (axis j) = axis i := by
    funext r
    change axis j (h.deck z hz r) = axis i r
    rw [axis_at,axis_at,← e,Equiv.apply_eq_iff_eq]
  have p : HasFDerivAt g (fderiv ℝ g (x ∘ h.scalar)) (C (x ∘ h.scalar)) := by
    rw [a]
    exact dy.hasFDerivAt
  have q := p.comp (x ∘ h.scalar) C.hasFDerivAt
  rw [show g ∘ C = g from funext (deck z hz)] at q
  have y := DFunLike.congr_fun (q.unique dy.hasFDerivAt) (axis j)
  rw [ContinuousLinearMap.comp_apply,b] at y
  exact y

include dx dy deck scale in
theorem copy_force : force g (x ∘ h.scalar) = force f x ∘ h.scalar := by
  funext j
  let C := Hessian.Cover.copy h.scalar
  have a := dy.hasFDerivAt.comp x C.hasFDerivAt
  rw [show g ∘ C = fun y => h.degree * f y from funext scale] at a
  have v := DFunLike.congr_fun (a.unique (dx.hasFDerivAt.const_mul h.degree)) (axis (h.scalar j))
  change fderiv ℝ g (x ∘ h.scalar) (axis (h.scalar j) ∘ h.scalar) =
    h.degree * force f x (h.scalar j) at v
  apply mul_left_cancel₀ h.degree_pos.ne'
  refine Eq.trans ?_ v
  rw [← linear_sum]
  have u := h.scalar_sum (fun i => force g (x ∘ h.scalar) j * axis (h.scalar j) i)
  have b : ∑ i, force g (x ∘ h.scalar) j * axis (h.scalar j) i = force g (x ∘ h.scalar) j := by
    rw [sum_eq_single (h.scalar j)]
    · simp [axis_at]
    · intro i _ hi
      simp [axis_at,hi]
    simp
  rw [b] at u
  refine u.symm.trans (sum_congr rfl fun i _ => ?_)
  by_cases t : h.scalar i = h.scalar j
  · exact congrArg (fun a => a * axis (h.scalar j) (h.scalar i))
      (h.force_equal dy deck t).symm
  simp [Function.comp_apply,axis_at,t]

end MeshTiling

end KSVacuum.Haar.Forest.Rect.Mesh
