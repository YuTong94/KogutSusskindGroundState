import KSVacuum.CoverKernelReflectStripKernel
import Mathlib.MeasureTheory.Group.Integral

/-!
# Reflection of marked strips and the exact adjoint identity
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Classical ENNReal Quaternion InnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
open Physical.PW.Micro
open Function (uncurry)

theorem reverse_integral {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {n : ℕ} (f : (Fin n → X) → ℝ) :
    (∫ x, f (x ∘ Fin.rev) ∂rowLaw μ n) = ∫ x, f x ∂rowLaw μ n := by
  have a := (measurePreserving_piCongrLeft (fun _ => μ) (@Fin.revPerm n)).symm
    (MeasurableEquiv.piCongrLeft (fun _ => X) _)
  exact a.integral_comp' f

variable {N M n : ℕ} [NeZero N] [NeZero M] {K : Layer N M → Layer N M → ℝ}

theorem strip_integral_rev (F : Strip N M n → ℝ) :
    stripIntegral (F ∘ reverseStrip) = Function.swap (stripIntegral F) := by
  funext A B
  change (∫ x, ∫ g, F (withEnds A B x ∘ Fin.rev,(g ∘ Fin.rev)⁻¹)
    ∂rowLaw (normalLaw N M) (n+1) ∂rowLaw (planeLaw N M) n) = _
  simp_rw [ends_rev]
  refine Eq.trans ?_ (reverse_integral (planeLaw N M)
    (fun x => ∫ g, F (withEnds B A x,g) ∂rowLaw (normalLaw N M) (n+1)))
  apply integral_congr_ae
  filter_upwards with x
  let f (g : Fin (n+1) → Frames N M) := F (withEnds B A (x ∘ Fin.rev),g)
  let : Measure.IsInvInvariant (normalLaw N M) :=
    Measure.pi.isInvInvariant (fun _ : SpatialSite N M => probability)
  let : Measure.IsInvInvariant (rowLaw (normalLaw N M) (n+1)) :=
    Measure.pi.isInvInvariant (fun _ : Fin (n+1) => normalLaw N M)
  exact (reverse_integral (normalLaw N M) (fun g => f g⁻¹)).trans
    (integral_inv_eq_self f _)

theorem strip_kernel_rev (s : ∀ X Y, K X Y = K Y X)
    (q : ∀ X Y g, K (twist g X) (twist g Y) = K X Y) (F : Strip N M n → ℝ) :
    stripKernel K (F ∘ reverseStrip) = Function.swap (stripKernel K F) := by
  unfold stripKernel
  rw [← strip_integral_rev]
  apply congrArg stripIntegral
  funext z
  rw [Function.comp_apply,Function.comp_apply,strip_density_rev s q]

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
