import KSVacuum.WeakQuotientFrames
import KSVacuum.RectGaugeTriple

/-!
# The oriented colour triples at the temporal seam preserve Lebesgue volume
-/

noncomputable section
open Finset Real MeasureTheory Filter Topology
open scoped Classical
namespace KSVacuum.QuotientVolume

open scoped ENNReal

open Haar.Forest.Rect.Mesh

def signed (g : Haar.GroupQ) (b : Bool) : Circle.Color →ₗ[ℝ] Circle.Color :=
  if b then -(turn g).toLinearMap else (turn g).toLinearMap

theorem signed_inverse (g : Haar.GroupQ) (b : Bool) (x : Circle.Color) :
    signed g⁻¹ b (signed g b x) = x := by
  cases b <;> simp [signed,turn_inverse]

def signedMap (g : Haar.GroupQ) (b : Bool) :
    Circle.Color ≃ᵐ Circle.Color where
  toFun := signed g b
  invFun := signed g⁻¹ b
  left_inv := signed_inverse g b
  right_inv x := by simpa using signed_inverse g⁻¹ b x
  measurable_toFun := (signed g b).continuous_of_finiteDimensional.measurable
  measurable_invFun := (signed g⁻¹ b).continuous_of_finiteDimensional.measurable

def signedIsometry (g : Haar.GroupQ) (b : Bool) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun x := WithLp.toLp 2 (signed g b x)
  invFun x := WithLp.toLp 2 (signed g⁻¹ b x)
  left_inv x := congrArg (WithLp.toLp 2) (signed_inverse g b x)
  right_inv x := by
    have t := signed_inverse g⁻¹ b x
    rw [inv_inv] at t
    exact congrArg (WithLp.toLp 2) t
  map_add' x y := congrArg (WithLp.toLp 2) (map_add (signed g b) x.ofLp y.ofLp)
  map_smul' r x := congrArg (WithLp.toLp 2) (map_smul (signed g b) r x.ofLp)
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    cases b <;> simp [EuclideanSpace.norm_sq_eq,signed,turn_mass]

theorem signed_law (g : Haar.GroupQ) (b : Bool) :
    MeasurePreserving (signedMap g b) MeasureTheory.volume MeasureTheory.volume :=
  (PiLp.volume_preserving_ofLp (Fin 3)).comp
    ((signedIsometry g b).measurePreserving.comp (PiLp.volume_preserving_toLp (Fin 3)))

end KSVacuum.QuotientVolume
