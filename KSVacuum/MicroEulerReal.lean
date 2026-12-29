import KSVacuum.MicroEulerBiquaternions

/-!
# The real quaternion slice and bilinear continuation without complex conjugation
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

open scoped Quaternion RealInnerProductSpace

def includeQ : ℍ →+* Biquat where
  toFun x := ⟨x.re,x.imI,x.imJ,x.imK⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp <;> ring

theorem includeQ_injective : Function.Injective includeQ := by
  intro p q h
  ext
  · exact Complex.ofReal_injective (congrArg QuaternionAlgebra.re h)
  · exact Complex.ofReal_injective (congrArg QuaternionAlgebra.imI h)
  · exact Complex.ofReal_injective (congrArg QuaternionAlgebra.imJ h)
  exact Complex.ofReal_injective (congrArg QuaternionAlgebra.imK h)

theorem includeQ_star (q : ℍ) : includeQ (star q) = star (includeQ q) := by
  ext <;> simp [includeQ]

theorem includeQ_smul (t : ℝ) (q : ℍ) :
    includeQ (t • q) = (t:ℂ) • includeQ q := by
  ext <;> simp [includeQ]

def embedL : ℍ →L[ℝ] Biquat :=
  LinearMap.toContinuousLinearMap
    { toFun := includeQ
      map_add' := map_add _
      map_smul' := fun t x => by rw [includeQ_smul,Complex.coe_smul]; rfl }

def flipQ : Biquat →L[ℂ] Biquat :=
  LinearMap.toContinuousLinearMap
    { toFun := star
      map_add' := star_add
      map_smul' := Quaternion.star_smul }

def realQ : Biquat →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q : Biquat => q.re
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

def bilinear (p q : Biquat) := realQ (p * flipQ q)

theorem bilinear_real (p q : ℍ) :
    bilinear (includeQ p) (includeQ q) = (⟪p,q⟫ : ℝ) := by
  change (includeQ p * star (includeQ q)).re = _
  rw [← includeQ_star,← map_mul,Quaternion.inner_def]
  rfl

theorem bilinear_swap (p q : Biquat) : bilinear p q = bilinear q p := by
  change (p * star q).re = (q * star p).re
  simp
  ring

end KSVacuum.Physical.MicroEuler
