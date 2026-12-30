import KSVacuum.WeakMaxwellMatrixFamily

/-!
# The spatial SU(2) product law gives a unitary map of L² spaces
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Physical.FixedBox.Fundamental

open UniformGap.MatrixModel Haar
open scoped ComplexConjugate InnerProductSpace
variable {N m : ℕ}

section Pullbacks
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y}

theorem pullback_eq {f g : X → Y} (a : MeasurePreserving f μ ν)
    (b : MeasurePreserving g μ ν) (e : f = g) (z : Lp ℂ 2 ν) :
    Lp.compMeasurePreserving f a z = Lp.compMeasurePreserving g b z := by
  subst g
  rfl

theorem pullback_inverse (e : X ≃ᵐ Y) (h : MeasurePreserving e μ ν) (z : Lp ℂ 2 μ) :
    Lp.compMeasurePreserving e h (Lp.compMeasurePreserving e.symm (h.symm e) z) = z := by
  rw [← Lp.compMeasurePreserving_comp_apply]
  exact (pullback_eq _ (MeasurePreserving.id μ)
    (funext fun x => e.symm_apply_apply x) z).trans (Lp.compMeasurePreserving_id_apply z)

theorem pullback_commutes (e : X ≃ᵐ Y) (h : MeasurePreserving e μ ν)
    {A : X → X} {B : Y → Y} (p : MeasurePreserving A μ μ) (q : MeasurePreserving B ν ν)
    (t : ∀ x, e (A x) = B (e x)) (z : Lp ℂ 2 μ) :
    Lp.compMeasurePreserving e.symm (h.symm e) (Lp.compMeasurePreserving A p z) =
      Lp.compMeasurePreserving B q (Lp.compMeasurePreserving e.symm (h.symm e) z) := by
  rw [← Lp.compMeasurePreserving_comp_apply,← Lp.compMeasurePreserving_comp_apply]
  apply pullback_eq
  funext y
  change A (e.symm y) = e.symm (B y)
  apply e.injective
  rw [t,e.apply_symm_apply,e.apply_symm_apply]

end Pullbacks

abbrev MatrixHilbert (N : ℕ) := Lp ℂ 2 (matrixLaw N)

def coordinates (N : ℕ) : Hilbert N ≃ₗᵢ[ℂ] MatrixHilbert N where
  toFun := Lp.compMeasurePreserving (configurations N).symm ((configurations_law N).symm _)
  invFun := Lp.compMeasurePreserving (configurations N) (configurations_law N)
  left_inv := pullback_inverse _ (configurations_law N)
  right_inv := pullback_inverse _ ((configurations_law N).symm _)
  map_add' := map_add _
  map_smul' := map_smul (Lp.compMeasurePreservingₗᵢ ℂ _ ((configurations_law N).symm _))
  norm_map' x := Lp.norm_compMeasurePreserving x _

theorem coordinates_ae (x : Hilbert N) :
    (coordinates N x : ConfigSU N → ℂ) =ᵐ[matrixLaw N] x ∘ (configurations N).symm :=
  Lp.coeFn_compMeasurePreserving x ((configurations_law N).symm _)

end KSVacuum.Physical.FixedBox.Fundamental
