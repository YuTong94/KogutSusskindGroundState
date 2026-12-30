import KSVacuum.WeakGaussianModes

/-!
# Spatial Jacobian of the whole time circle as a pure power
-/

noncomputable section
open Real Finset MeasureTheory
open scoped Classical ENNReal
namespace KSVacuum.Weak.Gaussian

open Oscillator Haar Coordinates
open scoped Quaternion
variable {N M n k K m : ℕ} (hn : 0 < N) (r : Plan N M)
  {σ δ α x : ℝ} (Ω : GroupQ)

open Initialization

def treeCircle (n : ℕ) (x : ℝ) :
    (Fin n → Mesh.Vector N) →ₗ[ℝ] (Fin n → Mesh.Vector N) :=
  LinearMap.pi fun i => (treeMatrix hn r x).comp (LinearMap.proj i)

theorem treeCircle_det (n : ℕ) (x : ℝ) :
    |(treeCircle hn r n x).det| = treeJacobian hn r x ^ n := by
  rw [show (treeCircle hn r n x).det = ∏ _ : Fin n, (treeMatrix hn r x).det from
    LinearMap.det_pi (fun _ : Fin n => treeMatrix hn r x),
    prod_const,card_univ,Fintype.card_fin,abs_pow,treeJacobian]

def treeChange (n : ℕ) (hx : 0 < x) :
    (Fin n → Mesh.Vector N) ≃ₗ[ℝ] (Fin n → Mesh.Vector N) :=
  (treeCircle hn r n x).equivOfDetNeZero
    (abs_ne_zero.mp ((treeCircle_det hn r n x).symm ▸ (pow_pos (treeJacobian_pos hn r hx) n).ne'))

def inverseTree (n : ℕ) (hx : 0 < x) :
    (Fin n → Mesh.Vector N) ≃ᵐ (Fin n → Mesh.Vector N) :=
  (treeChange hn r n hx).symm.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv

theorem inverseTree_volume (n : ℕ) (hx : 0 < x) :
    MeasurePreserving (inverseTree hn r n hx) volume
      (ENNReal.ofReal (treeJacobian hn r x ^ n) • volume) := by
  refine ⟨(inverseTree hn r n hx).measurable,?_⟩
  let e := treeChange hn r n hx
  have q := Measure.map_linearMap_addHaar_eq_smul_addHaar volume e.symm.isUnit_det'.ne_zero
  rw [LinearEquiv.det_coe_symm,inv_inv] at q
  rw [← treeCircle_det]
  exact q

def freeCoords (n : ℕ) (hx : 0 < x) :
    (Fin n → Residual N) ≃ᵐ (Fin n → Mesh.Vector N) :=
  (MeasurableEquiv.piCongrRight fun _ : Fin n => (residualReindex hn).symm).trans
    (inverseTree hn r n hx)

theorem freeCoords_volume (n : ℕ) (hx : 0 < x) :
    MeasurePreserving (freeCoords hn r n hx) volume
      (ENNReal.ofReal (treeJacobian hn r x ^ n) • volume) :=
  (inverseTree_volume hn r n hx).comp (measurePreserving_pi _ _
    (fun _ : Fin n => (reindex_volume hn).symm (residualReindex hn)))

theorem freeCoords_spatial (hx : 0 < x) (z : Fin n → Residual N) (i : Fin n) :
    unpack hn (z i) = Linear.treeMap hn (Y hn r x (freeCoords hn r n hx z i)) := by
  let y := freeCoords hn r n hx z
  have e : treeChange hn r n hx y = fun j => (residualReindex hn).symm (z j) :=
    (treeChange hn r n hx).apply_symm_apply _
  have q : treeMatrix hn r x (y i) = (residualReindex hn).symm (z i) := congrFun e i
  have a := treeMatrix_image hn r x (y i)
  rw [q,MeasurableEquiv.apply_symm_apply] at a
  rw [a,recover_tree]
  rfl

end KSVacuum.Weak.Gaussian
