import KSVacuum.WeakGaussianSections

/-!
# The determinant of the spatial tree projection in free normal coordinates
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
open scoped InnerProductSpace

def labels (hn : 0 < N) : Index N ≃ Label N :=
  Fintype.equivOfCardEq (by
    change Fintype.card (Fin (Module.finrank ℝ (Oscillator.Space N))) = _
    rw [Fintype.card_fin,(coordinates hn).finrank_eq,finrank_euclideanSpace])

def residualReindex : Mesh.Vector N ≃ᵐ Residual N :=
  (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (labels hn)).trans (asVector (Label N))

theorem reindex_volume :
    MeasurePreserving (residualReindex hn) volume volume :=
  (PiLp.volume_preserving_toLp (Label N)).comp
    (volume_measurePreserving_piCongrLeft (fun _ => ℝ) (labels hn))

def expansion : Mesh.Vector N →ₗ[ℝ] Oscillator.Space N where
  toFun := Mesh.expand (basis hn r 0)
  map_add' x y := by simp only [Mesh.expand,Pi.add_apply,add_smul,sum_add_distrib]
  map_smul' a x := by simp only [Mesh.expand,Pi.smul_apply,smul_eq_mul,mul_smul,
    Finset.smul_sum,RingHom.id_apply]

theorem expansion_injective : Function.Injective (expansion hn r) := by
  intro y w p
  change Mesh.expand (basis hn r 0) y = Mesh.expand (basis hn r 0) w at p
  funext i
  rw [← Mesh.expand_coeff (basis hn r 0) y i,p,Mesh.expand_coeff]

def treeMatrix (x : ℝ) : Mesh.Vector N →ₗ[ℝ] Mesh.Vector N where
  toFun y i := B₀ hn (√x • expansion hn r y) (labels hn i)
  map_add' y z := by simp only [map_add,smul_add,PiLp.add_apply]; rfl
  map_smul' a y := by
    rw [map_smul (expansion hn r),smul_comm,map_smul]
    rfl

theorem treeMatrix_image (x : ℝ) (y : Mesh.Vector N) :
    residualReindex hn (treeMatrix hn r x y) = B₀ hn (√x • expansion hn r y) := by
  ext i
  obtain ⟨j,rfl⟩ := (labels hn).surjective i
  exact MeasurableEquiv.piCongrLeft_apply_apply (labels hn) (β := fun _ => ℝ)
    (treeMatrix hn r x y) j

theorem treeMatrix_injective (hx : 0 < x) : Function.Injective (treeMatrix hn r x) := by
  intro u v e
  have p := congrArg (residualReindex hn) e
  rw [treeMatrix_image,treeMatrix_image] at p
  exact expansion_injective hn r (smul_right_injective _ (Real.sqrt_pos.mpr hx).ne'
    ((bijective hn).1 p))

def treeJacobian (x : ℝ) := |(treeMatrix hn r x).det|

theorem treeJacobian_pos (hx : 0 < x) : 0 < treeJacobian hn r x := by
  have h := treeMatrix_injective hn r hx
  let e := LinearEquiv.ofBijective (treeMatrix hn r x) ⟨h,LinearMap.surjective_of_injective h⟩
  exact abs_pos.mpr e.isUnit_det'.ne_zero

end KSVacuum.Weak.Gaussian
