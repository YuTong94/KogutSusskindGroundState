import KSVacuum.GaussianRing
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Change of basis and Jacobian for an entire time circle
-/

noncomputable section
open Finset Real LinearMap
open scoped InnerProductSpace
namespace KSVacuum.Oscillator.Mesh

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (b : OrthonormalBasis ι ℝ E) (w : ι → ℝ)

open MeasureTheory

variable (d : OrthonormalBasis ι ℝ E) [DecidableEq ι]

def changeModes : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
  (Matrix.mulVecLin (Matrix.diagonal w)).comp (Matrix.mulVecLin (b.toBasis.toMatrix d))

theorem det_modes (hw : ∀ i, 0 < w i) :
    |(changeModes b w d).det| = ∏ i, w i := by
  rw [changeModes,det_comp,Matrix.det_mulVecLin,Matrix.det_mulVecLin,Matrix.det_diagonal,abs_mul,
    ← Module.Basis.det_apply,abs_of_pos (prod_pos fun i _ => hw i)]
  have e := b.det_to_matrix_orthonormalBasis d
  rw [Real.norm_eq_abs] at e
  rw [e,mul_one]

theorem change_modes (x : ι → ℝ) (i : ι) :
    changeModes b w d x i = w i * ⟪expand d x,b i⟫_ℝ := by
  rw [changeModes,comp_apply,Matrix.mulVecLin_apply,Matrix.mulVec_diagonal,
    Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,expand,sum_inner]
  simp only [Module.Basis.toMatrix_apply,OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply,real_inner_smul_left]
  exact congrArg (w i * ·) (sum_congr rfl fun j _ => by rw [mul_comm,real_inner_comm])

theorem substitute {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasureSpace V] [BorelSpace V]
    [Measure.IsAddHaarMeasure (volume : Measure V)] (T : V →ₗ[ℝ] V) (hT : T.det ≠ 0)
    (F : V → ℝ) : (∫ x, F x) = |T.det| * ∫ y, F (T y) := by
  let e := (T.equivOfDetNeZero hT).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have a : (∫ y, F y ∂Measure.map T volume) = ∫ y, F (T y) := integral_map_equiv e F
  rw [← a,Measure.map_linearMap_addHaar_eq_smul_addHaar volume hT,integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _),smul_eq_mul,abs_inv,mul_inv_cancel_left₀ (abs_ne_zero.mpr hT)]

omit [DecidableEq ι] in
theorem circle_volume {T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)} {J : ℝ} (hJ : 0 < J)
    (hT : |T.det| = J) (l : ℕ) (F : (Fin l → ι → ℝ) → ℝ) :
    (∫ z, F z) = J^l * ∫ y : Fin l → ι → ℝ, F (fun i => T (y i)) := by
  let A := LinearMap.pi fun i : Fin l => T.comp (LinearMap.proj i)
  have k : |A.det| = J^l := by
    rw [show A.det = ∏ _ : Fin l, T.det from det_pi (fun _ : Fin l => T),
      prod_const,card_univ,Fintype.card_fin,abs_pow,hT]
  have a : A.det ≠ 0 := abs_ne_zero.mp (k.symm ▸ (pow_pos hJ l).ne')
  exact (substitute A a F).trans (congrArg (· * ∫ y, F (A y)) k)

end KSVacuum.Oscillator.Mesh
