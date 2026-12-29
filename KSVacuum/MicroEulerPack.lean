import KSVacuum.MicroEulerBounds
import Mathlib.Analysis.Complex.Basic

/-!
# Continuous linear changes of order between path and link coordinates
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {J : Type} [Fintype J]

def pack : (J → C(I,E)) →L[ℂ] C(I,J → E) :=
  LinearMap.mkContinuous
    { toFun := fun p => ContinuousMap.pi (X := fun _ : J => E) p
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun p => by
      rw [one_mul]
      apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
      intro t
      exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j =>
        ((p j).norm_coe_le_norm t).trans (norm_le_pi_norm p j))

theorem pack_apply (p : J → C(I,E)) (t : I) (j : J) : pack p t j = p j t := rfl

def unpack (j : J) : C(I,J → E) →L[ℂ] C(I,E) :=
  ContinuousLinearMap.compLeftContinuous ℂ I (ContinuousLinearMap.proj j)

omit [Fintype J] in
theorem unpack_apply (p : C(I,J → E)) (j : J) (t : I) : unpack j p t = p t j := rfl

theorem unpack_norm (p : C(I,J → E)) (j : J) : ‖unpack j p‖ ≤ ‖p‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun t =>
    (norm_le_pi_norm (p t) j).trans (p.norm_coe_le_norm t)

theorem pack_unpack (p : C(I,J → E)) : pack (fun j => unpack j p) = p := rfl

theorem path_smooth_iff {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    {F : P → C(I,J → E)} {n : ℕ∞ω} :
    ContDiff ℂ n F ↔ ∀ j, ContDiff ℂ n (fun x => unpack j (F x)) := by
  constructor
  · exact fun h j => (unpack (E := E) j).contDiff.comp h
  intro h
  have b : ContDiff ℂ n (fun x j => unpack j (F x)) := contDiff_pi.mpr h
  exact (pack (E := E) (J := J)).contDiff.comp b

end KSVacuum.Physical.MicroEuler
