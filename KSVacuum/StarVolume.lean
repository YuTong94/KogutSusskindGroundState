import KSVacuum.SixDeterminant
import KSVacuum.HaarFrame

/-!
# Star Jacobian for all colors and measurable triangular translations
-/

noncomputable section
open MeasureTheory Finset LinearMap
namespace KSVacuum.QuotientVolume.Star

variable {I J : Type} [Fintype I] [Fintype J]

abbrev Batch (I : Type) := I × Fin 3 → Six

def batch (I : Type) (r : ℝ) : Batch I →ₗ[ℝ] Batch I :=
  LinearMap.pi fun i => (response r).comp (LinearMap.proj i)

theorem batch_det (I : Type) [Fintype I] (r : ℝ) :
    (batch I r).det = r^(24 * Fintype.card I) := by
  rw [show (batch I r).det = ∏ _ : I × Fin 3, (response r).det from
        det_pi (fun _ : I × Fin 3 => response r),
      determinant,prod_const,card_univ,Fintype.card_prod,Fintype.card_fin,← pow_mul]
  congr 1
  ring

theorem batch_law (I : Type) [Fintype I] (n : ℕ) (hn : 0 < n) :
    MeasurePreserving (batch I (n:ℝ)⁻¹) volume
      (ENNReal.ofReal ((n:ℝ)^(24 * Fintype.card I)) • volume) := by
  have b : (batch I (n:ℝ)⁻¹).det ≠ 0 := by rw [batch_det]; positivity
  refine ⟨(batch I (n:ℝ)⁻¹).continuous_of_finiteDimensional.measurable,?_⟩
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume b,batch_det,inv_pow,inv_inv,
    abs_of_nonneg (by positivity)]

theorem shear {f : (J → ℝ) → Batch I} {g : Batch I → (J → ℝ)}
    (hf : Measurable f) (hg : Measurable g) :
    MeasurePreserving (fun z : Batch I × (J → ℝ) => (z.1+f z.2,z.2-g (z.1+f z.2)))
      (volume.prod volume) (volume.prod volume) := by
  have a : MeasurePreserving (fun z : (J → ℝ) × Batch I => (z.1,z.2+f z.1))
      (volume.prod volume) (volume.prod volume) :=
    Haar.fiber (F := fun y x => x+f y) (measurable_snd.add (hf.comp measurable_fst))
      (fun y => measurePreserving_add_right volume _)
  have b : MeasurePreserving (fun z : Batch I × (J → ℝ) => (z.1,z.2-g z.1))
      (volume.prod volume) (volume.prod volume) := by
    simp only [sub_eq_add_neg]
    exact Haar.fiber (F := fun x y => y + -g x) (measurable_snd.add (hg.comp measurable_fst).neg)
      (fun x => measurePreserving_add_right volume _)
  exact b.comp (Measure.measurePreserving_swap.comp (a.comp Measure.measurePreserving_swap))

theorem full_volume (n : ℕ) (hn : 0 < n) {f : (J → ℝ) → Batch I} {g : Batch I → (J → ℝ)}
    (hf : Measurable f) (hg : Measurable g) :
    MeasurePreserving (fun z : Batch I × (J → ℝ) =>
      let y := batch I (n:ℝ)⁻¹ z.1 + f z.2
      (y,z.2-g y))
      (volume.prod volume)
      (ENNReal.ofReal ((n:ℝ)^(24 * Fintype.card I)) • (volume.prod volume)) := by
  have a := (batch_law I n hn).prod (MeasurePreserving.id (volume : Measure (J → ℝ)))
  rw [Measure.prod_smul_left] at a
  exact ((shear hf hg).smul_measure _).comp a

end KSVacuum.QuotientVolume.Star
