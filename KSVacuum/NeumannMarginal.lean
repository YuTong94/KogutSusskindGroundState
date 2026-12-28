import KSVacuum.NeumannJoin

/-!
# Product disintegration along the pin coordinates
-/

noncomputable section
open MeasureTheory Set Finset Real
namespace KSVacuum.Neumann

variable {I : Type}

variable (p : I → Prop) [DecidablePred p]

def split : (I → ℝ) ≃ᵐ (Pins p → ℝ) × (Free p → ℝ) :=
  MeasurableEquiv.piEquivPiSubtypeProd (fun _ => ℝ) p

def project (z : I → ℝ) (i : Pins p) := z i.val
def remaining (z : I → ℝ) (i : Free p) := z i.val

omit [DecidablePred p] in
theorem project_measurable : Measurable (project p) :=
  Measurable.of_eval fun i => measurable_pi_apply i.val

@[simp] theorem split_join (z : (Pins p → ℝ) × (Free p → ℝ)) :
    (split p).symm z = join p z.1 z.2 := rfl

namespace Box
variable [Fintype I] (B : Box I)

theorem law_split :
    MeasurePreserving (Neumann.split p) B.μ (((B.part p).μ).prod (B.rest p).μ) := by
  rw [B.product, (B.part p).product, (B.rest p).product]
  exact measurePreserving_piEquivPiSubtypeProd B.marginal p

/-- Integrate every free variable, retaining a continuous function of the pins. -/
def partialIntegral (f : Fn I) : Fn (Pins p) where
  toFun x := (B.rest p).J (sectionFree p x f)
  continuous_toFun := continuous_parametric_integral_of_continuous
    (f := fun x y => f (join p x y)) (f.continuous.comp (continuous_join p))
    (isCompact_Icc (a := (B.rest p).lo) (b := (B.rest p).hi))

theorem rectangles (f : Fn I) (S : Set (Pins p → ℝ)) (T : Set (Free p → ℝ)) :
    (∫ z in (Neumann.split p) ⁻¹' (S ×ˢ T), f z ∂B.μ) =
      ∫ x in S, ∫ y in T, f (join p x y) ∂(B.rest p).μ ∂(B.part p).μ := by
  have mp := (B.law_split p).symm _
  have h := (mp.integrable_comp_emb (Neumann.split p).symm.measurableEmbedding).mpr (B.integrable f)
  have e := mp.setIntegral_preimage_emb (Neumann.split p).symm.measurableEmbedding f
    ((Neumann.split p) ⁻¹' (S ×ˢ T))
  rw [← e]
  have q : (Neumann.split p).symm ⁻¹' ((Neumann.split p) ⁻¹' (S ×ˢ T)) = S ×ˢ T := by
    ext z
    simp
  rw [q, setIntegral_prod (fun z => f ((Neumann.split p).symm z)) h.integrableOn]
  rfl

theorem project_integral (f : Fn I) (S : Set (Pins p → ℝ)) :
    (∫ z in project p ⁻¹' S, f z ∂B.μ) = ∫ x in S, B.partialIntegral p f x ∂(B.part p).μ := by
  have h := B.rectangles p f S Set.univ
  rw [Set.prod_univ] at h
  simp only [setIntegral_univ] at h
  exact h

theorem fubini (f : Fn I) : B.J f = (B.part p).J (B.partialIntegral p f) := by
  have h := B.project_integral p f Set.univ
  simpa only [J_apply, preimage_univ, setIntegral_univ] using h

end Box

end KSVacuum.Neumann
