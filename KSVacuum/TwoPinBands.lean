import KSVacuum.OppositePins

/-!
# Two-band domination of independent restricted source laws, §4.1

The oscillations in this statement involve ordinary conditional log
densities. The cost of requiring the target tests enters only where
the two source pins can occur.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal
namespace KSVacuum.Bands

variable {I J Ω : Type} [MeasurableSpace I] [MeasurableSpace J] [MeasurableSpace Ω]
    {μ : Measure I} {ν : Measure J} {ρ : Measure Ω} {D E L : ℝ}

namespace JointPins
variable (P : JointPins μ ν)

variable (S R : JointPins μ ν)

structure Compatible (D E L : ℝ) : Prop where
  conditional : ∀ y z, (P.given y).Near (S.given z) D
  marginal : P.right.Near R.right E
  regular : ∀ x y, (∃ v, S.pass (x,v) ≠ 0) → (∃ u, R.pass (u,y) ≠ 0) →
    discount L ≤ P.pass (x,y)

variable {P S R}

theorem Compatible.point (a : P.Compatible S R D E L) (z : I × J) :
    discount (D+E+L) * (S.first z.1 * R.second z.2) ≤ P.kept z := by
  by_cases e : S.first z.1 = 0
  · simp [e]
  by_cases f : R.second z.2 = 0
  · simp [f]
  have l := P.conditional S z.1 z.2 (a.conditional z.2)
  have r := le_trans (mul_le_mul_right (R.second_le z.2) (discount E))
    (P.right.ratio R.right a.marginal z.2)
  have u := a.regular z.1 z.2 (S.first_pin e) (R.second_pin f)
  rw [discount_mul,discount_mul]
  refine le_trans ?_ (mul_le_mul' (mul_le_mul' l r) u)
  exact le_of_eq (by ac_rfl)

theorem Compatible.domination [SFinite μ] [SFinite ν] (a : P.Compatible S R D E L) :
    discount (D+E+L) • (S.law.map Prod.fst).prod (R.law.map Prod.snd) ≤ P.law := by
  rw [S.first_eq,R.second_eq,prod_withDensity S.first_meas R.second_meas,
    ← withDensity_smul (f := fun z : I × J => S.first z.1 * R.second z.2) _ ((S.first_meas.comp measurable_fst).mul
      (R.second_meas.comp measurable_snd))]
  exact withDensity_mono (ae_of_all _ a.point)

theorem Compatible.labels [SFinite μ] [SFinite ν] (a : P.Compatible S R D E L)
    {B : Type} [MeasurableSpace B] {f : I → B} {g : J → B}
    (hf : Measurable f) (hg : Measurable g) :
    discount (D+E+L) • (S.law.map (f ∘ Prod.fst)).prod (R.law.map (g ∘ Prod.snd)) ≤
      P.law.map (Prod.map f g) := by
  rw [← Measure.map_map hf measurable_fst,← Measure.map_map hg measurable_snd,
    Measure.map_prod_map _ _ hf hg,← Measure.map_smul _ (hf.prodMap hg).aemeasurable]
  exact Measure.map_mono a.domination (hf.prodMap hg)

end JointPins
end KSVacuum.Bands
