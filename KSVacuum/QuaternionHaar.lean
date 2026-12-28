import KSVacuum.HaarBall
import KSVacuum.HaarTransport

/-!
# Normalized Haar probability on the group of unit quaternions

Right invariance follows by exchanging the factors in the law of
the quotient of two independent Haar variables. The representation
is the inclusion into the real quaternion algebra.
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure Set
open scoped Quaternion
namespace KSVacuum.Haar

section Invariant
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  (μ : Measure G) [IsProbabilityMeasure μ] [IsMulLeftInvariant μ]

theorem inv_law : MeasurePreserving Inv.inv μ μ := by
  let p := μ.prod μ
  let f (z : G × G) := z.1⁻¹ * z.2
  have h : MeasurePreserving f p μ := measurePreserving_snd.comp (measurePreserving_prod_inv_mul μ μ)
  have k : MeasurePreserving (Inv.inv ∘ f) p μ := by
    have e : Inv.inv ∘ f = f ∘ Prod.swap := by ext; simp [f]
    rw [e]
    exact h.comp measurePreserving_swap
  refine ⟨measurable_inv,?_⟩
  calc
    _ = map Inv.inv (map f p) := by rw [h.map_eq]
    _ = μ := (map_map measurable_inv h.measurable).trans k.map_eq

theorem right_law : IsMulRightInvariant μ := by
  refine ⟨fun g => ?_⟩
  have e : (fun x => x*g) = Inv.inv ∘ (fun x => g⁻¹ * x) ∘ Inv.inv := by
    ext; simp
  rw [e]
  exact ((inv_law μ).comp ((measurePreserving_mul_left μ g⁻¹).comp (inv_law μ))).map_eq

end Invariant

scoped instance : MeasurableSpace ℍ := borel _
scoped instance : BorelSpace ℍ := ⟨rfl⟩

abbrev GroupQ := ↥(unitary ℍ)
def reprQ : GroupQ →* ℍ := (unitary ℍ).subtype

def probability : Measure GroupQ :=
  haarMeasure (⟨⟨univ,isCompact_univ⟩,by simp⟩ : TopologicalSpace.PositiveCompacts GroupQ)

instance : IsProbabilityMeasure probability := ⟨haarMeasure_self⟩
instance : IsMulLeftInvariant probability := by unfold probability; infer_instance
instance : IsMulRightInvariant probability := right_law _
instance : IsInvInvariant probability := ⟨(inv_law _).map_eq⟩

theorem measurable_repr : Measurable reprQ := measurable_subtypeVal

theorem repr_unit (g : GroupQ) : ‖reprQ g‖ = 1 := by
  have e : star (reprQ g) * reprQ g = 1 := g.property.1
  have h := congrArg norm e
  rw [norm_mul,Quaternion.norm_star,norm_one] at h
  nlinarith [norm_nonneg (reprQ g)]

def unit (q : ℍ) (h : ‖q‖ = 1) : GroupQ := ⟨q,star_unit h,unit_star h⟩

theorem cap_mass {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    (r/4)^4 ≤ probability.real (cap reprQ r) :=
  cap_lower probability measurable_repr repr_unit hr hr'

theorem tree_law {N : ℕ} (hn : 0 < N) :
    MeasurePreserving (fix hn) (product probability (Edge N)) (product probability (Free N)) :=
  residual_law probability hn

theorem root_law (n : ℕ) :
    MeasurePreserving seam (chainLaw probability n) probability :=
  seam_law probability n

end KSVacuum.Haar
