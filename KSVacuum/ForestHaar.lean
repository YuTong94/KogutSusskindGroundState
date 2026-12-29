import KSVacuum.ForestSelect

/-!
# Product Haar law in the gauge and remaining edge coordinates
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped Classical
namespace KSVacuum.Haar.Forest

variable {V E G : Type} {t : Tree V} (L : Routing t E) [Fintype V] [Fintype E] [Group G]
  [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  (ν : Measure G) [IsProbabilityMeasure ν] [IsInvInvariant ν]

omit [MeasurableMul₂ G] in
theorem Routing.raw :
    MeasurePreserving (fun U : E → G =>
        (L.oriented U,fun j : L.Rest => U j.val))
      (product ν E)
      ((product ν t.Inside).prod (product ν L.Rest)) := by
  have a := selected_law L.branch L.injective L.forward ν
  have f : (⇑(selected L.branch L.injective L.forward) : (E → G) → _) =
      (fun U : E → G => (L.oriented U,fun j : L.Rest => U j.val)) := by
    funext U
    rw [selected_eq]
    rfl
  rw [f] at a
  exact a

variable [IsMulLeftInvariant ν] [IsMulRightInvariant ν]

theorem Routing.joint (r : ℕ) (hr : ∀ i, t.d i ≤ r) :
    MeasurePreserving (L.coordinates (G := G)) (product ν E)
      ((product ν t.Inside).prod (product ν L.Rest)) :=
  (t.joint ν r hr (fun j : L.Rest => L.first j.val)
    (fun j => L.last j.val)).comp (L.raw ν)

end KSVacuum.Haar.Forest
