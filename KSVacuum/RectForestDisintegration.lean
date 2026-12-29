import KSVacuum.RectForestReserved
import KSVacuum.ForestSelect

/-!
# Exact factorization into internal gauges, six-link stars and residual coordinates
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect

namespace Mesh
variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (x : Vert N M T) (v : Vert n m l) (i : Fin 3)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]

def starLink (s : P.Slot) : P.Free := ⟨P.childEdge s,P.reserved_free _ (P.reserved_child s)⟩

theorem starLink_inj : Function.Injective P.starLink := fun _ _ h =>
  P.child_inj (congrArg Subtype.val h)

theorem starLink_iff (e : P.Free) : Chosen P.starLink e ↔ P.reserved e.val := by
  rw [← P.child_range]
  constructor
  · rintro ⟨s,rfl⟩
    exact ⟨s,rfl⟩
  rintro ⟨s,q⟩
  exact ⟨s,Subtype.ext q⟩

abbrev Residual := Others P.starLink

theorem residual_count :
    Fintype.card P.Residual =
      2 * (Fintype.card (Vert N M T) - Fintype.card (Vert n m l)) := by
  let e : P.Slot ≃ {s : P.Free // Chosen P.starLink s} :=
    Equiv.ofInjective _ P.starLink_inj
  change Fintype.card {s : P.Free // ¬Chosen P.starLink s} = _
  rw [Fintype.card_subtype_compl,← Fintype.card_congr e,Fintype.card_congr P.stars,P.free_count]
  have a : Fintype.card (Edge n m l) = Fintype.card (Vert n m l)*3 := by simp [Edge]
  omega

variable {G : Type} [Group G]

def separate : (Edge N M T → G) ≃ ((P.Internal → G) × (P.Slot → G) × (P.Residual → G)) :=
  P.routing.split.trans ((Equiv.refl _).prodCongr
    (selected P.starLink P.starLink_inj (fun s => !s.2.2)))

theorem separate_eq (U : Edge N M T → G) :
    P.separate U =
      (P.forest.extract (P.routing.oriented U),
       (fun s => if s.2.2 then (P.routing.fixed U (P.childEdge s))⁻¹
        else P.routing.fixed U (P.childEdge s)),
       fun r => P.routing.fixed U r.val.val) := by
  apply Prod.ext
  · rfl
  change selected P.starLink P.starLink_inj (fun s => !s.2.2)
    (P.routing.coordinates U).2 = _
  rw [selected_eq]
  refine Prod.ext ?_ rfl
  funext s
  by_cases h : s.2.2 = true <;> simp only [h,Bool.false_eq_true,↓reduceIte] <;>
    rfl

variable [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  (ν : Measure G) [IsProbabilityMeasure ν] [IsInvInvariant ν]
  [IsMulLeftInvariant ν] [IsMulRightInvariant ν]

theorem separate_haar :
    MeasurePreserving (P.separate (G := G)) (product ν (Edge N M T))
      ((product ν P.Internal).prod ((product ν P.Slot).prod (product ν P.Residual))) :=
  ((MeasurePreserving.id _).prod
    (selected_law P.starLink P.starLink_inj (fun s => !s.2.2) ν)).comp (P.rectangular_haar ν)

end Mesh

end KSVacuum.Haar.Forest.Rect
