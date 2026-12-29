import KSVacuum.RectForestBlack

/-!
# Forest gauges on actual rectangular tori preserve normalized product Haar measure
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect

namespace Mesh
variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (x : Vert N M T) (v : Vert n m l) (i : Fin 3)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]

def forest : Tree (Vert N M T) where
  p := P.parent
  d := P.height
  drop x h := Nat.lt_of_succ_le (P.advance x h).1.le

def routing : Routing P.forest (Edge N M T) where
  first := Prod.fst
  last := tip
  branch i := P.link i.val
  forward i := P.blackCell i.val
  endpoints i := P.link_ends i.val

abbrev Internal := P.forest.Inside
abbrev Free := P.routing.Rest

theorem reserved_free (e : Edge N M T) (h : P.reserved e) : ¬P.routing.used e := by
  rintro ⟨i,rfl⟩
  exact P.avoids i.val i.property h

variable {G : Type} [Group G]

theorem anchor_gauge (U : Edge N M T → G) :
    P.forest.gauge (P.routing.oriented U) (P.anchor v) = 1 :=
  P.forest.at_root _ _ ((P.height_zero _).mpr (P.at_anchor _))

theorem fixed_link (U : Edge N M T → G) (h : ¬P.rooted x) :
    P.routing.fixed U (P.link x) = 1 :=
  P.routing.identity U ⟨x,mt (P.height_zero x).mp h⟩

theorem rectangular_inverse :
    Function.LeftInverse (P.routing.restore (G := G)) P.routing.coordinates ∧
    Function.RightInverse (P.routing.restore (G := G)) P.routing.coordinates :=
  ⟨P.routing.restore_coordinates,P.routing.coordinates_restore⟩

variable [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  (ν : Measure G) [IsProbabilityMeasure ν] [IsInvInvariant ν]
  [IsMulLeftInvariant ν] [IsMulRightInvariant ν]

theorem rectangular_haar :
    MeasurePreserving (P.routing.coordinates (G := G)) (product ν (Edge N M T))
      ((product ν P.Internal).prod (product ν P.Free)) :=
  P.routing.joint ν (3*k+1) (fun x => P.height_bound x)

end Mesh

end KSVacuum.Haar.Forest.Rect
