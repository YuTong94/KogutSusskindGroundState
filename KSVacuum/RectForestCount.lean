import KSVacuum.RectForestLaw

/-!
# Exact gauge and off-forest dimensions in a rectangular torus
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect

namespace Mesh
variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (x : Vert N M T) (v : Vert n m l) (i : Fin 3)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]

theorem anchor_inj : Function.Injective P.anchor :=
  Function.LeftInverse.injective (g := P.parentCell) (fun v => P.cell_anchor v)

include P in
theorem volume_le : Fintype.card (Vert n m l) ≤ Fintype.card (Vert N M T) :=
  Fintype.card_le_of_injective _ P.anchor_inj

def roots : {x : Vert N M T // P.height x = 0} ≃ Vert n m l where
  toFun x := P.parentCell x.val
  invFun v := ⟨P.anchor v,(P.height_zero _).mpr (P.at_anchor v)⟩
  left_inv x := Subtype.ext ((P.anchor_iff x.val).mp ((P.height_zero _).mp x.property)).symm
  right_inv v := P.cell_anchor v

theorem internal_count :
    Fintype.card P.Internal = Fintype.card (Vert N M T) - Fintype.card (Vert n m l) := by
  change Fintype.card {x : Vert N M T // ¬P.height x = 0} = _
  rw [Fintype.card_subtype_compl,Fintype.card_congr P.roots]

theorem free_count :
    Fintype.card P.Free = 2 * Fintype.card (Vert N M T) + Fintype.card (Vert n m l) := by
  let e : P.Internal ≃ {s : Edge N M T // P.routing.used s} :=
    Equiv.ofInjective _ P.routing.injective
  change Fintype.card {s : Edge N M T // ¬P.routing.used s} = _
  rw [Fintype.card_subtype_compl,← Fintype.card_congr e,P.internal_count]
  have h := P.volume_le
  have r : Fintype.card (Edge N M T) = Fintype.card (Vert N M T)*3 := by
    simp [Edge]
  omega

end Mesh

end KSVacuum.Haar.Forest.Rect
