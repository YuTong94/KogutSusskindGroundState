import KSVacuum.RectForestDisintegration

/-!
# At most three times the maximal cell volume in residual link coordinates
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect

namespace Mesh
variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (x : Vert N M T) (v : Vert n m l) (i : Fin 3)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]

def address (e : P.Residual) : Vert n m l := P.parentCell e.val.val.1

abbrev LocalLabel (k : ℕ) := Fin (k+1) × Fin (k+1) × Fin (k+1) × Fin 3

def number (e : P.Residual) : LocalLabel k :=
  let z := e.val.val.1
  (⟨P.east.coord z.1,(P.east.below _).trans_le (P.east.limits _).2⟩,
   ⟨P.north.coord z.2.1,(P.north.below _).trans_le (P.north.limits _).2⟩,
   ⟨P.time.coord z.2.2,(P.time.below _).trans_le (P.time.limits _).2⟩,e.val.val.2)

def decode (v : Vert n m l) (r : LocalLabel k) : Edge N M T :=
  ((P.east.base v.1 + (r.1.val:ZMod N),
    P.north.base v.2.1 + (r.2.1.val:ZMod M),
    P.time.base v.2.2 + (r.2.2.1.val:ZMod T)),r.2.2.2)

theorem place (e : P.Residual) : P.decode (P.address e) (P.number e) = e.val.val := by
  simp [decode,address,parentCell,number,Partition.reconstruct]

theorem local_count :
    Fintype.card {e : P.Residual // P.address e = v} ≤ 3*(k+1)^3 := by
  let f := fun e : {e : P.Residual // P.address e = v} => P.number e.val
  have h : Function.Injective f := by
    intro e d q
    have a := P.place e.val
    have b := P.place d.val
    rw [d.property] at b
    rw [e.property,show P.number e.val = P.number d.val from q,b] at a
    exact Subtype.ext (Subtype.ext (Subtype.ext a.symm))
  refine (Fintype.card_le_of_injective f h).trans_eq ?_
  simp only [LocalLabel,Fintype.card_prod,Fintype.card_fin]
  ring

end Mesh

end KSVacuum.Haar.Forest.Rect
