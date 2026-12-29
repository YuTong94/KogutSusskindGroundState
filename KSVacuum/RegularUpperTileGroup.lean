import KSVacuum.RegularUpperTileEight
import KSVacuum.RegularUpperTileCover

/-!
# Equality of the original and the regrouped repeated events
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

namespace MicroSlice.Tile.Local

variable {A B C a b c k N M T n m l : ℕ}

variable {X : Cut N (2*(2*m)) (fun _ => a)} {Y : Cut M (2*(2*n)) (fun _ => b)}
  {S : Cut T (2*(2*l)) (fun _ => c)}
  {E : Cut N (2*m) (fun _ => doubled a)} {F : Cut M (2*n) (fun _ => doubled b)}
  {G : Cut T (2*l) (fun _ => doubled c)} {r s t : Bool}
  (p : Packed X E r) (q : Packed Y F s) (h : Packed S G t) (D : Set (Tile a b c))

include p q h

theorem eight_hold {U : Edge N M T → GroupQ} (d : U ∈ repeatedEvent X Y S D)
    (i : Board m n l) :
    read (E.point i.1) (F.point i.2.1) (G.point i.2.2) U ∈ eight D r s t := by
  intro u v w
  obtain ⟨x,ax,bx⟩ := p i.1 u
  obtain ⟨y,ay,by'⟩ := q i.2.1 v
  obtain ⟨z,az,bz⟩ := h i.2.2 w
  have H := (repeated_iff X Y S D U).mp d (x,y,z)
  simp only [ax,ay,az,bx,by',bz] at H
  rw [eighth,piece_read]
  exact H

variable [NeZero m] [NeZero n] [NeZero l]

theorem repeated_eight : repeatedEvent E F G (eight D r s t) = repeatedEvent X Y S D := by
  ext U
  rw [repeated_iff]
  constructor
  · intro d
    rw [repeated_iff]
    rintro ⟨i,j,k⟩
    obtain ⟨x,u,ax,bx⟩ := p.exhaustive i
    obtain ⟨y,v,ay,by'⟩ := q.exhaustive j
    obtain ⟨z,w,az,bz⟩ := h.exhaustive k
    have H := (eight_orient D r s t _ _ _ _).mp (d (x,y,z)) u v w
    rw [eighth,piece_read] at H
    simpa only [ax,ay,az,bx,by',bz] using H
  exact fun d i => (eight_orient ..).mpr (eight_hold p q h D d i)

end MicroSlice.Tile.Local

end KSVacuum.Haar.Forest.Rect.Mesh
