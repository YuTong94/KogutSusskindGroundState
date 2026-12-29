import KSVacuum.RectBlockPlanes

/-!
# The one-step physical readout realizes the rectangular variational constraint
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Linearized

open Atlas TreeChart Multiplicative Mesh Finset
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open PeriodicGrid.Forms Fin.CommRing
open Exhaustion.Energy
variable {k n m l N M T : ℕ}
  (g : Partition k N n) (f : Partition k M m)
  (x y τ : ℤ) (a : Fin 3) (U : Exhaustion.PlaneR)
  (P : Mesh k N M T n m l) (A : Edge N M T → ℍ)
  (i : Fin 3) (v : Vert N M T) (e : Edge n m l)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero k]
  (Q : Mesh k N M (l*k) n m l) (Z : Edge N M (l*k) → ℍ)
  (h : Ordinary Q.east) (d : Ordinary Q.north) (s : ∀ τ, Q.time.axis.t τ = τ*k)

include h d s

theorem plain_upper :
    PeriodicGrid.Forms.upper Q.east.axis Q.north.axis (data Z a) =
      prescribed (data (plain Q Z) a) := by
  funext ⟨τ,i,x,y⟩
  rw [prescribed_at,data,map_intCast,mean_line]
  have w : (Q.time.axis.t (τ+1) - Q.time.axis.t τ).toNat = k := by
    rw [s,s,add_mul,one_mul,add_sub_cancel_left,Int.toNat_natCast]
  unfold Ordinary at h d
  rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl|rfl|rfl
  · rw [upper_space _ _ _ _ _ _ _ _ (by decide)]
    simp only [decide_true,show decide ((0:Fin 3) = 1) = false by decide,read_east _ _ _ _ _ h]
    simp [layer,Mesh.span,offsetAt,move_y,move_x,Mesh.anchor,Partition.base_cast,Partition.length_cast,h,d,s]
  · rw [upper_space _ _ _ _ _ _ _ _ (by decide)]
    simp only [decide_true,show decide ((1:Fin 3) = 0) = false by decide,read_north _ _ _ _ _ d]
    simp [layer,Mesh.span,offsetAt,move_y,move_x,Mesh.anchor,Partition.base_cast,Partition.length_cast,h,d,s]
  rw [upper_time,read_time]
  simp only [Mesh.span, Matrix.cons_val_two,Partition.length_cast,w]
  simp [layer,offsetAt,move_y,move_x,move_t,Mesh.anchor,Partition.base_cast,h,d,s]

theorem implements :
    Implements Q (PeriodicGrid.Forms.upper Q.east.axis Q.north.axis) where
  plain_read Z a := plain_upper a Q Z h d s
  real_read := upper_real _ _

end KSVacuum.Haar.Forest.Rect.Linearized
