import KSVacuum.CoverKernelResidual
import KSVacuum.CoverKernelSheets

/-!
# Scalar fibres have separation at least the shortest parent period
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Hessian Hessian.Cover
variable {k N M T n m l N' M' T' n' m' l' : ℕ}
variable {P : Mesh k N M T n m l} {Q : Mesh k N' M' T' n' m' l'}


namespace ParentTiling

theorem axis_distance (u : n ∣ n') (x y : ZMod n')
    (e : ZMod.castHom u (ZMod n) y = ZMod.castHom u (ZMod n) x) (s : x ≠ y) :
    n ≤ (Grid.cycle n').dist x y := by
  have b : ZMod.castHom u (ZMod n) ((x-y).valMinAbs : ZMod n') = 0 := by
    rw [ZMod.coe_valMinAbs,map_sub,e,sub_self]
  rw [map_intCast] at b
  have f : ((x-y).valMinAbs : ZMod n) = ((0:ℤ):ZMod n) := b.trans (Int.cast_zero.symm)
  obtain ⟨k,t⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp f.symm
  rw [sub_zero] at t
  have p : k ≠ 0 := by
    intro a
    rw [a,mul_zero] at t
    exact s (sub_eq_zero.mp (by rw [← ZMod.coe_valMinAbs (x-y),t,Int.cast_zero]))
  change n ≤ (x-y).valMinAbs.natAbs
  rw [t,Int.natAbs_mul,Int.natAbs_natCast]
  exact Nat.le_mul_of_pos_right _ (by omega)

theorem apart (h : ParentTiling n m l n' m' l') :
    Apart h.vertex (Grid.torus n' m' l') (Sheets.shortest n m l) := by
  rintro ⟨x,y,z⟩ ⟨u,v,w⟩ e ne
  obtain ⟨a,b⟩ := Prod.mk.inj e
  obtain ⟨b,c⟩ := Prod.mk.inj b
  rw [Grid.d,Nat.cast_le]
  change min n (min m l) ≤ max ((Grid.cycle n').dist x u)
    (max ((Grid.cycle m').dist y v) ((Grid.cycle l').dist z w))
  by_cases p : x = u
  · by_cases q : y = v
    · have t : z ≠ w := by rintro rfl; exact ne (by rw [p,q])
      exact le_trans ((min_le_right _ _).trans (min_le_right _ _))
        (le_max_of_le_right (le_max_of_le_right (axis_distance h.time z w c t)))
    exact le_trans ((min_le_right _ _).trans (min_le_left _ _))
      (le_max_of_le_right (le_max_of_le_left (axis_distance h.north y v b q)))
  exact le_trans (min_le_left _ _) (le_max_of_le_left (axis_distance h.east x u a p))

end ParentTiling


namespace MeshTiling
variable (h : MeshTiling P Q)
variable [NeZero N] [NeZero M] [NeZero T] [NeZero n] [NeZero m] [NeZero l]
variable [NeZero N'] [NeZero M'] [NeZero T'] [NeZero n'] [NeZero m'] [NeZero l']

theorem scalar_apart : Apart h.scalar Q.scalarGrid (Sheets.shortest n m l) := by
  intro i j e d
  apply h.parent.apart (Q.location i) (Q.location j)
  · rw [h.location,h.location,e]
  exact fun a => d (h.scalar_unique a e)

theorem scalar_window {r : ℕ} (s : FitsWindow n m l r) : Apart h.scalar Q.scalarGrid r := by
  intro i j e d
  apply le_trans _ (h.scalar_apart i j e d)
  rw [Nat.cast_le]
  unfold FitsWindow at s
  unfold Sheets.shortest
  omega

end MeshTiling

end KSVacuum.Haar.Forest.Rect.Mesh
