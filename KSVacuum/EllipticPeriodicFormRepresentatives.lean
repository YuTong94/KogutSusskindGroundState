import KSVacuum.EllipticPeriodicFormMinimum

/-!
# One representative of every fine site, near its actual coarse knot
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace PeriodicGrid

open Exhaustion
open Fin.CommRing
variable {T M l : ℕ} [NeZero N] [NeZero T]
  {B c α R t H : ℝ} {a : Fin 3} {S : Fin T → Slice N} {P Q U V : Slice N}
open Exhaustion.Energy
variable [NeZero M] [NeZero L] (h : N ∣ L) (q : M ∣ L)
variable {X Y : VectorField (Rect T N M) 2} {g f : AxisMap k}
variable {h : N ∣ L} {q : M ∣ L} {A : RectPath h q k c Y}
  [NeZero m] [NeZero l] {W : VectorField (Rect T m l) 2}
namespace Forms

open Hessian

def liftSite (L : ℕ) (u : Plane N M) : Site L := (u.1.valMinAbs,u.2.valMinAbs)

omit [NeZero N] [NeZero M] [NeZero L] in
theorem lift_project (h : N ∣ L) (q : M ∣ L) (u : Plane N M) :
    projection h q (liftSite L u) = u := by
  rw [liftSite,project_int,ZMod.coe_valMinAbs,ZMod.coe_valMinAbs]

theorem lift_dist (u : Plane N M) :
    (PlaneGrid L).dist (liftSite L u) 0 ≤ (grid N M).dist u 0 := by
  change max ((↑u.1.valMinAbs:ZMod L)-0).valMinAbs.natAbs
    ((↑u.2.valMinAbs:ZMod L)-0).valMinAbs.natAbs ≤
      max (u.1-0).valMinAbs.natAbs (u.2-0).valMinAbs.natAbs
  simp only [sub_zero]
  exact max_le_max (reduction_dist _) (reduction_dist _)

def root (g f : AxisMap k) (L : ℕ) (x : Plane m l) : Site L :=
  (knot g L x.1,knot f L x.2)

omit [NeZero N] [NeZero M] [NeZero L] [NeZero m] [NeZero l] in
theorem project_root (h : N ∣ L) (q : M ∣ L) (g f : AxisMap k) (x : Plane m l) :
    projection h q (root g f L x) = anchorAt g f N M x :=
  project_int h q _ _

def near (g f : AxisMap k) (L : ℕ) (x : Plane m l) (u : Plane N M) :=
  liftSite L (u - anchorAt g f N M x) + root g f L x

omit [NeZero N] [NeZero M] [NeZero L] [NeZero m] [NeZero l] in
theorem project_near (h : N ∣ L) (q : M ∣ L) (g f : AxisMap k) (x : Plane m l) (u : Plane N M) :
    projection h q (near g f L x u) = u := by
  rw [near,map_add,lift_project,project_root,sub_add_cancel]

omit [NeZero N] [NeZero M] [NeZero L] [NeZero m] [NeZero l] in
theorem near_inj (h : N ∣ L) (q : M ∣ L) (g f : AxisMap k) (x : Plane m l) :
    Function.Injective (near (N := N) (M := M) g f L x) :=
  Function.LeftInverse.injective (project_near h q g f x)

omit [NeZero m] [NeZero l] in
theorem near_dist (g f : AxisMap k) (x : Plane m l) (u : Plane N M) :
    (PlaneGrid L).d (near g f L x u) (root g f L x) ≤
      (grid N M).d u (anchorAt g f N M x) := by
  have d := dist_translate (liftSite L (u - anchorAt g f N M x)) 0 (root g f L x)
  rw [zero_add] at d
  rw [near,d,Grid.d,Grid.d,Nat.cast_le]
  apply (lift_dist _).trans
  simp only [grid,Grid.box,Grid.cycle,Prod.fst_sub,Prod.snd_sub,Prod.fst_zero,Prod.snd_zero,sub_zero]
  exact le_rfl

end Forms

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
