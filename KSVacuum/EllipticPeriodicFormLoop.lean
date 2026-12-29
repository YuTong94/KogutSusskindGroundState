import KSVacuum.EllipticPeriodicFormGrouping

/-!
# Oriented face sums at a lifted rectangular site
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

variable (g f : AxisMap k) (x y : ℤ) (c t : ℝ) (Q U : Slice L)

def edge (g f : AxisMap k) (L : ℕ) (a : Fin 3) (x y : ℤ) :=
  probe g f L (decide (a=0)) (decide (a=1)) x y

def link (g f : AxisMap k) (a : Fin 3) (x y : ℤ) (V : Fields L) :=
  edge g f L a x y (component a L V)

def jump (a : Fin 3) (x y : ℤ) (W : PlaneC) :=
  if a = 0 then W (x+1) y - W x y else W x (y+1) - W x y

def turn (x y : ℤ) (V W : PlaneC) := W (x+1) y - W x y - (V x (y+1) - V x y)

def loop (g f : AxisMap k) (x y : ℤ) (V : Fields L) :=
  turn x y (fun i j => link g f 0 i j V) (fun i j => link g f 1 i j V)

def face (g f : AxisMap k) (a : Fin 3) (x y : ℤ) (V W : Fields L) :=
  link g f a x y W - link g f a x y V - jump a x y (fun i j => link g f 2 i j V)

omit [NeZero L] in
theorem edge_gradient (p : a ≠ 2) (v : Nodes L) :
    edge g f L a x y (difference k a L v) =
      jump a x y (fun i j => probe g f L false false i j v) := by
  fin_cases a
  · exact probe_x ..
  · exact probe_y ..
  contradiction

omit [NeZero L] in
theorem probe_curl (V : Fields L) :
    probe g f L true true x y (magneticCurl k L V) = loop g f x y V := by
  rw [magneticCurl,LinearMap.sub_apply,comp_apply,comp_apply,map_sub,probe_x,probe_y]
  rfl

theorem face_flux :
    loop g f x y (path k c t Q U) =
      probe g f L true true x y (Elliptic.magnetic k c t Q U) := by
  rw [← probe_curl,path_curl]

def voltage (g f : AxisMap k) (c t : ℝ) (Q U : Slice L) (a : Fin 3) (x y : ℤ) :=
  edge g f L a x y (slabVelocity k c t a Q U)

theorem voltage_cont (a : Fin 3) :
    Continuous (fun t => voltage g f c t Q U a x y) :=
  (edge g f L a x y).continuous_of_finiteDimensional.comp (velocity_continuous ..)

theorem link_deriv (p : a ≠ 2) :
    HasDerivAt (fun s => link g f a x y (path k c s Q U))
      (voltage g f c t Q U a x y + jump a x y (fun i j => link g f 2 i j Q.field)) t := by
  change HasDerivAt _ (edge g f L a x y _ +
    jump a x y (fun i j => probe g f L false false i j (component 2 L Q.field))) t
  rw [← edge_gradient g f x y p,← map_add,← path_velocity,sub_add_cancel]
  exact apply_deriv _ (apply_deriv _ (path_deriv ..))

end Forms

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
