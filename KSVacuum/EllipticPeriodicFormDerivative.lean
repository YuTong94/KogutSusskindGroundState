import KSVacuum.EllipticPeriodicFormLoop

/-!
# Electric circulation is the derivative of spatial flux on the rectangle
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

def around (g f : AxisMap k) (x y : ℤ) (c t : ℝ) (Q U : Slice L) :=
  turn x y (voltage g f c t Q U 0) (voltage g f c t Q U 1)

theorem loop_deriv :
    HasDerivAt (fun s => loop g f x y (path k c s Q U)) (around g f x y c t Q U) t := by
  have d (i j : ℤ) (a : Fin 3) (p : a ≠ 2) := link_deriv g f i j c t Q U p
  have b := ((d (x+1) y 1 (by decide)).sub (d x y 1 (by decide))).sub
    ((d x (y+1) 0 (by decide)).sub (d x y 0 (by decide)))
  have z (V : PlaneC) :
      (voltage g f c t Q U 1 (x+1) y + jump 1 (x+1) y V -
        (voltage g f c t Q U 1 x y + jump 1 x y V)) -
      (voltage g f c t Q U 0 x (y+1) + jump 0 x (y+1) V -
        (voltage g f c t Q U 0 x y + jump 0 x y V)) = around g f x y c t Q U := by
    simp only [jump,show (1:Fin 3) ≠ 0 by decide,↓reduceIte,around,turn]
    ring
  rw [z] at b
  exact b

theorem around_cont : Continuous (fun t => around g f x y c t Q U) :=
  ((voltage_cont g f (x+1) y c Q U 1).sub (voltage_cont g f x y c Q U 1)).sub
    ((voltage_cont g f x (y+1) c Q U 0).sub (voltage_cont g f x y c Q U 0))

theorem temporal_integral (p : a ≠ 2) :
    face g f a x y Q.field U.field = ∫ t in (0:ℝ)..1, voltage g f c t Q U a x y := by
  have b := voltage_cont g f x y c Q U a
  let z := jump a x y (fun i j => link g f 2 i j Q.field)
  have v := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1)
    (fun s _ => link_deriv g f x y c s Q U p)
    ((b.add (continuous_const (y := z))).intervalIntegrable _ _)
  rw [intervalIntegral.integral_add (b.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const,sub_zero,one_smul,path_one,path_zero] at v
  rw [face,← v,add_sub_cancel_right]

end Forms

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
