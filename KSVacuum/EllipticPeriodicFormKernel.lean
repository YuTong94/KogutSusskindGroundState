import KSVacuum.EllipticPeriodicFormProbe

/-!
# Rectangular tensor entries for the spatial and temporal averages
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

def kernel (g f : AxisMap k) (a b : Bool) (j : Plane m l) (u : Plane N M) :=
  (k:ℝ) * (kernel1 g a j.1 u.1 * kernel1 f b j.2 u.2)

omit [NeZero m] [NeZero l] [NeZero N] [NeZero M] in
theorem kernel_nonneg (g f : AxisMap k) (a b : Bool) (j : Plane m l) (u : Plane N M) :
    0 ≤ kernel g f a b j u :=
  mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (kernel1_nonneg ..) (kernel1_nonneg ..))

omit [NeZero m] [NeZero l] in
theorem kernel_support {a b : Bool} {j : Plane m l} {u : Plane N M}
    (e : kernel g f a b j u ≠ 0) :
    (grid N M).d u (anchorAt g f N M j) ≤ 4*k := by
  have t := right_ne_zero_of_mul e
  have b := max_le (kernel1_support (left_ne_zero_of_mul t))
    (kernel1_support (right_ne_zero_of_mul t))
  rw [Grid.d]
  exact_mod_cast b

theorem kernel_bound (w : g.Repeats m N) (p : f.Repeats l M)
    (s : ColumnMass g m N) (r : ColumnMass f l M)
    (a b : Bool) (j : Plane m l) (u : Plane N M) :
    (k:ℝ) * kernel g f a b j u ≤ 1 := by
  rw [kernel,show (k:ℝ) * (k * (kernel1 g a j.1 u.1 * kernel1 f b j.2 u.2)) =
    (k * kernel1 g a j.1 u.1) * (k * kernel1 f b j.2 u.2) by ring]
  exact (mul_le_of_le_one_left (mul_nonneg (Nat.cast_nonneg _) (kernel1_nonneg ..))
    (axis_entry w s a u.1 j.1)).trans (axis_entry p r b u.2 j.2)

theorem rectangular_real (w : g.Repeats m N) (p : f.Repeats l M) (a b : Bool)
    (x y : ℤ) (V : Plane N M → ℝ) :
    (k:ℝ) * readR g f a b (fun i j => V (i,j)) x y =
      ∑ u : Plane N M, kernel g f a b ((x:ZMod m),(y:ZMod l)) u * V u := by
  have r (i : ℤ) : f.sample b (fun j => V (i,j)) y =
      f.read b M l (fun j => V (i,j)) y :=
    (congrFun (p.cover_read b (fun j => V (i,j))) y).symm
  rw [readR]
  simp_rw [r]
  change (k:ℝ) * g.sample a (cycle (fun i => f.read b M l (fun j => V (i,j)) y)) x = _
  rw [← w.cover_read,cycle,expand (g.read a N m),Fintype.sum_prod_type]
  simp_rw [expand (f.read b M l) (fun j => V (_,j))]
  simp only [mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by unfold kernel kernel1; ring

theorem rectangular_complex (w : g.Repeats m N) (p : f.Repeats l M) (a b : Bool)
    (x y : ℤ) (V : Plane N M → ℂ) :
    (k:ℂ) * readC g f a b (fun i j => V (i,j)) x y =
      ∑ u : Plane N M, (kernel g f a b ((x:ZMod m),(y:ZMod l)) u:ℂ) * V u := by
  apply Complex.ext
  · simpa [readC,Complex.mul_re,Complex.re_sum] using
      rectangular_real w p a b x y (fun i => (V i).re)
  simpa [readC,Complex.mul_im,Complex.im_sum] using
    rectangular_real w p a b x y (fun i => (V i).im)

end Forms

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
