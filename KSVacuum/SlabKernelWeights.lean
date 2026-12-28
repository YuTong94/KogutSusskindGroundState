import KSVacuum.SlabStencil

/-!
# Actual nonnegative matrix coefficients of the Euclidean averaging maps
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab

variable {k m N : ℕ}  {g f : AxisMap k}
open Hessian

def kernel2 (g f : AxisMap k) (a b : Bool) (i : ZMod m × ZMod m) (x : ZMod N × ZMod N) :=
  (k:ℝ) * (kernel1 g a i.1 x.1 * kernel1 f b i.2 x.2)

theorem kernel2_nonneg (g f : AxisMap k) (a b : Bool) (i : ZMod m × ZMod m)
    (x : ZMod N × ZMod N) : 0 ≤ kernel2 g f a b i x :=
  mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (kernel1_nonneg ..) (kernel1_nonneg ..))

theorem kernel2_support [NeZero N] {a b : Bool} {i : ZMod m × ZMod m} {x : ZMod N × ZMod N}
    (h : kernel2 g f a b i x ≠ 0) : (PlaneGrid N).d x (anchor g f N i) ≤ 4*k := by
  have a' := right_ne_zero_of_mul h
  have b' := max_le (kernel1_support (left_ne_zero_of_mul a'))
    (kernel1_support (right_ne_zero_of_mul a'))
  rw [Hessian.Grid.d]
  exact_mod_cast b'

theorem average_kernel [NeZero N] (g f : AxisMap k) (a b : Bool) (i : ZMod m × ZMod m)
    (u : Plane N) :
    k * average g f a b N m u i.1 i.2 = ∑ x : ZMod N × ZMod N, kernel2 g f a b i x * u x.1 x.2 := by
  change k * g.read a N m (fun j => f.read b N m (u j) i.2) i.1 = _
  rw [expand (g.read a N m),Fintype.sum_prod_type]
  simp_rw [expand (f.read b N m) (u _)]
  simp only [mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by unfold kernel2 kernel1; ring

theorem complex_kernel [NeZero N] (g f : AxisMap k) (a b : Bool) (i : ZMod m × ZMod m)
    (u : CPlane N) :
    (k:ℂ) * complexify (average g f a b N m) u i.1 i.2 =
    ∑ x : ZMod N × ZMod N, (kernel2 g f a b i x:ℂ) * u x.1 x.2 := by
  apply Complex.ext
  · simpa [complexify,Complex.mul_re,Complex.re_sum, realPart] using
      average_kernel g f a b i (realPart u)
  · simpa [complexify,Complex.mul_im,Complex.im_sum, Uneven.imaginary] using
      average_kernel g f a b i (Uneven.imaginary u)

theorem M_kernel [NeZero N] (g f : AxisMap k) (u : Nodes N) (i : ZMod m × ZMod m) :
    M g f N m u i = ∑ x, (kernel2 g f false false i x:ℂ) * u x :=
  complex_kernel g f false false i (node N u)

theorem L_kernel [NeZero N] (g f : AxisMap k) (u : Fields N)
    (a : Fin 3) (i : ZMod m × ZMod m) :
    L g f N m u (a,i) =
      ∑ x, (kernel2 g f (decide (a = 0)) (decide (a = 1)) i x:ℂ) * u (a,x) :=
  complex_kernel g f _ _ i (field N u a)

end KSVacuum.Uneven.Slab
