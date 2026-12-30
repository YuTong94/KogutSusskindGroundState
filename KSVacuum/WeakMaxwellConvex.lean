import KSVacuum.WeakMaxwellEnergy
import KSVacuum.RootedJetReadSlot
import Mathlib.Analysis.Convex.Jensen

/-!
# Convexity of the periodic energy in the link tangents
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.TreeChart.Twisted

open Oscillator.Colour
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {k N M T n m l : ℕ}
variable {d X Y : ℕ} {g f : Uneven.AxisMap d} {c γ J K B β : ℝ} {D : Responses g f c}
open Linearized
variable [NeZero N] [NeZero M] [NeZero T]

def realTerm (D : Responses g f c) (v : Energy.Lattice) (a : Fin 3)
    (A : Edge N M T → ℍ) (w : Index × Index) :=
  (Energy.Flow.term (D.matrix v) (lifted A a) (lifted A a) w).re

variable (s : Assignment D γ J K) (p : 0 < γ) (v : Energy.Lattice) (a : Fin 3)
  (A B : Edge N M T → ℍ) {r t : ℝ} (h : r + t = 1)

include s p in
theorem term_sum : HasSum (realTerm D v a A) (D.value v (lifted A a)) :=
  Complex.hasSum_re ((s.weight v).summable v p (lifted_bounded a) (lifted_bounded a)).hasSum

omit [NeZero N] [NeZero M] [NeZero T] in
include h in
theorem term_affine (D : Responses g f c) (w : Index × Index) :
    realTerm D v a (r • A + t • B) w + (r*t) * realTerm D v a (A-B) w =
      r * realTerm D v a A w + t * realTerm D v a B w := by
  rw [show t = 1-r by linarith]
  simp [realTerm,Energy.Flow.term,lifted,colour_add,colour_sub,colour_smul]
  ring

include s p h
theorem value_affine :
    D.value v (lifted (r • A + t • B) a) + (r*t)*D.value v (lifted (A-B) a) =
      r*D.value v (lifted A a) + t*D.value v (lifted B a) := by
  have q := term_sum (N := N) (M := M) (T := T) s p v a
  apply ((q (r • A + t • B)).add ((q (A-B)).mul_left (r*t))).unique
  convert ((q A).mul_left r).add ((q B).mul_left t) using 1
  exact funext (term_affine v a A B h D)

omit h in
theorem leading_convex :
    ConvexOn ℝ Set.univ (leading (N := N) (M := M) (T := T) D) := by
  refine ⟨convex_univ,fun A _ B _ r t hr ht h => ?_⟩
  simp only [smul_eq_mul,leading,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun a _ => sum_le_sum fun x _ => ?_
  rw [← value_affine s p (root x) a A B h]
  exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg hr ht)
    (s.positive _ _ (lifted_bounded a)))

end KSVacuum.Haar.Forest.Rect.TreeChart.Twisted
