import KSVacuum.RectJetExtension
import KSVacuum.RectTreeBound

/-!
# Derivative bounds for arbitrary signed paths and cutoff tree loops
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Jets

open Finset
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {A : Type} [NormedRing A] [NormedAlgebra ℝ A]
    {n r : ℕ} {C D K L : ℝ}
open Atlas
variable {U V : E → GroupQ}
open TreeChart
variable {N M T : ℕ} {W : E → Edge N M T → GroupQ}
  (h : ∀ e, Link n (fun t => W t e) D)
  (x : Vert N M T) (z : Fin 3 → ℤ) (i : Fin 3)
include h

theorem segment_bound (r : ℕ) :
    Link n (fun t => segment (W t) x i r) (r*D) := by
  induction r generalizing x with
  | zero => rw [Nat.cast_zero,zero_mul]; exact Link.const 1
  | succ r ih =>
    rw [Nat.cast_succ,add_mul,one_mul,add_comm (_ * D) D]
    exact (h (x,i)).mul (ih (x+step i))

theorem walk_bound (d : ℤ) : Link n (fun t => walk (W t) x i d) (d.natAbs*D) := by
  cases d with
  | ofNat r => exact segment_bound h x i r
  | negSucc r => exact (segment_bound h (shiftAt x i (.negSucc r)) i (r+1)).inv

theorem ordered_bound : Link n (fun t => ordered x z (W t)) (TreeChart.length z*D) := by
  rw [TreeChart.length,Nat.cast_add,Nat.cast_add,add_mul,add_mul]
  exact ((walk_bound h x 0 _).mul (walk_bound h _ 1 _)).mul (walk_bound h _ 2 _)

theorem ordered_box (u : InBox z r) :
    Link n (fun t => ordered x z (W t)) (3*r*D) := by
  refine (ordered_bound h x z).mono (mul_le_mul_of_nonneg_right ?_ (h (x,0)).scale)
  unfold TreeChart.length
  have w := u 0
  have p := u 1
  have q := u 2
  exact_mod_cast (show (z 0).natAbs + (z 1).natAbs + (z 2).natAbs ≤ 3*r by omega)

theorem loop_bound (u : Size z i r) :
    Link n (fun t => TreeChart.loop (W t) x z i) ((6*r+1)*D) := by
  have a := ((ordered_box h x z u.1).mul (h (arrive x z,i))).mul
    (ordered_box h x _ u.2).inv
  rw [show (6*r+1)*D = 3*r*D+D+3*r*D by ring]
  exact a

end KSVacuum.Haar.Forest.Rect.Jets
