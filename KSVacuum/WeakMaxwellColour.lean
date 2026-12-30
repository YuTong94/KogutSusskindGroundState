import KSVacuum.WeakMaxwellEnergy

/-!
# Colour rotation invariance at each individual cell of the cover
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

def across (x y : ℍ) := ∑ a, colour x a * colour y a

theorem polar (x y : ℍ) :
    ∑ a, colour (x+y) a ^ 2 =
      (∑ a, colour x a ^ 2) + (∑ a, colour y a ^ 2) + 2 * across x y := by
  simp only [across,colour_add,← sum_add_distrib,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem across_turn (Ω : GroupQ) (x y : ℍ) (u : x.re = 0) (v : y.re = 0) :
    across (turn Ω x) (turn Ω y) = across x y := by
  have h := polar (turn Ω x) (turn Ω y)
  rw [← map_add,colour_sq _ (by simp [turn_re,u,v]),colour_sq _ (by simp [turn_re,u]),
    colour_sq _ (by simp [turn_re,v]),LinearIsometry.norm_map,LinearIsometry.norm_map,
    LinearIsometry.norm_map] at h
  have q := polar x y
  rw [colour_sq _ (by simp [u,v]),colour_sq _ u,colour_sq _ v] at q
  linarith only [h,q]

variable (s : Assignment D γ J K) (p : 0 < γ) (v : Energy.Lattice)
  {C : ℝ} {W : Index → ℍ} (bd : ∀ e, ‖W e‖ ≤ C)
include s p bd

theorem charge_formula :
    charge D v W = ∑' w : Index × Index,
      across (W w.1) (W w.2) * (D.matrix v w.1 w.2).re := by
  let t := fun a => Energy.Flow.term (D.matrix v) (component W a) (component W a)
  have b (a : Fin 3) : Summable (t a) := (s.weight v).summable v p
    (component_bound bd a) (component_bound bd a)
  have h (a : Fin 3) : D.value v (component W a) = ∑' w, (t a w).re :=
    Complex.re_tsum (b a)
  simp only [charge,h]
  rw [← Summable.tsum_finsetSum (fun a _ => (Complex.hasSum_re (b a).hasSum).summable)]
  refine tsum_congr fun w => ?_
  rw [across,sum_mul]
  refine sum_congr rfl fun a _ => ?_
  simp [t,Energy.Flow.term,component,mul_assoc]

theorem charge_turn (Ω : GroupQ) (sk : ∀ e, (W e).re = 0) :
    charge D v (fun i => turn Ω (W i)) = charge D v W := by
  have u (i : Index) : ‖turn Ω (W i)‖ ≤ C :=
    (LinearIsometry.norm_map ..).trans_le (bd i)
  rw [charge_formula s p v u,charge_formula s p v bd]
  exact tsum_congr fun w => congrArg (· * _) (across_turn Ω _ _ (sk w.1) (sk w.2))

end KSVacuum.Haar.Forest.Rect.TreeChart.Twisted
