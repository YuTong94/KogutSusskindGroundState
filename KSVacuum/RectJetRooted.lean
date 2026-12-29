import KSVacuum.RectJetSeries

/-!
# Smooth rooted actions and absolute derivative bounds independent of all periods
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
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow TreeChart.Series
variable {d : ℕ} (v : Energy.Lattice) (I : Slots d)
  {α β R : ℝ} {P : Coefficient d} (b : LogBound n C) (p : 0 < α)
variable (s : Controlled P α R)

def envelope (P : Coefficient d) (v : Energy.Lattice) (n : ℕ) (C D α : ℝ)
    (j : ℕ) (I : Slots d) := price n d j C D α * (weight α v I * |P v I|)

include h b p s

theorem dominated :
    Majorized n (fun I t => contribution P v (W t) I) (envelope P v n C D α) where
  smooth I := ((monomial_control h v I b).left (P v I)).smooth
  sum _ _ := (s v).1.mul_left _
  bound j u I t := derivative_bound h v I b p P j u t

theorem rooted :
    ContDiff ℝ n (fun t => evaluate P v (W t)) :=
  (dominated h v b p s).regular

theorem rooted_derivative (u : r ≤ n) (x : E) :
    iteratedFDeriv ℝ r (fun t => evaluate P v (W t)) x =
      ∑' I, iteratedFDeriv ℝ r (fun t => contribution P v (W t) I) x :=
  (dominated h v b p s).exchange u x

theorem rooted_bound (u : r ≤ n) (x : E) :
    ‖iteratedFDeriv ℝ r (fun t => evaluate P v (W t)) x‖ ≤ price n d r C D α * R := by
  refine ((dominated h v b p s).estimate u x).trans ?_
  unfold envelope
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (s v).2 (price_nonneg b p (h (project N M T v,0)).scale r)

end KSVacuum.Haar.Forest.Rect.Jets
