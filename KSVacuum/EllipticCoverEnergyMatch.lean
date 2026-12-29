import KSVacuum.EllipticCoverEnergyCover

/-!
# Exact agreement with the componentwise stationary equation of the exhaustion
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace Exhaustion

open scoped ENNReal
namespace Energy

variable {G H : Type} [AddCommGroup G] [AddCommGroup H]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (p < ∞)]
  {a c : ℝ} {u v : Signal G p} {e : Frame G}

variable (P : Lattice →+ G) (s r : Signal G p) (t : ℤ)

omit [Fact (1 ≤ p)] [Fact (p < ∞)] in
theorem slice_add : slice P (s+r) t = slice P s t + slice P r t := rfl

omit [Fact (1 ≤ p)] [Fact (p < ∞)] in
theorem slice_sub : slice P (s-r) t = slice P s t - slice P r t := rfl

omit [Fact (1 ≤ p)] [Fact (p < ∞)] in
theorem slice_neg : slice P (-s) t = -slice P s t := rfl

omit [Fact (1 ≤ p)] [Fact (p < ∞)] in
theorem slice_smul (a : ℂ) : slice P (a • s) t = a • slice P s t := rfl

theorem time_plus : slice P (move (image P axes).time s) t = slice P s (t+1) := by
  funext x y
  simp [image,axes,slice,← map_add,move_at]

theorem time_minus : slice P (move (-(image P axes).time) s) t = slice P s (t-1) := by
  funext x y
  simp [image,axes,slice,← map_neg,← map_add,move_at,sub_eq_add_neg]

theorem grad_x (k : ℕ) : slice P (grad k (image P axes).x s) t = diff k 0 1 (slice P s t) := by
  funext x y
  simp [grad,image,axes,slice,← map_add,move_at,diff,shift]

theorem grad_y (k : ℕ) : slice P (grad k (image P axes).y s) t = diff k 1 1 (slice P s t) := by
  funext x y
  simp [grad,image,axes,slice,← map_add,move_at,diff,shift]

theorem back_x (k : ℕ) : slice P (grad k (-(image P axes).x) s) t = diff k 0 (-1) (slice P s t) := by
  funext x y
  simp [grad,image,axes,slice,← map_neg,← map_add,move_at,diff,shift]

theorem back_y (k : ℕ) : slice P (grad k (-(image P axes).y) s) t = diff k 1 (-1) (slice P s t) := by
  funext x y
  simp [grad,image,axes,slice,← map_neg,← map_add,move_at,diff,shift]

variable (X : VectorField G p) (k : ℕ)

theorem mag_slice : slice P (magnetic (image P axes) k X) t = curl k (inflate P X) t := by
  rw [magnetic,slice_sub,grad_x,grad_y]
  rfl

theorem x_slice : slice P (electricX (image P axes) k X) t = flux k (inflate P X) t 0 := by
  rw [electricX,slice_sub,slice_sub,time_plus,grad_x]
  rfl

theorem y_slice : slice P (electricY (image P axes) k X) t = flux k (inflate P X) t 1 := by
  rw [electricY,slice_sub,slice_sub,time_plus,grad_y]
  rfl

theorem stress_slice (hc : 0 < c) :
    slice P (panel (image P axes) k c (magnetic (image P axes) k X)) t = stress k c (inflate P X) t := by
  rw [panel,slice_add,slice_smul,lift_slice P k hc (A := fun _ => 2) (fun _ => by norm_num),
    lift_slice P k hc Spectrum.sign_bound,sides,slice_add,time_minus,time_plus]
  simp only [mag_slice]
  rfl

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
