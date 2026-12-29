import KSVacuum.RectHessianCore

/-!
# Uniform estimates for each root and the long-path part of its action
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas
variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (x : Vert N M T) (v : Vert n m l)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
open Hessian Cube.Matrix Finset
open TreeChart TreeChart.Series Hessian.Coordinates Atlas.ArrayChart Metric Jets
variable {d : ℕ} {α C J R : ℝ} {A : Coefficient d}
  (w : Window k) (q : Bounds w r C)
  {V W : Edge n m l → GroupQ} {u : P.Scalar → ℝ}
  (b : Curvature V w.parent) (h : ‖u‖ ≤ w.core)
  (s : Controlled A α J) (p : 0 < α) (c : 0 ≤ J)

def rate (k r : ℕ) (C : ℝ) := outputRate k r C (prefactor r C)
def rootAction (w : Window k) (A : Coefficient d) (V : Edge n m l → GroupQ)
    (x : Vert N M T) (y : P.Scalar → ℝ) :=
  evaluate A (root x) (P.fields w V (P.bundle y))

theorem rate_nonneg (k r : ℕ) (C : ℝ) : 0 ≤ rate k r C :=
  output_nonneg _ _ _ (prefactor_pos _ _).le

theorem unitCost_nonneg (r d : ℕ) (α : ℝ) (e : 0 ≤ C) : 0 ≤ unitCost r d α C :=
  mul_nonneg (mul_nonneg (by positivity) (scaleCost_nonneg _ _ _)) (pow_nonneg e _)

include b h q

theorem free_rate (e : Edge N M T) :
    AtLink r u (fun y => P.fields w V (P.bundle y) e) (rate k r C) :=
  fields_rate P (B := fun _ => V) (y := P.bundle)
    (fun _ => .const _ (prefactor_pos _ _).le) (P.bundled_rotation w q h) w q
    ⟨b,P.in_cube w h⟩ e

theorem star_log_rate (j : P.Star) :
    At r u (fun y => starLog w (P.parameters j V (P.bundle y))) (r.factorial*C)
      (parameterRate k (prefactor r C)) :=
  star_rate P (B := fun _ => V) (y := P.bundle)
    (fun _ => .const _ (prefactor_pos _ _).le) (P.bundled_rotation w q h) j w q ⟨b,P.in_cube w h⟩

include s p c

theorem root_smooth : ContDiffAt ℝ r (P.rootAction w A V x) u :=
  (pulled_root (root x) p s (P.free_rate w q b h) c).smooth

theorem root_bound :
    ‖iteratedFDeriv ℝ r (P.rootAction w A V x) u‖ ≤ unitCost r d α (rate k r C) * J :=
  pulled_cost (root x) p s (P.free_rate w q b h) c

theorem tail_bound (cut : ℕ) :
    ‖iteratedFDeriv ℝ r (P.rootAction w (farPart A cut) V x) u‖ ≤
      unitCost r d (α/2) (rate k r C) * (Real.exp (-(α/2)*cut) * J) :=
  P.root_bound x w q b h (s.far p cut) (half_pos p) (by positivity)

end KSVacuum.Haar.Forest.Rect.Mesh
