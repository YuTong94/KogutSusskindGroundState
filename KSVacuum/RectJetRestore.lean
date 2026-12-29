import KSVacuum.RectJetPrices
import KSVacuum.RectFamilyInverse

/-!
# Uniform bounds for each reserved link and each star log Jacobian
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Jets

open Atlas
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : E}
    {k n m l r N M T : ℕ} {C D K : ℝ}
    {U : E → Edge N M T → GroupQ} (h : ∀ e, AtLink r u (fun t => U t e) D)
    (x : Vert N M T) (i : Fin 3)
    (P : Mesh k N M T n m l) (v : Vert n m l) (p : Port)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
open StarBlock Atlas.ArrayChart
variable {B : E → Edge n m l → GroupQ} (hb : ∀ e, AtLink r u (fun t => B t e) D)
    {y : E → P.Residual → Color} (hy : ∀ e, AtLink r u (fun t => rotate (y t e)) D)
    (s : P.Star) (j : Fin 6) (q : Sample k) (w : Mesh.Window k)
variable (a : Bounds w r C) (hu : (B u,y u) ∈ P.domain w)

def reservedRate (k r : ℕ) (C D : ℝ) := prefactor r C * parameterRate k D + fixedRate k*D

def outputRate (k r : ℕ) (C D : ℝ) := max (reservedRate k r C D) (freeRate k D)

theorem output_nonneg (k r : ℕ) (C : ℝ) (d : 0 ≤ D) : 0 ≤ outputRate k r C D :=
  (freeRate_nonneg _ d).trans (le_max_right _ _)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
include hu in
theorem in_region : P.parameters s (B u) (y u) ∈ region w := by
  rw [region,Metric.mem_closedBall,dist_eq_norm]
  exact P.parameters_bound s w hu

include hb hy a hu

theorem star_rate :
    At r u (fun t => starLog w (P.parameters s (B t) (y t))) (r.factorial*C) (parameterRate k D) :=
  a.log.compose (parameters_rate P hb hy s) (in_region P s w hu)

theorem solved_rate (q : P.Slot) :
    AtLink r u (fun t => P.restored (B t) (P.pivot (B t))
      (put (P.origin (B t)) (y t)) w.star q) (reservedRate k r C D) := by
  have c := (a.solve q.2).compose (parameters_rate P hb hy q.1) (in_region P q.1 w hu)
  have l : AtLink r u (fun t => rotate
      (column (ports.symm q.2) (w.star.solve (P.parameters q.1 (B t) (y t)))))
      (prefactor r C * parameterRate k D) := c.unit (repr_unit _).le
  exact l.mul (pivot_rate P hb q)

end KSVacuum.Haar.Forest.Rect.Jets
