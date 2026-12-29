import KSVacuum.RegularUpperExponent
import KSVacuum.RegularUpperSplit
import KSVacuum.RegularUpperFree

/-!
# Spatial and temporal upper bounds imply an interval Wilson bound
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Physical.PW.Micro TreeChart.RegularAction
open scoped ENNReal
namespace MicroSlice
variable {N M T : ℕ} {a c θ : ℝ}
  (U : Edge N M T → GroupQ) (t : ZMod T) (x : SpatialSite N M) (i : Axis)

variable [NeZero N] [NeZero M]
  {K : (SpatialEdge N M → GroupQ) → (SpatialEdge N M → GroupQ) → ℝ}

/-- An upper bound on the full group, including exceptional branch cut values. -/
def Controlled (a c : ℝ)
    (K : (SpatialEdge N M → GroupQ) → (SpatialEdge N M → GroupQ) → ℝ) :=
  ∀ P Q, K P Q ≤ exp (-(exponent c / a) * intervalCost P Q) *
    (prefactor * heatScale (a*c)) ^ Fintype.card (SpatialEdge N M)

theorem controlled_of_bounds (ha : 0 < a) (hc : 0 < c)
    (s : ∀ P Q, K P Q ≤ exp (-(exponent c / a) * spatialPotential P) *
      (prefactor * heatScale (a*c)) ^ Fintype.card (SpatialEdge N M))
    (d : ∀ P Q, K P Q ≤ exp (-((∑ i, dist (P i) (Q i)^2) / (a*c))) *
      (upperRatio * heatScale (a*c)) ^ Fintype.card (SpatialEdge N M)) :
    Controlled a c K := by
  intro P Q
  have e := heatScale_pos (mul_pos ha hc)
  have u := prefactor_pos
  have r := upperRatio_pos
  refine average_upper (by positivity) (s P Q) ((d P Q).trans ?_)
    (gain ha hc (spatialPotential_range P).1 (sum_nonneg fun _ _ => sq_nonneg _))
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg r.le e.le)
      (mul_le_mul_of_nonneg_right prefactor_big e.le) _) (exp_pos _).le

theorem Controlled.limit {ι : Type} {l : Filter ι} [l.NeBot]
    {F : ι → (SpatialEdge N M → GroupQ) → (SpatialEdge N M → GroupQ) → ℝ}
    (u : ∀ᶠ n in l, Controlled a c (F n))
    (q : ∀ P Q, Tendsto (fun n => F n P Q) l (𝓝 (K P Q))) :
    Controlled a c K := fun P Q =>
  le_of_tendsto (q P Q) (u.mono fun _ h => h P Q)

end MicroSlice

end KSVacuum.Haar.Forest.Rect.Mesh
