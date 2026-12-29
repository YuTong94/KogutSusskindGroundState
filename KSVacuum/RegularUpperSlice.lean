import KSVacuum.MicroHeatPotential
import KSVacuum.RectForestBonds
import KSVacuum.RegularActionWilson

/-!
# Spacetime fields in temporal gauge over a single observation interval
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

def point (x : SpatialSite N M) (t : ZMod T) : Vert N M T := (x.1,x.2,t)

def axis (i : Axis) := directions.symm (some i)

def plane (U : Edge N M T → GroupQ) (t : ZMod T) (e : SpatialEdge N M) :=
  U (point e.1 t,axis e.2)

def back (U : Edge N M T → GroupQ) (t : ZMod T) (e : SpatialEdge N M) :=
  U (point e.1 t,2) * U (point e.1 (t+1),axis e.2) *
    (U (point e.1 t + step (axis e.2),2))⁻¹

theorem point_time : point x (t + 1) = point x t + step 2 := by
  simp [step,point]

theorem point_space : point (x + spatialStep i) t = point x t + step (axis i) := by
  cases i <;> simp [step,point,axis,directions,spatialStep]

theorem space : spatialSquare (reprQ ∘ plane U t) x = 2 * squareCost U (point x t) 0 1 := by
  simp only [spatialSquare,Function.comp_apply,plane,point_space,← map_mul,← dist_repr,
    square_cost,Folding.face]
  rw [mul_div_cancel₀ _ two_ne_zero]
  rfl

theorem time :
    dist (plane U t (x,i)) (back U t (x,i)) ^ 2 = 2 * squareCost U (point x t) (axis i) 2 := by
  rw [square_cost,Folding.face,mul_div_cancel₀ _ two_ne_zero,plane,back,point_time,
    ← shift_right _ _ (U (point x t + step (axis i),2)),inv_mul_cancel_right]

variable [NeZero T]

def density (K : (SpatialEdge N M → GroupQ) → (SpatialEdge N M → GroupQ) → ℝ)
    (U : Edge N M T → GroupQ) :=
  ∏ t : ZMod T, ENNReal.ofReal (K (plane U t) (back U t))

theorem density_measurable [NeZero N] [NeZero M] {K : (SpatialEdge N M → GroupQ) → (SpatialEdge N M → GroupQ) → ℝ}
    (h : Measurable (Function.uncurry K)) : Measurable (density (T := T) K) := by
  refine Finset.measurable_fun_prod _ fun t _ => ?_
  have p : Continuous (fun u : Edge N M T → GroupQ => (plane u t,back u t)) := by
    unfold plane back
    fun_prop
  exact (h.comp p.measurable).ennreal_ofReal

end MicroSlice

end KSVacuum.Haar.Forest.Rect.Mesh
