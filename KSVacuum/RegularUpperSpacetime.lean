import KSVacuum.RegularUpperHeat
import KSVacuum.VarianceSymmetryHistoryBounds

/-!
# The unrestricted bound for the actual periodic product density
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

variable [NeZero N] [NeZero M] [NeZero T]
  {K : (SpatialEdge N M → GroupQ) → (SpatialEdge N M → GroupQ) → ℝ}

def upperScalar (a c : ℝ) := 2 * log (prefactor * heatScale (a*c))

def baseScalar (a c : ℝ) := 2 * log (heatScale (a*c))

theorem upperScalar_eq (ha : 0 < a) (hc : 0 < c) :
    upperScalar a c = baseScalar a c + 2 * log prefactor := by
  rw [upperScalar,log_mul prefactor_pos.ne' (heatScale_pos (mul_pos ha hc)).ne',baseScalar]
  ring

theorem Controlled.density_upper (h : Controlled a c K) (ha : 0 < a) (hc : 0 < c) :
    density K U ≤ historyExp (upperScalar a c * Fintype.card (Vert N M T) -
      exponent c * wilson U / a) := by
  let D := prefactor * heatScale (a*c)
  have d : 0 < D := mul_pos prefactor_pos (heatScale_pos (mul_pos ha hc))
  let f := fun t => -(exponent c / a) * intervalCost (plane U t) (back U t) +
    Fintype.card (SpatialEdge N M) * log D
  have q (t : ZMod T) : K (plane U t) (back U t) ≤ exp (f t) := by
    unfold f
    rw [exp_add,exp_natCast_mul,exp_log d]
    exact h _ _
  have e : (∑ t, f t) = upperScalar a c * Fintype.card (Vert N M T) -
      exponent c * wilson U / a := by
    simp only [f,sum_add_distrib,← mul_sum,← wilson_split,sum_const,card_univ,
      nsmul_eq_mul,SpatialEdge,SpatialSite,Vert,Fintype.card_prod,
      show Fintype.card Axis = 2 by decide,Nat.cast_mul,Nat.cast_ofNat,upperScalar,D]
    ring
  rw [← e,historyExp,exp_sum,ENNReal.ofReal_prod_of_nonneg (fun _ _ => (exp_pos _).le)]
  exact Finset.prod_le_prod fun t _ => ENNReal.ofReal_le_ofReal (q t)

end MicroSlice

end KSVacuum.Haar.Forest.Rect.Mesh
