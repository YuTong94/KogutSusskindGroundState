import KSVacuum.MicroHeatSpatialMotion
import KSVacuum.MicroHeatWeight
import KSVacuum.MicroHeatMarkedBound

/-!
# A spatial upper bound from any interior sample of an even bridge mesh
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

open Quadrature.Hopf TimeRing

variable {N M : ℕ} [NeZero N] [NeZero M]
variable {a c θ : ℝ} (ha : 0 < a) (hc : 0 < c) (small : 36 * (a*c) ≤ 1)
  (p : 0 ≤ θ) (k : 64*θ*c ≤ 1)

include ha p in
theorem slice_bound (P U : SpatialEdge N M → GroupQ) :
    exp (-(2*θ/a)*spatialPotential U) ≤ exp (-(θ/a)*spatialPotential P) *
      ∏ i, excursion a θ (P i) (U i) := by
  unfold excursion
  rw [← exp_sum,← mul_sum,← exp_add,exp_le_exp]
  have b := mul_le_mul_of_nonneg_left (spatial_motion P U) (div_nonneg p ha.le)
  rw [show 2*θ/a = 2*(θ/a) by ring,show 8*θ/a = 8*(θ/a) by ring]
  linarith only [b]

include ha hc small p k in
theorem slice_upper (n : ℕ) (j : Fin (n+n+1)) (P Q : SpatialEdge N M → GroupQ) :
    (∫ Z, walkDensity (bridgeStep (a*c) n) P Q (sliceWeight a θ spatialPotential j) Z
      ∂walkLaw (SpatialEdge N M) (n+n+1)) ≤
      exp (-(θ/a)*spatialPotential P) * (216*upperRatio^2*heatScale (a*c)) ^
        Fintype.card (SpatialEdge N M) := by
  let s := bridgeStep (a*c) n
  have h : 0 < s := bridgeStep_pos (mul_pos ha hc) n
  have u : s ≤ 1 := (bridgeStep_le (mul_pos ha hc) n).trans (by linarith only [small])
  let f := fun i (z : Paths GroupQ (n+n+1)) =>
    chainDensity s (P i) (Q i) z * excursion a θ (P i) (z j)
  have e (i : SpatialEdge N M) : Continuous (f i) :=
    (density_continuous h (P i) (Q i) _).mul
      ((excursion_continuous a θ (P i)).comp (continuous_apply j))
  have d : Continuous (fun Z : Walk (SpatialEdge N M) (n+n+1) => ∏ i, f i (Z i)) :=
    continuous_finsetProd _ fun i _ => (e i).comp (continuous_apply i)
  have b : (∫ Z, ∏ i, f i (Z i) ∂walkLaw (SpatialEdge N M) (n+n+1)) ≤
      (216*upperRatio^2*heatScale (a*c)) ^ Fintype.card (SpatialEdge N M) := by
    rw [walkLaw,integral_fintype_prod_eq_prod
      (E := fun _ : SpatialEdge N M => Paths GroupQ (n+n+1)) f]
    refine (prod_le_prod₀ (s := univ) (f := fun i => ∫ z, f i z ∂base probability (n+n+1))
      (fun i _ => integral_nonneg fun z =>
      mul_nonneg (density_nonneg h u (P i) (Q i) z) (exp_pos _).le)
      (fun i _ => excursion_integral ha hc small k n j (P i) (Q i))).trans_eq ?_
    rw [prod_const,card_univ]
  let C := exp (-(θ/a)*spatialPotential P)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left b (exp_pos _).le)
  rw [← integral_const_mul]
  refine integral_mono (int_compact (walkDensity_continuous h
    (sliceWeight_continuous a θ spatialPotential_continuous j) P Q))
    (int_compact ((continuous_const (y := C)).mul d)) fun Z => ?_
  have m := mul_le_mul_of_nonneg_right (slice_bound ha p P (fun i => Z i j))
    (prod_nonneg (s := univ) (fun i _ => density_nonneg h u (P i) (Q i) (Z i)))
  unfold walkDensity sliceWeight
  refine m.trans_eq ?_
  simp only [f,prod_mul_distrib]
  ring

end KSVacuum.Physical.PW.Micro
