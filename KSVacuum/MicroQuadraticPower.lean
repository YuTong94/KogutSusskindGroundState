import KSVacuum.MicroQuadraticMatched
import KSVacuum.MicroQuadraticUnit

/-!
# The three colors reproduce the radius-two quadratic power at every time
-/

noncomputable section
open Filter Topology Metric Finset MeasureTheory
open scoped Quaternion RealInnerProductSpace unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler
open PW.Micro Haar
variable {N M : ℕ} [NeZero N] [NeZero M]

open Uneven.Slab.Elliptic.Exhaustion.Energy
open Uneven.Slab.Elliptic.PeriodicGrid.Forms (output)
open Haar.Forest.Rect.Linearized
open scoped ENNReal
variable {T : ℕ} [NeZero T] {r c : ℝ} {A : Haar.Forest.Rect.Edge N M T → ℍ}
  {τ : ZMod T} {p w : ℝ → RealPath N M} {P W Z : RealPath N M}
  (v : Variation c (firstAngle A τ) (lastAngle A τ) p w P W Z)
  (u : Short r) (hc : 0 < c) (d : c < r)

def powerLine (c : ℝ) (P W : RealPath N M) (x : SpatialSite N M) : C(I,ℝ) :=
  c⁻¹ • (squareTrack (coordinate (x,.x) W) + squareTrack (coordinate (x,.y) W)) +
    c • squareTrack (curlLine x P)

theorem quadraticSite_power (P W : RealPath N M) (x : SpatialSite N M) (hc : 0 < c) :
    quadraticSite c P W x = 2 * total (powerLine c P W x) := by
  rw [quadraticSite,show (univ : Finset Axis) = {.x,.y} by decide,sum_pair (by decide)]
  simp only [powerLine,map_add,map_smul,smul_eq_mul]
  field_simp

omit [NeZero N] [NeZero M] [NeZero T] in
theorem framePower_continuous (X : History T N M) (τ : ZMod T) (x : SpatialSite N M) (c : ℝ) :
    Continuous (framePower X τ x c) := by
  have s (i : Fin 3) : Continuous (fun t =>
      ‖Flow.inside (rectFrame T N M) 1 c t X i (τ,x)‖^2) :=
    ((lp.evalCLM ℂ (fun _ : Rect T N M => ℂ) 2 (τ,x)).continuous.comp
      (Flow.continuous_component (rectFrame T N M) 1 c X i)).norm.pow 2
  exact (continuous_const.mul ((s 0).add (s 1))).add (continuous_const.mul (s 2))

include v u hc d

theorem Variation.power (x : SpatialSite N M) (t : I) :
    ∑ i, framePower (output (data A i)) τ x c t = 4 * powerLine c P W x t := by
  have a (i : Fin 3) : Flow.inside (rectFrame T N M) 1 c t (output (data A i)) 0 (τ,x) =
      shade i (W t (x,.x)) := v.electric u hc d i x t .x
  have b (i : Fin 3) : Flow.inside (rectFrame T N M) 1 c t (output (data A i)) 1 (τ,x) =
      shade i (W t (x,.y)) := v.electric u hc d i x t .y
  have j (e : SpatialEdge N M) : coordinate e W t = W t e := rfl
  simp only [framePower,a,b,v.magnetic u hc d,sum_add_distrib,← mul_sum,
    shade_square _ (v.speed_imaginary t _),shade_square _ (v.curl_imaginary x t),powerLine,
    _root_.add_apply,_root_.smul_apply,squareTrack_apply,smul_eq_mul,j]
  ring

theorem Variation.integral (x : SpatialSite N M) :
    ∑ i, (∫ t in (0:ℝ)..1, framePower (output (data A i)) τ x c t) / 2 =
      quadraticSite c P W x := by
  rw [← sum_div,← intervalIntegral.integral_finsetSum (f := fun i =>
    framePower (output (data A i)) τ x c) (fun _ _ => (framePower_continuous ..).intervalIntegrable _ _)]
  have y : (∫ t in (0:ℝ)..1, ∑ i, framePower (output (data A i)) τ x c t) =
      ∫ t in (0:ℝ)..1, 4 * extend (powerLine c P W x) t := by
    refine intervalIntegral.integral_congr fun t h => ?_
    rw [Set.uIcc_of_le zero_le_one] at h
    let s : I := ⟨t,h⟩
    change _ = 4 * extend (powerLine c P W x) (s:ℝ)
    rw [extend_val]
    exact v.power u hc d x s
  rw [y,intervalIntegral.integral_const_mul,quadraticSite_power P W x hc,total_apply]
  ring

end KSVacuum.Physical.MicroEuler
