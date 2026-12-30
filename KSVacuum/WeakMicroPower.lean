import KSVacuum.WeakMicroBoundary

/-!
# Summing the three colour energies of the microscopic solution
-/

noncomputable section
open Filter Topology Finset Real MeasureTheory
open scoped Classical Quaternion unitInterval
namespace KSVacuum.Weak.Gaussian.Micro

open Hodge Oscillator Physical Physical.MicroEuler PW.Micro Haar.Forest.Rect.TreeChart

variable {N M : ℕ} (hn : 0 < N) (r : Plan N M) (x c : ℝ)
  (a b : Mesh.Vector N) (g : Gauge hn) (i : Fin 3)
variable [NeZero N]

def colourPower (v : SpatialSite N N) (t : ℝ) :=
  let P := plane (N := N) i (motion hn r x c a b g t)
  let W := plane (N := N) i (tangent hn r x c a b g t)
  c⁻¹ * (‖W (v,.x)‖^2 + ‖W (v,.y)‖^2) + c * ‖planeCurl P v‖^2

theorem colourPower_cont (v : SpatialSite N N) :
    Continuous (colourPower hn r x c a b g i v) := by
  have p := continuous_iff_continuousAt.mpr fun t => (motion_rate hn r x c a b g i t).continuousAt
  have w := continuous_iff_continuousAt.mpr fun t => (tangent_rate hn r x c a b g i t).continuousAt
  have d (e : SpatialEdge N N) := (continuous_apply e).comp p
  have f (e : SpatialEdge N N) := (continuous_apply e).comp w
  exact (continuous_const.mul (((f _).norm.pow 2).add ((f _).norm.pow 2))).add
    (continuous_const.mul ((((d _).add (d _)).sub ((d _).add (d _))).norm.pow 2))

theorem colourPower_sum (v : SpatialSite N N) (t : ℝ) :
    ∑ i : Fin 3, colourPower hn r x c a b g i v t =
      c⁻¹ * (‖tangent hn r x c a b g t (point v) .x‖^2 +
        ‖tangent hn r x c a b g t (point v) .y‖^2) +
        c * ‖curl (Y hn r x (path hn r a b (c/N) t)) (point v)‖^2 := by
  simp only [colourPower,plane_curl _ (motion_periodic hn r x c a b g t),
    motion_curl,plane,sum_add_distrib,← mul_sum,Twisted.coords _ (tangent_skew hn r x c a b g t _ _),
    Twisted.coords _ (curl_angle (Y_skew hn r x _) _)]

theorem as_integral (P W : PlanePath N N)
    (p : ∀ t : I, P t = plane i (motion hn r x c a b g t))
    (w : ∀ t : I, W t = plane i (tangent hn r x c a b g t)) (v : SpatialSite N N) :
    siteEnergy c P W v = (∫ t in (0:ℝ)..1, colourPower hn r x c a b g i v t) / 2 := by
  rw [siteEnergy]
  congr 1
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le zero_le_one] at ht
  let s : I := ⟨t,ht⟩
  change power c P W v (s:ℝ) = _
  rw [power,extend_val,extend_val,p,w]
  rfl

end KSVacuum.Weak.Gaussian.Micro
