import KSVacuum.WeakMaxwellPotential
import KSVacuum.WeakMaxwellEnergy

/-!
# Linear growth of the primitive for all quotient gauge directions
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.QuotientVolume.Torus

open Haar Haar.Forest Haar.Forest.Rect.TreeChart.Twisted
open KSVacuum.QuotientVolume.Interval Weak.TerminalChart
variable {N M S d : ℕ} [NeZero N] [NeZero M] [NeZero S] [NeZero d]
open Physical.PW.Micro Oscillator.Colour KSVacuum.QuotientVolume.Circle
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable (Ω : GroupQ) (u : Parameters N S)
open Haar.Forest.Rect
variable (t x y : ℤ)

theorem clock_bound (a : ℤ) :
    ‖clockSum (rate Ω u) a‖ ≤ (a.natAbs:ℝ)*‖rootAngle u‖ := by
  have e (f : ℕ → ℤ) (r : ℕ) : ‖∑ i ∈ range r, rate Ω u (f i)‖ ≤ r*‖rootAngle u‖ := by
    have q : ∀ i ∈ range r, ‖rate Ω u (f i)‖ ≤ ‖rootAngle u‖ := by
      intro i _
      rw [rate,LinearIsometry.norm_map]
      exact norm_le_pi_norm _ _
    simpa only [sum_const,card_range,nsmul_eq_mul] using norm_sum_le_of_le _ q
  refine (norm_sub_le ..).trans ((add_le_add
    (e (fun i => i) a.toNat) (e (fun i => -(i:ℤ)-1) (-a).toNat)).trans_eq ?_)
  rw [← add_mul,← Nat.cast_add,show a.toNat+(-a).toNat = a.natAbs by omega]

def siteAngles (p : Fin S × Sites N) := Atlas.embed (potential (NeZero.pos N) u p.1 p.2)

theorem gauge_bound (v : Energy.Lattice) :
    ‖gaugeAt Ω u v‖ ≤ (‖siteAngles u‖ + ‖rootAngle u‖) * (1+(steps v:ℝ)) := by
  have a : ‖angleAt u v‖ ≤ ‖siteAngles u‖ :=
    norm_le_pi_norm (siteAngles u) (layer S v.1,spatialSiteEquiv N (v.2.1,v.2.2))
  have b : (v.1.natAbs:ℝ) ≤ (steps v:ℝ) := by
    exact_mod_cast Nat.le_add_left v.1.natAbs _
  refine (norm_add_le ..).trans ?_
  rw [LinearIsometry.norm_map]
  refine (add_le_add a (clock_bound Ω u v.1)).trans ?_
  rw [add_mul]
  exact add_le_add (le_mul_of_one_le_right (norm_nonneg _) (by simp))
    ((mul_comm ..).le.trans (mul_le_mul_of_nonneg_left (by linarith only [b])
      (norm_nonneg _)))

def gaugeScalar (a : Fin 3) (v : Energy.Lattice) : ℂ :=
  -((2 * coord a (gaugeAt Ω u v):ℝ):ℂ)

theorem gauge_growth (a : Fin 3) : PolynomialGrowth (gaugeScalar Ω u a) := by
  refine ⟨1,2*(‖siteAngles u‖ + ‖rootAngle u‖),by positivity,fun v => ?_⟩
  rw [gaugeScalar,norm_neg,Complex.norm_real,norm_mul,Real.norm_of_nonneg
    (by norm_num : (0:ℝ) ≤ 2),pow_one,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((coord_bound _ _).trans (gauge_bound Ω u v)) (by norm_num)

end KSVacuum.QuotientVolume.Torus
