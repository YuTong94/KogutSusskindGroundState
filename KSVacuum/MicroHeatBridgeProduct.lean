import KSVacuum.MicroHeatObservedBridge
import KSVacuum.MicroHeatProduct

/-!
# Conditional bridge survival without a small-volume restriction
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

open TimeRing

abbrev Walk (I : Type) (m : ℕ) := I → Paths GroupQ m

variable {I : Type} [Fintype I]

def walkLaw (I : Type) [Fintype I] (m : ℕ) :=
  Measure.pi (fun _ : I => base probability m)

instance (m : ℕ) : IsProbabilityMeasure (walkLaw I m) := by unfold walkLaw; infer_instance

def allInside (A : I → GroupQ) (R : ℝ) (m : ℕ) : Set (Walk I m) :=
  Set.univ.pi fun i => stays (region (A i) R) m

theorem allInside_measurable (A : I → GroupQ) (R : ℝ) (m : ℕ) :
    MeasurableSet (allInside A R m) :=
  MeasurableSet.univ_pi fun i => stays_measurable (region_measurable (A i) R) m

def walkDensity (s : ℝ) (P Q : I → GroupQ) {m : ℕ} (W : Walk I m → ℝ) (Z : Walk I m) :=
  W Z * ∏ i, chainDensity s (P i) (Q i) (Z i)

/-- The bridge comparison is exponential in the number of links, with a
small error per link. The tilt may mix all link paths. -/
theorem bridge_product {T R L : ℝ} (ht : 0 < T) (v : 18*T ≤ 1) (hr : 0 ≤ R)
    (n : ℕ) (A P Q : I → GroupQ)
    (e : ∀ i, geodesic (A i) (P i) ≤ R/64) (f : ∀ i, geodesic (A i) (Q i) ≤ R/64)
    {W : Walk I (n+n+1) → ℝ} (w : Continuous W) (p : ∀ Z, 0 ≤ W Z)
    (l : 0 ≤ L) (osc : Survival.Oscillation L W) (u : L * bridgeCost T R ≤ 1) :
    (1 - L * bridgeCost T R) ^ Fintype.card I *
      (∫ Z, walkDensity (bridgeStep T n) P Q W Z ∂walkLaw I (n+n+1)) ≤
    ∫ Z in allInside A R (n+n+1),
      walkDensity (bridgeStep T n) P Q W Z ∂walkLaw I (n+n+1) := by
  have hs := bridgeStep_pos ht n
  have a := (bridgeStep_le ht n).trans (by linarith only [v] : T ≤ 1)
  exact Survival.product (base probability (n+n+1)) (fun i => stays (region (A i) R) (n+n+1))
    w (fun i => density_continuous hs (P i) (Q i) _) p
    (fun i => density_nonneg hs a (P i) (Q i))
    (fun i => stays_measurable (region_measurable _ _) _)
    l (bridgeCost_pos T R).le osc
    (fun i => bridge_tail ht v hr n (A i) (P i) (Q i) (e i) (f i)) u

end KSVacuum.Physical.PW.Micro
