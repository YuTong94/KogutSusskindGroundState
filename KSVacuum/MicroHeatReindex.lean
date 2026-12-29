import KSVacuum.MicroHeatDyadic
import KSVacuum.MicroHeatMagnetic

/-!
# Covariance of magnetic convolutions under finite reindexing
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

variable {I J : Type} [Fintype I] [Fintype J]

def relabel (e : J ≃ I) : LinkField I ≃ᵐ LinkField J :=
  (MeasurableEquiv.piCongrLeft (fun _ => GroupQ) e).symm

theorem relabel_law (e : J ≃ I) : MeasurePreserving (relabel e) (lawField I) (lawField J) :=
  (measurePreserving_piCongrLeft (fun _ => probability) e).symm
    (MeasurableEquiv.piCongrLeft (fun _ => GroupQ) e)

theorem reindex_free (e : J ≃ I) (t : ℝ) (P Q : LinkField I) :
    freeDensity t P Q = freeDensity t (relabel e P) (relabel e Q) :=
  (Equiv.prod_comp e (fun i => oneLink t (P i) (Q i))).symm

theorem reindex_dyadic (e : J ≃ I) (V : LinkField J → ℝ) (a s : ℝ)
    (n : ℕ) (P Q : LinkField I) :
    dyadicKernel a (V ∘ relabel e) n s P Q =
      dyadicKernel a V n s (relabel e P) (relabel e Q) := by
  induction n generalizing P Q s with
  | zero =>
    rw [dyadic_zero,dyadic_zero,magneticStep,magneticStep,reindex_free e]
    rfl
  | succ n ih =>
    rw [dyadic_succ,dyadic_succ,fieldChain,fieldChain,
      ← (relabel_law e).integral_comp' (fun Z => dyadicKernel a V n (s/2) (relabel e P) Z *
        dyadicKernel a V n (s/2) Z (relabel e Q))]
    apply integral_congr_ae
    filter_upwards with Z
    rw [ih,ih]

theorem square_dyadic {N : ℕ} [NeZero N] (a s : ℝ) (n : ℕ) (U V : Config N) :
    dyadicKernel a (spatialPotential ∘ squareSpatial) n s U V =
      dyadicKernel a spatialPotential n s (squareSpatial U) (squareSpatial V) :=
  reindex_dyadic (spatialEdgeEquiv N) spatialPotential a s n U V

end KSVacuum.Physical.PW.Micro
