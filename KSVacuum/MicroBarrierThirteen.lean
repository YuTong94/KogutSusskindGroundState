import KSVacuum.MicroBarrierPointwise
import KSVacuum.MicroBarrierRegime

/-!
# Microscopic WKB comparison on rectangular spatial tori
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

namespace Barrier

variable {r c R S C a : ℝ} (w : MicroEuler.Slab r S c) (t : TimeWindow c R S physicalDrift)
include w t

theorem physical_estimate (h : 0 ≤ C) (step : AccurateStep a c R C physicalDrift)
    {N M : ℕ} [NeZero N] [NeZero M] (A B : Slice N M)
    (b : ∀ s ∈ Set.Ioc 0 c, ∀ Y ∈ balls A S,
      Coefficients (MicroEuler.profiles r A) C s Y)
    (e : ∀ i, geodesic (A i) (B i) ≤ R/64) :
    0 < kernelLimit a c spatialPotential A B ∧ 0 < parametrix r c a A B ∧
    |log (kernelLimit a c spatialPotential A B / parametrix r c a A B)| ≤
      errorPrice C * (Fintype.card (SpatialEdge N M):ℝ) * a^4 :=
  ⟨spatial_positive step.pos t.time step.bound A B,parametrix_pos ..,
    (physical_data w h A b).pointwise t step e⟩

/-- The smallness threshold is chosen independently of the two lattice
counts once the angular bounds hold with a common price. -/
theorem uniform_estimate (h : 0 ≤ C) (u : UniformCoefficients r c S C) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ (N M : ℕ) [NeZero N] [NeZero M] (A B : Slice N M),
      (∀ i, geodesic (A i) (B i) ≤ R/64) →
      0 < kernelLimit a c spatialPotential A B ∧ 0 < parametrix r c a A B ∧
      |log (kernelLimit a c spatialPotential A B / parametrix r c a A B)| ≤
        errorPrice C * (Fintype.card (SpatialEdge N M):ℝ) * a^4 := by
  filter_upwards [t.small_steps C] with a step
  intro N M _ _ A B
  exact physical_estimate w t h step A B (u N M A)

/-- At fixed volume the actual stationary path and the actual solutions of
the transport equations already give a uniform estimate for every endpoint. -/
theorem volume_estimate (N M : ℕ) [NeZero N] [NeZero M] :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ A B : Slice N M,
      (∀ i, geodesic (A i) (B i) ≤ R/64) →
      0 < kernelLimit a c spatialPotential A B ∧ 0 < parametrix r c a A B ∧
      |log (kernelLimit a c spatialPotential A B / parametrix r c a A B)| ≤
        D * (Fintype.card (SpatialEdge N M):ℝ) * a^4 := by
  obtain ⟨K,h,k⟩ := w.coefficients N M
  refine ⟨errorPrice K,errorPrice_pos h,?_⟩
  filter_upwards [t.small_steps K] with a step
  exact fun A B => physical_estimate w t h step A B (k A)

omit w t

theorem finite_tori :
    ∃ r S R c : ℝ, MicroEuler.Slab r S c ∧ TimeWindow c R S physicalDrift ∧
      ∀ (N M : ℕ) [NeZero N] [NeZero M], ∃ D : ℝ, 0 < D ∧
      ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ A B : Slice N M,
        (∀ i, geodesic (A i) (B i) ≤ R/64) →
        0 < kernelLimit a c spatialPotential A B ∧ 0 < parametrix r c a A B ∧
        |log (kernelLimit a c spatialPotential A B / parametrix r c a A B)| ≤
          D * (Fintype.card (SpatialEdge N M):ℝ) * a^4 := by
  obtain ⟨r,S,R,c,h,p⟩ := window_exists
  exact ⟨r,S,R,c,h,p,fun N M _ _ => volume_estimate h p N M⟩

end Barrier

end KSVacuum.Physical.PW.Micro
