import KSVacuum.EllipticCoverWeighted

/-!
# Feasibility and uniformly weighted boundary fields on the cover
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace Exhaustion

open Fin.CommRing
variable {B c α R : ℝ} {z x y t : ℤ} {a i₀ : Fin 3} {σ : ℕ → ℕ}
variable [NeZero b] (s r : Pattern n) (hb : 0 < b) (hc : 0 < c) (e : scale c ≤ B) (a : Fin 3)
variable {D : Pair} (q : Tendsto σ atTop atTop)
  (h : Tendsto (sequence s r hb hc e a ∘ σ) atTop (𝓝 D))
  (s₀ : s.p 0 = 0) (r₀ : r.p 0 = 0)

/-- Boundary data extracted along one common subsequence for the given pulse. -/
structure Limit (s r : Pattern n) (hb : 0 < b) (hc : 0 < c) (e : scale c ≤ B) (a : Fin 3)
    (D : Pair) : Prop where
  approximation : ∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (sequence s r hb hc e a ∘ σ) atTop (𝓝 D)
  constraint : read (s.axis hb) (r.axis hb) (potential D) = unitAt a
  fieldBound : Windows B (spatialExponent B / (b*n:ℕ)) (potential D)
  multiplierBound : Windows B (spatialExponent B) (multiplier D)
  fieldSum : Summable (potential D)
  multiplierSum : Summable (multiplier D)

include s₀ r₀ in
theorem padded_limit : ∃ D, Limit s r hb hc e a D := by
  obtain ⟨D,σ,t,h⟩ := extract s r hb hc e a
  have q := t.tendsto_atTop
  exact ⟨D,⟨σ,t,h⟩,feasible s r hb hc e a q h,fine_windows s r hb hc e a q h s₀ r₀,
    coarse_windows s r hb hc e a q h,potential_sum s r hb hc e a q h s₀ r₀,
    multiplier_sum s r hb hc e a q h⟩

theorem centered_limit (x y : ℤ) :
    ∃ D, Limit (center s x) (center r y) hb hc e a D :=
  padded_limit _ _ hb hc e a (centered s x) (centered r y)

variable {s r hb hc e a}

theorem Limit.weighted_bounds (w : Limit s r hb hc e a D) :
    let β := spatialExponent B
    let fine := weighted B (β/(b*n:ℕ)) (potential D)
    let coarse := weighted B β (multiplier D)
    Summable fine ∧ Summable coarse ∧ (∑' z, fine z) ≤ totalBound B ∧
      (∑' z, coarse z) ≤ totalBound B :=
  ⟨w.fieldBound.summable,w.multiplierBound.summable,w.fieldBound.bound,w.multiplierBound.bound⟩

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
