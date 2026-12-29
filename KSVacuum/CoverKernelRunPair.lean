import KSVacuum.CoverKernelRunRoom

/-!
# Matching both clock periods to one physical blocking plan
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms

namespace RunPlan
variable {N q l m n j i : ℕ} {hm : 1 < m} {x z b : ℝ}
open Oscillator
variable {c : ℝ} (θ : Threshold) {r : ℕ}
variable {B β τ D α A ρ : ℝ} (hc : 0 < c) (sf : scale c ≤ B)
  (r₀ : Elliptic.Rate B β) (small : 2*β ≤ jointExponent B)

/-- One spatial prefix for both temporal samples of the spectral
comparison. The lattice period for the heat kernel, the physical
duration and the retained volume are given explicitly. -/
def ClockPair (hm : 1 < m) (N q : ℕ) [NeZero N] (x b τ D α A ρ : ℝ) : Prop :=
  ∃ j < Plan.levels m N,
    (Plan.manuscript m hm N).2.factor q = firstPitch m N * m^j ∧
    spacing m (firstPitch m N) (x/N) (j+1) = b ∧
    ∀ r : ℕ, 0 < r → r ≤ 2 →
      ∃ a : RunPlan N q (roundedCount θ c b x r) m (firstPitch m N) j,
        let t := a.run hc sf r₀ small
        (t.level 0).T = roundedCount θ c b x r * (Plan.manuscript m hm N).2.factor q ∧
        duration j (roundedCount θ c b x r) c (spacing m (firstPitch m N) (x/N)) =
          x * (r * θ.rounded (c*b/x)) ∧
        (t.level (j+1)).sites ≤ (2*(θ.T+1)*m^3/c) * Weak.R x^6 ∧
        ∀ G, (t.level 0).Invariant G → Series.Admissible G τ D →
          a.Canonical hc sf r₀ small α A ρ G (spacing m (firstPitch m N) (x/N))

theorem clock_pair [NeZero N] (g : Weak.GridAt m hm N x b q)
    (h : Families m B β τ D α A ρ (x/Weak.R x^2) (buffer c*x))
    (large : 100 ≤ m) (hx : 0 < x) (hr : 8 < Weak.R x)
    (size : (m:ℝ)^2*Weak.R x^2 ≤ N) (w : 32*c ≤ Weak.R x^2) :
    ClockPair θ hc sf r₀ small hm N q x b τ D α A ρ := by
  have q₀ := (Plan.manuscript m hm N).2.positive_input g.cut.mem
  have q₂ := (show 2 ∣ 32 by decide).trans g.cut.multiple
  obtain ⟨j,hj,u,f,e⟩ := of_grid g large hr size q₀ q₂
  refine ⟨j,hj,f,e,?_⟩
  intro r p high
  let a := u.with_time θ hc hx g.cut.pos p
  have d := weak_width a hc hx (by rw [duration,e]; exact long_time θ hc hx g.cut.pos p)
  refine ⟨a,?_,?_,?_,?_⟩
  · rw [(a.initial_counts hc sf r₀ small).2.2.1,f,mul_assoc]
  · rw [duration,e]
    exact rounded_time θ hx c b r
  · apply a.site_bound θ hc sf r₀ small g hx w
    exact (Nat.mul_le_mul_left _ high).trans_eq (mul_comm _ _)
  exact h hc sf r₀ small a (x/N) (by have := NeZero.pos N; positivity)
    (e.trans_le g.cut.le) d.1 d.2

end RunPlan

end KSVacuum.Haar.Forest.Rect.Mesh
