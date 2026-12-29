import KSVacuum.CoverKernelRectOscillation

/-!
# Pressure oscillation at fixed and shrinking physical lengths
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms

namespace RectPlan
open RunPlan MicroSlice MicroSlice.Tile

variable {m j q : ℕ}
variable {c B β : ℝ} (hc : 0 < c) (sf : scale c ≤ B)
  (r₀ : Elliptic.Rate B β) (small : 2*β ≤ jointExponent B)
variable {τ D α A ρ H L b y z : ℝ} {R : ℕ} {G : Entries}
  {W : Finset (Σ k : ℕ, Window k)}
variable {U U₀ : ℝ} {hm : 0 < m}

variable (t : RunPlan.Reflects m hc sf r₀ small)
  (d : Budget (standardWindows m hm) R B β τ D α A ρ c H L b y)
  (seed : Seed B β τ D ρ c z H L y)
  (h : TailReady (manyRate (standardWindows m hm) R ρ c B) ((2*U₀)^3) b)
  (p : 0 < α) (hρ : 0 < ρ) (g : 200 ≤ R) (big : U ≤ U₀)
include t d seed h p hρ g big
variable (large : 100 ≤ m) (v : 0 ≤ U) (l : 32*b ≤ 4*y) (e : m*z ≤ b)
include large v l e

theorem pressure_compact :
    (Band.periods (4*y) U z z).Oscillates z c
      (2 * compactPrice (pressureBudget (standardWindows m hm) α A B β ρ H) c m b) := by
  obtain ⟨G,S,a⟩ := Seed.cubes hc sf r₀ small t d seed h p hρ g big
  obtain ⟨j,f,w⟩ := pressure_spacing large seed.pos e
  have q : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have u := (mul_pos q seed.pos).trans_le e
  intro _ _ _ _ _ _ _ _ _ _ _ _ i i'
  exact (a.oscillates_at hc sf r₀ small large seed.pos seed.bound v w l i i').trans
    (mul_le_mul_of_nonneg_left (Mesh.pressure_compact pressureBudget_pos.le hc q u f) zero_le_two)

theorem pressure_shrinking {x : ℝ} (px : 0 < x) (rx : 1 ≤ Weak.R x)
    (bx : b = x / Weak.R x ^ 2) :
    (Band.periods (4*y) U z z).Oscillates z c
      (2 * (shrinkingPrice (pressureBudget (standardWindows m hm) α A B β ρ H) c m *
        Weak.R x ^ 7 / x^3)) := by
  obtain ⟨G,S,a⟩ := Seed.cubes hc sf r₀ small t d seed h p hρ g big
  obtain ⟨j,f,w⟩ := pressure_spacing large seed.pos e
  have q : (0:ℝ) < m := Nat.cast_pos.mpr hm
  rw [bx] at f
  intro _ _ _ _ _ _ _ _ _ _ _ _ i i'
  exact (a.oscillates_at hc sf r₀ small large seed.pos seed.bound v w l i i').trans
    (mul_le_mul_of_nonneg_left (Mesh.pressure_shrinking pressureBudget_pos.le hc q px rx f)
      zero_le_two)

end RectPlan

end KSVacuum.Haar.Forest.Rect.Mesh
