import KSVacuum.CoverKernelRectSeed
import KSVacuum.CoverKernelRectBand
import KSVacuum.RegularUpperTailTorus

/-!
# Short failure on the initial torus with no blocking steps
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms

namespace RectPlan

open RunPlan MicroSlice MicroSlice.Tile Physical.PW.Micro

variable (X Y T : ℕ) [NeZero X] [NeZero Y] [NeZero T]
variable {c B β : ℝ} (hc : 0 < c) (sf : scale c ≤ B)
  (r₀ : Elliptic.Rate B β) (small : 2*β ≤ jointExponent B)
variable {τ D α A ρ H L b y z : ℝ} {R : ℕ} {G : Entries}
  {W : Finset (Σ k : ℕ, Window k)}
variable {m n : ℕ} {U : ℝ}

theorem zero_short (d : Budget W R B β τ D α A ρ c H L b y)
    (p : 0 < α) (seed : Seed B β τ D ρ c z H L y) (e : z ≤ b) (hρ : 0 < ρ)
    (cx : Band (2*y) U z z X) (cy : Band (2*y) U z z Y) (ct : Band (2*y) U z z T) :
    (zero X Y T hc sf r₀ small).ShortFailure (sampleLaw X Y T z c)
      (spacing m n z) ρ (manyRate W R ρ c B) R := by
  let t := zero X Y T hc sf r₀ small
  have hz := seed.pos
  obtain ⟨G,S,g,f⟩ := seed.start
  obtain ⟨inv,h,offset⟩ := f X Y T hc sf r₀ small
    (by linarith only [hz,cx.1]) (by linarith only [hz,cy.1]) (by linarith only [hz,ct.1])
  have w : t.Uses W := fun i b => (Nat.not_lt_zero i b).elim
  have s : t.Spacings (spacing m n z) := fun i b => (Nat.not_lt_zero i b).elim
  have l : (t.level 0).Length z y := by
    change y ≤ X*z ∧ y ≤ Y*z ∧ y ≤ T*z
    exact ⟨by linarith only [hz,cx.1,mul_nonneg (Nat.cast_nonneg (α := ℝ) X) hz.le],
      by linarith only [hz,cy.1,mul_nonneg (Nat.cast_nonneg (α := ℝ) Y) hz.le],
      by linarith only [hz,ct.1,mul_nonneg (Nat.cast_nonneg (α := ℝ) T) hz.le]⟩
  have u := d.runs t w _ s hz e l G inv g
  have a := (u.valid 0 le_rfl).2
  have v := d.moments _ hz e
  have o := base_trace X Y T hc sf r₀ small
  have r := GridLevel.InitialEstimate.microscopic (controlled_kernel hz hc seed.bound) hz hc
    h (spatial_continuous hz hc seed.bound).measurable p v.1 a o.positive o.assignment
    v.2.1 seed.nonneg offset
  rw [← base_law hc sf r₀ small X Y T z]
  exact t.short_initial (α := α) (A := A) (H := H) (L := L) hz hρ hc (fun _ u w => d.many _ u (w.trans e)) r

end RectPlan

end KSVacuum.Haar.Forest.Rect.Mesh
