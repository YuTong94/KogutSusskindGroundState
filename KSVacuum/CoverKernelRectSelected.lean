import KSVacuum.CoverKernelRectVolume
import KSVacuum.CoverKernelRectZero

/-!
# Short failure for the sampled law on every admissible reflected rectangle
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms

variable {X Y q r l m n j i : ℕ}

namespace RectPlan

open RunPlan MicroSlice MicroSlice.Tile Physical.PW.Micro

variable (a : RectPlan X Y q r l m n j)
variable [NeZero X] [NeZero Y] {c B β : ℝ} (hc : 0 < c) (sf : scale c ≤ B)
  (r₀ : Elliptic.Rate B β) (small : 2*β ≤ jointExponent B)
variable {τ D α A ρ H L b y z : ℝ} {R : ℕ} {G : Entries}
  {W : Finset (Σ k : ℕ, Window k)}
variable [NeZero (l*n*m^j)] {U : ℝ}

theorem reflected_short (d : Budget (standardWindows m a.m_pos) R B β τ D α A ρ c H L b y)
    (p : 0 < α) (seed : Seed B β τ D ρ c z H L y) (e : spacing m n z (j+1) ≤ b)
    (hρ : 0 < ρ)
    (cx : Band (2*y) U (spacing m n z (j+1)) z X)
    (cy : Band (2*y) U (spacing m n z (j+1)) z Y)
    (ct : Band (2*y) U (spacing m n z (j+1)) z (l*n*m^j)) :
    (a.run hc sf r₀ small).ShortFailure (sampleLaw X Y (l*n*m^j) z c)
      (spacing m n z) ρ (manyRate (standardWindows m a.m_pos) R ρ c B) R := by
  have hz := seed.pos
  have k := MicroSlice.Tile.Local.spacing_positive a.m_pos a.n_pos hz (j+1)
  have x₀ := (le_add_of_nonneg_right k.le).trans cx.1
  have y₀ := (le_add_of_nonneg_right k.le).trans cy.1
  have t₀ := (le_add_of_nonneg_right k.le).trans ct.1
  have u : y ≤ ((l*n*m^j:ℕ):ℝ)*z := by
    have w : 0 ≤ ((l*n*m^j:ℕ):ℝ)*z := by positivity
    linarith only [t₀,w]
  obtain ⟨G,S,g,f⟩ := seed.start
  obtain ⟨inv,h,offset⟩ := f X Y (l*n*m^j) hc sf r₀ small x₀ y₀ t₀
  exact a.short hc sf r₀ small d p hz e x₀ y₀ u inv g (controlled_kernel hz hc seed.bound)
    (spatial_continuous hz hc seed.bound).measurable seed.nonneg h offset hρ

end RectPlan

end KSVacuum.Haar.Forest.Rect.Mesh
