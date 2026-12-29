import KSVacuum.CoverKernelRectShrinking

/-!
# The two pressure ranges with one common choice of microscopic list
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

variable (p : 0 < α) (hρ : 0 < ρ) (g : 200 ≤ R) (large : 100 ≤ m)
include hc sf r₀ small p hρ g large

theorem brackets (v : 0 ≤ U) (y₀ : 0 < y)
    (d : Weak.small (fun b => Budget (standardWindows m hm) R B β τ D α A ρ c H L b y) ∧
      Weak.small (fun x => Budget (standardWindows m hm) R B β τ D α A ρ c H L
        (x/Weak.R x^2) (y*x))) :
    Weak.small (fun a => Budget (standardWindows m hm) R B β τ D α A ρ c H L a y ∧
      ∀ z, Seed B β τ D ρ c z H L y → m*z ≤ a →
        Bracket (manyRate (standardWindows m hm) R ρ c B) y U z c a) ∧
    Weak.small (fun x => Budget (standardWindows m hm) R B β τ D α A ρ c H L
      (x/Weak.R x^2) (y*x) ∧
      ∀ z, Seed B β τ D ρ c z H L (y*x) → m*z ≤ x/Weak.R x^2 →
        ∀ a, 0 < a → a ≤ x/Weak.R x^2 →
          Bracket (manyRate (standardWindows m hm) R ρ c B) (y*x) (U*x) z c a) := by
  constructor
  · obtain ⟨b,pb,sb,db⟩ := d.1.and
      (tail_ready (manyRate (standardWindows m hm) R ρ c B) ((2*U)^3))
    let y' := min b (y/8)
    have z' : 0 < y' := by unfold y'; positivity
    obtain ⟨q,h⟩ := db y' z' (min_le_left ..)
    have l : 32*y' ≤ 4*y := by linarith only [show y' ≤ y/8 from min_le_right ..]
    have w : Weak.small (fun a => a ≤ y') :=
      ⟨y',z',(min_le_left ..).trans_lt sb,fun _ _ f => f⟩
    apply ((d.1.and w).and (bracket_compact hc sf r₀ small p hρ g large v l q h)).mono
    rintro a _ _ ⟨⟨u,w⟩,f⟩
    exact ⟨u,fun z s e => f z s (e.trans w)⟩
  have s := bracket_shrinking (τ := τ) (D := D) (A := A) (H := H) (L := L)
    hc sf r₀ small p hρ g large hm v y₀
  exact (d.2.and s).mono fun _ _ _ e => ⟨e.1,fun z => e.2 z e.1⟩

end RectPlan

end KSVacuum.Haar.Forest.Rect.Mesh
