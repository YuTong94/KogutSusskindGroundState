import KSVacuum.CoverKernelRectBrackets

/-!
# Joint microscopic and pressure conditions before the unequal-grid tail estimate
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

structure Ready (m R : ℕ) (hm : 0 < m) (B β τ D α A ρ c H L b y U : ℝ) : Prop where
  budget : Budget (standardWindows m hm) R B β τ D α A ρ c H L b y
  seed : ∀ z, 0 < z → m*z ≤ b → Seed B β τ D ρ c z H L y
  bracket : ∀ z, 0 < z → m*z ≤ b → ∀ a, 0 < a → a ≤ b →
    Bracket (manyRate (standardWindows m hm) R ρ c B) y U z c a

theorem Bracket.smaller {δ a : ℝ} (s : Bracket δ y U z c b)
    (p : 0 < δ) (q : 0 ≤ U) (v : 0 < a) (e : a ≤ b) : Bracket δ y U z c a := by
  obtain ⟨E,t,l,w⟩ := s
  exact ⟨E,t,l,w.smaller p (pow_nonneg q 3) v e⟩

theorem below (p : 0 < m) (q : 0 < z) (g : m*z ≤ b) : z ≤ b := by
  have l : (1:ℝ) ≤ m := by exact_mod_cast p
  exact (le_mul_of_one_le_left q.le l).trans g

variable (p : 0 < α) (hρ : 0 < ρ) (g : 200 ≤ R) (large : 100 ≤ m)
include hc sf r₀ small p hρ g large

theorem joint (v : 0 ≤ U) (y₀ : 0 < y)
    (d : Weak.small (fun b => Budget (standardWindows m hm) R B β τ D α A ρ c H L b y) ∧
      Weak.small (fun x => Budget (standardWindows m hm) R B β τ D α A ρ c H L
        (x/Weak.R x^2) (y*x)))
    (t : Weak.small (fun b => ∀ a, 0 < a → a ≤ b → Seed B β τ D ρ c a H L y) ∧
      Weak.small (fun x => ∀ a, 0 < a → a ≤ x/Weak.R x^2 → Seed B β τ D ρ c a H L (y*x))) :
    Weak.small (fun b => Ready m R hm B β τ D α A ρ c H L b y U) ∧
    Weak.small (fun x => Ready m R hm B β τ D α A ρ c H L (x/Weak.R x^2) (y*x) (U*x)) := by
  have e := brackets hc sf r₀ small p hρ g large v y₀ d
  have k := manyRate_pos (standardWindows m hm) R hρ hc r₀.positive
  constructor
  · apply (t.1.and e.1).mono
    rintro b _ _ ⟨seed,j,w⟩
    refine ⟨j,fun z hz l => seed z hz (below hm hz l),?_⟩
    exact fun z hz l _ ha u => (w z (seed z hz (below hm hz l)) l).smaller k v ha u
  apply (t.2.and e.2).mono
  rintro x _ _ ⟨seed,j,w⟩
  exact ⟨j,fun z hz l => seed z hz (below hm hz l),
    fun z hz l => w z (seed z hz (below hm hz l)) l⟩

end RectPlan

end KSVacuum.Haar.Forest.Rect.Mesh
