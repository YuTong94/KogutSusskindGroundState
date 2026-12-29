import KSVacuum.CoverKernelRectBounds
import KSVacuum.RegularActionRange
import KSVacuum.RegularUpperTailKernel

/-!
# One spacing range for restricted moments and short failures on reflected rectangles
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms

namespace RectPlan
variable {c B β : ℝ}
variable {τ D α A ρ H L b y z : ℝ} {R : ℕ} {G : Entries}
  {W : Finset (Σ k : ℕ, Window k)}

/-- Common input bounds for all rectangular runs, including the reflected
periods selected after the microscopic torus has been fixed. -/
structure Budget (W : Finset (Σ k : ℕ, Window k)) (R : ℕ)
    (B β τ D α A ρ c H L b y : ℝ) : Prop where
  runs : AllRuns W B β τ D α A ρ b y
  moments : MomentRange α A B β ρ b
  many : ManyRange W R α A B β ρ c H L b

theorem ranges (q : WindowRatios W B β) (r₀ : Elliptic.Rate B β)
    (hc : 0 < c) (t : 0 < τ) (D : ℝ) :
    ∃ α A, 0 < α ∧ α ≤ τ ∧ 0 ≤ A ∧
      ∀ (R : ℕ) (H L ρ : ℝ), 0 < ρ → ∀ δ, 0 < δ →
        Weak.small (fun b => Budget W R B β τ D α A ρ c H L b δ) ∧
        Weak.small (fun x => Budget W R B β τ D α A ρ c H L (x / (Weak.R x)^2) (δ*x)) := by
  obtain ⟨α,A,p,d,k,h⟩ := both_ranges q r₀.positive r₀.pos t D
  refine ⟨α,A,p,d,k,?_⟩
  intro R H L ρ pρ δ v
  obtain ⟨u,w⟩ := h ρ pρ δ v
  have l := moment_range (α := α) (A := A) (β := β) pρ r₀.positive
  have f := many_range (α := α) (A := A) (β := β) (H := H) (L := L)
    W R pρ hc r₀.positive
  constructor
  · exact (u.and (l.and f)).mono fun _ _ _ s => ⟨s.1,s.2.1,s.2.2⟩
  apply ((w.and (l.and f)).and (Weak.log_large 0)).mono
  intro x hx _ s
  have a := spacing_le_size x ((le_max_left ..).trans s.2) hx
  exact ⟨s.1.1,fun _ t e => s.1.2.1 _ t (e.trans a),fun _ t e => s.1.2.2 _ t (e.trans a)⟩

end RectPlan

end KSVacuum.Haar.Forest.Rect.Mesh
