import KSVacuum.RootedJetGridRanges
import KSVacuum.RootedJetGridUniform

/-!
# Uniform iteration from the two terminal lower bounds in the history argument
-/

noncomputable section
open Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace ENNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms
variable {X Y : ℕ} [NeZero X] [NeZero Y] {c B β α A C μ : ℝ}
variable {n i j l : ℕ} (t : GridRun X Y c B β n)
open Finset
open Linearized
variable {W : Finset (Σ k : ℕ, Window k)} {ρ τ H : ℝ}
  {U V : GridLevel X Y c B β} (h : GridMove U V)
variable {D b : ℝ} {z : ℕ → ℝ} {G : Entries}
  (u : t.Uses W) (s : t.Spacings z) (p : 0 < z 0) (e : z n ≤ b)
attribute [local irreducible] physicalRate physicalCharge depthAt flatExponent uniformCap
open Real Hessian.Cover
variable {δ L x : ℝ} (a : 0 < δ) (d : 0 < L)

def AllRuns (W : Finset (Σ k : ℕ, Window k)) (B β τ D α A ρ : ℝ) (b y : ℝ) : Prop :=
  ∀ {X Y n : ℕ} [NeZero X] [NeZero Y] {c : ℝ} (t : GridRun X Y c B β n),
    t.Uses W → ∀ z, t.Spacings z → 0 < z 0 → z n ≤ b → (t.level n).Length (z n) y →
      ∀ G, (t.level 0).Invariant G → Series.Admissible G τ D → t.Iterates G α A ρ z

theorem both_ranges (q : WindowRatios W B β) (v : 0 < B) (m : 0 < β)
    (r : 0 < τ) (D : ℝ) :
    ∃ α A, 0 < α ∧ α ≤ τ ∧ 0 ≤ A ∧
      ∀ ρ, 0 < ρ → ∀ δ, 0 < δ →
        Weak.small (fun b => AllRuns W B β τ D α A ρ b δ) ∧
        Weak.small (fun x => AllRuns W B β τ D α A ρ (x / (Weak.R x)^2) (δ*x)) := by
  obtain ⟨α,A,p,l,a,h⟩ := uniform_iteration q v m r D
  refine ⟨α,A,p,l,a,?_⟩
  intro ρ hρ δ hδ
  have d := periodFactor_pos (W := W) (α := α) (A := A) (B := B) (β := β)
  constructor
  · apply ((h ρ hρ).and (fixed_periods W hδ d)).mono
    intro b _ _ v X Y n _ _ c t u z s f g e G inv t₀
    exact v.1 t u z s f g (t.fixed u s f hδ d v.2 g e) G inv t₀
  · apply (((h ρ hρ).and (shrinking_periods W hδ d)).and (Weak.log_large 0)).mono
    intro x hx _ v X Y n _ _ c t u z s f g e G inv t₀
    have b := spacing_le_size x ((le_max_left ..).trans v.2) hx
    exact v.1.1 t u z s f (g.trans b) (t.shrinking u s f hδ d v.1.2 hx g e) G inv t₀

end KSVacuum.Haar.Forest.Rect.Mesh
