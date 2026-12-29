import KSVacuum.RegularActionRange
import KSVacuum.RootedJetGridBothRanges

/-!
# Weak and compact families with a common Wilson exponent, budget and initial list
-/

noncomputable section
open Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace ENNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series TreeChart.RegularAction
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms
open Finset Real
variable {X Y n i : ℕ} [NeZero X] [NeZero Y] {c B β α A C ρ : ℝ}
  {U V : GridLevel X Y c B β} (t : GridRun X Y c B β n)
  {G : Entries} {z : ℕ → ℝ}
variable {W : Finset (Σ k : ℕ, Window k)} {τ D : ℝ}

def AllMoments (W : Finset (Σ k : ℕ, Window k)) (B β τ D α A ρ b y : ℝ) : Prop :=
  ∀ {X Y n : ℕ} [NeZero X] [NeZero Y] {c : ℝ} (t : GridRun X Y c B β n), 0 < n →
    t.Uses W → ∀ z, t.Spacings z → 0 < z 0 → z n ≤ b → (t.level n).Length (z n) y →
    ∀ G, (t.level 0).Invariant G → Series.Admissible G τ D → t.WithMoments G α A ρ z

theorem moments_of_all {b y x : ℝ} (p : 0 < α)
    (r : AllRuns W B β τ D α A ρ b y) (e : MomentRange α A B β ρ x) (h : b ≤ x) :
    AllMoments W B β τ D α A ρ b y := by
  intro X Y n _ _ c t d u z s f a l G inv adm
  exact (r t u z s f a l G inv adm).withMoments p d f e (a.trans h)

theorem uniform_moments (q : WindowRatios W B β) (v : 0 < B) (m : 0 < β)
    (r : 0 < τ) (D : ℝ) :
    ∃ α A, 0 < α ∧ α ≤ τ ∧ 0 ≤ A ∧
      ∀ ρ, 0 < ρ → ∀ δ, 0 < δ →
        Weak.small (fun b => AllMoments W B β τ D α A ρ b δ) ∧
        Weak.small (fun x => AllMoments W B β τ D α A ρ (x / (Weak.R x)^2) (δ*x)) := by
  obtain ⟨α,A,p,l,a,h⟩ := both_ranges q v m r D
  refine ⟨α,A,p,l,a,?_⟩
  intro ρ hρ δ hδ
  obtain ⟨e,f⟩ := h ρ hρ δ hδ
  have u := moment_range (α := α) (A := A) (β := β) hρ v
  constructor
  · exact (e.and u).mono fun _ _ _ z => moments_of_all p z.1 z.2 le_rfl
  exact ((f.and u).and (Weak.log_large 0)).mono fun x hx _ z =>
    moments_of_all p z.1.1 z.1.2 (spacing_le_size x ((le_max_left ..).trans z.2) hx)

end KSVacuum.Haar.Forest.Rect.Mesh
