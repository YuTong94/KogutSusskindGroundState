import KSVacuum.RootedJetAliases
import KSVacuum.RootedJetSharpRows

/-!
# Entrywise exponential estimates for the periodic circulation matrices
-/

noncomputable section
open Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace ENNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas TreeChart TreeChart.Series Linearized Real Finset
open Uneven.Slab.Elliptic.Exhaustion hiding origin project
open Energy.Flow
variable {N M T N' M' T' n m l n' m' l' k : ℕ}
  {P : Mesh k N M T n m l} {Q : Mesh k N' M' T' n' m' l'}
  [NeZero N] [NeZero M] [NeZero T] [NeZero N'] [NeZero M'] [NeZero T']
  [NeZero n] [NeZero m] [NeZero l] [NeZero n'] [NeZero m'] [NeZero l']
  {L : (Edge n m l → Color) →ₗ[ℝ] (Edge N M T → ℍ)}
  {L' : (Edge n' m' l' → Color) →ₗ[ℝ] (Edge N' M' T' → ℍ)}
  (h : ParentTiling N M T N' M' T') (u : ParentTiling n m l n' m' l')
variable {R S : ℕ} (v x : Energy.Lattice) (i a : Series.Slot)
  (fit : FitsWindow n m l R) (r : R ≤ S) (t : slotDistance v a ≤ R)
  {μ : ℝ} (p : 0 ≤ μ)
variable {β E : ℝ} (q : μ ≤ β/2/2/2)
  {φ : Vert N' M' T' → Vert n' m' l'}
  (c : φ (project N' M' T' x) = project n' m' l' v)
  (z : ∀ Z, Linearized.Skew (L Z))
  (g : CurlBound k β E φ L') (copy : CopiesLift h u L L')

include fit r t p q c z g copy

omit [NeZero N] [NeZero M] [NeZero T] in
theorem CopiesLift.compare :
    |boxMatrix L R v x i a - boxMatrix L' S v x i a| ≤
      exp (-μ*R) * (exp (μ*slotDistance x i/k) *
        (Local.amplitude (rowBase E μ) k * (1+(slotDistance x i:ℝ))^2)) := by
  have d := u.direction_error v a fit r t p
  rw [← c] at d
  have y := g.reading p q (exp_pos _).le x i d
  change |readSlot N' M' T' x i (L' (u.angles (boxDirection n m l R v a) -
    boxDirection n' m' l' S v a))| ≤ _ at y
  rw [map_sub,map_sub,copy,h.reading x i _ (z _)] at y
  exact y

end KSVacuum.Haar.Forest.Rect.Mesh
