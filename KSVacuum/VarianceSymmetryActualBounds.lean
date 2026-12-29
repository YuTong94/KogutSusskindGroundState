import KSVacuum.VarianceSymmetryGridActual
import KSVacuum.VarianceSymmetryCompact
import KSVacuum.VarianceSymmetrySlots

/-!
# Physical bounds on the lifted finite Taylor coefficients independently of period size
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas StarBlock Atlas.ArrayChart
open TreeChart TreeChart.Series Hessian.Coordinates
open Uneven.Slab.Elliptic.Exhaustion.Energy.Flow
open Perturbed.Variance
variable {k n m l N M T : ℕ}
variable (P : Mesh k N M T n m l)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
variable (H : Vert n m l → GroupQ) (V : Edge n m l → GroupQ) (w : Window k)
variable {d : ℕ} {g f : Uneven.AxisMap d} {c α γ J A : ℝ}
  {D : Responses g f c} {G : Entries} (s₀ : Series.Admissible G α A) (p : 0 < α)
  (lγ : 0 < γ) (t : ClassicalSymmetry G) (s₁ : LowerSymmetry G)
variable {B β : ℝ} {X Y : ℕ} (q₁ : g.Repeats N X) (q₂ : f.Repeats M Y)
  (grid : CompleteGrid g f c B β) (hc : 0 < c)
  (cells : Assignment D γ J (8192*B)) (bB : 0 < B)
variable {δ : ℝ} (b₀ : Curvature V δ)
  (size : FitsWindow n m l (depthAt w α A γ J B))
  (small : δ ≤ curvatureLimit w α A γ J B)

attribute [local irreducible] totalCost supplementCost forceLimit tolerance

attribute [local irreducible] childPrice parentPrice higherPrice chartRadius
attribute [local irreducible] classicalRootCost childChangeCost parentProfilePrice
attribute [local irreducible] parentExteriorRate parentExteriorCost

def rootJetRate (w : Window k) (α A γ J B : ℝ) :=
  min (min α (min γ (influenceRate w α A γ J B))) (parentExteriorRate w α A γ J B)

def rootJetExterior (w : Window k) (α A γ J B : ℝ) :=
  exteriorPrice (classicalRootCost w α A γ J B) (parentExteriorCost w α A γ J B)

def rootJetPrice (w : Window k) (α A γ J B : ℝ) :=
  groupedPrice (parentPrice w α A γ J B) (parentProfilePrice w α A γ J B)

def rootJetBudget (w : Window k) (α A γ J B : ℝ) :=
  tensorPrice k (chartRadius w α A γ J B/2) (curvatureLimit w α A γ J B/2)
      (rootJetRate w α A γ J B) (rootJetExterior w α A γ J B) (rootJetPrice w α A γ J B)

include s₀ p lγ t q₁ q₂ grid hc cells bB size

theorem physical_bounds :
    P.ParentBounds w α A γ J B D G (chartRadius w α A γ J B/2) (curvatureLimit w α A γ J B/2)
      (rootJetRate w α A γ J B) (rootJetExterior w α A γ J B) (rootJetPrice w α A γ J B) := by
  have u := lt_min p (lt_min lγ (P.rate_positive w s₀ p lγ cells bB))
  have v := P.parentExteriorRate_pos w s₀ p lγ t q₁ q₂ grid hc cells bB size
  refine P.parentBounds_of_profiles w s₀ p lγ t q₁ q₂ grid hc cells bB size u v
    (P.classical_root_exterior w s₀ p lγ t q₁ q₂ grid hc cells bB size) ?_ ?_
  · exact fun i hi => P.parentCoefficient_exterior w s₀ p lγ t q₁ q₂ grid hc cells bB size (o := i) hi
  intro i hi x Z hZ
  exact P.parentProfile_cost x 1 w s₀ p lγ t q₁ q₂ grid hc cells bB (trivial n m l) size
    (half_pos (curvatureLimit_pos bB w α A γ J)).le hZ hi

include s₁ in
theorem physical_rescaled {L : ℕ} (fit : FitsWindow n m l L) :
    BoundedEntries (P.rescaledJets w α A γ J B D G L) (tensorRate (rootJetRate w α A γ J B))
      (rootJetBudget w α A γ J B) := by
  obtain ⟨a,b⟩ := P.rescaledJets_symmetry w s₀ p lγ t s₁ q₁ q₂ grid hc cells bB size L
  exact ⟨P.rescaledJets_admissible w L (P.physical_bounds w s₀ p lγ t q₁ q₂ grid hc cells bB size) fit,
    a,b,P.rescaledJets_slots w s₀ p lγ t q₁ q₂ grid hc cells bB size L⟩

end KSVacuum.Haar.Forest.Rect.Mesh
