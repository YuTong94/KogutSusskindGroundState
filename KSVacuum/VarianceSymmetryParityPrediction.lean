import KSVacuum.VarianceSymmetryVerifiedCover
import KSVacuum.VarianceSymmetryParityAction

/-!
# The arithmetic mean gives a single prediction for both parity logarithms
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas StarBlock Atlas.ArrayChart TreeChart TreeChart.Series
open Linearized Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms
variable {k : ℕ} (w : Window k) {α A B β μ ρ R Q : ℝ}
  (p : 0 < α) (bB : 0 < B) (hρ : 0 < ρ) (ratio₀ : RatioOK k (ratePrice B β))
  (hR : 0 < R) (hμ : 0 < μ) (m₀ : μ ≤ rateOf β)

attribute [local irreducible] totalCost supplementCost forceLimit tolerance curvatureLimit
attribute [local irreducible] stepConstant stepExponent stepInverse stepJacobian

theorem parity_log_error {x y u v S E : ℝ} (a : |x-(S-u)| ≤ E) (b : |y-(S-u)| ≤ E)
    (c : |x-(S-v)| ≤ E) :
    |x-(S-(u+v)/2)| ≤ 2*E ∧ |y-(S-(u+v)/2)| ≤ 2*E := by
  simp only [abs_le] at a b c ⊢
  constructor <;> constructor <;> linarith

variable {n m l N M T d r X Y : ℕ} (P : Mesh k N M T n m l)
  [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
  {g f : AxisMap d} {g₁ f₁ : AxisMap r} {c η C S W z : ℝ}
  {D : Responses g f c} {D₁ : Responses g₁ f₁ c} {G F : Entries}
  (V : Edge n m l → GroupQ)

theorem parity_prediction
    (q₁ : g₁.Repeats n X) (q₂ : f₁.Repeats m Y) (grid : CompleteGrid g₁ f₁ c B β)
    (hc : 0 < c) (pη : 0 < η) (a : RepeatingOutputs n m l F)
    (h : P.CoverPrediction w α A B β ρ z D D₁ G V F S η C W)
    (h' : P.CoverPrediction w α A B β ρ z D D₁ G (nextLayer 1 V) F S η C W)
    (same : P.restrictedMass w (activity D G z) (chord (threshold ρ z)) (nextLayer 1 V) =
      P.restrictedMass w (activity D G z) (chord (threshold ρ z)) V) :
    P.CoverPrediction w α A B β ρ z D D₁ G V (parityMean F) S η C (2*W) := by
  obtain ⟨t,b,u,v,q,h₁,h₂⟩ := h
  obtain ⟨_,_,_,_,_,h₃,_⟩ := h'
  rw [same] at h₃
  refine ⟨t,b.parity,u,v,q,?_⟩
  have i := parity_action V q₁ q₂ grid hc b.admissible pη a D₁ (k*z)
  rw [i,mul_assoc 2 W,mul_assoc 2]
  exact parity_log_error h₁ h₂ h₃

def parityEntries (w : Window k) (α A γ J B : ℝ) (D : Responses g f c) (G : Entries) :=
  parityMean (P.coverEntries w α A γ J B D G)

end KSVacuum.Haar.Forest.Rect.Mesh
