import KSVacuum.VarianceRootLabelledRaw
import KSVacuum.VarianceRootLabelledHessian
import KSVacuum.VarianceRootLabelledPull

/-!
# A uniform mixed input bound at any rate below the prescribed flat gap
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas
variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (x : Vert N M T) (v : Vert n m l)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
open Hessian Cube.Matrix Finset
open StarBlock Atlas.ArrayChart
variable (H : Vert n m l → GroupQ) (V : Edge n m l → GroupQ) (U : Edge N M T → GroupQ)
  (s : P.Star) (e : P.Residual) (j : Fin 6)
  (w : Window k) (y : P.Residual → Color)
open TreeChart TreeChart.Series Hessian.Coordinates Metric
open Uneven.Slab.Elliptic.Exhaustion.Energy.Flow
variable {d : ℕ} {g f : Uneven.AxisMap d} {c α γ J K σ A : ℝ}
  {D : Responses g f c} {G : Entries} (s₀ : Series.Admissible G α A) (p : 0 < α)
  (a₀ : Assignment D γ J K) (lγ : 0 < γ) (t : ClassicalSymmetry G) (b : Curvature V w.parent)
  (u : P.Scalar → ℝ)
variable (hσ : |σ| ≤ 1) {L R ε : ℝ}
  (T₀ : P.Scalar → Vert n m l → GroupQ) (e₀ : 0 ≤ ε)
variable {B β z E : ℝ} {X Y : ℕ} (q₁ : g.Repeats N X) (q₂ : f.Repeats M Y)
  (grid : CompleteGrid g f c B β) (hc : 0 < c)
  (cells : Assignment D γ J (8192*B)) (bB : 0 < B)
variable {δ : ℝ} (b₀ : Curvature V δ) (i : P.Scalar)
variable (size : FitsWindow n m l (depthAt w α A γ J B))
  (small : δ ≤ curvatureLimit w α A γ J B)

attribute [local irreducible] totalCost supplementCost forceLimit tolerance
open Real
open Perturbed.Variance
open Perturbed.Variance.Roots
variable {F : Entries} {o : ℕ}
open Jets
attribute [local irreducible] freeRadius curvatureLimit zLimit cubeRadius chargeWidth
variable {τ : ℝ} (slow : α ≤ flatExponent w γ J B) (pτ : 0 < τ) (margin₀ : τ < 6*α)

def flatInputPrice (w : Window k) (α A γ J B τ : ℝ) (r : ℕ) :=
  let θ := τ + (6*α-τ)/2
  pullJetPrice 8 (multiplicity k) 9 (θ-τ) (flatMorsePrice w α A γ J B θ (r+1))
    (greenPrice k B) (flatRawPrice w α A r) 3 r

theorem flatInput_nonneg (w : Window k) (α A γ J B τ : ℝ) (r : ℕ) :
    0 ≤ flatInputPrice w α A γ J B τ r := pullJet_nonneg ..

attribute [local irreducible] flatRawPrice flatMorsePrice greenPrice pullJetPrice

include s₀ p lγ cells bB size t q₁ q₂ grid hc slow pτ margin₀ in
theorem mixedInput_labelled (r o : ℕ) (j : P.BulkRoot) :
    Labelled (Grid.torus n m l) P.mixSite τ r (flatInputPrice w α A γ J B τ r)
      0 (P.location (P.bulkRootLabel j)) ∅ (mix (fun y =>
        P.bulkRootInputs w α A γ J B D G (shiftedParent 1 (bundleParent n m l y)) j o)) := by
  let θ := τ + (6*α-τ)/2
  have k₀ : τ < θ := by unfold θ; linarith
  have m₀ : θ < 6*α := by unfold θ; linarith
  have h := P.flat_morse w s₀ p lγ t q₁ q₂ grid hc cells bB size slow (pτ.trans k₀) m₀ (r+1)
  have eq : (fun a b : P.Scalar => Classical.propDecidable (a = b)) =
      (fun a b : P.Residual × Fin 3 => instDecidableEqProd a b) := Subsingleton.elim _ _
  rw [eq] at h
  have y := P.classical_well 1 w s₀ p lγ t (σ := 1) (by simp) q₁ q₂ grid hc cells bB
    (trivial n m l) size (curvatureLimit_pos bB w α A γ J).le
  have d : θ ≤ 16*α := by linarith
  exact h.pull_jet (W := fun x => P.rawTerm w G (shiftedParent 1 (bundleParent n m l x)))
    (τ := P.rawLabel) (r := o) pτ k₀ P.free_packed (parent_packed n m l)
    (fun _ _ => rfl) (fun a => (P.mixedRaw_labelled w s₀ p r o a).reduce d)
    (y.clip_pos (free_pos bB w α A γ J)) j

end KSVacuum.Haar.Forest.Rect.Mesh
