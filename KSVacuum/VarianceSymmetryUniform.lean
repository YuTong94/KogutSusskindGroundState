import KSVacuum.VarianceSymmetryClosure

/-!
# Volume-uniform weak spacing for the finite parent extraction at a rectangular refinement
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
  (hR : 0 < R) (hμ : 0 < μ) (hQ : 0 ≤ Q)

attribute [local irreducible] totalCost supplementCost forceLimit tolerance curvatureLimit
attribute [local irreducible] stepConstant stepExponent stepInverse stepJacobian


def extractionDepth (w : Window k) (α A B β μ z : ℝ) :=
  max (marginDepth w α A (rateOf β) (matrixPrice B β) B z) (treeDepth μ z)

/-- A stronger quadratic decay exponent pays for the complete endpoint window. -/
theorem gap_tail {z ν : ℝ} (p : 0 < μ) (a : μ ≤ ν) (b : 0 ≤ Q) :
    Q * exp (-ν * treeDepth μ z) ≤ Q * exp (-μ * logBox μ z) := by
  apply mul_le_mul_of_nonneg_left _ b
  rw [exp_le_exp,neg_mul,neg_mul,neg_le_neg_iff]
  exact mul_le_mul a (Nat.cast_le.mpr (by unfold treeDepth; omega))
    (Nat.cast_nonneg _) (p.le.trans a)

include p bB hρ ratio₀ hR hμ hQ

/-- The small-spacing cutoff is chosen before the torus, the response,
the input coefficients and the parent field. The derivative and exterior
bounds are hypotheses on the physical functions preceding extraction. -/
theorem uniform_parent_extraction (A E : ℝ) (K : ℕ → ℕ → ℝ) :
    Weak.small fun z => ∀ {n m l N M T X Y d : ℕ}
      [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
      [NeZero X] [NeZero Y] (P : Mesh k N M T n m l)
      {g f : AxisMap d} {c : ℝ}, P.StepData g f X Y c B β →
      FitsWindow n m l (extractionDepth w α A B β μ z) →
      ∀ (G : Entries), Series.Admissible G α A → ClassicalSymmetry G → LowerSymmetry G →
      ∀ (D : Responses g f c),
      P.ParentBounds w α A (rateOf β) (matrixPrice B β) B D G R
        (curvatureLimit w α A (rateOf β) (matrixPrice B β) B / 2) μ E K →
      ∀ (V : Edge n m l → GroupQ), Round V (threshold ρ (k*z)) →
      ∀ {d' : ℕ} {g' f' : AxisMap d'} {c' : ℝ} (D' : Responses g' f' c'),
      (∀ x : Vert n m l, |P.quadraticGap w α A (rateOf β) (matrixPrice B β) B D G
          (treeDepth μ z) D' (root x) V| ≤ Q * exp (-μ * logBox μ z)) →
      Series.Admissible (P.rescaledJets w α A (rateOf β) (matrixPrice B β) B D G (treeDepth μ z))
        (tensorRate μ) (tensorPrice k R (curvatureLimit w α A (rateOf β) (matrixPrice B β) B / 2)
          μ E K) ∧
      P.FiniteParent w α A (rateOf β) (matrixPrice B β) B ρ z D G V (treeDepth μ z) D'
        (parentCharge k (stepConstant w α A B β ρ) E Q K) := by
  apply ((uniform_rooted_expansion w p bB hρ ratio₀ A).and
    (taylor_ready w hμ hρ hR bB α A (rateOf β) (matrixPrice B β))).mono
  rintro z _ _ ⟨u,a⟩ n m l N M T X Y d _ _ _ _ _ _ _ _ P g f c st sz G hG t s₁ D e V h
    d' g' f' c' D' gap
  have m₀ := sz.mono (le_max_left ..)
  have t₀ := sz.mono (le_max_right ..)
  have y := u P st m₀ G hG t D V h
  exact P.finite_parent_closed V w hG p (st.exponent P) t s₁
    st.grids.child.east.toRepeats st.grids.child.north.toRepeats st.cover st.aspect
    (st.assignment P D) bB (m₀.mono (le_max_left ..)) D' z hρ hQ e a t₀ h.chordal gap y

end KSVacuum.Haar.Forest.Rect.Mesh
