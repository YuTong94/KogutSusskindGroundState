import KSVacuum.VarianceRootLabelledSaddle
import KSVacuum.VarianceRootLabelledGerm
import KSVacuum.VarianceRootLabelledShift
import KSVacuum.VarianceRootMixedPhysical

/-!
# The flat Morse input is supplied by the assigned quadratic tensor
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

include s₀ p a₀ lγ hσ in
theorem mixedHessian_labelled (r : ℕ) :
    KernelJet (Grid.torus n m l) P.mixSite P.location (6*min α γ) r
      (flatForcePrice w α A γ J (r+1)) 0 ∅ (P.mixedHessian w D G σ) := by
  have y := P.mixedForce_labelled w s₀ p a₀ lγ hσ (r+1)
  apply y.jacobian_slice.congr
  have d := (P.mixedClassical_smooth w s₀ p a₀ lγ hσ).of_le (by simp : (2:WithTop ℕ∞) ≤ ∞)
  filter_upwards [d.eventually (by simp)] with v hv
  rw [P.mixedForce_slice]
  have eq : Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) = v := by funext i; cases i <;> rfl
  have q : ContDiffAt ℝ 2 (fun z => Sum.elim z (v ∘ Sum.inr)) (v ∘ Sum.inl) := by
    apply contDiffAt_pi.mpr
    rintro (i|i)
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : P.Scalar => ℝ) i).contDiff.contDiffAt
    exact contDiffAt_const
  have z := ContDiffAt.comp (g := P.mixedClassical w D G σ)
    (f := fun x => Sum.elim x (v ∘ Sum.inr)) _ (by rw [eq]; exact hv) q
  exact (jacD_force z).symm

def flatMorsePrice (w : Window k) (α A γ J B τ : ℝ) (r : ℕ) :=
  max (flatSaddlePrice w α A γ J B τ r) (flatForcePrice w α A γ J (r+1))

attribute [local irreducible] flatForcePrice flatSaddlePrice

include s₀ p lγ cells bB size t q₁ q₂ grid hc slow pτ margin₀ in
theorem flat_morse (r : ℕ) :
    MorseJet (Grid.torus n m l) parentSite P.location τ r
      (flatMorsePrice w α A γ J B τ r) (greenPrice k B) (freeRadius w α A γ J B)
      ((fun x => P.classical w D G 1 (shiftedParent 1 x)) ∘ bundleParent n m l) := by
  have y := P.mixed_chart 1 w s₀ p lγ t q₁ q₂ grid hc cells bB (trivial n m l) size
    (half_pos (curvatureLimit_pos bB w α A γ J)).le
  have z : Coordinates.point (freeRadius w α A γ J B)
      (P.classical w D G 1 (shiftedParent 1 0)) = 0 := by
    rw [shifted_zero]
    exact P.saddle_zero w s₀ p lγ t (σ := 1) (by simp) q₁ q₂ grid hc cells bB size
  refine ⟨y.germ (chartRadius_pos bB w α A γ J) (bundleParent n m l) z,
    (flatForce_nonneg p lγ w A J (r+1)).trans (le_max_right ..),?_,?_,?_⟩
  · change GreenAt _ _ _ _ (matrix (P.classical w D G 1
      (shiftedParent 1 (bundleParent n m l 0))) 0)
    rw [map_zero,shifted_zero]
    exact (P.flat_green w s₀ p lγ q₁ q₂ grid hc cells bB 1 slow).reduce margin₀.le
  · have b := P.scalarSaddle_labelled w s₀ p lγ t (σ := 1) (by simp) q₁ q₂ grid hc cells bB
      size slow pτ margin₀ r
    exact b.enlarge (le_max_left ..)
  have d := P.mixedHessian_labelled w s₀ p cells lγ (σ := 1) (by simp) r
  rw [min_eq_left (slow.trans (flatExponent_le ..))] at d
  exact (d.reduce margin₀.le).enlarge (le_max_right ..)

end KSVacuum.Haar.Forest.Rect.Mesh
