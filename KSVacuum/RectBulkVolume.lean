import KSVacuum.RectMarginUniform
import KSVacuum.MorseFourth

/-!
# Lebesgue measure on free color links and on the scalar chart
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace ENNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas
variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (x : Vert N M T) (v : Vert n m l)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
open Hessian Cube.Matrix Finset
open StarBlock Atlas.ArrayChart
variable (H : Vert n m l → GroupQ) (V : Edge n m l → GroupQ) (U : Edge N M T → GroupQ)
  (s : P.Star) (a : P.Slot) (e : P.Residual) (j : Fin 6)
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

def unbundle : (P.Residual → Color) ≃ᵐ (P.Scalar → ℝ) where
  toFun y j := y j.1 j.2
  invFun := P.bundle
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := by
    change Measurable (fun (y : P.Residual → Color) (j : P.Scalar) => y j.1 j.2)
    fun_prop
  measurable_invFun := P.bundle.continuous.measurable

theorem unbundle_volume :
    MeasurePreserving P.unbundle MeasureTheory.volume MeasureTheory.volume := by
  refine ⟨P.unbundle.measurable,?_⟩
  symm
  apply Measure.pi_eq (μ := fun _ : P.Scalar => MeasureTheory.volume)
  intro s hs
  rw [Measure.map_apply P.unbundle.measurable (MeasurableSet.univ_pi hs)]
  have e : P.unbundle ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (fun i : P.Residual => Set.univ.pi (fun j => s (i,j))) := by
    ext y
    constructor
    · exact fun h i _ j _ => h (i,j) (Set.mem_univ _)
    exact fun h i _ => h i.1 (Set.mem_univ _) i.2 (Set.mem_univ _)
  rw [e,volume_pi_pi,Fintype.prod_prod_type]
  simp_rw [volume_pi_pi]

theorem bundle_volume :
    MeasurePreserving P.unbundle.symm MeasureTheory.volume MeasureTheory.volume :=
  P.unbundle_volume.symm

end KSVacuum.Haar.Forest.Rect.Mesh
