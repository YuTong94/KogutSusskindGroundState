import KSVacuum.RectGaugePair

/-!
# Orthogonal changes of the free frame preserve the classical energy as a germ
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace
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

def colourFrame : (P.Scalar → ℝ) →L[ℝ] (P.Scalar → ℝ) :=
  ContinuousLinearMap.pi fun a =>
    (ContinuousLinearMap.proj a.2).comp ((turn (P.rootFrame H a.1.val.val.1)⁻¹).comp
      ((ContinuousLinearMap.proj a.1).comp P.bundle))

theorem colour_at (i : Fin 3) : P.colourFrame H u (e,i) = P.moved H (P.bundle u) e i := rfl

theorem bundle_colour : P.bundle (P.colourFrame H u) = P.moved H (P.bundle u) := rfl

theorem orthogonal : ∑ i, (P.colourFrame H u i)^2 = ∑ i, (u i)^2 := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  exact sum_congr rfl fun e _ => turn_mass (P.rootFrame H e.val.val.1)⁻¹ (P.bundle u e)

theorem colour_inverse : P.colourFrame (fun v => (H v)⁻¹) (P.colourFrame H u) = u := by
  funext a
  rcases a with ⟨e,i⟩
  simp only [colour_at,bundle_colour,moved,rootFrame,turn_inverse]
  rfl

include s₀ p a₀ lγ t b in
theorem classical_germ (σ : ℝ) :
    P.classical w D G σ V =ᶠ[𝓝 0]
      P.classical w D G σ (changeFrame V H) ∘ P.colourFrame H := by
  filter_upwards [Metric.ball_mem_nhds (0 : P.Scalar → ℝ) (half_pos w.box.pos)] with z hz
  rw [mem_ball,dist_zero_right] at hz
  simp only [classical,Function.comp_apply,fiberEnergy,P.bundle_colour,
    P.fields_frame H V w (P.bundle z) b (by rwa [P.bundle_norm]),classical_frame _ _ s₀ p t a₀ lγ]

end KSVacuum.Haar.Forest.Rect.Mesh
