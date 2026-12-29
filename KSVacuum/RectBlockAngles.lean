import KSVacuum.RectBlockDifferential

/-!
# Angle coordinates and small-curvature competitors along arbitrary tangent paths
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Linearized

open Atlas TreeChart Multiplicative Mesh StarBlock Finset
variable {k n m l r N M T : ℕ}
  {U : ℝ → Edge N M T → GroupQ} {A : Edge N M T → ℍ}
  (h : Tangent U A) (P : Mesh k N M T n m l) (x : Vert N M T) (v : Vert n m l)
  (i : Fin 3) (a b d : ℤ) (p : Port)
open Metric

def colourField (A : Edge N M T → ℍ) : Edge N M T → Color := fun e => colour (A e)

def angles (V : Edge N M T → GroupQ) : Edge N M T → Color := fun e => angle (V e)

@[simp] theorem angles_one : angles (1 : Edge N M T → GroupQ) = 0 := by funext i; simp [angles]

include h

theorem Tangent.angles :
    HasDerivAt (fun t => Linearized.angles (U t)) (colourField A) 0 := by
  refine hasDerivAt_pi.mpr fun e => hasDerivAt_pi.mpr fun i => ?_
  exact (edge_rate h e).angle_rate i

theorem Tangent.colour_embed (e : Edge N M T) : embed (colourField A e) = A e := by
  rw [← from_imaginary (A e) (h.real_zero e)]
  apply congrArg embed
  funext i
  change colour (A e) i = _
  fin_cases i <;> simp [colour,tangentCoord,axisQ,Quaternion.inner_def]

variable [NeZero N] [NeZero M] [NeZero T]

theorem Tangent.close {δ : ℝ} (d : 0 < δ) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ e, dist (U t e) 1 < δ := by
  apply eventually_all.mpr
  intro e
  have q : ContinuousAt (fun t => ‖reprQ (U t e) - reprQ 1‖) 0 :=
    ((h.rate e).continuousAt.sub continuousAt_const).norm
  simp only [dist_repr]
  exact q.eventually (gt_mem_nhds (by simpa [h.at_zero]))

theorem Tangent.recovered :
    ∀ᶠ t in 𝓝 (0:ℝ), shiftedParent 1 (Linearized.angles (U t)) = U t := by
  filter_upwards [h.close (div_pos Chart.width_pos (show (0:ℝ) < 4 by norm_num))] with t ht
  funext e
  simpa [shiftedParent,Linearized.angles] using angle_recovers (ht e)

theorem Tangent.small {δ : ℝ} (d : 0 < δ) :
    ∀ᶠ t in 𝓝 (0:ℝ), Curvature (U t) δ := by
  filter_upwards [h.close (div_pos d (show (0:ℝ) < 4 by norm_num))] with t ht
  exact (nearby_curvature (trivial N M T) (by positivity : 0 ≤ δ/4)
    (fun e => (ht e).le)).mono (by linarith)

end KSVacuum.Haar.Forest.Rect.Linearized
