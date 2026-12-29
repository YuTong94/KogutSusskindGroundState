import KSVacuum.RegularUpperPressureRun
import KSVacuum.RegularUpperTailPhysical

/-!
# Using only reflected failures on uniform grids to control the pressure
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas StarBlock Atlas.ArrayChart TreeChart TreeChart.Series
open Linearized Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms
open MeasureTheory.Measure
open scoped ENNReal
variable {X Y n : ℕ} [NeZero X] [NeZero Y] {c B β α A C μ ρ S E : ℝ}
  {U V : GridLevel X Y c B β} {G F : Entries}

open TreeChart.RegularAction Folding
variable {i j r : ℕ} {L H R θ : ℝ}
variable {W : Finset (Σ k : ℕ, Window k)} {z : ℕ → ℝ}

open Physical.PW.Micro MicroSlice
namespace GridRun
variable {t : GridRun X Y c B β n} (s : t.WithMoments G α A ρ z)
  {κ : (SpatialEdge (t.level 0).N (t.level 0).M → GroupQ) →
    (SpatialEdge (t.level 0).N (t.level 0).M → GroupQ) → ℝ}
  (heat : MicroSlice.Controlled (z 0) c κ) (m : Measurable (Function.uncurry κ))
  (d : 0 ≤ H) (h : (t.level 0).InitialEstimate ρ (z 0) G R H (MicroSlice.density κ))
  (offset : baseScalar (z 0) c * (t.level 0).sites - R ≤
    L * (t.level 0).sites * log (2 / z 0))
  (u : t.Uses W) (hρ : 0 < ρ) (p : 0 < B) (g : 200 ≤ r)
  {V₀ : ℝ} (vol : (t.level n).sites * z n ^ 3 ≤ V₀)
  (e : UniformCut W r α A B β ρ c H L V₀ (z n))
  {J : ℕ → ℕ} {P : ℕ → ℝ} {D : ℕ → Set (t.level 0).Links}
  (rfls : t.ReflectedFailures ((t.level 0).law (MicroSlice.density κ)) z ρ r J P D)
include s heat m d h offset u hρ p g vol e rfls

theorem WithMoments.uniform_discard :
    ((t.level 0).law (MicroSlice.density κ)).real (t.passes z ρ n le_rfl)ᶜ ≤ 1/2 := by
  have : IsProbabilityMeasure ((t.level 0).law (MicroSlice.density κ)) :=
    s.probability heat m d h
  have hc := (t.trace_data s.nonempty (Nat.zero_le n)).aspect
  have k := half_pos (manyRate_pos W r hρ hc p)
  have a := s.uniform_face_bound heat m d h offset u hρ p g vol e rfls
  have w : t.FaceBound z ρ (manyRate W r ρ c B / 2 / 2)
      ((t.level 0).law (MicroSlice.density κ)) := by
    intro i b f
    refine (a i b f).trans ?_
    rw [Scales.tail,Scales.tail,exp_le_exp]
    exact mul_le_mul_of_nonneg_right (neg_le_neg (half_le_self k.le))
      (rpow_nonneg (t.positive s.iterates.steps.spacing s.initial b).le _)
  have h₁ := t.history_small s.iterates.steps.spacing s.initial hρ (half_pos k) w vol
  exact (h₁.trans e.2.2).trans (by norm_num)

/-- Both estimates refer to the full microscopic partition function. -/
theorem WithMoments.uniform_partition :
    |log ((t.level 0).partition (MicroSlice.density κ)).toReal - t.leadingScalar α A G z R| ≤
      pressureBudget W α A B β ρ H * (t.level n).sites * log (2 / z n) := by
  have hc := (t.trace_data s.nonempty (Nat.zero_le n)).aspect
  exact s.log_partition u (MicroSlice.density_measurable m) d h
    (GridLevel.density_finite heat s.initial hc)
    (s.uniform_discard heat m d h offset u hρ p g vol e rfls)

end GridRun

end KSVacuum.Haar.Forest.Rect.Mesh
