import KSVacuum.RegularUpperTailInduction
import KSVacuum.RegularUpperTailKernel

/-!
# Uniform-grid tails for the controlled physical kernel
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

def UniformCut (W : Finset (Σ k : ℕ, Window k)) (r : ℕ) (α A B β ρ c H L V₀ b : ℝ) :=
  ManyRange W r α A B β ρ c H L b ∧ TailReady (manyRate W r ρ c B) V₀ b

theorem uniform_cut (W : Finset (Σ k : ℕ, Window k)) (r : ℕ)
    (hρ : 0 < ρ) (hc : 0 < c) (p : 0 < B) {V₀ : ℝ} :
    Weak.small (UniformCut W r α A B β ρ c H L V₀) :=
  (many_range W r hρ hc p).and (tail_ready _ _)

namespace GridRun
variable {t : GridRun X Y c B β n} (s : t.WithMoments G α A ρ z)
  {κ : (SpatialEdge (t.level 0).N (t.level 0).M → GroupQ) →
    (SpatialEdge (t.level 0).N (t.level 0).M → GroupQ) → ℝ}
  (heat : MicroSlice.Controlled (z 0) c κ) (m : Measurable (Function.uncurry κ))
  (d : 0 ≤ H) (h : (t.level 0).InitialEstimate ρ (z 0) G R H (MicroSlice.density κ))
  (offset : baseScalar (z 0) c * (t.level 0).sites - R ≤
    L * (t.level 0).sites * log (2 / z 0))
include s heat m d h

variable (u : t.Uses W) (hρ : 0 < ρ) (p : 0 < B) (g : 200 ≤ r)
  {V₀ : ℝ} (vol : (t.level n).sites * z n ^ 3 ≤ V₀)
  (e : UniformCut W r α A B β ρ c H L V₀ (z n))
  {J : ℕ → ℕ} {P : ℕ → ℝ} {D : ℕ → Set (t.level 0).Links}
  (rfls : t.ReflectedFailures ((t.level 0).law (MicroSlice.density κ)) z ρ r J P D)
include u hρ p g vol e rfls offset

theorem WithMoments.uniform_face_bound :
    t.FaceBound z ρ (manyRate W r ρ c B / 2) ((t.level 0).law (MicroSlice.density κ)) := by
  have : IsProbabilityMeasure ((t.level 0).law (MicroSlice.density κ)) :=
    s.probability heat m d h
  have hc := (t.trace_data s.nonempty (Nat.zero_le n)).aspect
  exact t.uniform_faces s.iterates.steps.spacing s.initial hρ
    (s.short heat m d h offset u hρ p e.1) rfls g (manyRate_pos W r hρ hc p) vol e.2

theorem WithMoments.uniform_history :
    ((t.level 0).law (MicroSlice.density κ)).real (t.passes z ρ n le_rfl)ᶜ ≤
      faceLossPrice (manyRate W r ρ c B / 2 / 2) * (t.level n).sites *
        Scales.tail (manyRate W r ρ c B / 2 / 2) (z n) := by
  have : IsProbabilityMeasure ((t.level 0).law (MicroSlice.density κ)) :=
    s.probability heat m d h
  have hc := (t.trace_data s.nonempty (Nat.zero_le n)).aspect
  exact t.history_loss s.iterates.steps.spacing s.initial hρ
    (half_pos (manyRate_pos W r hρ hc p)) (s.ready n le_rfl).1
    (s.uniform_face_bound heat m d h offset u hρ p g vol e rfls)

end GridRun

end KSVacuum.Haar.Forest.Rect.Mesh
