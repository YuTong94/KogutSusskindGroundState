import KSVacuum.RegularUpperTailHypotheses
import KSVacuum.RegularUpperFailure
import KSVacuum.RegularUpperSkeleton

/-!
# Short failure probability for a controlled physical microscopic kernel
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

def ManyRange (W : Finset (Σ k : ℕ, Window k)) (r : ℕ) (α A B β ρ c H L b : ℝ) :=
  ∀ z, 0 < z → z ≤ b → ManyReady W r α A B β ρ c H L z

theorem many_range (W : Finset (Σ k : ℕ, Window k)) (r : ℕ)
    (hρ : 0 < ρ) (hc : 0 < c) (p : 0 < B) :
    Weak.small (ManyRange W r α A B β ρ c H L) := by
  obtain ⟨b,e,q,h⟩ := many_small (α := α) (A := A) (β := β) (H := H) (L := L)
    W r hρ hc p
  exact ⟨b,e,q,fun _ _ x _ u a => h _ u (a.trans x)⟩

namespace GridRun
variable {t : GridRun X Y c B β n} (s : t.WithMoments G α A ρ z)
  {κ : (SpatialEdge (t.level 0).N (t.level 0).M → GroupQ) →
    (SpatialEdge (t.level 0).N (t.level 0).M → GroupQ) → ℝ}
  (heat : MicroSlice.Controlled (z 0) c κ) (m : Measurable (Function.uncurry κ))
  (d : 0 ≤ H) (h : (t.level 0).InitialEstimate ρ (z 0) G R H (MicroSlice.density κ))
  (offset : baseScalar (z 0) c * (t.level 0).sites - R ≤
    L * (t.level 0).sites * log (2 / z 0))
include s heat m d h

include offset

theorem WithMoments.short (u : t.Uses W) (hρ : 0 < ρ) (p : 0 < B)
    (v : ManyRange W r α A B β ρ c H L (z n)) :
    t.ShortFailure ((t.level 0).law (MicroSlice.density κ)) z ρ (manyRate W r ρ c B) r := by
  intro i b D f
  have a := s.iterates.steps.spacing
  have e := s.many heat m d h offset u b hρ p (v _ (t.positive a s.initial b)
    (t.growing a s.initial b le_rfl)) f
  exact (ENNReal.toReal_mono (historyExp_ne _) e).trans_eq
    (ENNReal.toReal_ofReal (exp_pos _).le)

end GridRun

end KSVacuum.Haar.Forest.Rect.Mesh
