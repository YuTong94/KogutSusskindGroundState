import KSVacuum.RegularUpperCompactJoin
import KSVacuum.CoarseFrameBandRead

/-!
# Domination for the two readouts on an identified terminal torus
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open RunPlan
variable {m N l q n j : ℕ} {c x x₀ X y z b u v t : ℝ}

namespace FixedStop
open CoarseFrame
variable {M T D r : ℕ} [NeZero N] [NeZero M] [NeZero T] {δ ε L : ℝ}

theorem FrameBudget.read (w : FrameBudget q l D CoarseFrame.constant δ t ε L)
    (e : 2 ∣ l) (ex : N = q) (ey : M = q) (et : T = l) (h : r ≤ T/8)
    (Y : Bands.Stage (CoarseFrame.State N M T) (Band.Index N M r → GroupQ))
    (left : ∀ U, Y.left U = U ∘ Band.read N M T r false)
    (right : ∀ U, Y.right U = U ∘ Band.read N M T r true)
    (src : Y.source = bandLaw N M T δ) (dst : Y.target = bandLaw N M T t) :
    Y.Dominates (Bands.discount L) := by
  subst N M T
  have g : 2*r < l := by have := w.time;omega
  exact (w.fill e Y left right src dst
    (Band.read_injective _ _ false g) (Band.read_injective _ _ true g)
    (fun i => (Band.read_time false i).mono h)
    (fun i => (Band.read_time true i).mono h)).dominates

end FixedStop

end KSVacuum.Haar.Forest.Rect.Mesh
