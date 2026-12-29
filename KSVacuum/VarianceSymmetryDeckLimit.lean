import KSVacuum.VarianceSymmetryDeckValue
import KSVacuum.VarianceSymmetryCompatibility
import KSVacuum.VarianceRootDeckTensors
import KSVacuum.VarianceSymmetryLocal

/-!
# The limit coefficients repeat with all periods of the undeformed mesh
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

variable {k N M T n m l N' M' T' n' m' l' : ℕ}
variable {P : Mesh k N M T n m l} {Q : Mesh k N' M' T' n' m' l'}

namespace MeshTiling
variable (h : MeshTiling P Q)

variable [NeZero N] [NeZero M] [NeZero T] [NeZero n] [NeZero m] [NeZero l]
variable [NeZero N'] [NeZero M'] [NeZero T'] [NeZero n'] [NeZero m'] [NeZero l']
open Atlas TreeChart TreeChart.Series
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {d X Y : ℕ} {g f : Uneven.AxisMap d} {c B β γ α J A : ℝ}
    {D : Responses g f c} {G : Entries} (w : Window k)
variable (q₁ : g.Repeats N X) (q₂ : f.Repeats M Y)
    (grid : CompleteGrid g f c B β) (hc : 0 < c) (g₀ : RepeatingClassical N M T G)
variable (s₀ : Series.Admissible G α A) (p : 0 < α) (lγ : 0 < γ)
    (cells : Assignment D γ J (8192*B))
variable (t : ClassicalSymmetry G) (bB : 0 < B) (g₁ : RepeatingLower N M T G)
attribute [local irreducible] totalCost supplementCost forceLimit tolerance
attribute [local irreducible] freeRadius curvatureLimit zLimit cubeRadius chargeWidth
include q₁ q₂ grid hc g₀ s₀ p lγ cells t bB g₁

theorem deck_germ (size : FitsWindow n' m' l' (depthAt w α A γ J B)) :
    h.DeckOrderGerm w α A γ J B D G := by
  intro v j hj z hz
  have b := curvatureLimit_pos bB w α A γ J
  have u := jetRadius_pos zero_lt_one b
  filter_upwards [closedBall_mem_nhds (0 : Edge n' m' l' → Color) u] with X hX
  have e := jet_curvature (mem_closedBall_zero_iff.mp hX)
  exact h.deck_parentOrder w (shiftedParent 1 X) z hz q₁ q₂ grid hc g₀ s₀ p lγ cells t
    bB e size le_rfl g₁ v j hj

include h in
theorem deck_limit (size : FitsWindow n' m' l' (depthAt w α A γ J B)) :
    RepeatingOutputs n m l (limitEntries atTop (Q.replicatedJets w α A γ J B D G)) := by
  apply RepeatingOutputs.limit
  apply Eventually.of_forall
  intro i
  let r := Q.replica_tiling i
  exact (h.trans r).repeated_jets
    ((h.trans r).deck_germ w q₁ q₂ grid hc g₀ s₀ p lγ cells t bB g₁ (r.parent.fits size)) i

end MeshTiling

end KSVacuum.Haar.Forest.Rect.Mesh
