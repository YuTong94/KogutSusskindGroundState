import KSVacuum.WeakTerminalLocalize
import KSVacuum.ClosureAverage

/-!
# Pullback of the restricted physical integrand
-/

noncomputable section
open Finset MeasureTheory Real
open scoped Quaternion Classical
namespace KSVacuum.Weak.TerminalChart

open Haar Physical Coordinates
variable {L n : ℕ} (hl : 0 < L) (hn : 0 < n)

variable {M : ℕ} (r : Plan L M) {x J δ α b d : ℝ} (D : RestrictedAction (Bond L n) x J)

/-- At a retained configuration the negative log gauge average exactly
reproduces its density. The cutoff also vanishes at every rejected point. -/
theorem sample_chart (fg : ∀ U g, act hl U g ∈ D.good ↔ U ∈ D.good)
    (recog : Recognized hl D b) (Ω : GroupQ) (z : Space hl (Fin n)) (p : principal hl z) :
    exp (-volumeCost hl z) * sample hl r D δ α (edge hl Ω z) =
      restricted (domain hl r (finRotate n) (twist Ω) b x)
        (chartAction hl r α δ x (actionOn hl D Ω)) z := by
  have t := domain_iff hl r D b recog Ω z p
  by_cases e : z ∈ domain hl r (finRotate n) (twist Ω) b x
  · obtain ⟨hg,hp⟩ := t.mp e
    have a := averaged_pos hl D fg _ hg
    rw [sample,Set.indicator_of_mem hp,restricted,Set.indicator_of_mem e,
      density,chartAction,Terminal.tilt,sampled,actionOn,neg_add_rev,exp_add,neg_add_rev,
      neg_neg,exp_add,exp_log a,mul_comm (averaged hl D _)]
  · rw [sample_zero hl r D fg _ (mt t.mpr e),mul_zero,
      restricted,Set.indicator_of_notMem e]

theorem weight_chart (fg : ∀ U g, act hl U g ∈ D.good ↔ U ∈ D.good)
    (recog : Recognized hl D b) (Ω : GroupQ) (h : Atlas.LinkBox d) (s : 3*d ≤ 1)
    (z : Space hl (Fin n)) (u : z ∈ cube hl d) :
    (localWeight hl d z).toReal * sample hl r D δ α (assemble hl Ω (rotations hl z)) =
      exp (-logScale L n) * restricted (domain hl r (finRotate n) (twist Ω) b x)
        (chartAction hl r α δ x (actionOn hl D Ω)) z := by
  rw [weight_product hl h s u,mul_assoc]
  exact congrArg (exp (-logScale L n) * ·)
    (sample_chart hl r D fg recog Ω z (cube_principal hl s u))

end KSVacuum.Weak.TerminalChart
