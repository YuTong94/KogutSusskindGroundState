import KSVacuum.WeakQuotientPlaneGauge

/-!
# Transfer of the spatial period under a single blocking step
-/

noncomputable section
open Finset Real MeasureTheory Filter Topology
open scoped Classical
namespace KSVacuum.QuotientVolume.Circle

open Haar
open Weak
variable {N T : ℕ} (hn : 0 < N) (σ : Fin T → Fin T) (O : Twist T)

open scoped Quaternion
open Weak.Coordinates

theorem B_sections {M L U : ℕ} (hm : 0 < M) (τ : Fin U → Fin U) (R : Twist U)
    (g : KSVacuum.Grid N M) (r : Plan M L)
    (A : Data N T) (B : Data M U) (t : Fin T) (s : Fin U)
    (e : plane hm B s = Linear.block g (plane hn A t)) :
    Linear.B r (spatial hm (sections hm τ R B).2 s) =
      Linear.B r (Linear.block g (spatial hn (sections hn σ O A).2 t)) := by
  funext i
  apply smul_right_injective ℍ (by norm_num : (1/2:ℝ) ≠ 0)
  dsimp only
  rw [← B_plane hm τ R r B s i,e]
  exact B_plane hn σ O (.step g r) A t i

theorem representative_sections (z : Angles hn T) :
    (sections hn σ O (representative hn z)).2 = z := by
  have e := sections_shift hn σ O 0 z
  rw [shift_zero,add_zero] at e
  exact congrArg Prod.snd e

end KSVacuum.QuotientVolume.Circle
