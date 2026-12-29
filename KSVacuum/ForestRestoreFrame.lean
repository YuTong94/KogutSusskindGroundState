import KSVacuum.ForestFrames
import KSVacuum.ForestFactor

/-!
# Gauge action on restored links with fixed off-forest variables
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped Classical
namespace KSVacuum.Haar.Forest

variable {V E G : Type} {t : Tree V} (L : Routing t E) [Group G]
  (U : E → G) (H : V → G)

namespace Routing

theorem extend_one (v : V) : t.extend (1 : t.Inside → G) v = 1 := by
  unfold Tree.extend
  split <;> rfl

theorem restore_one (z : L.Rest → G) (e : E) :
    L.restore (1,z) e = if h : L.used e then 1 else z ⟨e,h⟩ := by
  simp only [restore,extend_one,one_mul,inv_one,mul_one]

theorem restore_act (A : t.Inside → G) (z : L.Rest → G) :
    L.restore (A,z) = L.act (L.restore (1,z)) (fun v => (t.extend A v)⁻¹) := by
  funext e
  rw [act,restore_one,inv_inv]
  rfl

end Routing

end KSVacuum.Haar.Forest
