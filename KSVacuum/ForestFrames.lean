import KSVacuum.ForestRoots

/-!
# Transport of a gauge transformation to the forest roots
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped Classical
namespace KSVacuum.Haar.Forest

variable {V E G : Type} {t : Tree V} (L : Routing t E) [Group G]
  (U : E → G) (H : V → G)

namespace Routing

def act (e : E) := (H (L.first e))⁻¹ * U e * H (L.last e)

theorem oriented_act (i : t.Inside) :
    L.oriented (L.act U H) i =
      (H i.val)⁻¹ * L.oriented U i * H (t.p i.val) := by
  have e := L.endpoints i
  by_cases h : L.forward i = true <;>
    simp [h,Prod.mk.injEq] at e <;>
    simp [oriented,h,act,e.1,e.2,mul_assoc]

theorem gauge_act (v : V) :
    t.gauge (L.oriented (L.act U H)) v =
    (H v)⁻¹ * t.gauge (L.oriented U) v * H (t.root v) := by
  induction v using (measure t.d).wf.induction with
  | h v ih =>
    by_cases a : t.d v = 0
    · simp [t.at_root _ _ a,t.root_of_zero _ a]
    let i : t.Inside := ⟨v,a⟩
    rw [t.at_step _ i,t.at_step (L.oriented U) i,L.oriented_act,
      ih _ (t.drop _ a),t.root_step v a]
    simp [i,mul_assoc]

theorem fixed_act (e : E) :
    L.fixed (L.act U H) e = (H (t.root (L.first e)))⁻¹ * L.fixed U e *
      H (t.root (L.last e)) := by
  simp [fixed,gauge_act,act,mul_assoc]

theorem fixed_unchanged (a : ∀ v, t.d v = 0 → H v = 1) :
    L.fixed (L.act U H) = L.fixed U := by
  funext e
  rw [fixed_act,a _ (t.root_zero _),a _ (t.root_zero _),inv_one,one_mul,mul_one]

end Routing

end KSVacuum.Haar.Forest
