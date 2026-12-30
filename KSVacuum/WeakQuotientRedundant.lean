import KSVacuum.WeakQuotientValues
import KSVacuum.WeakQuotientCrossings

/-!
# Full fine gauge directions split as an internal gradient plus reference
-/

noncomputable section
open Finset Real MeasureTheory Filter Topology
open scoped Classical
namespace KSVacuum.QuotientVolume.Interval

open Haar KSVacuum.QuotientVolume.Circle
variable {N M S d : ℕ} {hn : 0 < N} {hm : 0 < M}

namespace Anchors
variable (a : Anchors hn hm) (hd : 0 < d)

theorem rest_raised (u : P N (S*d)) :
    a.rest hd u = group N S d u - a.raised hd (a.factor S hd u).2 := by
  funext j
  have e : (fun p : Sites M × Fin 3 => (a.factor S hd u).2 (j,p)) =
      a.extract hd (group N S d u j) := rfl
  rw [Pi.sub_apply,raised,e,extension_extract]
  rfl

variable {a}
theorem Crossings.redundant (w : a.Crossings) (τ : Fin S → Fin S) (R : Twist S)
    (u : P N (S*d)) :
    Circle.shift hn (advance hd τ) (rotate R d) u =
      a.gradient hd τ R (a.factor S hd u).1 +
      w.place d (Circle.shift hm τ R (a.factor S hd u).2) := by
  funext t
  obtain ⟨t,s,c⟩ := t
  obtain ⟨⟨j,i⟩,rfl⟩ := finProdFinEquiv.surjective t
  rw [Pi.add_apply,gradient_factor,w.placed hd,rest_raised,action_sub,
    ← action_group]
  simp only [Pi.sub_apply,sub_add_cancel]

end Anchors

end KSVacuum.QuotientVolume.Interval
