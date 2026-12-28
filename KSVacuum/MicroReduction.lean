import KSVacuum.MicroMatch
import KSVacuum.HistoryReduction

/-!
# Large-count input stated on the explicit spacetime law
-/

noncomputable section
open MeasureTheory Filter Real
open scoped Quaternion
namespace KSVacuum.Physical
open Haar Weak Oscillator TimeRing
set_option maxHeartbeats 160000

variable {N L M m n k : ℕ} {x c α δ t : ℝ} {hm : 1 < m} {q : Threshold}
  {p : Constants m q c} {g : Split m hm N x}


namespace Microscopic

structure WeakInput (hm : 1 < m) where
  q : Threshold
  c : ℝ
  positive : 0 < c
  p : Constants m q c
  count : 3*p.chart.C ≤ p.D
  large : 2 ≤ p.K
  J : ℝ
  nonnegative : 0 ≤ J
  estimates : Weak.small (fun x => ∀ (hx : 0 < x) {N : ℕ} (d : Size N),
    (m:ℝ)^2*R x^2 ≤ N → ∃ (g : Split m hm N x) (hδ : 0 < c*g.b/x),
      Nonempty (Comparison d p g hx hδ J))

def WeakInput.histories (w : WeakInput hm) : DirectHistories hm where
  q := w.q
  c := w.c
  positive := w.positive
  p := w.p
  count := w.count
  large := w.large
  histories := by
    have z := terminal_size w.positive w.count w.large hm
    apply (w.estimates.and (z.and (log_large (w.J*w.p.D)))).mono
    rintro x hx _ ⟨a,t,r⟩ _ _ d hN
    obtain ⟨s,e,⟨u⟩⟩ := a hx d hN
    exact ⟨s,e,⟨u.data w.nonnegative w.large r (t s)⟩⟩

theorem WeakInput.weak_gap (w : WeakInput hm) (hm' : 36 ≤ m) :
    Weak.small (fun x => ∀ {N : ℕ} (d : Size N),
      min (7/10) (Weak.gapBound w.q) ≤ gap d.pos hm x 1) :=
  w.histories.pinned_weak hm'

end Microscopic
end KSVacuum.Physical
