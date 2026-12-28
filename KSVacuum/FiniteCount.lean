import KSVacuum.PinnedWellGap
import KSVacuum.LinkOverlap

/-!
# The small-count part of §7.1 on the actual gauge-invariant space

The estimate holds for all integer lattice sizes at least two in
the indicated regime. No parity assumption or spectral data is needed.
-/

noncomputable section
namespace KSVacuum.Physical
open Atlas Well

variable {m N : ℕ} {C d K x : ℝ}

theorem pinned_well (hn : 0 < N) (hN : 2 ≤ N) (hm : 1 < m) (hm' : 36 ≤ m)
    (hx : 0 < x) (c : Slice.Constants d K C)
    (k : Well.Fits (1000*C) m N (Well.radius x)) : 7/10 ≤ gap hn hm x 1 := by
  have a : Slice.Room hn hm d K C (Well.radius x) := ⟨c,hm',radius_pos hx,k⟩
  simpa only [radius_pow hx] using a.pinned_gap hN

theorem small_count (hm : 1 < m) (hm' : 36 ≤ m) :
    Weak.small (fun x => ∀ {N : ℕ} (hn : 0 < N), 2 ≤ N →
      (N:ℝ) < (m:ℝ)^2*Weak.R x^2 → 7/10 ≤ gap hn hm x 1) := by
  obtain ⟨d,h⟩ := Atlas.link_box
  obtain ⟨K,C,c⟩ := Slice.constants h
  apply (Well.fits_small (1000*C) (by linarith [c.bound]) m).mono
  intro x hx _ k N hn hN u
  exact pinned_well hn hN hm hm' hx c (k u)

end KSVacuum.Physical
