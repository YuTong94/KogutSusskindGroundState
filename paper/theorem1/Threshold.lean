import KSVacuum.TheoremOneThreshold

/-!
Regression check for §3 of Theorem1Audit.tex. The proofs and the numerical
threshold are part of the library and its independent kernel checks.
-/

open Real KSVacuum KSVacuum.TheoremOne

example : Oscillator.heatCap 1 ≤ 4096 := heat_cap_one

example : forty.T = 40 := rfl

example {δ : ℝ} (hd : 0 < δ) (hs : δ ≤ 1/32) :
    (forty.periods δ:ℝ) * δ ∈ Set.Icc (40:ℝ) 41 := (forty_periods hd hs).2.2.1

example : (1:ℝ)/60 < log 2 / 41 := rational_floor

example {m : ℕ} {hm : 1 < m} (hm' : 36 ≤ m) (w : Physical.Microscopic.FiberInput hm)
    (ht : w.q.T = forty.T) :
    Weak.small (fun x => ∀ {N : ℕ} (d : Size N),
      log 2 / 41 ≤ Physical.gap d.pos hm x 1) :=
  small_box_of_fiber hm' w ht
