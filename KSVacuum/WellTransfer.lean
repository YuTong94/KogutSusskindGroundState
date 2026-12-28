import KSVacuum.WellIntegrals

/-!
# A cutoff and a change of coordinates in either direction

The two partitions and the two comparison maps can be different.
Only the four local integral identities and estimates are shared.
-/

noncomputable section
namespace KSVacuum.Well

variable {N m : ℕ} {hn : 0 < N} {hm : 1 < m} {s C d : ℝ} {j : Side}
  {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {a b r t : ℝ} {h : TwoLevels H a b} {f : TwoLevels F r t}

structure Cut (hm : 1 < m) (hn : 0 < N) (s d : ℝ) (j : Side)
    (h : TwoLevels H a b) (f : TwoLevels F r t) where
  inside : H →ₗ[ℂ] H
  outside : H →ₗ[ℂ] H
  transfer : H →ₗ[ℂ] F
  partition : ∀ v, IMS d (‖v‖^2) (‖inside v‖^2) (‖outside v‖^2)
    (h.form v) (h.form (inside v)) (h.form (outside v))
  isometry : ∀ v, ‖transfer v‖ = ‖inside v‖
  inner : ∀ v, InteriorIntegral hm hn s d (‖inside v‖^2)
    (j.choose (h.form (inside v)) (f.form (transfer v)))
    (j.choose (f.form (transfer v)) (h.form (inside v)))
  outer : ∀ v, ExteriorIntegral hm hn s j (‖outside v‖^2) (h.form (outside v))

def Cut.toTransfer (u : Cut hm hn s d j h f) (hm' : 36 ≤ m) (hs : 0 < s)
    (hC : 30000 ≤ C) (hd : 0 ≤ d) (hd' : d ≤ 1/4) (hd₀ : delta C N s ≤ d) :
    FormTransfer h f (1-4*d) (barrier N s) (5*d) where
  map := u.transfer
  contraction v := by
    rw [u.isometry]
    linarith [(u.partition v).localize.1,sq_nonneg ‖u.outside v‖]
  bound v := by
    have e := (u.inner v).compare hm' hs hC hd (by linarith) hd₀ (by linarith)
    have hi : (1-4*d)*f.form (u.transfer v) ≤ h.form (u.inside v) + 4*d*‖u.inside v‖^2 := by
      cases j with
      | physical => exact e.1
      | gaussian => exact e.2
    have ho := (u.outer v).lower hm' hs
    obtain ⟨he,hq⟩ := (u.partition v).localize
    rw [u.isometry,← he,add_sub_cancel_left]
    linarith only [hi,ho,hq,congrArg (fun z : ℝ => d*z) he,
      mul_nonneg hd (sq_nonneg ‖u.outside v‖)]

end KSVacuum.Well
