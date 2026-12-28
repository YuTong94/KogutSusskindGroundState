import KSVacuum.TerminalAngles

/-!
# The temporal links in spatial tree gauge

The tree frame on each endpoint of a temporal link can be chosen
independently. The plaquette estimate transports along the tree
exactly once. There is no dependence on the number of time slices.
-/

noncomputable section
open scoped Quaternion
namespace KSVacuum.Weak
open Axis

def TimeRegular (U V : Links) (W : Frame) (d : ℝ) :=
  ∀ v i, ‖U v i * W (move v i 1) - W v * V v i‖ ≤ d

def across (g h W : Frame) : Frame := fun v => g v * W v * star (h v)

variable {U V : Links} {W g h : Frame} {d : ℝ} {N : ℕ}

theorem across_frame (hg : IsFrame g) (hh : IsFrame h) (hw : IsFrame W) :
    IsFrame (across g h W) := by
  intro v
  simp [across,norm_mul,hg v,hh v,hw v]

theorem TimeRegular.change (he : TimeRegular U V W d) (hg : IsFrame g) (hh : IsFrame h) :
    TimeRegular (gauge g U) (gauge h V) (across g h W) d := by
  intro v i
  let w := move v i 1
  have e₁ : gauge g U v i * across g h W w = g v * (U v i * W w) * star (h w) := by
    change (g v * U v i * star (g w)) * (g w * W w * star (h w)) = _
    simp only [← mul_assoc]
    rw [mul_assoc (g v * U v i) (star (g w)) (g w),star_unit (hg w),mul_one]
  have e₂ : across g h W v * gauge h V v i = g v * (W v * V v i) * star (h w) := by
    change (g v * W v * star (h v)) * (h v * V v i * star (h w)) = _
    simp only [← mul_assoc]
    rw [mul_assoc (g v * W v) (star (h v)) (h v),star_unit (hh v),mul_one]
  change ‖gauge g U v i * across g h W w - _‖ ≤ _
  rw [e₁,e₂,norm_diff_mul (by rw [Quaternion.norm_star,hh w] : ‖star (h w)‖ = 1),
    norm_mul_diff (hg v)]
  exact he v i

def timeTree (hn : 0 < N) (U V : Links) (W : Frame) :=
  across (tree hn U) (tree hn V) W

theorem root_time (hn : 0 < N) (U V : Links) (W : Frame) :
    timeTree hn U V W 0 = W 0 := by simp [timeTree,across,tree_based]

theorem time_distance (hn : 0 < N) (hu : Unitary U) (hv : Unitary V)
    (he : TimeRegular U V W d) (v : Sites N) :
    ‖timeTree hn U V W (liftSite v) - W 0‖ ≤ 2*N*d := by
  have hd : 0 ≤ d := (norm_nonneg _).trans (he 0 .x)
  let R := timeTree hn U V W
  have h := he.change (tree_frame hn hu) (tree_frame hn hv)
  have bottom (a : ℕ) (ha : a < N) : ‖R (a,0) - W 0‖ ≤ a*d := by
    induction a with
    | zero =>
      change ‖timeTree hn U V W 0 - W 0‖ ≤ _
      simp [root_time]
    | succ a ih =>
      have e := h (a,0) x
      rw [tree_bottom hn hu a ha,tree_bottom hn hv a ha,one_mul,mul_one] at e
      rw [Nat.cast_succ,Nat.cast_succ]
      apply (norm_sub_le_norm_sub_add_norm_sub _ (R (a,0)) _).trans
      exact (add_le_add e (ih (by omega))).trans_eq (by ring)
  have column (a b : ℕ) (ha : a < N) (hb : b < N) :
      ‖R (a,b) - W 0‖ ≤ (a+(b:ℝ))*d := by
    induction b with
    | zero => simpa using bottom a ha
    | succ b ih =>
      have e := h (a,b) y
      rw [tree_vertical hn hu a b ha hb,tree_vertical hn hv a b ha hb,one_mul,mul_one] at e
      rw [Nat.cast_succ,Nat.cast_succ]
      apply (norm_sub_le_norm_sub_add_norm_sub _ (R (a,b)) _).trans
      exact (add_le_add e (ih (by omega))).trans_eq (by ring)
  apply (column v.1.val v.2.val v.1.isLt v.2.isLt).trans
  apply mul_le_mul_of_nonneg_right _ hd
  rw [two_mul]
  exact_mod_cast Nat.add_le_add v.1.isLt.le v.2.isLt.le

theorem time_log (hn : 0 < N) (hu : Unitary U) (hv : Unitary V)
    (hw : IsFrame W) (he : TimeRegular U V W d) (v : Sites N) :
    ∃ q : ℍ, ‖q‖ = 1 ∧ timeTree hn U V W (liftSite v) = q * W 0 ∧
      ‖angularLog q‖ ≤ 2*Real.pi*N*d := by
  let w := timeTree hn U V W (liftSite v)
  have h : ‖w‖ = 1 := across_frame (tree_frame hn hu) (tree_frame hn hv) hw _
  have hq : ‖w * star (W 0)‖ = 1 := by rw [norm_mul,h,Quaternion.norm_star,hw 0,one_mul]
  refine ⟨_,hq,by change w = _; rw [mul_assoc,star_unit (hw 0),mul_one],?_⟩
  rw [(angularLog_spec hq).2.1]
  apply (chord_round hq).2.trans
  rw [← norm_diff_mul (hw 0),mul_assoc,star_unit (hw 0),mul_one,one_mul]
  exact (mul_le_mul_of_nonneg_left (time_distance hn hu hv he v) Real.pi_pos.le).trans_eq (by ring)

end KSVacuum.Weak
