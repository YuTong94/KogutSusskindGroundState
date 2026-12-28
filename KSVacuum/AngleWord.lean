import KSVacuum.TerminalAngles

/-!
# Linearizing a rooted word in parallel frames

Inputs are signed edge angles after transport into the common frame.
The estimates are global, including arbitrarily long words and the
chosen logarithm at the antipode.
-/

noncomputable section
open scoped Quaternion
open NormedSpace Real
namespace KSVacuum.Weak

def word (w : List ℍ) := (w.map fun a => NormedSpace.exp ((1/2:ℝ) • a)).prod

def skew (w : List ℍ) := ∀ a ∈ w, a.re = 0

theorem word_unit {w : List ℍ} (hw : skew w) : ‖word w‖ = 1 := by
  induction w with
  | nil => simp [word]
  | cons a w ih =>
    have h : skew w := fun _ e => hw _ (List.mem_cons_of_mem _ e)
    rw [show word (a::w) = NormedSpace.exp ((1/2:ℝ) • a) * word w by simp [word]]
    rw [norm_mul,angular_exp_norm (hw _ (List.mem_cons_self ..)),ih h,one_mul]

theorem word_approx {w : List ℍ} (hw : skew w) {d : ℝ}
    (he : ∀ a ∈ w, ‖a‖ ≤ d) :
    Approx (word w) ((1/2:ℝ) • w.sum) (w.length * d / 2) := by
  induction w with
  | nil => simpa [word] using Approx.one
  | cons a w ih =>
    have h : skew w := fun _ e => hw _ (List.mem_cons_of_mem _ e)
    have h' : ∀ a ∈ w, ‖a‖ ≤ d := fun a e => he a (List.mem_cons_of_mem _ e)
    have ha := hw a (List.mem_cons_self ..)
    have e : Approx (NormedSpace.exp ((1/2:ℝ) • a)) ((1/2:ℝ) • a) (d/2) := by
      apply (Approx.exponential (by simp [ha])).mono
      rw [norm_smul_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
      linarith [he a (List.mem_cons_self ..)]
    rw [show word (a::w) = NormedSpace.exp ((1/2:ℝ) • a) * word w by simp [word],
      List.sum_cons,smul_add,List.length_cons,Nat.cast_add,Nat.cast_one,
      show ((w.length:ℝ)+1)*d/2 = d/2 + w.length*d/2 by ring]
    exact e.mul (ih h h')

theorem log_approx {q a : ℍ} {d : ℝ} (hu : ‖q‖ = 1)
    (h : Approx q ((1/2:ℝ) • a) (d/2)) :
    ‖angularLog q‖ ≤ Real.pi*d ∧ ‖a‖ ≤ d ∧
      ‖angularLog q - a‖ ≤ (Real.pi^2+1) * d^2 / 2 := by
  obtain ⟨ha,hb,hc⟩ := angularLog_spec hu
  have h₁ : ‖angularLog q‖ ≤ Real.pi*d := by
    rw [hb]
    exact (chord_round hu).2.trans (mul_le_mul_of_nonneg_left (by linarith [h.dist]) pi_pos.le)
  have h₂ := h.size
  rw [norm_smul_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)] at h₂
  refine ⟨h₁,by linarith,?_⟩
  have e := angular_exp_error (a := (1/2:ℝ) • angularLog q) (by simp [ha])
  rw [hc,norm_smul_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)] at e
  have f := norm_sub_le_norm_sub_add_norm_sub ((1/2:ℝ) • angularLog q) (q-1) ((1/2:ℝ) • a)
  rw [← smul_sub,norm_smul_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),
    norm_sub_rev ((1/2:ℝ) • angularLog q) (q-1)] at f
  linarith only [e,f,h.error,pow_le_pow_left₀ (norm_nonneg _) h₁ 2]

theorem word_log {w : List ℍ} (hw : skew w) {d : ℝ}
    (he : ∀ a ∈ w, ‖a‖ ≤ d) :
    ‖angularLog (word w)‖ ≤ Real.pi * (w.length*d) ∧ ‖w.sum‖ ≤ w.length*d ∧
      ‖angularLog (word w) - w.sum‖ ≤ (Real.pi^2+1) * (w.length*d)^2 / 2 :=
  log_approx (word_unit hw) (word_approx hw he)

end KSVacuum.Weak
