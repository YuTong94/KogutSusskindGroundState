import KSVacuum.TerminalPin
import KSVacuum.TreeChart

/-!
# Pin suppression and control of terminal spatial angles

The estimates are pointwise. In particular they hold simultaneously
for all colour frames and for every value of the temporal closure.
-/

noncomputable section
open Real Finset
namespace KSVacuum.Weak
variable {L M : ℕ} {r : Plan L M} {x ε : ℝ} {U : Links}

theorem pin_small (hr : r.Large) (hl : 0 < L) (hu : Ball U)
    (he : ∀ v i, ‖U v i - 1‖ ≤ ε) :
    r.pin Smoothing.profile U ≤ 4 * (L:ℝ)^4 * ε^2 := by
  let I : Links := fun _ _ => 1
  have hI : Unitary I := fun _ _ => norm_one
  have hf : Flat I := fun _ => rfl
  have h : Near U I ε := ⟨hu,hI.ball,he⟩
  have e (i : Axis) : ‖r.period Smoothing.profile U i - 1‖ ≤ (L:ℝ)^2 * ε := by
    have hs (n : ℕ) : segment I 0 i n = 1 := by
      induction n with
      | zero => rfl
      | succ n ih => simp [segment,ih,I]
    have hp := h.period r i
    rw [r.period_of_flat _ hI hf,winding,hs] at hp
    rw [sq]
    exact hp.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hr.twenty hl) (by positivity)) h.nonneg)
  unfold Plan.pin
  linarith only [pow_le_pow_left₀ (norm_nonneg _) (e .x) 2,
    pow_le_pow_left₀ (norm_nonneg _) (e .y) 2]

theorem ball_weight (hr : r.Large) (hl : 0 < L) (hx : 0 < x)
    {ι : Type*} [Fintype ι] {A : ι → Links} {α δ : ℝ}
    (hd : 0 < δ) (ha' : α ≤ 1)
    (hu : ∀ j, Ball (A j)) (he : ∀ j v i, ‖A j v i - 1‖ ≤ x^2) :
    α*δ/x * ∑ j, r.pin Smoothing.profile (A j) ≤
      (Fintype.card ι * δ) * (4 * (L:ℝ)^4 * x^3) := by
  calc
    _ ≤ 1*δ/x * ∑ _j : ι, 4 * (L:ℝ)^4 * (x^2)^2 := by
      have h := sum_le_sum (s := univ) fun j _ => pin_small hr hl (hu j) (he j)
      have h' := sum_nonneg (s := univ) fun j _ => (r.pin_bounds Smoothing.profile (hu j)).1
      gcongr
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]; field_simp

theorem period_cost (r : Plan L M) (U : Links) (i : Axis) :
    2 * ‖r.period Smoothing.profile U i - 1‖^2 ≤ r.pin Smoothing.profile U := by
  unfold Plan.pin
  cases i <;> nlinarith [sq_nonneg ‖r.period Smoothing.profile U .x - 1‖,
    sq_nonneg ‖r.period Smoothing.profile U .y - 1‖]

theorem discard (r : Plan L M) (hx : 0 < x) {α δ : ℝ}
    (hd : 0 < δ) (ha : 1/2 ≤ α)
    {ι : Type*} [Fintype ι] {A : ι → Links} (j : ι) (i : Axis)
    (h : x^η ≤ ‖r.period Smoothing.profile (A j) i - 1‖) :
    exp (-(α*δ/x * ∑ k, r.pin Smoothing.profile (A k))) ≤ Scales.tail δ x := by
  have e : (x^η)^2 / x = x^(-Scales.q) := by
    rw [← rpow_mul_natCast hx.le,← rpow_sub_one hx.ne']
    norm_num [Scales.q,η]
  rw [Scales.tail,neg_mul,exp_le_exp,neg_le_neg_iff,← e]
  have ht : 2 * (x^η)^2 ≤ ∑ k, r.pin Smoothing.profile (A k) := by
    apply le_trans _ (single_le_sum (f := fun k => r.pin Smoothing.profile (A k))
      (fun k _ => (by unfold Plan.pin; positivity)) (mem_univ j))
    apply le_trans _ (period_cost r _ i)
    gcongr
  calc
    _ = 1/2 * δ/x * (2*(x^η)^2) := by ring
    _ ≤ _ := by gcongr

theorem angular_bound (hr : r.Large) (hl : 0 < L) (hu : Unitary U) (hp : Periodic L U)
    (hc : Curvature U ε) (hy : ∀ i, ‖r.period Smoothing.profile U i - 1‖ ≤ ε)
    (v : Site) (i : Axis) : ‖residualLog hl U v i‖ ≤ 4*Real.pi*(L:ℝ)^4 * ε := by
  have hg := gauge_unitary (tree_frame hl hu) hu v i
  rw [residualLog,(angularLog_spec hg).2.1]
  apply (chord_round hg).2.trans
  have e := norm_sub_le_norm_sub_add_norm_sub (winding U L i)
    (r.period Smoothing.profile U i) 1
  rw [norm_sub_rev (winding U L i) (r.period Smoothing.profile U i)] at e
  have ew := e.trans (add_le_add (r.period_error hr Smoothing.profile hu hc i) (hy i))
  have h₀ : (1:ℝ) ≤ L := by exact_mod_cast hl
  have he : 0 ≤ ε := hc.nonneg
  have h₁ := mul_le_mul_of_nonneg_right (le_self_pow₀ h₀ (by decide : 4 ≠ 0)) he
  have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h₀ (by decide : 2 ≤ 4)) he
  have h₃ := mul_le_mul_of_nonneg_right (one_le_pow₀ h₀ (n := 4)) he
  rw [show 4*Real.pi*(L:ℝ)^4 * ε = Real.pi*(4*L^4*ε) by ring]
  apply mul_le_mul_of_nonneg_left _ pi_pos.le
  linarith only [tree_residual hl hu hp hc v i, ew, h₁, h₂, h₃]

end KSVacuum.Weak
