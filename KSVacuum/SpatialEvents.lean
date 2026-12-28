import KSVacuum.CurvatureBudget

/-!
# Reducing a first failure to one exact plaquette

If the first failure has side k and the last sampled grid has side L,
a bad exact plaquette must occur on the grid with side max(L,k).
The event on the coarser untested levels thus costs no union over
positions on the finer microscopic lattice.
-/

noncomputable section
open Real
namespace KSVacuum

namespace Plan
variable {N M k : ℕ} {r : Plan N M} {U : Links}

def atSize {N M : ℕ} (r : Plan N M) (U : Links) (k : ℕ) : Links :=
  match r with
  | .done => U
  | @step N _ _ s t => if k = N then U else t.atSize (s.block Profile.exactRule U) k

theorem inputs_le (h : k ∈ r.inputs) : k ≤ N := by
  induction r with
  | done => simp [inputs] at h
  | step s t ih =>
    rw [inputs,Finset.mem_insert] at h
    exact h.elim (fun a => a.le) (fun a => (ih a).trans s.le)

theorem failure_mem {δ : ℕ → ℝ} (h : r.failure U δ k) : k ∈ r.inputs := by
  induction r generalizing U with
  | done => exact False.elim h
  | step s t ih =>
    rw [inputs,Finset.mem_insert]
    rcases h with ⟨h,_⟩ | ⟨_,h⟩
    · exact Or.inl h.symm
    · exact Or.inr (ih h)

theorem atSize_unitary (r : Plan N M) (hu : Unitary U) (k : ℕ) :
    Unitary (r.atSize U k) := by
  induction r generalizing U with
  | done => exact hu
  | step s t ih =>
    rw [atSize]
    split
    · exact hu
    · exact ih (s.block_exact_unitary hu)

theorem atSize_periodic (h : k ∈ r.inputs) (hp : Periodic N U) :
    Periodic k (r.atSize U k) := by
  induction r generalizing U with
  | done => simp [inputs] at h
  | step s t ih =>
    rw [inputs,Finset.mem_insert] at h
    rw [atSize]
    split
    · subst k; exact hp
    · rename_i e
      exact ih (h.resolve_left e) (s.block_periodic _ hp)

end Plan

namespace Weak
variable {N M D k L : ℕ} {r : Plan N M} {x : ℝ} {U : Links}

theorem max_mem (hk : k ∈ r.inputs) (hL : L ∈ r.inputs) : max L k ∈ r.inputs := by
  rcases le_total L k with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem fail_curvature (h : r.Large) (hm : 0 < M) (hp : r.Pitches D)
    (hx : 0 < x) (hc : x ^ η ≤ cap D) (hu : Unitary U)
    (hk : k ∈ r.inputs) (hL : L ∈ r.inputs) (hb : (L:ℝ)^4 * x^η ≤ cap D)
    (hf : r.failure U (radius D) k) :
    ¬ Curvature (r.atSize U (max L k)) ((x/(max L k:ℕ)) ^ η) := by
  induction r generalizing U with
  | done => simp [Plan.inputs] at hk
  | @step N K M s t ih =>
    have ek := Plan.inputs_le hk
    have el := Plan.inputs_le hL
    have he := regular_threshold h hm hx hc
    rw [Plan.Pitches] at hp
    rw [Plan.inputs,Finset.mem_insert] at hk hL
    rw [Plan.failure] at hf
    rw [Plan.atSize]
    split
    · rename_i e
      rw [e]
      intro hcurv
      by_cases et : L = N
      · subst L
        have hN : (1:ℝ) ≤ N := by exact_mod_cast s.pos.trans_le s.le
        have he' := rpow_le_rpow (by positivity) (div_le_self hx.le hN) eta_pos.le
        have hist := continuation hu h hm (D := D) (by rw [Plan.Pitches]; exact hp) hcurv
          ((mul_le_mul_of_nonneg_left he' (by positivity)).trans hb)
        have hk' : k ∈ (Plan.step s t).inputs := by rwa [Plan.inputs,Finset.mem_insert]
        have cost := Plan.failure_cost (r := Plan.step s t) hk' hf
        rw [Plan.penalty_zero hist] at cost
        have := (Plan.step s t).positive_input hk'
        exact (by positivity : (0:ℝ) < (k:ℝ)^4).not_ge cost
      · have ek' : k = N := by omega
        have pass : Curvature U (radius D t.depth) ∧ s.Regular (radius D t.depth) :=
          ⟨fun v => (hcurv v).trans he,regular hp.1 _⟩
        rcases hf with ⟨_,hno⟩ | ⟨_,hf⟩
        · exact hno pass
        · have lt : K < N := by
            have e' : 36 ≤ s.pitch := h.1
            have e'' : 36 * K ≤ N := (Nat.mul_le_mul_right _ e').trans
              (Nat.div_mul_le_self N K)
            have := s.pos
            omega
          exact (not_le.mpr lt) (ek' ▸ Plan.inputs_le (Plan.failure_mem (r := t) hf))
    · rename_i e
      have h₁ : k ≠ N := by omega
      have h₂ : L ≠ N := by omega
      rcases hf with ⟨h₃,_⟩ | ⟨pass,hf⟩
      · exact (h₁ h₃.symm).elim
      · rw [s.block_agrees hu pass.1 pass.2] at hf
        exact ih h.2 hm hp.2 (s.block_exact_unitary hu) (hk.resolve_left h₁)
          (hL.resolve_left h₂) hf

theorem fail_site (h : r.Large) (hm : 0 < M) (hp : r.Pitches D)
    (hx : 0 < x) (hc : x ^ η ≤ cap D) (hu : Unitary U) (hper : Periodic N U)
    (hk : k ∈ r.inputs) (hL : L ∈ r.inputs) (hb : (L:ℝ)^4 * x^η ≤ cap D)
    (hf : r.failure U (radius D) k) {a : ℝ} (ha : 0 < a) (ha' : a ≤ x/(max L k:ℕ)) :
    ∃ v : Sites (max L k),
      a ^ η < roundDistance (plaquette (r.atSize U (max L k)) (liftSite v)) := by
  by_contra! hf'
  apply fail_curvature h hm hp hx hc hu hk hL hb hf
  intro v
  have hj := max_mem hk hL
  rw [← (plaquette_periodic (Plan.atSize_periodic hj hper)).restrict (r.positive_input hj) v]
  have e := (chord_round (plaquette_unitary (r.atSize_unitary hu (max L k))
    (liftSite (residue (r.positive_input hj) v.1, residue (r.positive_input hj) v.2)))).1
  exact le_trans (by linarith [hf' (residue (r.positive_input hj) v.1,
    residue (r.positive_input hj) v.2),rpow_pos_of_pos ha η] : _ ≤ a^η)
    (rpow_le_rpow ha.le ha' eta_pos.le)

end Weak
end KSVacuum
