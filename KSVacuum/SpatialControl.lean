import KSVacuum.PlaquetteTail

/-!
# Closing the spatial error budget

The three constants are fixed before x tends to zero. Each law may use
different spacings and a different number of fine lattice sites.
-/

noncomputable section
open Real
namespace KSVacuum.Weak

structure Parameters where
  c : ℝ
  pos : 0 < c
  H : ℝ
  D : ℝ

def gradientCost (m : ℕ) := rateCap m * m

theorem gradientCost_nonneg (m : ℕ) : 0 ≤ gradientCost m :=
  mul_nonneg (rateCap_pos m).le (by positivity)

structure Control (m : ℕ) (p : Parameters) (x : ℝ) : Prop where
  upper : x ≤ 1
  tests : x ^ η ≤ cap (m^2)
  last : ∀ L : ℕ, (L:ℝ) ≤ p.H * R x ^ 2 → (L:ℝ)^4 * x^η ≤ cap (m^2)
  penalty : ∀ (N : ℕ) (hm : 1 < m) (B : ℝ), B ≤ p.D * R x ^ 7 →
    exp (1+B) * (pinRate m hm N (radius (m^2)) / x *
      ∑ k ∈ (Plan.manuscript m hm N).2.inputs, envelope p.c x k * (k:ℝ)^4) ≤ 1

theorem control {m : ℕ} (hm : 1 < m) (p : Parameters) : small (Control m p) := by
  have hcap := cap_pos (D := m^2) (by positivity)
  have ht := tilted_penalty (half_pos p.pos) (Scales.constant_pos (half_pos p.pos) 2).le
    p.D (rateCap m) (rateCap_pos m).le zero_lt_one
  apply (((eventual_decay eta_pos 1 0 hcap).and
    (eventual_decay eta_pos (p.H^4) 8 hcap)).and ht).mono
  rintro x hx' hx ⟨⟨h₁,h₂⟩,h₃⟩
  refine ⟨hx.le,by simpa using h₁,?_,?_⟩
  · intro L hL
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hL 4)
      (by positivity)).trans (by simpa [mul_pow, ← pow_mul] using h₂)
  · intro N hm' B hB
    exact h₃ (Plan.manuscript m hm' N).2 (envelope p.c x) B
      (pinRate m hm' N (radius (m^2))) hB (by unfold pinRate; positivity)
      (rate_bound m hm' N) (fun _ _ => le_rfl)

theorem manuscript_pos {N m : ℕ} (hm : 1 < m) (hn : 0 < N) :
    0 < (Plan.manuscript m hm N).1 := by
  unfold Plan.manuscript
  split
  · exact (by decide : 0 < 32)
  · exact hn

end KSVacuum.Weak
