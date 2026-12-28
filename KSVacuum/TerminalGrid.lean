import KSVacuum.NominalGrid

/-!
# The final sampled grid, Proposition 3

Choose the largest nominal spacing at most y. Since only the first
ratio may differ from m, the bracket is strict on the lower side
provided the first step is already below the cutoff.
-/

noncomputable section
namespace KSVacuum.Plan
variable {N K M m : ℕ} {r : Plan N M} {a x y b : ℝ}

structure Cut (r : Plan N M) (a y b : ℝ) (L : ℕ) : Prop extends Terminal r a b L where
  pos : 0 < b
  le : b ≤ y
  max : ∀ k ∈ r.inputs, r.nominal a k ≤ y → r.nominal a k ≤ b

theorem Cut.step {s : Grid N K} {t : Plan K M} {L : ℕ}
    (g : Cut t (a*s.pitch) y b L) (hlt : K < N) (ha : 0 < a) :
    Cut (step s t) a y b L := by
  have h₁ : a ≤ b := by
    rw [← g.value]
    exact (le_mul_of_one_le_right ha.le (by exact_mod_cast s.pitch_pos :
      (1:ℝ) ≤ s.pitch)).trans (t.nominal_min (by have := s.pitch_pos; positivity) L)
  refine ⟨g.toTerminal.step hlt h₁,g.pos,g.le,?_⟩
  intro k hk
  rw [inputs,Finset.mem_insert] at hk
  by_cases e : k = N
  · subst k
    simp [nominal,factor,h₁]
  · rw [nominal_step s t e]
    exact g.max k (hk.resolve_left e)

theorem regular_cut (hm : 1 < m) (j : ℕ) (ha : 0 < a) (hay : a ≤ y)
    (hx : 64*y < x) (hL : x ≤ 2*a*(32*(m:ℝ)^j)) :
    ∃ L b, Cut (regular m hm j) a y b L ∧ y < b*m := by
  induction j generalizing a with
  | zero =>
    simp only [pow_zero,mul_one] at hL
    linarith
  | succ j ih =>
    rw [regular]
    have hj : 0 < 32*m^j := by positivity
    have hlt : 32*m^j < 32*m^(j+1) := by
      rw [pow_succ,← mul_assoc]
      exact lt_mul_of_one_lt_right hj hm
    let s : Grid (32*m^(j+1)) (32*m^j) := ⟨hj,hlt.le⟩
    let t := regular m hm j
    have hs : s.pitch = m := by
      rw [Grid.pitch,pow_succ,← mul_assoc,Nat.mul_div_cancel_left _ hj]
    change ∃ L b, Cut (step s t) a y b L ∧ _
    by_cases h : a*m ≤ y
    · rw [pow_succ] at hL
      obtain ⟨L,b,hb,he⟩ := ih (a := a*m) (by positivity) h (by linarith)
      rw [show (m:ℝ) = s.pitch by exact_mod_cast hs.symm] at hb
      exact ⟨L,b,hb.step hlt ha,he⟩
    · refine ⟨_,a,⟨Terminal.here ha (dvd_mul_right _ _) hlt (by rwa [hs]),ha,hay,?_⟩,
        lt_of_not_ge h⟩
      intro k hk hky
      rw [inputs,Finset.mem_insert] at hk
      by_cases e : k = 32*m^(j+1)
      · subst k; simp [nominal,factor]
      · rw [nominal_step s t e,hs] at hky
        exact (h ((t.nominal_min (by positivity) k).trans hky)).elim

theorem first_width (s : Grid N K) (hx : 0 < x) :
    x ≤ 2*(x/N*s.pitch)*K := by
  have hn := s.pos.trans_le s.le
  have e : (N:ℝ) ≤ 2 * s.pitch * (K:ℝ) := by
    have he : N < (s.pitch+1)*K := (Nat.div_lt_iff_lt_mul s.pos).mp (Nat.lt_succ_self s.pitch)
    have hp := s.pitch_pos
    exact_mod_cast he.le.trans (Nat.mul_le_mul_right K (by omega : s.pitch+1 ≤ 2*s.pitch))
  calc
    _ = x / N * N := (div_mul_cancel₀ _ (by positivity)).symm
    _ ≤ x / N * (2 * s.pitch * (K:ℝ)) := mul_le_mul_of_nonneg_left e (by positivity)
    _ = _ := by ring

theorem manuscript_cut (hm : 1 < m) (hx : 0 < x) (hy : 0 < y)
    (hxy : 64*y < x) (hn : (m:ℝ)^2 * x ≤ N * y) :
    ∃ L b, Cut (manuscript m hm N).2 (x/N) y b L ∧ y < b*m := by
  have hm' : (1:ℝ) < m := by exact_mod_cast hm
  have hsize : 32*m ≤ N := by
    have h : (m:ℝ) ≤ (m:ℝ)^2 := by nlinarith
    have h' : 32*(m:ℝ)*y ≤ N*y := by
      linarith [show (0:ℝ) < m*y by positivity,mul_le_mul_of_nonneg_right h hx.le,mul_lt_mul_of_pos_left hxy (by positivity : (0:ℝ) < m)]
    exact_mod_cast le_of_mul_le_mul_right h' hy
  have hN : 0 < N := lt_of_lt_of_le (by positivity : 0 < 32*m) hsize
  let K := 32 * m ^ levels m N
  have hK : 0 < K := by unfold K; positivity
  have hlt : K < N := (lt_mul_of_one_lt_left hK hm).trans_le (first_size m hm hsize).1
  let s : Grid N K := ⟨hK,hlt.le⟩
  have hp : (s.pitch:ℝ) < (m:ℝ)^2 := by exact_mod_cast (first_pitch m hm hsize).2
  have ha : 0 < x / N * s.pitch := by have := s.pitch_pos; positivity
  have hle : x / N * s.pitch ≤ y := by
    rw [div_mul_eq_mul_div,div_le_iff₀' (by positivity)]
    linarith [mul_lt_mul_of_pos_right hp hx]
  have e := first_width s hx
  unfold K at e
  push_cast at e
  obtain ⟨L,b,g,hb⟩ := regular_cut hm (levels m N) ha hle hxy e
  rw [manuscript,dite_eq_left hsize]
  exact ⟨L,b,g.step hlt (by positivity),hb⟩

end KSVacuum.Plan
