import KSVacuum.CompressedCharge

/-!
# The common final spin compression, §§7.4 and 8.1

All candidates have the same final operator. A physical gap bound
suffices for the unrestricted compressed gap, simplicity, physical
membership and pure-state accuracy at logarithmic additional spin.
-/

noncomputable section
namespace KSVacuum.Physical.Poly

variable {N m m' n p c : ℕ} {hn : 0 < N} {hm : 1 < m} {g x ε : ℝ}

theorem common_final (hn : 0 < N) (hm : 1 < m) (hm' : 1 < m') (x : ℝ)
    (n : ℕ) (j : Sector) :
    compressed (embed hn j n) hm x 0 = compressed (embed hn j n) hm' x 0 := by
  have h : multiplier hn hm x 0 = multiplier hn hm' x 0 := by
    ext v
    simp [multiplier_apply]
  rw [compressed,h]
  rfl

def finalGap (x g : ℝ) := min g (3*x/64)

structure FinalVacuum (hn : 0 < N) (hm : 1 < m) (x g ε : ℝ) (n : ℕ) : Prop where
  separation : g/2 ≤ Variational.gap (energy (embed hn .full n) hm x 0)
  states : ∃ (v : States hn .full) (w : band hn .full n),
    ‖v‖ = 1 ∧ v.val ∈ invariant hn ∧
    form hn hm .full x 0 v = Variational.first (form hn hm .physical x 0) ∧
    ‖w‖ = 1 ∧ w.val ∈ invariant hn ∧
    compressed (embed hn .full n) hm x 0 w =
      (Variational.first (energy (embed hn .full n) hm x 0):ℂ) • w ∧
    pureDistance v (embed hn .full n w) ≤ ε/8 ∧
    ∀ w' : band hn .full n, ‖w'‖ = 1 →
      energy (embed hn .full n) hm x 0 w' =
        Variational.first (energy (embed hn .full n) hm x 0) →
      ∃ z : ℂ, ‖z‖ = 1 ∧ z • w = w'

theorem final_vacuum (hN : 2 ≤ N) (hx : 0 < x)
    (hg : 0 < g) (hl : g ≤ gap hn hm x 0)
    (hc : Offset x (finalGap x g) c) (he : (1/2:ℝ)^p ≤ ε) (he' : ε ≤ 1)
    (hk : start N x + extra N p c ≤ n) :
    FinalVacuum hn hm x (finalGap x g) ε n := by
  have hG : 0 < finalGap x g := lt_min hg (by positivity)
  have l : finalGap x g ≤ Variational.gap (form hn hm .full x 0) :=
    (min_le_min hl le_rfl).trans (unrestricted_gap hn hN hm hx le_rfl)
  obtain ⟨v,hv,eq,d⟩ := endpoint_gap hn hN .full hx hG l hc he he' hk
  obtain ⟨w,hw,ew,hw',hs⟩ := d.vacuum
  let q := fullProblem hN hm hx (le_refl (0:ℝ))
  have eq' : Variational.first (form hn hm .full x 0) = q.level 0 :=
    (Variational.levels q.diagonal.discrete).1
  have v₀ : v ∈ q.bottom := q.bottom_iff.mpr (by rw [hv,one_pow,mul_one]; exact eq.trans eq')
  have hε : 0 < ε := lt_of_lt_of_le (by positivity) he
  have a : finalGap x g * (ε/8)^2 < 3*x/64 :=
    (mul_lt_of_lt_one_right hG (by nlinarith)).trans_le (min_le_right _ _)
  exact ⟨d.gap,v,w,hv,ground_fixed hN hx le_rfl v₀,
    eq.trans (unrestricted_first hn hN hm hx le_rfl),hw,
    low_fixed hN hx le_rfl ew (d.upper.trans_lt (by linarith only [a])),ew,hw',hs⟩

theorem uniform_final (hx : 0 < x) (h : PathBound hm x g) :
    ∃ c : ℕ, ∀ {N : ℕ} (s : Size N) {n p : ℕ} {ε : ℝ},
      (1/2:ℝ)^p ≤ ε → ε ≤ 1 → start N x + extra N p c ≤ n →
      FinalVacuum s.pos hm x (finalGap x g) ε n := by
  obtain ⟨c,hc⟩ := offset_exists hx
    (show 0 < finalGap x g from lt_min h.positive (by positivity))
  refine ⟨c,fun {_} s {_ _ _} he he' hk => ?_⟩
  exact final_vacuum (by have := s.four; omega) hx h.positive
    (h.second s le_rfl zero_le_one) hc he he' hk

end KSVacuum.Physical.Poly
