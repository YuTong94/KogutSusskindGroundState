import KSVacuum.SpatialTail
import KSVacuum.PeriodError

/-!
# Deterministic continuation past the last tested spacing

Levels are numbered backwards from the final reduction. The geometric
budget is summable and dominates the tested radius at every fine level.
At a terminal input of side L the stronger condition L⁴ δ ≤ cap suffices
to protect every remaining reduction.
-/

noncomputable section
open Real Finset
namespace KSVacuum.Weak
variable {N K M D : ℕ} {r : Plan N M} {x : ℝ}

def η : ℝ := 49/100
def cap (D : ℕ) : ℝ := 1/(16*(D:ℝ)^2)
def radius (D j : ℕ) := cap D / 2^j

theorem eta_pos : 0 < η := by unfold η; norm_num

theorem cap_pos (hd : 0 < D) : 0 < cap D := by unfold cap; positivity

theorem radius_ge (D j : ℕ) : 0 ≤ radius D j := by unfold radius cap; positivity

theorem regular {s : Grid N K} (hd : s.pitch ≤ D) (j : ℕ) :
    s.Regular (radius D j) := by
  have hp := s.pitch_pos.trans_le hd
  have hd' : (s.pitch:ℝ) ≤ D := by exact_mod_cast hd
  have h := radius_ge D j
  unfold Grid.Regular Grid.radiusError
  have e : radius D j ≤ cap D := div_le_self (cap_pos hp).le (one_le_pow₀ (by norm_num))
  calc
    _ ≤ 4 * (D:ℝ)^2 * cap D := by gcongr
    _ = 1/4 := by unfold cap; field_simp; ring

theorem radius_sum (D l : ℕ) : ∑ j ∈ range l, radius D j ≤ 2 * cap D := by
  refine (Scales.sum_spacing l (radius_ge D) ?_).trans_eq (by simp [radius])
  intro i _
  unfold radius
  rw [pow_succ]
  field_simp
  exact le_rfl

def rateCap (m : ℕ) := 128 * exp (growth (m^2) * (2*cap (m^2)))

theorem rateCap_pos (m : ℕ) : 0 < rateCap m := by unfold rateCap; positivity

theorem rate_bound (m : ℕ) (hm : 1 < m) (N : ℕ) :
    pinRate m hm N (radius (m^2)) ≤ rateCap m := by
  unfold pinRate rateCap
  have h : 0 ≤ growth (m^2) := by unfold growth; positivity
  gcongr
  exact radius_sum _ _

theorem depth_growth (h : r.Large) (hm : 0 < M) : 16^r.depth * M ≤ N := by
  induction r with
  | done => simp [Plan.depth]
  | @step N K M s t ih =>
    rw [Plan.Large] at h
    rw [Plan.depth,pow_succ',mul_assoc]
    exact (Nat.mul_le_mul (by omega : 16 ≤ s.pitch) (ih h.2 hm)).trans
      (Nat.div_mul_le_self N K)

theorem depth_input {s : Grid N K} {t : Plan K M}
    (h : (Plan.step s t).Large) (hm : 0 < M) :
    ((2:ℝ)^t.depth)^4 ≤ N := by
  have e := depth_growth h hm
  rw [Plan.depth,pow_succ] at e
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  norm_num
  exact_mod_cast (show 16^t.depth ≤ N by
    exact (Nat.le_mul_of_pos_right _ (by decide : 0 < 16)).trans
      ((Nat.le_mul_of_pos_right _ hm).trans e))

theorem regular_threshold {s : Grid N K} {t : Plan K M}
    (h : (Plan.step s t).Large) (hm : 0 < M)
    (hx : 0 < x) (hc : x ^ η ≤ cap D) :
    (x/(N:ℝ)) ^ η ≤ radius D t.depth := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast s.pos.trans_le s.le
  have hn' : (0:ℝ) < N := by linarith
  have hd : (2:ℝ)^t.depth ≤ (N:ℝ)^η := by
    apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity)
    rw [← rpow_mul_natCast hn'.le]
    refine (depth_input h hm).trans ?_
    exact (rpow_one (N:ℝ)).symm.le.trans (rpow_le_rpow_of_exponent_le hn (by unfold η; norm_num))
  have : 0 ≤ cap D := (by positivity : 0 ≤ x ^ η).trans hc
  rw [div_rpow hx.le hn'.le, radius]
  gcongr

theorem continuation {U : Links} (hu : Unitary U) (h : r.Large) (hm : 0 < M)
    (hp : r.Pitches D) {d : ℝ} (hc : Curvature U d) (hb : (N:ℝ)^4 * d ≤ cap D) :
    r.History Smoothing.profile U (radius D) := by
  induction r generalizing d U with
  | done => trivial
  | @step N K M s t ih =>
    have hd := hc.nonneg
    have he := depth_input h hm
    rw [Plan.Large] at h
    rw [Plan.Pitches] at hp
    have hm' := regular hp.1 t.depth
    have hn : (1:ℝ) ≤ N := by exact_mod_cast s.pos.trans_le s.le
    have h₁ : (2:ℝ)^t.depth ≤ (N:ℝ)^4 :=
      (le_self_pow₀ (one_le_pow₀ (by norm_num)) (by decide : 4 ≠ 0)).trans
        (he.trans (le_self_pow₀ hn (by decide)))
    have h₂ : d ≤ radius D t.depth :=
      (le_div_iff₀' (by positivity)).mpr ((mul_le_mul_of_nonneg_right h₁ hd).trans hb)
    have hs : s.Regular d := (mul_le_mul_of_nonneg_left h₂ (by positivity :
      0 ≤ 4*(s.pitch:ℝ)^2)).trans hm'
    rw [Plan.History]
    refine ⟨fun v => (hc v).trans h₂,hm',ih (s.block_regular_unitary hu hc hs _) h.2 hm
      hp.2 (s.block_curvature hu hc hs _) ?_⟩
    have hk : (K:ℝ)*s.pitch ≤ N := by
      exact_mod_cast (show K*s.pitch ≤ N by rw [mul_comm]; exact Nat.div_mul_le_self N K)
    have h₃ : (36:ℝ) ≤ s.pitch := by exact_mod_cast h.1
    calc
      _ = (K:ℝ)^4 * (36 * s.pitch^2) * d := by ring
      _ ≤ (K:ℝ)^4 * ((s.pitch:ℝ)^2 * s.pitch^2) * d := by gcongr; nlinarith
      _ = ((K:ℝ)*s.pitch)^4 * d := by ring
      _ ≤ (N:ℝ)^4 * d := by gcongr
      _ ≤ _ := hb

end KSVacuum.Weak
