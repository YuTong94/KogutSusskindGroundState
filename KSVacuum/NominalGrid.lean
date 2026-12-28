import KSVacuum.SpatialEvents

/-!
# Nominal spacings on the actual sequence of spatial grids

Each pitch multiplies the spacing. The first pitch is rounded down,
so the count times the spacing may fall strictly below the total length.
-/

noncomputable section
namespace KSVacuum.Plan
variable {N K M k : ℕ} {r : Plan N M} {a x : ℝ}

def factor {N M : ℕ} (r : Plan N M) (k : ℕ) : ℕ :=
  match r with
  | .done => 1
  | @step N _ _ s t => if k = N then 1 else s.pitch * t.factor k

def nominal (r : Plan N M) (a : ℝ) (k : ℕ) := a * r.factor k

theorem factor_pos (r : Plan N M) (k : ℕ) : 0 < r.factor k := by
  induction r with
  | done => exact Nat.one_pos
  | step s t ih =>
    rw [factor]
    split
    · exact Nat.one_pos
    · exact Nat.mul_pos s.pitch_pos ih

theorem factor_le (hk : k ∈ r.inputs) : r.factor k * k ≤ N := by
  induction r with
  | done => simp [inputs] at hk
  | @step N K M s t ih =>
    rw [inputs,Finset.mem_insert] at hk
    rw [factor]
    split
    · rename_i e; simp [e]
    · rename_i e
      rw [mul_assoc]
      exact (Nat.mul_le_mul_left _ (ih (hk.resolve_left e))).trans (Nat.div_mul_le_self N K)

theorem nominal_le (ha : 0 < a) (hx : a * N ≤ x) (hk : k ∈ r.inputs) :
    0 < r.nominal a k ∧ r.nominal a k ≤ x / k := by
  have := r.positive_input hk
  have := r.factor_pos k
  unfold nominal
  refine ⟨by positivity,(le_div_iff₀ (by positivity)).mpr ?_⟩
  rw [mul_assoc,← Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (factor_le hk)) ha.le).trans hx

theorem nominal_step (s : Grid N K) (t : Plan K M) {k : ℕ} (hk : k ≠ N) (a : ℝ) :
    (step s t).nominal a k = t.nominal (a * s.pitch) k := by
  rw [nominal,factor,ite_eq_right hk,nominal,Nat.cast_mul,mul_assoc]

theorem nominal_integral (r : Plan N M) (k : ℕ) (a : ℝ) :
    ∃ f : ℕ, 0 < f ∧ r.nominal a k = a * f :=
  ⟨_,r.factor_pos k,rfl⟩

/-- The last input at the chosen nominal scale. -/
structure Terminal (r : Plan N M) (a b : ℝ) (L : ℕ) : Prop where
  mem : L ∈ r.inputs
  value : r.nominal a L = b
  multiple : 32 ∣ L
  largest : ∀ k ∈ r.inputs, r.nominal a k ≤ b ↔ L ≤ k

theorem Terminal.step {s : Grid N K} {t : Plan K M} {L : ℕ} {b : ℝ}
    (g : Terminal t (a*s.pitch) b L) (hlt : K < N) (hab : a ≤ b) :
    Terminal (Plan.step s t) a b L := by
  have el := (inputs_le g.mem).trans_lt hlt
  refine ⟨Finset.mem_insert_of_mem g.mem,(nominal_step s t el.ne _).trans g.value,g.multiple,?_⟩
  intro k hk
  rw [inputs,Finset.mem_insert] at hk
  by_cases e : k = N
  · subst k
    simp [nominal,factor,hab,el.le]
  · rw [nominal_step s t e]
    exact g.largest k (hk.resolve_left e)

theorem nominal_min (r : Plan N M) (ha : 0 < a) (k : ℕ) : a ≤ r.nominal a k := by
  exact le_mul_of_one_le_right ha.le (by exact_mod_cast r.factor_pos k)

theorem Terminal.here {s : Grid N K} {t : Plan K M} (ha : 0 < a)
    (hn : 32 ∣ N) (hlt : K < N) (hs : 1 < s.pitch) :
    Terminal (Plan.step s t) a a N := by
  refine ⟨Finset.mem_insert_self _ _,by simp [nominal,factor],hn,?_⟩
  intro k hk
  rw [inputs,Finset.mem_insert] at hk
  by_cases e : k = N
  · subst k; simp [nominal,factor]
  · have h := (inputs_le (hk.resolve_left e)).trans_lt hlt
    have h' : a < a * s.pitch := lt_mul_of_one_lt_right ha (by exact_mod_cast hs)
    rw [nominal_step s t e]
    exact iff_of_false (not_le.mpr (h'.trans_le (t.nominal_min (by linarith) k))) (not_le.mpr h)

theorem loss_pitch (s : Grid N K) : (N:ℝ) ≤ s.loss * s.pitch * K := by
  unfold Grid.loss
  split
  · rename_i e
    rw [one_mul,mul_comm]
    exact_mod_cast e.le
  · have he : N < (s.pitch+1)*K := (Nat.div_lt_iff_lt_mul s.pos).mp (Nat.lt_succ_self s.pitch)
    have hp := s.pitch_pos
    exact_mod_cast he.le.trans (Nat.mul_le_mul_right K (by omega : s.pitch+1 ≤ 2*s.pitch))

theorem lower (ha : 0 < a) (hk : k ∈ r.inputs) :
    a*N ≤ r.loss * r.nominal a k * k := by
  induction r generalizing a with
  | done => simp [inputs] at hk
  | @step N K M s t ih =>
    rw [inputs,Finset.mem_insert] at hk
    by_cases e : k = N
    · subst k
      have h := (step s t).loss_one
      simp only [nominal,factor,↓reduceIte,Nat.cast_one,mul_one]
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left ha.le h) (by positivity)
    · have h := ih (by have := s.pitch_pos; positivity : 0 < a*s.pitch) (hk.resolve_left e)
      rw [nominal_step s t e,loss]
      calc
        _ ≤ a * (s.loss * s.pitch * K) := mul_le_mul_of_nonneg_left (loss_pitch _) ha.le
        _ = s.loss * (a*s.pitch*K) := by ring
        _ ≤ s.loss * (t.loss * t.nominal (a*s.pitch) k * k) :=
          mul_le_mul_of_nonneg_left h s.loss_ge
        _ = _ := by ring

theorem nominal_lower (h : r.loss ≤ 2) (hx : 0 < x) (hk : k ∈ r.inputs) :
    x ≤ 2*r.nominal (x/N) k * k := by
  have := (r.positive_input hk).trans_le (inputs_le hk)
  have := r.factor_pos k
  have e := lower (by positivity : 0 < x / N) hk
  rw [div_mul_cancel₀ _ (by positivity)] at e
  exact e.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h (by unfold nominal; positivity)) (by positivity))

end KSVacuum.Plan
