import KSVacuum.Packing

/-!
# Uniform Euclidean estimate on the actual linearized periods

The squared row norm contracts by the reciprocal of the nominal pitch.
The product of pitches is comparable to N on the prescribed plan. This
gives an operator bound independent of the starting side length, with
explicit dependence on the fixed ratio m.
-/

noncomputable section
namespace KSVacuum

section
variable {E ι : Type*} [NormedAddCommGroup E]

theorem sq_norm_sum_le (s : Finset ι) (f : ι → E) :
    ‖∑ i ∈ s, f i‖^2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖f i‖^2 := by
  have h := norm_sum_le s f
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  simpa using s.sum_mul_sq_le_sq_mul_sq (fun _ => (1 : ℝ)) (fun i => ‖f i‖)

theorem avg_energy [Fintype ι] [Nonempty ι] [NormedSpace ℝ E] (f : ι → E) :
    (Fintype.card ι : ℝ) * ‖avg f‖^2 ≤ ∑ i, ‖f i‖^2 := by
  have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  rw [avg, norm_smul, Real.norm_of_nonneg (by positivity)]
  have h := sq_norm_sum_le Finset.univ f
  rw [Finset.card_univ] at h
  field_simp
  exact h

end

namespace Plan

theorem regular_ratios (m : ℕ) (hm : 1 < m) (j : ℕ) :
    (regular m hm j).ratios = m^j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [regular, ratios, ih, Grid.pitch, pow_succ, ← mul_assoc,
      Nat.mul_div_cancel_left _ (by positivity : 0 < 32 * m^j), mul_comm]

theorem manuscript_ratios (m : ℕ) (hm : 1 < m) (N : ℕ) :
    N ≤ (32*m) * (manuscript m hm N).2.ratios := by
  let f : (Σ M, Plan N M) → ℕ := fun p => p.2.ratios
  change N ≤ 32*m * f (manuscript m hm N)
  unfold manuscript
  split
  · rename_i h
    change N ≤ _ * (_ * (regular m hm (levels m N)).ratios)
    rw [regular_ratios]
    let K := 32 * m ^ levels m N
    have hp : 0 < K := by unfold K; positivity
    have hd := (first_pitch m hm h).1
    change m ≤ N / K at hd
    have e : N < (N / K + 1) * K := (Nat.div_lt_iff_lt_mul hp).mp (by omega)
    have v : N / K + 1 ≤ m * (N / K) := by
      nlinarith [Nat.mul_le_mul_right (N/K) hm]
    refine (e.le.trans (Nat.mul_le_mul_right K v)).trans ?_
    change m * (N / K) * (32 * m ^ levels m N) ≤ 32*m * (N / K * m ^ levels m N)
    exact le_of_eq (by ring)
  · change N ≤ 32*m * 1
    omega

theorem manuscript_positive (m : ℕ) (hm : 1 < m) (N : ℕ) (hn : 0 < N) :
    0 < (manuscript m hm N).1 := by
  unfold manuscript
  split
  · exact Nat.zero_lt_succ _
  · exact hn

end Plan

namespace Linear

variable {E : Type*} [NormedAddCommGroup E] {N K M : ℕ}

def rowEnergy (N : ℕ) (A : Cochain E) (i : Axis) : ℝ :=
  ∑ j : Fin N, ‖row N A i j.val‖^2

/-- Sum over all microscopic links in direction i, counted exactly once. -/
def linkEnergy (N : ℕ) (A : Cochain E) (i : Axis) : ℝ :=
  ∑ v : Sites N, ‖A (liftSite v) i‖^2

theorem linkEnergy_eq (N : ℕ) (A : Cochain E) (i : Axis) :
    linkEnergy N A i =
      ∑ j : Fin N, ∑ k ∈ Finset.range N, ‖A (move (transverse i j.val) i k) i‖^2 := by
  rw [linkEnergy]
  cases i with
  | x =>
    rw [Fintype.sum_prod_type_right]
    apply Finset.sum_congr rfl
    intro j _
    simpa [liftSite, transverse, Axis.other, move] using
      Fin.sum_univ_eq_sum_range (fun k => ‖A (k, j.val) .x‖^2) N
  | y =>
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j _
    simpa [liftSite, transverse, Axis.other, move] using
      Fin.sum_univ_eq_sum_range (fun k => ‖A (j.val, k) .y‖^2) N

theorem rowEnergy_le (N : ℕ) (A : Cochain E) (i : Axis) :
    rowEnergy N A i ≤ N * linkEnergy N A i := by
  rw [rowEnergy, linkEnergy_eq, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [row, segment_sum]
  simpa only [Finset.card_range] using sq_norm_sum_le (Finset.range N)
    (fun k => A (move (transverse i j.val) i k) i)

variable [NormedSpace ℝ E]

theorem rowEnergy_block (s : Grid N K) {A : Cochain E} (h : Periodic N A) (i : Axis) :
    s.pitch * rowEnergy K (block s A) i ≤ rowEnergy N A i := by
  have hp : (0 : ℝ) < s.pitch := by exact_mod_cast s.pitch_pos
  have : NeZero s.pitch := ⟨s.pitch_pos.ne'⟩
  apply le_of_mul_le_mul_left _ hp
  rw [← mul_assoc, rowEnergy, Finset.mul_sum]
  let f : ℤ → ℝ := fun k => ‖row N A i k‖^2
  have hf : Function.Periodic f (N : ℤ) := fun k => by
    simp only [f, row_periodic h i k]
  refine le_trans ?_ (s.tent_sum hf (fun _ => sq_nonneg _))
  apply Finset.sum_le_sum
  intro j _
  rw [row_block s h]
  simpa only [Draw, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, f] using
    avg_energy (fun t : Draw s.pitch => row N A i (s.knot j.val + shift t))

theorem B_ratios_le (r : Plan N M) (hm : 0 < M) {A : Cochain E}
    (h : Periodic N A) (i : Axis) :
    r.ratios * ‖B r A i‖^2 ≤ rowEnergy N A i := by
  induction r generalizing A with
  | @done N =>
    let j : Fin N := ⟨0, hm⟩
    have k : (‖row N A i j.val‖^2) ≤ rowEnergy N A i :=
      Finset.single_le_sum (f := fun l : Fin N => ‖row N A i l.val‖^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    simpa [Plan.ratios, B, reduce, j, row, transverse] using k
  | step s tail ih =>
    rw [Plan.ratios, Nat.cast_mul, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih hm (block_periodic s h)) (by positivity)).trans
      (rowEnergy_block s h i)

/-- Uniform in N, including the short lattices on which no reduction is made. -/
theorem B_uniform (m : ℕ) (hm : 1 < m) (hn : 0 < N)
    {A : Cochain E} (h : Periodic N A) (i : Axis) :
    ‖B (Plan.manuscript m hm N).2 A i‖^2 ≤ 32 * (m : ℝ) * linkEnergy N A i := by
  let r := (Plan.manuscript m hm N).2
  have hl : (N : ℝ) ≤ 32 * (m : ℝ) * r.ratios := by
    exact_mod_cast Plan.manuscript_ratios m hm N
  have hr := (B_ratios_le r (Plan.manuscript_positive m hm N hn) h i).trans (rowEnergy_le N A i)
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < N by exact_mod_cast hn)
  calc
    _ ≤ 32 * (m : ℝ) * r.ratios * ‖B r A i‖^2 :=
      mul_le_mul_of_nonneg_right hl (sq_nonneg _)
    _ = 32 * (m : ℝ) * (r.ratios * ‖B r A i‖^2) := by ring
    _ ≤ 32 * (m : ℝ) * (N * linkEnergy N A i) :=
      mul_le_mul_of_nonneg_left hr (by positivity)
    _ = _ := by ring

end Linear
end KSVacuum
