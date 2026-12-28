import KSVacuum.QuaternionError
import KSVacuum.LinearBound

/-!
# Explicit polynomial cubic remainder in Lemma 2

No smallness cutoff is required. A global bound in the maximum link norm
also applies to the Euclidean norm, which dominates each component.
-/

noncomputable section
open scoped Quaternion
namespace KSVacuum

def LinkApprox (U A : Links) (ε : ℝ) : Prop := ∀ v i, Approx (U v i) (A v i) ε

namespace Grid
variable {N K : ℕ} (s : Grid N K)

theorem detour_length (v : Site) (i : Axis) (t : Sample s.pitch) :
    ((offset t).1.natAbs + (offset t).2.natAbs) + (s.span v i).natAbs +
      ((offset t).1.natAbs + (offset t).2.natAbs) ≤ 5*s.pitch := by
  obtain ⟨hx,hy⟩ := offset_support t
  have h := s.knot_step (index v i)
  have hp := s.span_pos v i
  unfold span at hp ⊢
  omega

end Grid

namespace LinkApprox
open Axis
variable {U A : Links} {ε : ℝ} (h : LinkApprox U A ε)
include h

theorem nonneg : 0 ≤ ε := (h 0 x).nonneg
theorem ball : Ball U := fun v i => (h v i).ball

theorem on_segment (v : Site) (i : Axis) (n : ℕ) :
    Approx (segment U v i n) (Linear.segment A v i n) (n * ε) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    exact Approx.one
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, segment, Linear.segment]
    exact ih.mul (h _ _)

theorem on_line (v : Site) (i : Axis) (k : ℤ) :
    Approx (line U v i k) (Linear.line A v i k) (k.natAbs * ε) := by
  unfold line Linear.line
  split
  · rw [show k.natAbs = k.toNat by omega]
    exact h.on_segment _ _ _
  · rw [show k.natAbs = (-k).toNat by omega]
    exact (h.on_segment _ _ _).reverse

theorem on_connector (v t : Site) :
    Approx (connector U v t) (Linear.connector A v t)
      (((t.1.natAbs + t.2.natAbs : ℕ) : ℝ) * ε) := by
  rw [Nat.cast_add, add_mul]
  exact (h.on_line _ _ _).mul (h.on_line _ _ _)

theorem on_detour {N K : ℕ} (s : Grid N K) (v : Site) (i : Axis) (t : Sample s.pitch) :
    Approx (detour U (s.anchor v) i (s.span v i) (offset t))
      (Linear.detour A (s.anchor v) i (s.span v i) (offset t)) (5 * s.pitch * ε) := by
  rw [Linear.detour, sub_eq_add_neg]
  apply Approx.mono (((h.on_connector _ _).mul (h.on_line _ _ _)).mul
    (h.on_connector _ _).reverse)
  rw [← add_mul, ← add_mul]
  apply mul_le_mul_of_nonneg_right _ h.nonneg
  exact_mod_cast s.detour_length v i t

theorem on_block {N K : ℕ} (s : Grid N K) (p : Profile) :
    LinkApprox (s.block p U) (Linear.block s A) (15 * s.pitch * ε) := by
  have : NeZero s.pitch := ⟨s.pitch_pos.ne'⟩
  intro v i
  have ha : Approx (s.mean U v i) (Linear.block s A v i) (5 * s.pitch * ε) :=
    Approx.average (h.on_detour s v i)
  rw [show (15:ℝ)*s.pitch*ε = 3*(5*s.pitch*ε) by ring]
  exact ha.normalize p (s.straight U v i) (line_ball h.ball _ _ _)

theorem on_plan {N M : ℕ} (r : Plan N M) (p : Profile) :
    LinkApprox (r.reduce p U) (Linear.reduce r A) (15^r.depth * r.ratios * ε) := by
  induction r generalizing U A ε with
  | done => simpa [Plan.depth, Plan.ratios, Plan.reduce, Linear.reduce] using h
  | step s tail ih =>
    rw [Plan.depth, Plan.ratios, Nat.cast_mul, pow_succ,
      show (15:ℝ)^tail.depth * 15 * (s.pitch * (tail.ratios : ℝ)) * ε =
        15^tail.depth * tail.ratios * (15*s.pitch*ε) by ring]
    exact ih (h.on_block s p)

theorem on_period {N M : ℕ} (r : Plan N M) (p : Profile) (i : Axis) :
    Approx (r.period p U i) (Linear.B r A i) (15^r.depth * N * ε) := by
  apply ((h.on_plan r p).on_segment 0 i M).mono
  have hp := r.ratios_le
  have hr : (r.ratios : ℝ) * M ≤ N := by exact_mod_cast hp
  calc
    _ = (15:ℝ)^r.depth * (r.ratios * (M : ℝ)) * ε := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr (by positivity)) h.nonneg

end LinkApprox

theorem angular_linkApprox {A : Links} (h : Angular A) {ε : ℝ} (he : ∀ v i, ‖A v i‖ ≤ ε) :
    LinkApprox (expLinks A 1) ((1/2 : ℝ) • A) (ε/2) := by
  intro v i
  simp only [Pi.smul_apply, expLinks, one_smul]
  apply (Approx.exponential (a := (1/2:ℝ) • A v i) (by simp [h v i])).mono
  rw [norm_smul_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  linarith [he v i]

namespace Plan

/-- The estimate used before specializing to the manuscript grid. -/
theorem pin_cubic {N M : ℕ} (r : Plan N M) (p : Profile) {A : Links} (h : Angular A)
    {ε : ℝ} (he : ∀ v i, ‖A v i‖ ≤ ε) :
    |r.pin p (expLinks A 1) -
      1/2 * (‖Linear.B r A .x‖^2 + ‖Linear.B r A .y‖^2)| ≤
      12 * (15^r.depth * N * (ε/2))^3 := by
  let e := 15^r.depth * N * (ε/2)
  have herr (i : Axis) :
      |‖r.period p (expLinks A 1) i - 1‖^2 - (1/2 * ‖Linear.B r A i‖)^2| ≤ 3*e^3 := by
    have k := ((angular_linkApprox h he).on_period r p i).squared_error
    rwa [Linear.B_smul, norm_smul_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)] at k
  rw [pin, abs_le]
  have hx := abs_le.mp (herr .x)
  have hy := abs_le.mp (herr .y)
  change - (12*e^3) ≤ _ ∧ _ ≤ 12*e^3
  constructor <;> linarith

theorem manuscript_growth (m : ℕ) (hm : 1 < m) (N : ℕ) (hn : 0 < N) :
    15 ^ (manuscript m hm N).2.depth ≤ 16 * N ^ 4 := by
  calc
    _ ≤ 16 ^ (Nat.log 2 N + 1) := (Nat.pow_le_pow_left (by decide : 15 ≤ 16) _).trans
      (Nat.pow_le_pow_right (by decide) (manuscript_depth m hm N))
    _ = 16 * (2 ^ Nat.log 2 N)^4 := by
      rw [pow_succ, mul_comm, ← pow_mul, mul_comm _ 4, pow_mul]
      rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 hn.ne') 4)

theorem large_ratio_growth (m : ℕ) (hm : 1 < m) (hm' : 15 ≤ m) (N : ℕ) (hn : 0 < N) :
    15 ^ (manuscript m hm N).2.depth ≤ N := by
  let f : (Σ M, Plan N M) → ℕ := fun p => p.2.depth
  change 15 ^ f (manuscript m hm N) ≤ N
  unfold manuscript
  split
  · rename_i he
    change 15 ^ ((regular m hm (levels m N)).depth+1) ≤ _
    rw [regular_depth, pow_succ, mul_comm]
    refine le_trans ?_ (first_size m hm he).1
    exact Nat.mul_le_mul hm' ((Nat.pow_le_pow_left hm' _).trans
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 32)))
  · exact hn

end Plan

/-- Uniform explicit form of the cubic remainder. The constant and
exponent are deliberately loose to allow every m ≥ 2. -/
theorem pinN_cubic (m : ℕ) (hm : 1 < m) (N : ℕ) (hn : 0 < N) (p : Profile)
    {A : Links} (h : Angular A) {ε : ℝ} (he : ∀ v i, ‖A v i‖ ≤ ε) :
    |pinN m hm N p (expLinks A 1) -
      1/2 * (‖Linear.B (Plan.manuscript m hm N).2 A .x‖^2 +
             ‖Linear.B (Plan.manuscript m hm N).2 A .y‖^2)| ≤
      6144 * (N : ℝ)^15 * ε^3 := by
  let r := (Plan.manuscript m hm N).2
  have hp : (15 : ℝ)^r.depth ≤ 16*N^4 := by exact_mod_cast Plan.manuscript_growth m hm N hn
  have hε := (norm_nonneg _).trans (he 0 .x)
  apply (r.pin_cubic p h he).trans
  calc
    _ ≤ 12 * (16*(N : ℝ)^4 * N * (ε/2))^3 := by gcongr
    _ = _ := by ring

end KSVacuum
