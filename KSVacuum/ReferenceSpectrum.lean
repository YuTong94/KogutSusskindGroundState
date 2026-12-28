import KSVacuum.FockSector
import KSVacuum.GaussianTrace

/-!
# Reference spectrum on a symmetry sector

Work with an actual complex Hilbert space. In the normal-mode number
basis, the restricted eigenvectors may mix all occupations of equal
energy. The required identification is stated by Reference.
-/

noncomputable section
open Real Filter
namespace KSVacuum.Oscillator

variable {N M : ℕ} {hn : 0 < N} {r : Plan N M}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {S : HeatSpectrum} {α t : ℝ}

abbrev Reference (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (hn : 0 < N) (r : Plan N M) (α : ℝ) (S : HeatSpectrum) :=
  Sector E S (freq hn r α) (vacuumEnergy hn r α)

theorem reference_ground (h : Reference E hn r α S) :
    S.level 0 = vacuumEnergy hn r α :=
  h.ground (freq_nonneg hn r α)

theorem reference_trace (h : Reference E hn r α S)
    (ha : 1/4 ≤ α) (hu : α ≤ 1) (ht : 1 ≤ t) :
    1 ≤ S.Q t ∧ S.Q t ≤ envelope 1 (2/5) t := by
  have ht' := zero_lt_one.trans_le ht
  exact ⟨S.Q_ge_one ht', (h.trace_bound (fun i => lt_of_lt_of_le (by norm_num)
    (positive_floor hn r ha hu i)) ht').trans (pinned_partition hn r ha hu zero_lt_one ht)⟩

theorem reference_gap (h : Reference E hn r 1 S) : 9/10 ≤ S.gap := by
  apply h.gap (by norm_num)
  intro i
  have he := squared_lower hn r zero_le_one le_rfl i
  have hp := freq_nonneg hn r 1 i
  generalize freq hn r 1 i = w at hp he ⊢
  nlinarith

/-- This time works for all lattice sides and all invariant sectors
containing the Gaussian ground state. -/
structure Threshold where
  T : ℝ
  pos : 1 ≤ T
  estimate : ∀ t ≥ T, envelope 1 (2/5) t ≤ 11/10

theorem threshold_exists : Nonempty Threshold := by
  obtain ⟨T,ht,hu⟩ := uniform_time (show (0:ℝ) < 1/10 by norm_num)
  exact ⟨T,ht,fun t h => (hu t h).trans_eq (by norm_num)⟩

namespace Threshold
variable (q : Threshold)

def periods (δ : ℝ) := 32 * ⌈q.T / (32*δ)⌉₊

def rounded (δ : ℝ) := (q.periods δ:ℝ)*δ

theorem time_bounds {δ : ℝ} (hd : 0 < δ) :
    q.T ≤ q.rounded δ ∧ q.rounded δ < q.T + 32*δ := by
  have h : 0 < 32*δ := by positivity
  have hl := (div_le_iff₀ h).mp (Nat.le_ceil (q.T/(32*δ)))
  have ht : 0 ≤ q.T := zero_le_one.trans q.pos
  have hu := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg ht h.le)) h
  rw [add_mul,div_mul_cancel₀ _ h.ne'] at hu
  unfold rounded periods
  push_cast
  constructor <;> linarith

theorem allowed {δ : ℝ} (hd : 0 < δ) : 0 < q.periods δ ∧ 32 ∣ q.periods δ := by
  have h := (q.pos.trans (q.time_bounds hd).1)
  unfold rounded at h
  exact ⟨Nat.pos_of_ne_zero (fun he => by norm_num [he] at h),dvd_mul_right _ _⟩

theorem small {δ : ℝ} (hd : 0 < δ) (h : Reference E hn r 1 S) :
    S.Q (q.rounded δ) ≤ 11/10 := by
  have ht := (q.time_bounds hd).1
  exact (reference_trace h (by norm_num) le_rfl (q.pos.trans ht)).2.trans (q.estimate _ ht)

end Threshold
end KSVacuum.Oscillator
