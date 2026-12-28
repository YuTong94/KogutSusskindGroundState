import KSVacuum.DigitTail

/-!
# A uniform finite grid on a fixed logarithm cube

The final index is the tail. The K genuine digits stand for half-open
intervals of width 1/(4K) on [−1/8,1/8).
-/

noncomputable section
open MeasureTheory Finset
namespace KSVacuum.Initialization.Cells

variable {K : ℕ}

def locate (K : ℕ) (x : ℝ) := (4*x+1/2)*K

def index (K j : ℕ) : Fin (K+1) := ⟨min j K,by omega⟩

def bin (K : ℕ) (x : ℝ) : Fin (K+1) :=
  if 0 ≤ locate K x then index K ⌊locate K x⌋₊ else Fin.last K

def midpoint (K : ℕ) (i : Fin (K+1)) : ℝ := ((i.val+1/2 : ℝ)/K-1/2)/4

theorem bin_measurable (K : ℕ) : Measurable (bin K) := by
  have h : Measurable (locate K) := by unfold locate; fun_prop
  have t : Measurable (Nat.floor : ℝ → ℕ) := Nat.floor_mono.measurable
  exact Measurable.ite (measurableSet_le measurable_const h)
    ((measurable_of_countable (index K)).comp (t.comp h)) measurable_const

theorem bin_interval (x : ℝ) (h : (bin K x).val < K) :
    ((bin K x).val:ℝ) ≤ locate K x ∧ locate K x < ((bin K x).val:ℝ)+1 := by
  unfold bin at *
  split at h
  next hp =>
    rw [ite_eq_left hp]
    have lt : ⌊locate K x⌋₊ < K := by unfold index at h; simp at h; exact h
    simp only [index,min_eq_left lt.le]
    exact ⟨Nat.floor_le hp,Nat.lt_floor_add_one _⟩
  simp at h

theorem bin_close (hK : 0 < K) (x : ℝ) (h : (bin K x).val < K) :
    |x - midpoint K (bin K x)| ≤ 1 / (8*K) := by
  have hk : 0 < (K:ℝ) := by exact_mod_cast hK
  obtain ⟨a,b⟩ := bin_interval x h
  unfold locate at a b
  unfold midpoint
  rw [abs_le]
  constructor <;> field_simp <;> linarith

def uniform (hK : 0 < K) : Cells (Fin (K+1)) (1 / (8*K)) where
  digit := bin K
  label := bin_measurable K
  centre := midpoint K
  ok i := i.val < K
  blank := 0
  base := hK
  width := by positivity
  close := bin_close hK

theorem uniform_radius (hK : 0 < K) (x : ℝ) (h : |x| < 1/8) :
    (uniform hK).ok ((uniform hK).digit x) := by
  have hk : 0 < (K:ℝ) := by exact_mod_cast hK
  obtain ⟨a,b⟩ := abs_lt.mp h
  have d : 0 ≤ locate K x := mul_nonneg (by linarith) hk.le
  have e : locate K x < K := mul_lt_of_lt_one_left hk (by linarith)
  have q : ⌊locate K x⌋₊ < K := by exact_mod_cast (Nat.floor_le d).trans_lt e
  change (bin K x).val < K
  simp [bin,index,d,q]

end KSVacuum.Initialization.Cells
