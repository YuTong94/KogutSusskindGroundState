import KSVacuum.CoverKernelRunPaired

/-!
# Choosing a maximal coarse spacing and rounding each period in units of 32
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

namespace RunPlan
variable {m X Y P : ℕ} {a z : ℝ}

theorem last_power (g : 1 < m) (h : 0 < a) (u : a ≤ z) :
    ∃ i : ℕ, z/m < (m:ℝ)^i * a ∧ (m:ℝ)^i * a ≤ z := by
  have p : 1 < (m:ℝ) := by exact_mod_cast g
  obtain ⟨i,d,e⟩ := exists_nat_pow_near ((one_le_div h).mpr u) p
  refine ⟨i,(div_lt_iff₀ (zero_lt_one.trans p)).mpr ?_,(le_div_iff₀ h).mp d⟩
  rw [pow_succ] at e
  exact ((div_lt_iff₀ h).mp e).trans_eq (by ring)

theorem last_spacing (g : 1 < m) (h : 0 < a) (u : a ≤ z) :
    z/m < a ∨ ∃ j : ℕ, z/m < spacing m m a (j+1) ∧ spacing m m a (j+1) ≤ z := by
  obtain ⟨i,t,w⟩ := last_power g h u
  cases i with
  | zero => exact Or.inl (by simpa using t)
  | succ j => exact Or.inr ⟨j,by simpa only [spacing,pow_succ] using t,
      by simpa only [spacing,pow_succ] using w⟩

def roundBelow (P X : ℕ) := 32 * (X / (32*P))

def roundAbove (P X : ℕ) := roundBelow P X + 32

theorem below_multiple (P X : ℕ) : 32 ∣ roundBelow P X := dvd_mul_right _ _

theorem above_multiple (P X : ℕ) : 32 ∣ roundAbove P X :=
  dvd_add (below_multiple P X) dvd_rfl

theorem below_size (p : 0 < P) (h : 32*P ≤ X) : 32 ≤ roundBelow P X :=
  Nat.le_mul_of_pos_right _ (Nat.div_pos h (by positivity))

theorem round_axis (p : 0 < P) (X : ℕ) :
    roundBelow P X * P ≤ X ∧ X < roundAbove P X * P := by
  have r : roundBelow P X * P = 32*P * (X / (32*P)) := by unfold roundBelow; ring
  rw [roundAbove,Nat.add_mul,r]
  have e := Nat.mod_add_div X (32*P)
  have u := Nat.mod_lt X (show 0 < 32*P by positivity)
  omega

theorem enlarged_axis (p : 0 < P) (h : 32*P ≤ X) :
    X ≤ 2 * (roundBelow P X * P) ∧ roundAbove P X * P ≤ 2 * X := by
  have e := round_axis p X
  have r := Nat.mul_le_mul_right P (below_size p h)
  rw [roundAbove,Nat.add_mul] at e ⊢
  omega

end RunPlan

end KSVacuum.Haar.Forest.Rect.Mesh
