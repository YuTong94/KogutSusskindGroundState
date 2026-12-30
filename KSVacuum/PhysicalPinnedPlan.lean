import KSVacuum.Grid

/-!
# The maximal first spatial count in the pinned Hamiltonian
-/

namespace KSVacuum.Physical.FixedBox.Spatial

variable {N m : ℕ}

/-- The selected count is feasible, and the next count would be too large. -/
theorem first_iff (hm : 1 < m) (h : 32*m ≤ N) (j : ℕ) :
    j = Plan.levels m N ↔ m * (32*m^j) ≤ N ∧ N < m^2 * (32*m^j) := by
  constructor
  · rintro rfl
    exact Plan.first_size m hm h
  rintro ⟨lo,hi⟩
  apply Nat.le_antisymm (Plan.first_maximal m hm lo)
  by_contra e
  have step_le : j+1 ≤ Plan.levels m N := by omega
  apply (not_le.mpr hi)
  calc
    m^2 * (32*m^j) = m * (32*m^(j+1)) := by rw [pow_succ m j]; ring
    _ ≤ m * (32*m^Plan.levels m N) :=
      Nat.mul_le_mul_left m (Nat.mul_le_mul_left 32 (Nat.pow_le_pow_right (by omega) step_le))
    _ ≤ N := (Plan.first_size m hm h).1

/-- One floor-knot subdivision followed by exactly j regular subdivisions. -/
theorem plan_step (hm : 1 < m) {j : ℕ}
    (lo : m * (32*m^j) ≤ N) (hi : N < m^2 * (32*m^j)) :
    ∃ g : Grid N (32*m^j), Plan.manuscript m hm N = ⟨32,Plan.step g (Plan.regular m hm j)⟩ := by
  have h : 32*m ≤ N := by
    rw [mul_comm 32 m]
    exact (Nat.mul_le_mul_left m (Nat.le_mul_of_pos_right 32 (by positivity : 0 < m^j))).trans lo
  have e := (first_iff hm h j).mpr ⟨lo,hi⟩
  subst j
  rw [Plan.manuscript,dite_eq_left h]
  exact ⟨⟨by positivity,(Nat.le_mul_of_pos_left _ (by omega : 0 < m)).trans lo⟩,rfl⟩

/-- Below the first admissible count both periods use the original lattice. -/
theorem plan_small (hm : 1 < m) (h : N < 32*m) :
    Plan.manuscript m hm N = ⟨N,Plan.done⟩ := by
  rw [Plan.manuscript,dite_eq_right (not_le.mpr h)]

end KSVacuum.Physical.FixedBox.Spatial
