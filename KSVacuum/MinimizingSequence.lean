import KSVacuum.ConstrainedStates

/-!
# The Rayleigh sequence in a fixed finite volume

The nth vector minimizes energy orthogonally to its n predecessors.
All levels are defined directly on the strong-derivative form domain.
-/

noncomputable section
open Module Finset
open scoped InnerProductSpace
namespace KSVacuum.Physical

structure Problem (N m : ℕ) where
  hN : 2 ≤ N
  hm : 1 < m
  j : Sector
  x : ℝ
  u : ℝ
  hx : 0 < x
  hu : 0 ≤ u

namespace Problem
variable {N m n : ℕ} (p : Problem N m)

include p in
theorem pos : 0 < N := by have := p.hN; omega

abbrev State := States p.pos p.j
abbrev Q := form p.pos p.hm p.j p.x p.u

def select (f : Fin n → p.State) :=
  Classical.choose (exists_minimum p.hN p.hm p.hx p.hu f)

def vector (n : ℕ) : p.State :=
  p.select (n := n) (fun i => vector i.val)
termination_by n
decreasing_by exact i.isLt

def level (n : ℕ) := p.Q (p.vector n)

theorem minimal (n : ℕ) :
    Feasible (fun i : Fin n => p.vector i.val) (p.vector n) ∧
      ∀ w, Feasible (fun i : Fin n => p.vector i.val) w → p.level n ≤ p.Q w := by
  unfold level
  rw [vector]
  exact Classical.choose_spec (exists_minimum p.hN p.hm p.hx p.hu
    (fun i : Fin n => p.vector i.val))

theorem unit (n : ℕ) : ‖p.vector n‖ = 1 := (p.minimal n).1.1

theorem perp {i n : ℕ} (h : i < n) : ⟪p.vector i,p.vector n⟫_ℂ = 0 :=
  (p.minimal n).1.2 ⟨i,h⟩

theorem orth : Orthonormal ℂ p.vector := by
  refine ⟨p.unit,?_⟩
  intro i j h
  rcases h.lt_or_gt with h|h
  · exact p.perp h
  · rw [← inner_conj_symm,p.perp h,map_zero]

theorem ordered : Monotone p.level := by
  intro i j h
  exact (p.minimal i).2 _ ⟨p.unit j,fun a => p.perp (a.isLt.trans_le h)⟩

theorem nonneg (n : ℕ) : 0 ≤ p.level n := nonnegative _ _ p.hx p.hu _

theorem scale (c : ℂ) (w : p.State) : p.Q (c • w) = ‖c‖^2 * p.Q w := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,← pair_diag,← pair_diag,pair_smul,pair_scale,← mul_assoc,
    Complex.mul_conj,Complex.normSq_eq_norm_sq]

def Beyond (n : ℕ) (w : p.State) := ∀ i, i < n → ⟪p.vector i,w⟫_ℂ = 0

theorem lower {w : p.State} (h : p.Beyond n w) :
    p.level n * ‖w‖^2 ≤ p.Q w := by
  by_cases hw : w = 0
  · rw [hw,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero]
    exact nonnegative _ _ p.hx p.hu _
  have hu : Feasible (fun i : Fin n => p.vector i.val) (unitVector w) := by
    refine ⟨unitVector_unit hw,fun i => ?_⟩
    rw [unitVector,inner_smul_right (𝕜 := ℂ) (p.vector i.val) w,h i.val i.isLt,mul_zero]
  have e := (p.minimal n).2 _ hu
  rw [unitVector,p.scale,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
    inv_pow,inv_mul_eq_div] at e
  exact (le_div_iff₀ (pow_pos (norm_pos_iff.mpr hw) _)).mp e

end Problem
end KSVacuum.Physical
