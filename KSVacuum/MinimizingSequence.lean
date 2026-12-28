import KSVacuum.RealMinimizer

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
  Classical.choose (preferred_minimum p.hN p.hm p.hx p.hu f)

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
  exact (Classical.choose_spec (preferred_minimum p.hN p.hm p.hx p.hu
    (fun i : Fin n => p.vector i.val))).1

theorem real_vector (n : ℕ) : IsReal (p.vector n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [vector]
    exact (Classical.choose_spec (preferred_minimum p.hN p.hm p.hx p.hu
      (fun i : Fin n => p.vector i.val))).2 (fun i => ih i.val i.isLt)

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

theorem scale (c : ℂ) (w : p.State) : p.Q (c • w) = ‖c‖^2 * p.Q w :=
  form_scale p.hm p.x p.u c w

def Beyond (n : ℕ) (w : p.State) := ∀ i, i < n → ⟪p.vector i,w⟫_ℂ = 0

theorem lower {w : p.State} (h : p.Beyond n w) :
    p.level n * ‖w‖^2 ≤ p.Q w := by
  exact Minimal.lower (p.minimal n) w fun i => h i.val i.isLt

end Problem
end KSVacuum.Physical
