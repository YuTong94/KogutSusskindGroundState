import KSVacuum.PWHeatRemainder
import KSVacuum.SectorReduction

/-!
# Explicit finite-volume lower bound in both gauge sectors
-/

noncomputable section
open Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.PW
open Haar

set_option maxRecDepth 8000

open Real Transfer
variable {N m : ℕ} (p : Problem N m)

theorem level_gap (hp : p.j = .full) :
    p.x * (rho p/20) ≤ p.level 1 - p.level 0 := by
  have g := (div_le_iff₀ (decay_pos p 0)).mpr (decay_gap p hp)
  rw [decay,decay,← exp_sub] at g
  have h := (add_one_le_exp _).trans g
  have k : rho p ≤ 20*((p.level 1 - p.level 0)/p.x) := by
    rw [sub_div]
    linarith only [h]
  rw [mul_div_assoc'] at k
  have a := (le_div_iff₀ p.hx).mp k
  linarith

theorem full_gap (hp : p.j = .full) : p.x * (rho p/20) ≤ Variational.gap p.Q := by
  have h : Variational.first p.Q = p.level 0 ∧ Variational.second p.Q = p.level 1 :=
    Variational.levels p.diagonal.discrete
  rw [Variational.gap,h.1,h.2]
  exact level_gap p hp

variable {x u : ℝ} (hN : 2 ≤ N) (hm : 1 < m) (hx : 0 < x) (hu : 0 ≤ u)

theorem second_mono :
    (fullProblem hN hm hx hu).level 1 ≤ (physicalProblem hN hm hx hu).level 1 := by
  let p := fullProblem hN hm hx hu
  let q := physicalProblem hN hm hx hu
  let z : q.State := ⟨(p.vector 0).val,(p.vector 0).property,ground_fixed hN hx hu p.ground_mem⟩
  have e : z ∈ q.bottom := by
    apply q.bottom_iff.mpr
    have a : ‖z‖ = 1 := p.unit 0
    rw [a,one_pow,mul_one]
    exact (same_bottom hN hm hx hu).symm
  obtain ⟨c,hc⟩ := q.collinear e
  have ho : ⟪p.vector 0,forget p.pos (q.vector 1)⟫_ℂ = 0 := by
    change ⟪z,q.vector 1⟫_ℂ = 0
    rw [hc,inner_smul_left (𝕜 := ℂ) (q.vector 0),q.perp (by decide : 0 < 1),mul_zero]
  have l : p.level 1 * ‖q.vector 1‖^2 ≤ q.level 1 :=
    p.diagonal.discrete.higher (v := forget p.pos (q.vector 1)) ho
  rwa [q.unit,one_pow,mul_one] at l

theorem finite_gap (hn : 0 < N) :
    x * (rho (fullProblem hN hm hx hu)/20) ≤ gap hn hm x u := by
  let q := physicalProblem hN hm hx hu
  have h : Variational.first q.Q = q.level 0 ∧ Variational.second q.Q = q.level 1 :=
    Variational.levels q.diagonal.discrete
  change _ ≤ Variational.gap q.Q
  rw [Variational.gap,h.1,h.2]
  exact (level_gap (fullProblem hN hm hx hu) rfl).trans
    (sub_le_sub (second_mono hN hm hx hu) (same_bottom hN hm hx hu).le)

end KSVacuum.Physical.PW
