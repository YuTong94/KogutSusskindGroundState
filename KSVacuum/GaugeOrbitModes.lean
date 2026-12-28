import KSVacuum.GaugeAverage

/-!
# Averaging an unrestricted mode keeps its eigenvalue in the physical sector
-/

noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical
open Haar Insertion Transfer Real Scalar
set_option maxHeartbeats 180000

variable {N m : ℕ} (p : Problem N m) {x u r t : ℝ}

namespace Projection

variable (hN : 2 ≤ N) (hm : 1 < m) (hx : 0 < x) (hu : 0 ≤ u)
local notation "P" => fullProblem hN hm hx hu
local notation "Q" => physicalProblem hN hm hx hu
local notation "τ" => Problem.pos (fullProblem hN hm hx hu)


theorem orbit_mode (i : ℕ) (g : Gauge N) :
    pull τ g ((P).vector i).val ∈ (P).eigenspaceL2 ((P).level i) := by
  refine ⟨gaugeAct τ g ((P).vector i),?_,rfl⟩
  intro w
  let v := gaugeAct τ g⁻¹ w
  have e : gaugeAct τ g v = w := by
    apply Subtype.ext
    rw [gauge_value,show v = gaugeAct τ g⁻¹ w from rfl,gauge_value,← pull_mul,inv_mul_cancel,pull_one]
  have t := gauge_pair τ hm g x u v ((P).vector i)
  have j := (gaugeAct τ g).inner_map_map v ((P).vector i)
  rw [e] at t j
  exact t.trans (((P).eigen i v).trans (congrArg (fun a => (((P).level i:ℂ)*a)) j.symm))

theorem averaged_mode (i : ℕ) :
    includeReal N (avgReal τ ((P).basisReal i)) ∈ (Q).eigenspaceL2 ((P).level i) := by
  have z := avgReal_fixed τ ((P).basisReal i)
  have e : includeReal N (avgReal τ ((P).basisReal i)) ∈ (P).eigenspaceL2 ((P).level i) := by
    rw [avgReal_eq,Problem.basis_include]
    exact meanGauge_mem _ _ _ (orbit_mode hN hm hx hu i)
  obtain ⟨w,hw,k⟩ := e
  change w.val = _ at k
  let v : States τ .physical := ⟨w.val,w.property,k.symm ▸ z⟩
  refine ⟨v,?_,k⟩
  exact fun y => hw (forget τ y)

theorem mode_support (p : Problem N m) {v : RealSpace N}
    (h : includeReal N v ∈ p.eigenspaceL2 r) (i : ℕ) :
    p.level i = r ∨ ⟪p.basisReal i,v⟫_ℝ = 0 := by
  obtain ⟨w,hw,k⟩ := h
  change w.val = _ at k
  have e := p.eigen i w
  have a := hw (p.vector i)
  rw [← pair_flip] at a
  rw [e,map_mul,Complex.conj_ofReal,inner_conj_symm] at a
  have b : ⟪p.vector i,w⟫_ℂ = (⟪p.basisReal i,v⟫_ℝ:ℂ) := by
    rw [← p.basis_coefficient,← k]
    rfl
  rw [b] at a
  rcases (mul_eq_mul_right_iff.mp a) with l|l
  · exact Or.inl (Complex.ofReal_injective l)
  · exact Or.inr (Complex.ofReal_eq_zero.mp l)

end Projection
end KSVacuum.Physical
