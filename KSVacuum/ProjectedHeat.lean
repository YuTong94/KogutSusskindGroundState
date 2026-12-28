import KSVacuum.GaugeOrbitModes

/-!
# Projection identity for the actual heat semigroups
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


theorem ortho (p : Problem N m) {v w : RealSpace N} (h : p.ResolvesReal v)
    (k : ∀ i, ⟪p.basisReal i,w⟫_ℝ = 0) : ⟪v,w⟫_ℝ = 0 := by
  have e := Tendsto.inner (𝕜 := ℝ) h (tendsto_const_nhds (x := w))
  simp only [sum_inner,real_inner_smul_left,k,mul_zero,Finset.sum_const_zero] at e
  exact tendsto_nhds_unique e tendsto_const_nhds

theorem mode_heat (p : Problem N m) {v : RealSpace N} (ht : 0 < t)
    (h : includeReal N v ∈ p.eigenspaceL2 r) :
    p.heatOp ht v = exp (-t*r) • v := by
  have hv : p.ResolvesReal v := by
    obtain ⟨w,_,k⟩ := h
    exact p.state_prefix ⟨w,k.symm⟩
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  apply ortho p ((p.resolves_heat ht v).sub (hv.smul _))
  intro i
  rw [inner_sub_right,p.heat_coeff,real_inner_smul_right,decay]
  rcases mode_support p h i with e|e
  · rw [e,sub_self]
  · rw [e,mul_zero,mul_zero,sub_self]

theorem basis_average (ht : 0 < t) (i : ℕ) :
    (Q).heatOp ht ((P).basisReal i) =
      exp (-t*(P).level i) • avgReal τ ((P).basisReal i) := by
  rw [← mode_heat (Q) ht (averaged_mode hN hm hx hu i)]
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  apply ortho (Q) (((Q).resolves_heat ht _).sub ((Q).resolves_heat ht _))
  intro j
  have k : includeReal N ((Q).basisReal j) ∈ invariant τ := by
    rw [Problem.basis_include]
    exact ((Q).vector j).property.2
  rw [inner_sub_right,Problem.heat_coeff,Problem.heat_coeff,avgReal_pair τ k,sub_self]

theorem heat_average (ht : 0 < t) (v : RealSpace N) :
    (Q).heatOp ht v = (P).heatOp ht (avgReal τ v) := by
  let w := (Q).heatOp ht v - (P).heatOp ht (avgReal τ v)
  have k (i : ℕ) : ⟪(P).basisReal i,w⟫_ℝ = 0 := by
    have e : ⟪(P).basisReal i,(Q).heatOp ht v⟫_ℝ =
        ⟪(Q).heatOp ht ((P).basisReal i),v⟫_ℝ :=
      (((Q).heatExpansion ht 0).symmetric _ _).symm
    unfold w
    rw [inner_sub_right,e,basis_average,Problem.heat_coeff,
        real_inner_smul_left,avgReal_symm,decay,sub_self]
  have y (j : ℕ) : ⟪(Q).basisReal j,w⟫_ℝ = 0 :=
    ortho (P) ((P).state_prefix ⟨forget τ ((Q).vector j),(Q).basis_include j⟩) k
  have r : ⟪w,w⟫_ℝ = 0 := by
    exact (inner_sub_left _ _ w).trans (by
      rw [ortho (Q) ((Q).resolves_heat ht v) y,
        ortho (P) ((P).resolves_heat ht (avgReal τ v)) k,sub_self])
  exact sub_eq_zero.mp (inner_self_eq_zero.mp r)

end Projection
end KSVacuum.Physical
