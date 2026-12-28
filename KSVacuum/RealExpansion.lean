import KSVacuum.TraceSegment

/-!
# Real spectral resolution and convergence in the Hilbert norm
-/

noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical
open Haar Insertion Transfer Real Scalar

variable {N m : ℕ} (p : Problem N m)

namespace Problem

variable {t δ τ : ℝ} (ht : 0 < t) (hd : 0 < δ) {v w : RealSpace N}

def ResolvesReal (v : RealSpace N) : Prop :=
  Tendsto (fun n => ∑ i ∈ Finset.range n, ⟪p.basisReal i,v⟫_ℝ • p.basisReal i)
    atTop (𝓝 v)

namespace ResolvesReal
variable {p}

theorem of_state (e : p.InState v) : p.ResolvesReal v := p.state_prefix e

theorem sub (a : p.ResolvesReal v) (b : p.ResolvesReal w) : p.ResolvesReal (v-w) := by
  simp only [ResolvesReal,inner_sub_right,sub_smul,Finset.sum_sub_distrib]
  exact Tendsto.sub a b

theorem smul (c : ℝ) (a : p.ResolvesReal v) : p.ResolvesReal (c • v) := by
  simp only [ResolvesReal,real_inner_smul_right,← smul_smul,← Finset.smul_sum]
  exact Tendsto.const_smul a c

theorem parseval (a : p.ResolvesReal v) :
    HasSum (fun i => ⟪p.basisReal i,v⟫_ℝ ^2) (‖v‖^2) := by
  have h := Tendsto.inner (𝕜 := ℝ) a (tendsto_const_nhds (x := v))
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun i => sq_nonneg _)]
  simp only [sum_inner,real_inner_smul_left,real_inner_self_eq_norm_sq,← sq] at h
  exact h

end ResolvesReal

theorem resolves_heat (v : RealSpace N) : p.ResolvesReal (p.heatOp ht v) := by
  let e := p.heatExpansion ht 0
  change Tendsto (fun n => ∑ i ∈ Finset.range n, ⟪e.b i,e.op v⟫_ℝ • e.b i) _ _
  simp only [e.coefficient]
  exact (e.series _).tendsto_sum_nat

theorem resolves_basis (i : ℕ) : p.ResolvesReal (p.basisReal i) :=
  p.state_prefix ⟨p.vector i,p.basis_include i⟩

theorem heat_coeff (i : ℕ) :
    ⟪p.basisReal i,p.heatOp ht v⟫_ℝ = decay p.level t i * ⟪p.basisReal i,v⟫_ℝ := by
  rw [← p.heat_decay ht]
  exact (p.heatExpansion ht 0).coefficient i v

theorem tendsto_zero_sq {u : ℕ → RealSpace N}
    (h : Tendsto (fun i => ‖u i‖^2) atTop (𝓝 0)) : Tendsto u atTop (𝓝 0) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [dist_zero_right,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using h.sqrt

end Problem
end KSVacuum.Physical
