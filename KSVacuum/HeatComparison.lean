import KSVacuum.CyclicHeat
import KSVacuum.PinHeatOrder

/-!
# Order comparison inside a heat trace
-/

noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical
open Haar Insertion Transfer Real Scalar

variable {N m : ℕ} (p : Problem N m)

namespace Problem

variable {t δ τ : ℝ} (ht : 0 < t) (hd : 0 < δ) {v w : RealSpace N}

theorem heat_test (A : RealSpace N →L[ℝ] RealSpace N) :
    (p.heatExpansion ht 0).test A =
      ∫ U, ⟪p.kernel (half_pos ht) U,A (p.kernel (half_pos ht) U)⟫_ℝ ∂law N := by
  let e := p.heatExpansion (half_pos ht) 0
  refine Eq.trans ?_ (e.diagonal_integral A)
  apply ((p.heatExpansion ht 0).test_sum A).unique
  apply (e.diagonal_sum A).congr_fun
  intro i
  dsimp only [e]
  rw [p.heat_decay,p.heat_decay,decay,decay,sq,← exp_add,
    show -(t/2)*p.level i + -(t/2)*p.level i = -t*p.level i by ring]
  rfl

theorem test_order (A B : RealSpace N →L[ℝ] RealSpace N) {a b : ℝ}
    (h : ∀ v : RealSpace N, 0 ≤ v → a*⟪v,A v⟫_ℝ ≤ b*⟪v,B v⟫_ℝ) :
    a*(p.heatExpansion ht 0).test A ≤ b*(p.heatExpansion ht 0).test B := by
  rw [p.heat_test,p.heat_test,← integral_const_mul,← integral_const_mul]
  let e := p.heatExpansion (half_pos ht) 0
  exact integral_mono_ae ((e.diagonal_integrable A).const_mul a)
    ((e.diagonal_integrable B).const_mul b)
    ((p.heat_rows_positive (half_pos ht) 0).mono (fun _ hx => h _ hx))

theorem heat_nonnegative (hv : 0 ≤ v) : 0 ≤ p.heatOp ht v := by
  apply (Lp.coeFn_nonneg _).mp
  filter_upwards [(p.heatExpansion ht 0).action v,p.heat_rows_positive ht 0] with U b k
  exact (inner_nonnegative k hv).trans_eq b.symm

theorem heat_monotone (h : v ≤ w) : p.heatOp ht v ≤ p.heatOp ht w := by
  simpa only [map_sub,sub_nonneg] using p.heat_nonnegative ht (sub_nonneg.mpr h)

theorem heat_bounds (hv : 0 ≤ v) :
    p.heatOp ht v ∈ Set.Icc (exp (-t*p.shift) • p.bare.heatOp ht v) (p.bare.heatOp ht v) := by
  have k : ∀ᵐ U ∂law N, exp (-t*p.shift) • p.bare.kernel ht U ≤ p.kernel ht U ∧
      p.kernel ht U ≤ p.bare.kernel ht U := by
    filter_upwards [p.kernel_bounds ht] with U r
    refine ⟨(Lp.coeFn_le _ _).mp ?_, (Lp.coeFn_le _ _).mp (r.mono fun _ h => h.2)⟩
    filter_upwards [r,Lp.coeFn_smul (exp (-t*p.shift)) (p.bare.kernel ht U)] with V e b
    rw [b,Pi.smul_apply,smul_eq_mul]
    exact e.1
  refine ⟨(Lp.coeFn_le _ _).mp ?_,(Lp.coeFn_le _ _).mp ?_⟩
  · filter_upwards [k,(p.heatExpansion ht 0).action v,(p.bare.heatExpansion ht 0).action v,
      Lp.coeFn_smul (exp (-t*p.shift)) (p.bare.heatOp ht v)] with U a b c d
    have r := inner_mono hv a.1
    rw [real_inner_comm _ v,real_inner_comm _ v,real_inner_smul_left] at r
    rw [d,Pi.smul_apply,smul_eq_mul]
    exact (congrArg (exp (-t*p.shift) * ·) c).le.trans (r.trans_eq b.symm)
  · filter_upwards [k,(p.heatExpansion ht 0).action v,(p.bare.heatExpansion ht 0).action v]
      with U a b c
    have r := inner_mono hv a.2
    rw [real_inner_comm _ v,real_inner_comm _ v] at r
    exact b.le.trans (r.trans_eq c.symm)

end Problem
end KSVacuum.Physical
