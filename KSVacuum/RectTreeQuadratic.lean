import KSVacuum.RectTreeBound

/-!
# Quadratic limit of the nonlinear tree term inside each infinite cell sum
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.TreeChart

open Atlas Linearized Multiplicative
variable {k n m l r N M T : ℕ}
  (x : Vert N M T) (z : Fin 3 → ℤ) (i : Fin 3)
  {U : ℝ → Edge N M T → GroupQ} {A : Edge N M T → ℍ}
  (h : Tangent U A)
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
open Energy (Lattice)
variable (v u : Energy.Lattice) (e : Index) (a : Fin 3)
variable [NeZero N] [NeZero M] [NeZero T]
variable {g f : Uneven.AxisMap k} {c γ J K B δ : ℝ} {D : Responses g f c}

include h

omit [NeZero N] [NeZero M] [NeZero T] in
theorem datum_slope :
    Tendsto (fun t : ℝ => (t⁻¹ • datum v (U t) a) e) (𝓝[≠] 0) (𝓝 (reading v A a e)) := by
  have p := (datum_rate h v e a).tendsto_slope_zero
  have t : datum v (U 0) a e = 0 := by
    rw [datum,chi,(loop_rate _ _ _ h).zero,angle_one,Pi.zero_apply,Complex.ofReal_zero]
  simpa only [zero_add,t,sub_zero,Pi.smul_apply] using p

theorem datum_domination (p : 0 < γ) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ e, ‖(t⁻¹ • datum v (U t) a) e‖ ≤
      (16*logCost*(‖A‖+1)*(1/(γ/2))) * Real.exp (γ/2*rootDist v e) := by
  filter_upwards [self_mem_nhdsWithin,eventually_small h] with t ht u e
  have b : t ≠ 0 := ht
  have w := polynomial_exp (half_pos p) 1 (root_nonneg v e)
  rw [pow_one,pow_one,Nat.factorial_one,Nat.cast_one] at w
  rw [Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_inv,inv_mul_le_iff₀ (abs_pos.mpr b)]
  have R := logCost_pos
  refine (datum_bound v e a u).trans ?_
  calc
    _ = |t| * (16*logCost*(‖A‖+1)) * rootDist v e := by ring
    _ ≤ |t| * (16*logCost*(‖A‖+1)) * ((1/(γ/2)) * Real.exp (γ/2*rootDist v e)) :=
      mul_le_mul_of_nonneg_left w (by positivity)
    _ = _ := by ring

theorem quadratic (s : Assignment D γ J K) (p : 0 < γ) :
    Tendsto (fun t : ℝ => t⁻¹^2 * D.value v (datum v (U t) a)) (𝓝[≠] 0)
      (𝓝 (D.value v (lifted A a))) := by
  have q := logCost_pos
  have r := (s.weight v).pair_tendsto (b := fun t : ℝ => t⁻¹ • datum v (U t) a)
    p (A := 16*logCost*(‖A‖+1)*(1/(γ/2))) (by positivity) (datum_slope h v · a)
      (datum_domination h v a p)
  rw [← unchanged v a s p]
  simp_rw [← scale_value]
  exact r.re

end KSVacuum.Haar.Forest.Rect.TreeChart
