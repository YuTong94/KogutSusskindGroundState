import KSVacuum.RectTensorSum

/-!
# Every term above degree two vanishes at quadratic scale along a genuine tangent
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.TreeChart.Series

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
open Finset Real
variable {d L : ℕ} {α C : ℝ}
variable {V W : Edge N M T → GroupQ} (I : Slots d) {F : Coefficient d}
variable (hF : Controlled F α C) (p : 0 < α)

include hF p h

theorem Controlled.vanish (b : 2 < d) :
    Tendsto (fun t : ℝ => t⁻¹^2 * evaluate F v (U t)) (𝓝[≠] 0) (𝓝 0) := by
  let W := cost α d * (4*(‖A‖+1))^d * C
  have u : Tendsto (fun t : ℝ => |t|^(d-2) * W) (𝓝[≠] 0) (𝓝 0) := by
    have l : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa only [abs_zero,zero_pow (show d-2 ≠ 0 by omega),zero_mul] using
      (l.abs.pow (d-2)).mul_const W
  refine squeeze_zero_norm' ?_ u
  filter_upwards [self_mem_nhdsWithin,eventually_small h] with t ht e
  have w : t ≠ 0 := ht
  rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_inv,inv_pow,inv_mul_le_iff₀ (by positivity)]
  refine (hF.estimate v p e).trans_eq ?_
  dsimp only [W]
  rw [← mul_assoc (4:ℝ),mul_pow (4*(‖A‖+1)) |t|,← mul_assoc (|t|^2),
    ← pow_add,show 2+(d-2) = d by omega]
  ring

theorem Controlled.vanish_total (b : 2 < d) :
    Tendsto (fun t : ℝ => t⁻¹^2 * ∑ x : Vert N M T, evaluate F (root x) (U t))
      (𝓝[≠] 0) (𝓝 0) := by
  simp only [Finset.mul_sum]
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum (s := Finset.univ)
    (fun x _ => hF.vanish h (root (x : Vert N M T)) p b)

end KSVacuum.Haar.Forest.Rect.TreeChart.Series
