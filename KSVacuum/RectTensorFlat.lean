import KSVacuum.RectTensorList

/-!
# Zero values on arbitrary flat holonomies and zero first variation at identity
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
open Mesh Local
variable {G : Entries} (s : ℝ)

omit [NeZero N] [NeZero M] [NeZero T] in
theorem chi_flat (b : Curvature V 0) : chi x z i V = 0 := by
  apply norm_le_zero_iff.mp
  simpa only [mul_zero] using path V x z i (box_self z)
    (fun y _ i j => b.face y i j) le_rfl

omit [NeZero N] [NeZero M] [NeZero T] in
theorem evaluate_flat (b : Curvature V 0) (l : 0 < d) :
    evaluate F v V = 0 := by
  refine HasSum.tsum_eq (hasSum_zero.congr_fun ?_)
  intro I
  simp [contribution,monomial,component,chi_flat _ _ _ b,l.ne']

theorem classical_flat (b : Curvature V 0) :
    classicalEnergy D G s V = 0 := by
  have u : classicalPart D V = 0 := by
    simp [classicalPart,Responses.value,pairing,Energy.Flow.term,datum,chi_flat _ _ _ b]
  have r : higher G V = 0 := by
    refine Finset.sum_eq_zero fun d h => ?_
    have t := (Finset.mem_Icc.mp h).1
    exact Finset.sum_eq_zero fun x _ => evaluate_flat _ b (by omega)
  rw [classicalEnergy,u,r,mul_zero,add_zero]

include h in
theorem zero_rate (b : Admissible G α C) (p : 0 < α)
    (w : Assignment D γ J K) (a : 0 < γ) :
    HasDerivAt (fun t : ℝ => classicalEnergy D G s (U t)) 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simp only [zero_add,h.at_zero,classical_flat s (trivial N M T),sub_zero,smul_eq_mul]
  have l : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have r := l.mul (energy_limit h b p w a s)
  rw [zero_mul] at r
  refine r.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have e : t ≠ 0 := ht
  field_simp

end KSVacuum.Haar.Forest.Rect.TreeChart.Series
