import KSVacuum.RectTensorComponents

/-!
# Exact agreement of the real list entry with the nonlinear cover-cell action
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
variable (w : Index × Index) (Y : Responses g f c)
variable (s : Assignment D γ J K) (p : 0 < γ)
variable (V : Edge N M T → GroupQ)
include s p

omit [NeZero N] [NeZero M] [NeZero T] in
theorem tensor_evaluates :
    evaluate (tensor D) v V = ∑ a, D.value v (datum v V a) := by
  let f := contribution (tensor D) v V
  have a : Summable (f ∘ encode) :=
    ((tensor_bound s p).absolute v p V).of_norm.comp_injective encode_injective
  have h : Function.support f ⊆ Set.range encode := by
    intro I u
    by_contra l
    exact u (by simp [f,contribution,unencoded v D l])
  rw [evaluate,← encode_injective.tsum_eq h]
  change (∑' w, (f ∘ encode) w) = _
  rw [a.tsum_prod,tsum_fintype (fun i : Fin 3 => ∑' w, (f ∘ encode) (i,w))]
  refine Finset.sum_congr rfl fun i _ => ?_
  have b := datum_bounded v i V
  rw [Responses.value,pairing,Complex.re_tsum ((s.weight v).summable v p b b)]
  exact tsum_congr fun w => pair_eval v i w D V

theorem tensor_term : term (tensor D) V = classicalPart D V := by
  simp only [term,tensor_evaluates _ s p,classicalPart]
  rw [Finset.sum_comm]

end KSVacuum.Haar.Forest.Rect.TreeChart.Series
