import KSVacuum.RectTensorDistance

/-!
# The physical cover cells satisfy the input-list norm with the endpoint convention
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

theorem triplicate {f : Index × Index → ℝ} (l : Summable f) (q : ∀ w, 0 ≤ f w) :
    HasSum (fun z : PairSlot => f z.2) (3 * ∑' w, f w) := by
  have u : Summable fun z : PairSlot => f z.2 :=
    (summable_prod_of_nonneg (fun z => q z.2)).mpr
      ⟨fun _ => l,(hasSum_fintype _).summable⟩
  convert u.hasSum using 1
  rw [u.tsum_prod,tsum_fintype (fun _ : Fin 3 => ∑' i, f i)]
  simp

include s p in
theorem tensor_bound : Controlled (tensor D) γ (3 * Real.exp γ * J) := by
  intro v
  let f : Slots 2 → ℝ := fun I => weight γ v I * |tensor D v I|
  have z (I : Slots 2) (h : I ∉ Set.range encode) : f I = 0 := by
    simp [f,unencoded v D h]
  have b := triplicate (s.weight v).1 (fun w => by unfold weightedEntries; positivity)
  have q := b.mul_left (Real.exp γ)
  have e : Summable (f ∘ encode) :=
    Summable.of_nonneg_of_le (fun i => mul_nonneg (Real.exp_pos _).le (abs_nonneg _))
      (pair_weight v D p) q.summable
  refine ⟨(encode_injective.summable_iff z).mp e,?_⟩
  have h := (encode_injective.hasSum_iff z).mp e.hasSum
  rw [show (∑' I, weight γ v I * |tensor D v I|) = ∑' i, (f ∘ encode) i from h.tsum_eq]
  refine (e.tsum_le_tsum (pair_weight v D p) q.summable).trans ?_
  rw [q.tsum_eq]
  calc
    _ = 3 * Real.exp γ * ∑' w, weightedEntries v γ (D.matrix v) w := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (s.weight v).2 (by positivity)

end KSVacuum.Haar.Forest.Rect.TreeChart.Series
