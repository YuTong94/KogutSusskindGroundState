import KSVacuum.RectFlatFaces

/-!
# Summing radius-seven traces with bounded multiplicity on rectangular periods
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Linearized

open Atlas Folding
variable {k n m l r N M T : ℕ}
variable {U : ℝ → Edge N M T → GroupQ} {A : Edge N M T → ℍ}
  (x : Vert N M T) (i j : Fin 3)
variable [NeZero N] [NeZero M] [NeZero T]
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open PeriodicGrid.Forms Fin.CommRing
variable (a : Fin 3) (τ u v : ℤ)
open Finset

open Hessian

theorem neighbors_card (p : ZMod N × ZMod M) :
    ((neighbors p).card : ℝ) ≤ 256 := by
  have w : (PeriodicGrid.grid N M).Volume 4 2 := by
    convert (Grid.cycle_volume N).box (Grid.cycle_volume M) (by norm_num) using 1
    norm_num
  have b : neighbors p ⊆ (PeriodicGrid.grid N M).ball (((7:ℕ):ℝ)+1) p := by
    intro y hy
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    have h := (mem_filter.mp hy).2
    rw [Grid.flip]
    push_cast
    exact h.trans_lt (lt_add_one _)
  refine (Nat.cast_le.mpr (card_le_card b)).trans ((w p 7).trans ?_)
  norm_num

theorem sum_neighbors (f : ZMod N × ZMod M → ℝ) (q : ∀ p, 0 ≤ f p) :
    (∑ x : ZMod N, ∑ y : ZMod M, ∑ z ∈ neighbors (x,y), f z) ≤
      256 * ∑ z, f z := by
  rw [← Fintype.sum_prod_type' (fun x y => ∑ z ∈ neighbors (x,y), f z)]
  simp only [neighbors,sum_filter]
  rw [Finset.sum_comm,Finset.mul_sum]
  refine sum_le_sum fun z _ => ?_
  simp_rw [Grid.flip _ _ z]
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (neighbors_card z) (q z)

theorem time_order (f : Fin T → ℝ) :
    ∑ τ : ZMod T, f (-(ZMod.finEquiv T).symm τ) = ∑ d, f d :=
  Equiv.sum_comp ((ZMod.finEquiv T).symm.toEquiv.trans (Equiv.neg _)) f

end KSVacuum.Haar.Forest.Rect.Linearized
