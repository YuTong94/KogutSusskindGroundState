import KSVacuum.RectFlatCount

/-!
# All ordered face pairs are controlled by the three traces at a single vertex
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
variable {d X Y L : ℕ} [NeZero X] [NeZero Y] [NeZero L] {c C B α : ℝ}
  {g f : AxisMap d} (D : Columns g f T N M X Y c) (h : X ∣ L) (q : Y ∣ L)
  (tr : FaceBounds D h q C)

def componentSq (A : Edge N M T → ℍ) (a : Fin 3) (x : Vert N M T) (i j : Fin 3) :=
  (colour (curl x i j A) a)^2

omit [NeZero N] [NeZero M] [NeZero T] in
theorem component_swap : componentSq A a x i j = componentSq A a x j i := by
  simp only [componentSq,curl,colour_sub]
  ring

omit [NeZero N] [NeZero M] [NeZero T] in
theorem component_diag : componentSq A a x i i = 0 := by
  fin_cases a <;> simp [componentSq,curl,colour]

omit [NeZero N] [NeZero M] [NeZero T] in
theorem three_pairs :
    ∑ i, ∑ j, componentSq A a x i j =
    2*(componentSq A a x 0 1 + componentSq A a x 2 0 + componentSq A a x 2 1) := by
  simp only [Fin.sum_univ_three,component_diag]
  rw [component_swap x 1 0 a,component_swap x 0 2 a,component_swap x 1 2 a]
  ring

include tr in
theorem ordered_control :
    ∑ i, ∑ j, componentSq A a (u,v,τ) i j ≤
      6*C * ∑ z ∈ neighbors ((u:ZMod N),(v:ZMod M)), D.assigned h q (data A a) z (-(τ:Fin T)) := by
  have e := tr (data A a) τ u v
  dsimp only at e
  have p := e.1
  have r := e.2 0 (by decide)
  have s := e.2 1 (by decide)
  rw [spatial_data] at p
  rw [time_data 0 _ _ _ _ (by decide)] at r
  rw [time_data 1 _ _ _ _ (by decide)] at s
  simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs] at p r s
  rw [three_pairs]
  unfold componentSq
  linarith only [p,r,s]

end KSVacuum.Haar.Forest.Rect.Linearized
