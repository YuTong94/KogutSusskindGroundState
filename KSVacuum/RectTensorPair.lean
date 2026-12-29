import KSVacuum.RectTensorLimit

/-!
# Encoding the nontree part of each cover matrix as a colour diagonal tensor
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
variable (w : Index × Index) (Y : Responses g f c)

abbrev PairSlot := Fin 3 × Index × Index

def encode (z : PairSlot) : Slots 2 := ![(z.2.1,z.1),(z.2.2,z.1)]

theorem encode_injective : Function.Injective encode := by
  intro i j e
  have h := congrFun e 0
  have p := congrFun e 1
  simp only [encode,Matrix.cons_val_zero,Matrix.cons_val_one,Prod.mk.injEq] at h p
  exact Prod.ext h.2 (Prod.ext h.1 p.1)

def tree (v : Energy.Lattice) (e : Index) :=
  TreeEdge (displace v (origin e)) e.2.1

def pair (Y : Responses g f c) (v : Energy.Lattice) (w : Index × Index) : ℝ :=
  if tree v w.1 ∨ tree v w.2 then 0 else (Y.matrix v w.1 w.2).re

def tensor (Y : Responses g f c) : Coefficient 2 :=
  fun v => Function.extend encode (fun z => pair Y v z.2) (fun _ => 0)

theorem encoded (s : PairSlot) : tensor Y v (encode s) = pair Y v s.2 :=
  encode_injective.extend_apply _ _ _

theorem unencoded {I : Slots 2} (u : I ∉ Set.range encode) : tensor Y v I = 0 :=
  Function.extend_apply' _ _ _ u

theorem pair_le : |pair Y v w| ≤ ‖Y.matrix v w.1 w.2‖ := by
  unfold pair
  split
  · rw [abs_zero]; exact norm_nonneg _
  exact Complex.abs_re_le_norm _

theorem reach_encoded (z : PairSlot) :
    reach v (encode z) = max (distance v z.2.1) (distance v z.2.2) := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i
    · exact le_max_left _ _
    exact le_max_right _ _
  have b (i : Fin 2) : distance v (encode z i).1 ≤ reach v (encode z) :=
    Finset.le_sup (f := fun i => distance v (encode z i).1) (mem_univ i)
  exact max_le (b 0) (b 1)

end KSVacuum.Haar.Forest.Rect.TreeChart.Series
