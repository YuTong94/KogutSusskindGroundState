import KSVacuum.RectTensorList

/-!
# The three pieces of the action at one lifted parent root
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas TreeChart TreeChart.Series
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {n m l : ℕ}
variable {d : ℕ} {g f : Uneven.AxisMap d} {c : ℝ}

def rootQuadratic (D : Responses g f c) (v : Energy.Lattice) (V : Edge n m l → GroupQ) :=
  ∑ a, D.value v (datum v V a)

def rootHigher (G : Entries) (v : Energy.Lattice) (V : Edge n m l → GroupQ) :=
  ∑ r ∈ Icc 3 10, evaluate (G 0 r) v V

def rootCorrections (G : Entries) (z : ℝ) (v : Energy.Lattice) (V : Edge n m l → GroupQ) :=
  ∑ j ∈ Icc 1 4, z^(j-1) * ∑ r ∈ Icc 2 (10-2*j), evaluate (G j r) v V

def rootSeries (D : Responses g f c) (G : Entries) (z : ℝ)
    (v : Energy.Lattice) (V : Edge n m l → GroupQ) :=
  z⁻¹ * (rootQuadratic D v V + rootHigher G v V) + rootCorrections G z v V

theorem reindex_corrections (G : Entries) (z : ℝ) (v : Energy.Lattice) (V : Edge n m l → GroupQ) :
    rootCorrections G z v V =
      ∑ i ∈ range 4, z^i * ∑ r ∈ Icc 2 (10-2*(i+1)), evaluate (G (i+1) r) v V := by
  rw [rootCorrections,show Icc 1 4 = Ico 1 5 from by decide,Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_comm 1,Nat.add_sub_cancel,show 5-1=4 from rfl]

variable [NeZero n] [NeZero m] [NeZero l]
  (D : Responses g f c) (G : Entries) (z : ℝ) (V : Edge n m l → GroupQ)

theorem rootQuadratic_sum :
    ∑ x : Vert n m l, rootQuadratic D (root x) V = classicalPart D V :=
  sum_comm

theorem rootHigher_sum :
    ∑ x : Vert n m l, rootHigher G (root x) V = higher G V :=
  sum_comm

theorem rootCorrections_sum :
    ∑ x : Vert n m l, rootCorrections G z (root x) V = corrections G z V := by
  rw [corrections]
  unfold rootCorrections
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_sum,sum_comm]
  rfl

theorem rootSeries_sum :
    ∑ x : Vert n m l, rootSeries D G z (root x) V = Series.action D G z V := by
  simp only [rootSeries,sum_add_distrib,← mul_sum,rootQuadratic_sum,rootHigher_sum,
    rootCorrections_sum,Series.action,classicalEnergy,one_mul]

end KSVacuum.Haar.Forest.Rect.Mesh
