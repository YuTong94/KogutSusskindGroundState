import KSVacuum.RectFoldSum

/-!
# Normalization of the finite Wilson action and the unoriented plaquette sum
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace ENNReal
namespace KSVacuum.Haar.Forest.Rect.TreeChart.RegularAction

open Finset Real Folding
variable {N M T : ℕ} (U : Edge N M T → GroupQ) (x : Vert N M T)
  (i j : Fin 3) {r : ℕ} {δ γ : ℝ}

def plaquetteCost (g : GroupQ) := ‖reprQ g - 1‖^2 / 2

def squareCost :=
  plaquetteCost (U (x,i) * U (x+step i,j) * (U (x,j) * U (x+step j,i))⁻¹)

theorem square_cost : squareCost U x i j = face U x i j ^ 2 / 2 := by
  rw [squareCost,plaquetteCost,face,← end_dist,dist_repr,map_one]

theorem face_flip : face U x i j = face U x j i := dist_comm ..

theorem square_sum :
    squares U x / 4 = squareCost U x 0 1 + squareCost U x 0 2 + squareCost U x 1 2 := by
  have q (i : Fin 3) : face U x i i = 0 := dist_self _
  simp only [squares,Fin.sum_univ_three,q,square_cost,face_flip U x 1 0,
    face_flip U x 2 0,face_flip U x 2 1]
  ring

variable [NeZero N] [NeZero M] [NeZero T]

def wilson (U : Edge N M T → GroupQ) := (∑ x, squares U x) / 4

theorem wilson_nonneg : 0 ≤ wilson U :=
  div_nonneg (sum_nonneg (fun x _ => squares_nonneg U x)) (by norm_num)

theorem wilson_eq : wilson U =
    ∑ x, (squareCost U x 0 1 + squareCost U x 0 2 + squareCost U x 1 2) := by
  rw [wilson,Finset.sum_div]
  exact sum_congr rfl fun x _ => square_sum U x

end KSVacuum.Haar.Forest.Rect.TreeChart.RegularAction
