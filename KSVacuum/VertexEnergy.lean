import KSVacuum.VertexMotion

/-!
# The factor eight in the unrestricted gap estimate

At each vertex the square of the sum plus the six pairwise squared
differences equals four times the sum of squares. There are two
endpoints per link. The resulting remainder is a sum of energies of
motions, so it contracts under pointwise modulus.
-/

noncomputable section
open Finset
open scoped InnerProductSpace
namespace KSVacuum.Physical
open Haar Axis

variable {N : ℕ} {hn : 0 < N}

def differenceCost (A B : Motion hn) (w : States hn .full) := ‖A.rate w - B.rate w‖^2

theorem difference_contract (A B : Motion hn) (w : States hn .full) :
    differenceCost A B (modulus.act w) ≤ differenceCost A B w := by
  have h : ‖A.rate (modulus.act w) + -B.rate (modulus.act w)‖ ≤ ‖A.rate w + -B.rate w‖ :=
    (A.combine B.backwards).contract modulus w
  simp only [differenceCost,sub_eq_add_neg]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

def fourCost (A B C D : Motion hn) (w : States hn .full) :=
  differenceCost A B w + differenceCost A C w + differenceCost A D w +
    differenceCost B C w + differenceCost B D w + differenceCost C D w

theorem four_contract (A B C D : Motion hn) (w : States hn .full) :
    fourCost A B C D (modulus.act w) ≤ fourCost A B C D w := by
  unfold fourCost
  gcongr <;> exact difference_contract _ _ _

theorem four_identity (A B C D : Motion hn) (w : States hn .full) :
    ‖(A.rate w+B.rate w)+(C.rate w+D.rate w)‖^2 + fourCost A B C D w =
      4 * (‖A.rate w‖^2 + ‖B.rate w‖^2 + ‖C.rate w‖^2 + ‖D.rate w‖^2) := by
  simp only [fourCost,differenceCost,norm_add_sq_real,norm_sub_sq_real,inner_add_left,inner_add_right]
  ring

def incident (v : Vertex N) (w : States hn .full) :=
  ‖(fromVertex hn v x).rate w‖^2 + ‖(fromVertex hn v y).rate w‖^2 +
    ‖(toVertex hn v x).rate w‖^2 + ‖(toVertex hn v y).rate w‖^2

theorem incident_total (w : States hn .full) :
    ∑ v, incident v w = casimir w + casimir w := by
  let f := fun i => ‖partialD hn .full i w‖^2
  let g := fun i => ‖(rightMotion hn i).rate w‖^2
  simp only [incident,sum_add_distrib]
  change (∑ v, f (x,v)) + (∑ v, f (y,v)) + (∑ v, g (x,incoming hn x v)) +
    ∑ v, g (y,incoming hn y v) = _
  rw [add_assoc _ (∑ v, g (x,incoming hn x v)),axis_sum f,
    incoming_sum hn g x,incoming_sum hn g y,axis_sum g]
  exact congrArg (casimir w + ·) (right_total hn w)

def vertical (w : States hn .full) := ∑ v, ‖vertexD hn v w‖^2

def horizontal (w : States hn .full) :=
  ∑ v, fourCost (fromVertex hn v x) (fromVertex hn v y) (toVertex hn v x) (toVertex hn v y) w

theorem horizontal_nonneg (w : States hn .full) : 0 ≤ horizontal w :=
  sum_nonneg fun _ _ => by unfold fourCost differenceCost; positivity

theorem horizontal_contract (w : States hn .full) :
    horizontal (modulus.act w) ≤ horizontal w :=
  sum_le_sum fun _ _ => four_contract _ _ _ _ _

theorem eight (w : States hn .full) : vertical w + horizontal w = 8 * casimir w := by
  rw [vertical,horizontal,← sum_add_distrib]
  calc
    _ = ∑ v, 4 * incident v w := sum_congr rfl fun v _ =>
      four_identity (fromVertex hn v x) (fromVertex hn v y) (toVertex hn v x) (toVertex hn v y) w
    _ = _ := by rw [← mul_sum,incident_total]; ring

theorem vertical_le (w : States hn .full) : vertical w ≤ 8 * casimir w :=
  (le_add_of_nonneg_right (horizontal_nonneg w)).trans_eq (eight w)

end KSVacuum.Physical
