import KSVacuum.VarianceSymmetryProjection
import KSVacuum.RectGaugeAlignment

/-!
# The finite edge box is exactly the projection of the lifted links with both endpoints in range
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas TreeChart TreeChart.Series
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow hiding tip
variable {n m l L : ℕ} (v : Energy.Lattice)

def inWindow (x : Vert n m l) (L : ℕ) (i : Edge n m l) :=
  Near L x i.1 ∧ Near L x (tip i)

def slotAt (v : Energy.Lattice) (z : Fin 3 → ℤ) (i : Fin 3) : Index :=
  (v.1 + z 2,i,v.2.1 + z 0,v.2.2 + z 1)

theorem slotAt_origin (z : Fin 3 → ℤ) (i : Fin 3) :
    displace v (Energy.Flow.origin (slotAt v z i)) = z := by
  funext j
  fin_cases j <;> simp [displace,Energy.Flow.origin,slotAt]

theorem linkAt_slotAt (z : Fin 3 → ℤ) (i : Fin 3) :
    linkAt n m l (slotAt v z i) = (arrive (project n m l v) z,i) := by
  rw [linkAt,← project_eq v,slotAt_origin]
  rfl

theorem linkAt_window (e : Index) (h : Series.distance v e ≤ L) :
    inWindow (project n m l v) L (linkAt n m l e) := by
  have u := in_radius v e
  have a := (arrive_near (project n m l v) _ u.1).mono h
  have b := (arrive_near (project n m l v) _ u.2).mono h
  rw [project_eq] at a
  rw [arrive_advance,shift_one,project_eq] at b
  exact ⟨a,b⟩

variable [NeZero n] [NeZero m] [NeZero l]
  (p : FitsWindow n m l L) (i : Edge n m l)
include p

theorem window_lift (h : inWindow (project n m l v) L i) :
    let z := relative (project n m l v) i.1
    linkAt n m l (slotAt v z i.2) = i ∧ Series.distance v (slotAt v z i.2) ≤ L := by
  rcases i with ⟨y,j⟩
  let x := project n m l v
  have u := relative_short x y h.1
  have a := relative_short x (y + step j) h.2
  rw [relative_step x y j p h.1] at a
  constructor
  · rw [linkAt_slotAt,arrives]
  unfold Series.distance
  apply Finset.sup_le
  intro k _
  rw [slotAt_origin]
  exact max_le (u k) (a k)

end KSVacuum.Haar.Forest.Rect.Mesh
