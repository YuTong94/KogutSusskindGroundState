import KSVacuum.WeakMaxwellLetter
import KSVacuum.WordAction

/-!
# Signed link lists along the three ordered cover directions
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.TreeChart.Twisted

open Weak
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow

variable (A : Index → ℍ) (u v : Energy.Lattice) (e : Index) (i : Fin 3)

/-- Lift a move before reducing any coordinate modulo a period. -/
def hop (u : Energy.Lattice) (i : Fin 3) (b : ℤ) : Energy.Lattice :=
  ![(u.1,u.2.1+b,u.2.2),(u.1,u.2.1,u.2.2+b),(u.1+b,u.2)] i

theorem hop_zero : hop u i 0 = u := by fin_cases i <;> simp [hop]

theorem hop_add (a b : ℤ) : hop (hop u i a) i b = hop u i (a+b) := by
  fin_cases i <;> simp [hop,add_assoc]

theorem hop_project {N M T : ℕ} (a : ℤ) :
    project N M T (hop u i a) = shiftAt (project N M T u) i a := by
  fin_cases i <;> simp [project,hop,move_x,move_y,move_t]

def reverseAngles (p : List ℍ) : List ℍ := (p.map Neg.neg).reverse

def ray (A : Index → ℍ) (u : Energy.Lattice) (i : Fin 3) : ℕ → List ℍ
  | 0 => []
  | d+1 => A (u.1,i,u.2) :: ray A (hop u i 1) i d

def signedRay (A : Index → ℍ) (u : Energy.Lattice) (i : Fin 3) : ℤ → List ℍ
  | .ofNat d => ray A u i d
  | .negSucc d => reverseAngles (ray A (hop u i (.negSucc d)) i (d+1))

def branch (A : Index → ℍ) (v u : Energy.Lattice) :=
  (signedRay A v 0 (u.2.1-v.2.1) ++
  signedRay A (v.1,u.2.1,v.2.2) 1 (u.2.2-v.2.2)) ++
  signedRay A (v.1,u.2) 2 (u.1-v.1)

/-- Follow the rooted tree to the initial vertex, traverse the slot and
return from its terminal vertex by the reversed tree path. -/
def route (A : Index → ℍ) (v : Energy.Lattice) (e : Index) :=
  (branch A v (origin e) ++ [A e]) ++ reverseAngles (branch A v (Energy.Flow.tip e))

theorem ray_length (d : ℕ) : (ray A u i d).length = d := by
  induction d generalizing u with
  | zero => rfl
  | succ d ih => rw [ray,List.length_cons,ih]

theorem signedRay_length (d : ℤ) : (signedRay A u i d).length = d.natAbs := by
  cases d <;> simp [signedRay,reverseAngles,ray_length]

theorem branch_length : (branch A v u).length = TreeChart.length (displace v u) := by
  simp [branch,signedRay_length,TreeChart.length,displace,add_assoc]

theorem route_length :
    (route A v e).length ≤ 2*TreeChart.length (displace v (origin e))+2 := by
  simp only [route,List.length_append,List.length_cons,List.length_nil,reverseAngles,
    List.length_reverse,List.length_map,branch_length]
  rcases e with ⟨t,j,x,y⟩
  fin_cases j <;> simp [TreeChart.length,displace,origin,Energy.Flow.tip] <;> omega

theorem route_dist :
    ((route A v e).length:ℝ) ≤ 4 * rootDist v e + 2 := by
  have h := Nat.cast_le (α := ℝ) |>.mpr (route_length A v e)
  push_cast at h
  linarith only [h,length_dist v e]

end KSVacuum.Haar.Forest.Rect.TreeChart.Twisted
