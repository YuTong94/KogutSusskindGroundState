import KSVacuum.AxisApproximation

/-!
# The rectangle maps and their composition with the averages
-/

noncomputable section
open Finset
namespace KSVacuum.Uneven

variable {n k b m N : ℕ} {x y i j : ℤ}


variable [NeZero m] [NeZero N] {g f : AxisMap k}
    (h : g.Regular m N) (p : f.Regular m N)

def rect (g f : AxisMap k) (a b : Bool) (m N : ℕ) : Plane m →ₗ[ℝ] Plane N :=
  tensor (g.interp a m N) (f.interp b m N)

def filtered (g f : AxisMap k) (a b : Bool) (m N : ℕ) : Plane N →ₗ[ℝ] Plane N :=
  tensor (g.resample a m N) (f.resample b m N)

theorem rect_comp (g f : AxisMap k) (a b : Bool) (u : Plane N) :
    rect g f a b m N (average g f a b N m u) = filtered g f a b m N u := by
  funext i j
  unfold rect average
  rw [tensor_swap]
  have z (y : ZMod m) :
      g.interp a m N (fun x => tensor (g.read a N m) (f.read b N m) u x y) i =
      g.resample a m N (fun x => f.read b N m (u x) y) i := rfl
  simp_rw [z]
  exact (tensor_swap (g.resample a m N) (f.interp b m N) (fun x => f.read b N m (u x)) i j).symm

include h p

theorem rect_gradient (u : Plane m) :
    rect g f true false m N (dx 1 u) = dx k (rect g f false false m N u) ∧
    rect g f false true m N (dy 1 u) = dy k (rect g f false false m N u) :=
  ⟨column_diff _ h.toRepeats.interp_gradient _,row_diff _ p.toRepeats.interp_gradient _⟩

theorem filtered_upper (a b : Bool) (u : Plane N) :
    mass (filtered g f a b m N u) ≤ 144 * mass u := by
  have q := (AxisMap.resample_upper h a).product (AxisMap.resample_upper p b) (by norm_num) u
  norm_num at q
  exact q

end KSVacuum.Uneven
