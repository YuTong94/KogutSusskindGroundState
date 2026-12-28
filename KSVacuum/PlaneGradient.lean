import KSVacuum.CycleGradient

/-!
# Commutation of both tensor maps with spatial gradients
-/

noncomputable section
open Finset
namespace KSVacuum.Uneven

variable {n k b m N : ℕ} {x y i j : ℤ}

variable [NeZero m] [NeZero N] {g f : AxisMap k}
    (h : g.Repeats m N) (p : f.Repeats m N)

def dx (k : ℕ) (u : Plane m) (i j : ZMod m) := diff k (fun a => u a j) i
def dy (k : ℕ) (u : Plane m) (i j : ZMod m) := diff k (u i) j

omit [NeZero m] [NeZero N] in
theorem column_diff {L R : (ZMod m → ℝ) →ₗ[ℝ] (ZMod N → ℝ)}
    (P : (ZMod m → ℝ) →ₗ[ℝ] (ZMod N → ℝ))
    (a : ∀ u, L (diff k u) = diff b (R u)) (u : Plane m) :
    tensor L P (dx k u) = dx b (tensor R P u) := by
  ext i j
  have e (x : ZMod m) : P (dx k u x) j = diff k (fun z => P (u z) j) x := by
    have z : dx k u x = (k:ℝ) • (u (x+1) - u x) := rfl
    rw [z,map_smul,map_sub]
    rfl
  change L (fun x => P (dx k u x) j) i = _
  simp_rw [e]
  exact congrFun (a _) i

omit [NeZero m] [NeZero N] in
theorem row_diff {L R : (ZMod m → ℝ) →ₗ[ℝ] (ZMod N → ℝ)}
    (P : (ZMod m → ℝ) →ₗ[ℝ] (ZMod N → ℝ))
    (a : ∀ u, L (diff k u) = diff b (R u)) (u : Plane m) :
    tensor P L (dy k u) = dy b (tensor P R u) := by
  ext i j
  have w : (fun x => L (dy k u x) j) =
      (b:ℝ) • ((fun x => R (u x) (j+1)) - (fun x => R (u x) j)) := by
    funext x
    exact congrFun (a (u x)) j
  change P (fun x => L (dy k u x) j) i = _
  rw [w,map_smul,map_sub]
  rfl

include h p
omit [NeZero N] in
theorem gradient_read (u : Plane N) :
    average g f true false N m (dx k u) = dx 1 (average g f false false N m u) ∧
    average g f false true N m (dy k u) = dy 1 (average g f false false N m u) :=
  ⟨column_diff _ h.read_gradient _,row_diff _ p.read_gradient _⟩

theorem gradient_write (u : Plane m) :
    extend g f true false m N (dx 1 u) = dx k (extend g f false false m N u) ∧
    extend g f false true m N (dy 1 u) = dy k (extend g f false false m N u) :=
  ⟨column_diff _ h.write_gradient _,row_diff _ p.write_gradient _⟩

end KSVacuum.Uneven
