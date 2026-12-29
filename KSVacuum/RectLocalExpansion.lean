import KSVacuum.RectLocalProjection
import KSVacuum.RectFillLocal

/-!
# Lifting close parent cells to the fine grid
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect

variable {k n m l r t R N M T : ℕ}
variable {x y z : Vert N M T} (i : Fin 3)
variable (P : Mesh k N M T n m l) (v : Vert n m l) (s : P.Star) (p : Port)

theorem Partition.upper (a : Partition k N n) (z : ℤ) (t : ℕ) :
    a.axis.t (z+t) - a.axis.t z ≤ ((k:ℤ)+1)*t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.cast_succ,← add_assoc]
    linarith [a.short (z+t)]

theorem Partition.stretch (a : Partition k N n) (x y : ℤ) (h : (x-y).natAbs ≤ t) :
    (a.axis.t x - a.axis.t y).natAbs ≤ (k+1)*t := by
  have aux (x y : ℤ) (b : x-y ≤ t) : a.axis.t x - a.axis.t y ≤ ((k+1)*t:ℕ) := by
    have p := a.upper y t
    have q := a.axis.increasing.monotone (show x ≤ y+t by omega)
    push_cast
    omega
  have u := aux x y (by omega)
  have w := aux y x (by omega)
  omega

theorem Partition.expand [NeZero n] (a : Partition k N n)
    {x y : ZMod n} (u : Around t x y) : Around ((k+1)*t) (a.base x) (a.base y) := by
  obtain ⟨z,e,rfl⟩ := u
  let w := (x.val:ℤ)
  refine ⟨a.axis.t (w+z) - a.axis.t w,a.stretch _ _ (by omega),?_⟩
  have v : (w:ZMod n) = x := by simp [w]
  have b := a.base_cast (w+z)
  rw [Int.cast_add,v] at b
  have d := a.base_cast w
  rw [v] at d
  rw [b,d,Int.cast_sub,add_sub_cancel]

theorem Mesh.expand_near [NeZero n] [NeZero m] [NeZero l] {u v : Vert n m l}
    (h : Near t u v) : Near ((k+1)*t) (P.anchor u) (P.anchor v) :=
  ⟨P.east.expand h.east,P.north.expand h.north,P.time.expand h.time⟩

theorem Mesh.in_cell [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T] :
    Near k (P.anchor (P.parentCell x)) x := by
  have aux {N n : ℕ} [NeZero N] [NeZero n] (a : Partition k N n) (y : ZMod N) :
      Around k (a.base (a.owner y)) y := by
    refine ⟨a.coord y,?_,?_⟩
    · have := a.below y
      have := (a.limits (a.owner y)).2
      omega
    simpa only [Int.cast_natCast] using (a.reconstruct y).symm
  exact ⟨aux _ _,aux _ _,aux _ _⟩

end KSVacuum.Haar.Forest.Rect
