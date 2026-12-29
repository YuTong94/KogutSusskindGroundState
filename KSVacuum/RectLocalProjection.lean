import KSVacuum.RectLocalNear

/-!
# Compression of lifted maximum distances under half-open cell assignment
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect

open Uneven Uneven.Slab
variable {k n m l r t R N M T : ℕ}
variable {x y z : Vert N M T} (i : Fin 3)
variable (P : Mesh k N M T n m l) (v : Vert n m l) (s : P.Star) (p : Port)

theorem cell_displacement (g : AxisMap k) (x y : ℤ) (b : (y-x).natAbs ≤ k*t) :
    (g.cell y - g.cell x).natAbs ≤ t := by
  have aux (u v : ℤ) (e : (v-u).natAbs ≤ k*t) : g.cell v ≤ g.cell u + t := by
    by_contra! h
    have d := g.increasing.monotone (show g.cell u + 1 + (t:ℤ) ≤ g.cell v by omega)
    have p := knot_gap g (g.cell u+1) t
    rw [← Nat.cast_mul] at p
    have q := g.cell_spec u
    have r := g.cell_spec v
    omega
  have p := aux x y b
  have q := aux y x (by omega)
  omega

theorem Partition.compress [NeZero N] (a : Partition k N n)
    {x y : ZMod N} (u : Around r x y) (h : r ≤ k*t) :
    Around t (a.owner x) (a.owner y) := by
  obtain ⟨z,e,rfl⟩ := u
  let w := (x.val:ℤ)
  refine ⟨a.axis.cell (w+z) - a.axis.cell w,cell_displacement _ _ _ (by omega),?_⟩
  have v : (w:ZMod N) = x := by simp [w]
  have b := a.owner_cast (w+z)
  rw [Int.cast_add,v] at b
  have d := a.owner_cast w
  rw [v] at d
  rw [b,d,Int.cast_sub,add_sub_cancel]

theorem Mesh.compress [NeZero N] [NeZero M] [NeZero T] (u : Near r x y) (h : r ≤ k*t) :
    Near t (P.parentCell x) (P.parentCell y) :=
  ⟨P.east.compress u.east h,P.north.compress u.north h,P.time.compress u.time h⟩

theorem Mesh.contract [NeZero N] [NeZero M] [NeZero T] (u : Near r x y) :
    Near (r/k+1) (P.parentCell x) (P.parentCell y) := by
  apply P.compress u
  have p : 0 < k := by have := P.east.large; omega
  rw [mul_add,mul_one]
  have h := Nat.mod_add_div r k
  have m := Nat.mod_lt r p
  omega

end KSVacuum.Haar.Forest.Rect
