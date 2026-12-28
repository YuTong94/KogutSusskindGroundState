import KSVacuum.EllipticFaceRows

/-!
# Assigning each microscopic site to its actual half-open output cell
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open scoped InnerProductSpace ComplexConjugate
open LinearMap
variable {k m N : ℕ} [NeZero m] [NeZero N] {g f : AxisMap k}
variable {D : ℂ} {B c t α H : ℝ} (h : g.Regular m N) (p' : f.Regular m N)
  (a : Parameters D c t B)
variable {T : ℕ} {i j : Link m}
variable {β : ℝ} {z : Site N}

theorem periodic_value {X : Type} {s : ℤ → X} (v : Function.Periodic s (m:ℤ)) (i : ℤ) :
    s (i:ZMod m).val = s i := by
  have k := (v.int_mul (i/m)).sub_eq i
  rw [ZMod.val_intCast,Int.emod_def,mul_comm]
  simpa only [Int.cast_id] using k

def cellIndex (g : AxisMap k) (m : ℕ) (x : ZMod N) : ZMod m := g.cell x.val

def cellRoot (g f : AxisMap k) (m : ℕ) (x : Site N) : Site m :=
  (cellIndex g m x.1,cellIndex f m x.2)

def cellSites (g f : AxisMap k) (N : ℕ) [NeZero N] (x : Site m) : Finset (Site N) :=
  univ.filter fun z => cellRoot g f m z = x

omit [NeZero m] in
theorem cell_mem (g f : AxisMap k) (x : Site m) (z : Site N) :
    z ∈ cellSites g f N x ↔ cellRoot g f m z = x := by simp [cellSites]

omit [NeZero m] in
theorem cell_cast (h : g.Repeats m N) (a : ℤ) :
    cellIndex g m (a:ZMod N) = (g.cell a:ZMod m) := by
  have w : Function.Periodic (fun i => (g.cell i:ZMod m)) (N:ℤ) :=
    fun i => by simp [h.cell]
  exact periodic_value w a

omit [NeZero N] in
theorem knot_cast (h : g.Repeats m N) (a : ℤ) :
    knot g N (a:ZMod m) = (g.t a:ZMod N) := by
  have w : Function.Periodic (fun i => (g.t i:ZMod N)) (m:ℤ) :=
    fun i => by simp [h.knot]
  exact periodic_value w a

theorem cell_knot (h : g.Repeats m N) (a : ZMod m) :
    cellIndex g m (knot g N a) = a := by
  rw [knot,cell_cast h,g.cell_knot,Int.cast_natCast,ZMod.natCast_zmod_val]

theorem anchor_cell (h : g.Repeats m N) (u : f.Repeats m N) (x : Site m) :
    cellRoot g f m (anchor g f N x) = x :=
  Prod.ext (cell_knot h x.1) (cell_knot u x.2)

theorem index_dist (h : g.Repeats m N) (x : ZMod N) :
    (Hessian.Grid.cycle N).dist x (knot g N (cellIndex g m x)) ≤ 2*k := by
  rw [cellIndex,knot_cast h]
  have v := cycle_dist (N := N) (x.val:ℤ) (g.t (g.cell x.val))
  rw [Int.cast_natCast,ZMod.natCast_zmod_val] at v
  have t := g.cell_spec x.val
  have b := (g.span (g.cell x.val)).2
  exact v.trans (by omega)

theorem cell_dist (h : g.Repeats m N) (u : f.Repeats m N) (z : Site N) :
    (PlaneGrid N).d z (anchor g f N (cellRoot g f m z)) ≤ 2*k := by
  rw [Hessian.Grid.d]
  have q : (PlaneGrid N).dist z (anchor g f N (cellRoot g f m z)) ≤ 2*k :=
    max_le (index_dist h z.1) (index_dist u z.2)
  exact_mod_cast q

theorem cell_near (h : g.Repeats m N) (u : f.Repeats m N) (z : Site N) :
    (PlaneGrid N).d z (anchor g f N (cellRoot g f m z)) ≤ 4*k := by
  linarith [cell_dist h u z,Nat.cast_nonneg (α := ℝ) k]

end KSVacuum.Uneven.Slab.Elliptic
