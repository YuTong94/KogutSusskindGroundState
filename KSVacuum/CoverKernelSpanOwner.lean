import KSVacuum.RootedJetFibres
import KSVacuum.RectMarginStep

/-!
# Exact owner maps between any two levels of a rectangular grid
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Linearized.Span

open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion
variable {k n m l N M T : ℕ} (P : Mesh k N M T n m l)
  {d r p : ℕ} {g f : AxisMap r} {u v : AxisMap d}
  {φ : Energy.Lattice → Energy.Lattice}

/-- The owner in each spatial direction is found by locating a bottom knot
in the top partition. The time coordinate uses a straight half-open interval. -/
structure Tracks (g f : AxisMap r) (p : ℕ) (φ : Energy.Lattice → Energy.Lattice) : Prop where
  pos : 0 < p
  time : ∀ x, (φ x).1 * p ≤ x.1 ∧ x.1 < ((φ x).1+1)*p
  direct : ∃ (d : ℕ) (u v : AxisMap d), r = d*p ∧
    ∀ x, (φ x).2.1 = g.cell (u.t x.2.1) ∧ (φ x).2.2 = f.cell (v.t x.2.2)

theorem Tracks.identity (g f : AxisMap r) : Tracks g f 1 id :=
  ⟨one_pos,by intro x; simp, r,g,f,by simp,
    fun x => ⟨(g.cell_knot x.2.1).symm,(f.cell_knot x.2.2).symm⟩⟩

variable (east : Cascade g u P.east.axis) (north : Cascade f v P.north.axis)
  (time : ∀ i, P.time.axis.t i = i*k)

include east north time

theorem Tracks.snoc (q : Tracks u v p φ) : Tracks g f (p*k) (P.coverOwner ∘ φ) := by
  refine ⟨Nat.mul_pos q.pos P.east.axis.large,?_,?_⟩
  · intro x
    have a := q.time x
    have b := P.time.axis.cell_spec (φ x).1
    rw [time,time] at b
    have hp : (0:ℤ) ≤ p := Nat.cast_nonneg _
    simp only [Function.comp_apply,Mesh.coverOwner,Nat.cast_mul,mul_comm (p:ℤ) (k:ℤ),←mul_assoc]
    exact ⟨(mul_le_mul_of_nonneg_right b.1 hp).trans a.1,
      a.2.trans_le (mul_le_mul_of_nonneg_right (Int.add_one_le_iff.mpr b.2) hp)⟩
  obtain ⟨d₀,g₀,f₀,e,h⟩ := q.direct
  refine ⟨d₀,g₀,f₀,by rw [east.units,e,mul_assoc],?_⟩
  intro x
  simp only [Function.comp_apply,Mesh.coverOwner,(h x).1,(h x).2,
    east.nested.cell,north.nested.cell,and_self]

theorem Tracks.single : Tracks g f k P.coverOwner := by
  simpa only [one_mul,Function.comp_id] using (Tracks.identity u v).snoc P east north time

end KSVacuum.Haar.Forest.Rect.Linearized.Span
