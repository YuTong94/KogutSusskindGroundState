import KSVacuum.EllipticPeriodicFormColumns

/-!
# Minimum, local action and the exact dual pairing for arbitrary rectangular data
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace PeriodicGrid

open Exhaustion
open Fin.CommRing
variable {T M l : ℕ} [NeZero N] [NeZero T]
  {B c α R t H : ℝ} {a : Fin 3} {S : Fin T → Slice N} {P Q U V : Slice N}
open Exhaustion.Energy
variable [NeZero M] [NeZero L] (h : N ∣ L) (q : M ∣ L)
variable {X Y : VectorField (Rect T N M) 2} {g f : AxisMap k}
variable {h : N ∣ L} {q : M ∣ L} {A : RectPath h q k c Y}
  [NeZero m] [NeZero l] {W : VectorField (Rect T m l) 2}
namespace Forms

variable (D : Columns g f T m l N M c) (F : Data T m l)

theorem Columns.solves (hc : 0 < c) {u : Profiles (track h q k c (D.lift F))}
    (w : PeriodicProfiles h q u) : Solves g f (prescribed F) (rectangularArc h q w) := by
  refine ⟨D.read F, fun Z V e => ?_⟩
  rw [arc_value h q hc]
  exact ((D.dual F).minimum hc Z (e.trans (D.read F).symm)).1.trans (V.lower hc)

omit [NeZero m] [NeZero l] in
theorem Columns.column_solves (hc : 0 < c) (h : N ∣ L) (q : M ∣ L) (i : Label T m l) :
    Solves g f (target i.1 i.2) (canonical h q k c (D.field i)) := by
  refine ⟨D.feasible i, fun Z V e => ?_⟩
  rw [canonical,arc_value h q hc]
  exact ((D.equilibrium i).minimum hc Z (e.trans (D.feasible i).symm)).1.trans (V.lower hc)

theorem Columns.same (hc : 0 < c) (v : Solves g f (prescribed F) A) :
    SameCurvature k c (track h q k c Y) (track h q k c (D.lift F)) := by
  have w := (D.dual F).minimum hc Y (v.1.trans (D.read F).symm)
  exact same_track h q hc (w.2 (v.lower hc _ (D.read F)))

theorem Columns.cell (hc : 0 < c) (v : Solves g f (prescribed F) A) (Z : Finset (Site L)) (d : Fin T) :
    let S := track h q k c (D.lift F)
    (A.path d).localValue Z = cellEnergy k c Z (S d) (S (d-1)) := by
  rw [← (A.path d).reduce_local,(A.path d).reduce.local_equal hc (action_equal hc _ (v.equality hc) d)]
  exact (D.same F hc v).local_energy Z d

omit [NeZero N] [NeZero M] in
theorem Columns.pair (U : Data T m l) :
    Energy.work (D.lift U) (operator (rectFrame T N M) k c (D.lift F)) =
      -Energy.work (output U) (D.force F) :=
  D.dual F _ (output U) (D.read U)

theorem Columns.value (hc : 0 < c) (v : Solves g f (prescribed F) A) :
    A.value = -(Energy.work (output F) (D.force F)).re / 2 := by
  have e : A.value = rectAction k c (D.lift F) := by
    have b := v.2 _ (canonical h q k c (D.lift F)) (D.read F)
    rw [canonical,arc_value h q hc] at b
    exact le_antisymm b (((D.dual F).minimum hc Y (v.1.trans (D.read F).symm)).1.trans (A.lower hc))
  rw [e,rectAction,Energy.action,D.pair,Complex.neg_re]

end Forms

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
