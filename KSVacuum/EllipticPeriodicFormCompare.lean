import KSVacuum.EllipticPeriodicFormClasses
import KSVacuum.EllipticConnectedMinimum

/-!
# Comparison of minimizing paths with and without outgoing connectors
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

variable (w : g.Repeats m N) (p : f.Repeats l M) (hc : 0 < c) {P : Routes g f T m l L}
  {F : Coeff}
include w p hc

theorem ConnectedSolves.bound (v : ConnectedSolves P F A)
    (Z : VectorField (Rect T N M) 2) (r : rectRead g f Z = F) :
    A.value ≤ rectAction k c Z := by
  have b := v.2 _ (canonical h q k c (appended h q P Z)) ((appended_read h q Z w p P).trans r)
  rw [canonical,arc_value h q hc] at b
  exact b.trans_eq (same_action (exact_faces ..) c)

theorem ConnectedSolves.at_boundary (v : ConnectedSolves P F A) :
    Solves g f (rectRead g f Y) A := by
  refine ⟨rfl,fun Z D z => ?_⟩
  let U := scalarLift g f N M (excursion h q P Y)
  have s : rectRead g f (Z - exactForm (rectFrame T N M) k U) = F := by
    refine (map_sub (sampleMap g f) Z _).trans ?_
    change rectRead g f Z - rectRead g f (exactForm (rectFrame T N M) k U) = F
    rw [z,show rectRead g f (exactForm (rectFrame T N M) k U) =
      coarseGrad (excursion h q P Y) from gradient_read w p _]
    exact v.1
  exact ((v.bound w p hc _ s).trans_eq (same_action (exact_faces_sub ..) c)).trans (D.lower hc)

theorem ConnectedSolves.direct (v : ConnectedSolves P F A) :
    Solves g f F (canonical h q k c (stripped h q P Y)) := by
  refine ⟨(stripped_read h q Y w p P).trans v.1,fun Z D z => ?_⟩
  rw [canonical,arc_value h q hc]
  have a : rectAction k c (stripped h q P Y) = rectAction k c Y :=
    same_action (exact_faces_sub ..) c
  exact a.le.trans ((A.lower hc).trans ((v.bound w p hc Z z).trans (D.lower hc)))

theorem ConnectedSolves.value (v : ConnectedSolves P F A) :
    A.value = (canonical h q k c (stripped h q P Y)).value := by
  rw [canonical,arc_value h q hc]
  exact le_antisymm (v.bound w p hc _ ((stripped_read h q Y w p P).trans v.1))
    ((same_action (exact_faces_sub ..) c).le.trans (A.lower hc))

theorem Solves.with_routes (v : Solves g f F A) (P : Routes g f T m l L)
    {u : Profiles (track h q k c (appended h q P Y))} (e : PeriodicProfiles h q u) :
    ConnectedSolves P F (rectangularArc h q e) := by
  refine ⟨(appended_read h q Y w p P).trans v.1,fun Z D z => ?_⟩
  rw [arc_value h q hc]
  have a : rectAction k c (appended h q P Y) = rectAction k c Y := same_action (exact_faces ..) c
  have b := v.lower hc _ ((stripped_read h q Z w p P).trans z)
  exact a.le.trans ((b.trans_eq (same_action (exact_faces_sub ..) c)).trans (D.lower hc))

end Forms

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
