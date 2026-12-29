import KSVacuum.EllipticPeriodicAction
import KSVacuum.EllipticTimedMinimum

/-!
# Period translations commute with the full minimizing interpolation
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

theorem Related.path_eq {J : Finset (Site N)} (w : Related J P Q) (z : Related J U V)
    (k : ℕ) (c t : ℝ) (p : a ≠ 2) :
    component a N (path k c t P U) = gather J (component a N (path k c t Q V)) := by
  have e : correction k c t P U = gather J (correction k c t Q V) := by
    rw [correction,correction,w.curl,z.curl,gather_radial,gather_radial,map_add]
  have v := gather_rotate J k p (correction k c t Q V)
  rw [← e] at v
  simp only [rotate,comp_apply] at v
  simp only [path,map_sub,map_add,map_smul,v,w a,z a]

omit [NeZero N] [NeZero M]

theorem track_related (X : VectorField (Rect T N M) 2) (k : ℕ) (c : ℝ)
    (z : Site L) (w : z ∈ copies h q) (d : Fin T) :
    Related {z} (track h q k c X d) (track h q k c X d) := by
  intro i
  apply PiLp.ext
  intro y
  rw [gather_at,sum_singleton]
  change X i (project h q (clock d,y)) = X i (project h q (clock d,y+z))
  rw [project_copy h q z w (clock d,y)]

def Invariant (u : Nodes L) :=
  ∀ z ∈ copies h q, u = gather {z} u

theorem boundary_invariant (X : VectorField (Rect T N M) 2) (k : ℕ) (c : ℝ) (d : Fin T) (a : Fin 3) :
    Invariant h q (component a L (track h q k c X d).field) :=
  fun z w => track_related h q X k c z w d a

theorem path_invariant (X : VectorField (Rect T N M) 2) (k : ℕ) (c t : ℝ)
    (d : Fin T) (p : a ≠ 2) :
    Invariant h q (component a L (path k c t (track h q k c X d) (track h q k c X (d-1)))) :=
  fun z w => (track_related h q X k c z w d).path_eq (track_related h q X k c z w (d-1)) k c t p

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
