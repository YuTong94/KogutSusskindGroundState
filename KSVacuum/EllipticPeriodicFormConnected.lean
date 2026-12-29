import KSVacuum.EllipticPeriodicFormCompare

/-!
# Outgoing connectors leave all local actions and intermediate circulations unchanged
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
variable {r o : ℕ} [NeZero o] (J : Readback r L o)
include w p hc

theorem ConnectedSolves.cell (v : ConnectedSolves P F A) (Z : Finset (Site L)) (d : Fin T) :
    (A.path d).localValue Z =
      ((canonical h q k c (stripped h q P Y)).path d).localValue Z := by
  have r := v.direct w p hc
  have a := v.at_boundary w p hc
  let D := canonical h q k c (stripped h q P Y)
  rw [← (A.path d).reduce_local,(A.path d).reduce.local_equal hc
    (action_equal hc _ (a.equality hc) d),← (D.path d).reduce_local,(D.path d).reduce.local_equal hc
      (action_equal hc _ (r.equality hc) d)]
  have b : EqualFaces (rectFrame T N M) k (stripped h q P Y) Y := exact_faces_sub ..
  exact ((same_track h q hc b).local_energy Z d).symm

theorem ConnectedSolves.space (v : ConnectedSolves P F A)
    (s : Level k r R) (d : Fin T) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (A.path d).spatialFace J t =
      ((canonical h q k c (stripped h q P Y)).path d).spatialFace J t := by
  rw [(v.at_boundary w p hc).space_eq J hc s d ht,(v.direct w p hc).space_eq J hc s d ht]
  have b : EqualFaces (rectFrame T N M) k (stripped h q P Y) Y := exact_faces_sub ..
  exact ((same_track h q hc b).spatial J s d ht).symm

theorem ConnectedSolves.time (v : ConnectedSolves P F A)
    (s : Level k r R) (d : Fin T) (u : a ≠ 2) (ht : 0 ≤ t) (hr : t+R ≤ 1) :
    (A.path d).temporalFace J R t a =
      ((canonical h q k c (stripped h q P Y)).path d).temporalFace J R t a := by
  rw [(v.at_boundary w p hc).time_eq J hc s d u ht hr,(v.direct w p hc).time_eq J hc s d u ht hr]
  have b : EqualFaces (rectFrame T N M) k (stripped h q P Y) Y := exact_faces_sub ..
  exact ((same_track h q hc b).temporal J s d u ht hr).symm

theorem Columns.connected_actions (D : Columns g f T m l N M c) (G : Data T m l)
    (v : ConnectedSolves P (prescribed G) A) :
    (∑ d, ∑ x, D.assigned h q G x d = A.value) ∧
    ∀ x d, D.assigned h q G x d = (A.path d).localValue (tile g f N M L x) := by
  refine ⟨(D.total_action h q G hc (v.direct w p hc)).trans (v.value w p hc).symm,fun x d => ?_⟩
  rw [v.cell w p hc]
  exact D.local_action h q x d G hc (v.direct w p hc)

end Forms

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
