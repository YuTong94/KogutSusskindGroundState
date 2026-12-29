import KSVacuum.EllipticPeriodicFormConnected

/-!
# Circulation bounds with an arbitrary outgoing path for each source and retained plane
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

abbrev ConnectedRows (g f : AxisMap k) (m l : ℕ) [NeZero m] [NeZero l]
    (h : N ∣ L) (q : M ∣ L) (c γ C : ℝ) :=
  RowsUnder g f m l h q c γ C (fun F A => ∃ P : Routes g f _ m l L, ConnectedSolves P F A)

include w p hc in
theorem connected_rows {γ C : ℝ} (r : Rows g f m l h q c γ C) :
    ConnectedRows g f m l h q c γ C := by
  intro r' o T _ _ R s J j X A u
  choose P v using u
  have b := r s J j (fun d i => stripped h q (P d i) (X d i))
    (fun d i => canonical h q k c (stripped h q (P d i) (X d i)))
    (fun d i => (v d i).direct w p hc)
  constructor
  · intro t ht
    refine le_trans (le_of_eq ?_) (b.1 t ht)
    refine sum_congr rfl fun d _ => sum_congr rfl fun i _ => ?_
    rw [(v d i).space w p hc J s 0 ht]
  intro a ha t ht hr
  refine le_trans (le_of_eq ?_) (b.2 a ha t ht hr)
  refine sum_congr rfl fun d _ => sum_congr rfl fun i _ => ?_
  rw [(v d i).time w p hc J s 0 ha ht hr]

include w p hc in
theorem Columns.with_connectors (D : Columns g f T m l N M c)
    (G : Data T m l) (P : Routes g f T m l L)
    {u : Profiles (track h q k c (appended h q P (D.lift G)))} (b : PeriodicProfiles h q u) :
    ConnectedSolves P (prescribed G) (rectangularArc h q b) :=
  Solves.with_routes w p hc (D.solves G hc (flat_periodic h q k c _)) P b

end Forms

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
