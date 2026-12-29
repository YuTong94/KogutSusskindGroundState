import KSVacuum.EllipticPeriodicEntry

/-!
# Half-open rectangular cells and comparison with cyclic site distance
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
variable {g' f' : AxisMap k} {x y τ : ℤ}
variable {h : N ∣ L} {q : M ∣ L} {A : RectPath h q k c Y}
variable {r o : ℕ} [NeZero o] {i₀ : Fin 3} (J : Readback r L o)
variable [NeZero m] [NeZero l] (fam : Family g f m l N M c B α)
  (hc : 0 < c) (e : scale c ≤ B) (u : Rate B α)
open Hessian

abbrev grid (N M : ℕ) [NeZero N] [NeZero M] := (Grid.cycle N).box (Grid.cycle M)

def anchorAt (g f : AxisMap k) (N M : ℕ) (i : Plane m l) : Plane N M :=
  (knot g N i.1,knot f M i.2)

def inCell (g f : AxisMap k) (m l : ℕ) (z : Plane N M) : Plane m l :=
  (cellIndex g m z.1,cellIndex f l z.2)

def trip (d : Fin T) (i : Edge m l) (x : Plane m l) :=
  (grid m l).d i.2 x + timeDistance d

theorem anchor_spacing (w : g.Regular m N) (v : f.Regular l M) (x y : Plane m l) :
    (k:ℝ) * (grid m l).d x y ≤ (grid N M).d (anchorAt g f N M x) (anchorAt g f N M y) := by
  rw [Grid.d,Grid.d,← Nat.cast_mul,Nat.cast_le]
  change k * max _ _ ≤ max _ _
  rw [← Nat.mul_max_mul_left]
  exact max_le_max (knot_separation w _ _) (knot_separation v _ _)

theorem inCell_dist (w : g.Repeats m N) (v : f.Repeats l M) (z : Plane N M) :
    (grid N M).d z (anchorAt g f N M (inCell g f m l z)) ≤ 2*k := by
  have t : (grid N M).dist z (anchorAt g f N M (inCell g f m l z)) ≤ 2*k :=
    max_le (index_dist w z.1) (index_dist v z.2)
  rw [Grid.d]
  exact_mod_cast t

omit [NeZero L] [NeZero m] [NeZero l] in
theorem cyclic_shift (h : N ∣ L) (q : M ∣ L) (g f : AxisMap k) (d : Fin T)
    (i : Edge m l) (z : Site L) :
    cyclic k (clock d,projection h q (z + -originSite g f L i)) =
      (grid N M).d (projection h q z) (anchorAt g f N M i.2) / k + timeDistance d := by
  rw [map_add,map_neg,originSite,knotPair,project_int,← sub_eq_add_neg]
  change Exhaustion.radius _ _ / k + ↑(clock d).valMinAbs.natAbs = _
  rw [clock_dist]
  rfl

omit [NeZero T] in
theorem trip_le (w : g.Regular m N) (v : f.Regular l M) (d : Fin T) (i : Edge m l) (z : Plane N M) :
    trip d i (inCell g f m l z) ≤ (grid N M).d z (anchorAt g f N M i.2) / k + timeDistance d + 2 := by
  have a := anchor_spacing w v i.2 (inCell g f m l z)
  have b := inCell_dist w.toRepeats v.toRepeats z
  have t := (grid N M).triangle (anchorAt g f N M i.2) z (anchorAt g f N M (inCell g f m l z))
  rw [Grid.sym _ (anchorAt g f N M i.2) z] at t
  have t' : (grid N M).d (anchorAt g f N M i.2) (anchorAt g f N M (inCell g f m l z)) ≤
      (grid N M).d z (anchorAt g f N M i.2) + (grid N M).d z (anchorAt g f N M (inCell g f m l z)) := by
    unfold Grid.d
    exact_mod_cast t
  have p : (0:ℝ) < k := by exact_mod_cast g.large
  unfold trip
  rw [add_right_comm _ (timeDistance d:ℝ)]
  apply add_le_add_left
  rw [← sub_le_iff_le_add,le_div_iff₀ p]
  linarith

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
