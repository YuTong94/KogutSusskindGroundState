import KSVacuum.EllipticPeriodicBounds

/-!
# Splitting the rectangular pulse into its spatial copies on a common square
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
variable [NeZero L] (h : N ∣ L) (q : M ∣ L)

def projection (h : N ∣ L) (q : M ∣ L) : Site L →+ ZMod N × ZMod M :=
  (ZMod.castHom h (ZMod N)).toAddMonoidHom.prodMap (ZMod.castHom q (ZMod M)).toAddMonoidHom

def copies (h : N ∣ L) (q : M ∣ L) : Finset (Site L) :=
  univ.filter (fun z => projection h q z = 0)

omit [NeZero N] [NeZero T]

theorem mem_copies (z : Site L) : z ∈ copies h q ↔ projection h q z = 0 := by
  simp [copies]

omit [NeZero L] in
theorem project_int (x y : ℤ) : projection h q (x,y) = ((x:ZMod N),(y:ZMod M)) := by
  change ((ZMod.castHom h (ZMod N)) (x:ZMod L), (ZMod.castHom q (ZMod M)) (y:ZMod L)) = _
  rw [map_intCast,map_intCast]

def project (h : N ∣ L) (q : M ∣ L) : Rect T L L →+ Rect T N M :=
  (AddMonoidHom.id _).prodMap (projection h q)

omit [NeZero L] in
theorem project_grid (T : ℕ) (z : Energy.Lattice) :
    project h q (Energy.quotient T L L z) = Energy.quotient T N M z :=
  Prod.ext rfl (project_int h q z.2.1 z.2.2)

theorem project_copy (z : Site L) (b : z ∈ copies h q) (v : Rect T L L) :
    project h q (v.1,v.2+z) = project h q v := by
  change (v.1,projection h q (v.2+z)) = _
  rw [map_add,(mem_copies h q z).mp b,add_zero]
  rfl

theorem indicators (v w : Rect T L L) (r : ℂ) :
    (if project h q w = project h q v then r else 0) =
      ∑ z ∈ copies h q, if w = (v.1,v.2+z) then r else 0 := by
  split
  next e =>
    have a : w.1 = v.1 := congrArg (fun a : Rect T N M => a.1) e
    have b : projection h q w.2 = projection h q v.2 := congrArg Prod.snd e
    have c : w.2-v.2 ∈ copies h q := (mem_copies h q _).mpr (by rw [map_sub,b,sub_self])
    rw [sum_eq_single_of_mem _ c]
    · rw [add_sub_cancel,ite_eq_left (show w = (v.1,w.2) from Prod.ext a rfl)]
    intro z _ hz
    refine ite_eq_right (fun wv => hz ?_)
    have p : w.2 = v.2+z := congrArg Prod.snd wv
    rw [p,add_sub_cancel_left]
  next e =>
    apply Eq.symm
    refine sum_eq_zero fun z b => ite_eq_right (fun wv => e ?_)
    rw [wv,project_copy h q _ b]

theorem copies_sum (X : Signal Energy.Lattice 1) (v : Rect T L L) :
    Energy.fold (Energy.quotient T N M) X (project h q v) =
      ∑ z ∈ copies h q, Energy.fold (Energy.quotient T L L) X (v.1,v.2+z) := by
  refine (fold_at _ X _).unique ?_
  refine (hasSum_sum (s := copies h q)
    (fun z _ => fold_at (Energy.quotient T L L) X (v.1,v.2+z))).congr_fun fun w => ?_
  rw [← project_grid h q]
  exact indicators h q v _ _

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
