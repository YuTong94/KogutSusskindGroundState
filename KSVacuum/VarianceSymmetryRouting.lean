import KSVacuum.VarianceSymmetryMorph

/-!
# Compatibility of oriented forest routing with maps of meshes
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas StarBlock Atlas.ArrayChart
variable {k N M T n m l N' M' T' n' m' l' : ℕ}
variable {P : Mesh k N M T n m l} {Q : Mesh k N' M' T' n' m' l'}

namespace MeshMorph
variable (F : MeshMorph P Q)

theorem tip (e : Edge N' M' T') : F.below (Rect.tip e) = Rect.tip (F.bottom e) :=
  F.below_step _ _

theorem blackCell (x : Vert N' M' T') : Q.blackCell x = P.blackCell (F.below x) := by
  simp only [Mesh.blackCell,F.black,F.cell]

theorem height (x : Vert N' M' T') : Q.height x = P.height (F.below x) := by
  have a : Q.east.coord x.1 = P.east.coord (F.below x).1 := F.within x 0
  have b : Q.north.coord x.2.1 = P.north.coord (F.below x).2.1 := F.within x 1
  have c : Q.time.coord x.2.2 = P.time.coord (F.below x).2.2 := F.within x 2
  have d : Q.east.length (Q.east.owner x.1) =
      P.east.length (P.east.owner (F.below x).1) := by
    have s := F.span (Q.parentCell x) 0
    rw [F.cell] at s
    exact s
  simp only [Mesh.height,a,b,c,d,F.blackCell]

theorem backDir (x : Vert N' M' T') : Q.backDir x = P.backDir (F.below x) := by
  have a : Q.east.coord x.1 = P.east.coord (F.below x).1 := F.within x 0
  have b : Q.north.coord x.2.1 = P.north.coord (F.below x).2.1 := F.within x 1
  simp only [Mesh.backDir,a,b]

theorem parent (x : Vert N' M' T') : F.below (Q.parent x) = P.parent (F.below x) := by
  rw [Mesh.parent,F.blackCell,F.backDir,Mesh.parent]
  split
  · rw [F.below_step]
  rw [F.below_back]

theorem link (x : Vert N' M' T') : F.bottom (Q.link x) = P.link (F.below x) := by
  rw [Mesh.link,F.blackCell,F.backDir,Mesh.link]
  split
  · rfl
  exact Prod.ext (F.parent x) rfl

theorem onBlack [NeZero n] [NeZero n'] (x : Vert N' M' T') :
    Q.onBlack x ↔ P.onBlack (F.below x) := by
  simp only [Mesh.onBlack,← Mesh.height_zero,F.height,F.blackCell]

theorem reserved [NeZero n] [NeZero n'] (e : Edge N' M' T') :
    Q.reserved e ↔ P.reserved (F.bottom e) := by
  simp only [Mesh.reserved,F.onBlack,F.tip]
  rfl

variable [NeZero N] [NeZero M] [NeZero T] [NeZero n] [NeZero m] [NeZero l]
variable [NeZero N'] [NeZero M'] [NeZero T'] [NeZero n'] [NeZero m'] [NeZero l']

theorem used (e : Edge N' M' T') : Q.routing.used e ↔ P.routing.used (F.bottom e) := by
  simp only [MeshTiling.used_cases,F.height,F.blackCell,F.backDir,F.tip]
  rfl

def free (e : Q.Free) : P.Free := ⟨F.bottom e.val,fun t => e.property ((F.used e.val).mpr t)⟩

def residual (i : Q.Residual) : P.Residual :=
  ⟨F.free i.val,fun t => i.property ((Q.starLink_iff i.val).mpr
    ((F.reserved i.val.val).mpr ((P.starLink_iff (F.free i.val)).mp t)))⟩

theorem background (R : P.Residual → GroupQ) (e : Edge N' M' T') :
    Q.background (R ∘ F.residual) e = P.background R (F.bottom e) := by
  by_cases a : Q.routing.used e
  · rw [Mesh.background,Mesh.background,dite_eq_left a,dite_eq_left ((F.used e).mp a)]
  have b := mt (F.used e).mpr a
  rw [Mesh.background,Mesh.background,dite_eq_right a,dite_eq_right b]
  by_cases t : Q.reserved e
  · rw [dite_eq_left ((Q.starLink_iff _).mpr t),
      dite_eq_left ((P.starLink_iff _).mpr ((F.reserved e).mp t))]
  rw [dite_eq_right (mt (Q.starLink_iff _).mp t),
    dite_eq_right (mt (P.starLink_iff _).mp (mt (F.reserved e).mpr t))]
  rfl

end MeshMorph

end KSVacuum.Haar.Forest.Rect.Mesh
