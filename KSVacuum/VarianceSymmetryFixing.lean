import KSVacuum.VarianceSymmetryRouting

/-!
# Naturality of the forest gauge and of the zero-angle reference fields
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

theorem reference (B : Edge n m l → GroupQ) :
    Q.reference (B ∘ F.top) = P.reference B ∘ F.bottom := by
  funext e
  by_cases q : Q.Crosses e.1 e.2
  · have t : P.Crosses (F.bottom e).1 (F.bottom e).2 := (F.crosses _ _).mp q
    rw [Mesh.reference,ite_eq_left q,Function.comp_apply,Function.comp_apply,Mesh.reference,ite_eq_left t]
    exact congrArg B (Prod.ext (F.cell e.1) rfl)
  have t : ¬P.Crosses (F.bottom e).1 (F.bottom e).2 := mt (F.crosses e.1 e.2).mpr q
  rw [Mesh.reference,ite_eq_right q,Function.comp_apply,Mesh.reference,ite_eq_right t]

variable [NeZero N] [NeZero M] [NeZero T] [NeZero n] [NeZero m] [NeZero l]
variable [NeZero N'] [NeZero M'] [NeZero T'] [NeZero n'] [NeZero m'] [NeZero l']
variable (U : Edge N M T → GroupQ)

theorem gauge (x : Vert N' M' T') :
    Q.forest.gauge (Q.routing.oriented (U ∘ F.bottom)) x =
      P.forest.gauge (P.routing.oriented U) (F.below x) := by
  induction hd : Q.height x using Nat.strong_induction_on generalizing x with
  | ind d ih =>
    by_cases a : Q.height x = 0
    · exact (Q.forest.at_root _ x a).trans (P.forest.at_root _ _ ((F.height x).symm.trans a)).symm
    have b : P.height (F.below x) ≠ 0 := by rw [← F.height]; exact a
    have t : Q.height (Q.parent x) < d := by
      rw [← hd]
      exact Q.forest.drop x a
    have h := ih _ t (Q.parent x) rfl
    rw [F.parent] at h
    refine (Q.forest.at_step _ ⟨x,a⟩).trans (Eq.trans ?_ (P.forest.at_step _ ⟨F.below x,b⟩).symm)
    refine congrArg₂ (· * ·) ?_ h
    change (if Q.blackCell x then U (F.bottom (Q.link x)) else (U (F.bottom (Q.link x)))⁻¹) =
      (if P.blackCell (F.below x) then U (P.link (F.below x)) else (U (P.link (F.below x)))⁻¹)
    rw [F.blackCell,F.link]

theorem fixed (e : Edge N' M' T') :
    Q.routing.fixed (U ∘ F.bottom) e = P.routing.fixed U (F.bottom e) := by
  change (Q.forest.gauge (Q.routing.oriented (U ∘ F.bottom)) e.1)⁻¹ * U (F.bottom e) *
    Q.forest.gauge (Q.routing.oriented (U ∘ F.bottom)) (Rect.tip e) = _
  rw [F.gauge,F.gauge,F.tip]
  rfl

variable (B : Edge n m l → GroupQ)

theorem pivot (a : Q.Slot) : Q.pivot (B ∘ F.top) a = P.pivot B (F.slot a) := by
  simp only [Mesh.pivot,F.reference,Mesh.separate_eq,F.fixed,F.childEdge]
  rfl

theorem origin (i : Q.Residual) : Q.origin (B ∘ F.top) i = P.origin B (F.residual i) := by
  simp only [Mesh.origin,F.reference,Mesh.separate_eq,F.fixed]
  rfl

theorem put_origin (y : P.Residual → Color) :
    put (Q.origin (B ∘ F.top)) (y ∘ F.residual) = (put (P.origin B) y) ∘ F.residual := by
  funext i
  simp only [put,Function.comp_apply,F.origin]

end MeshMorph

end KSVacuum.Haar.Forest.Rect.Mesh
