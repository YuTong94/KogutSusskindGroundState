import KSVacuum.VarianceSymmetryFixing
import KSVacuum.VarianceSymmetryWalk

/-!
# Naturality of the exact reconstructed group fields for affine maps of meshes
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

variable (B : Edge n m l → GroupQ)

theorem target (s : Q.Star) (j : Fin 6) : Q.target s j (B ∘ F.top) = P.target (F.star s) j B := by
  simp only [Mesh.target,outgoingValue,Function.comp_apply,F.top_outgoing]
  rfl

variable [NeZero N] [NeZero M] [NeZero T] [NeZero n] [NeZero m] [NeZero l]
variable [NeZero N'] [NeZero M'] [NeZero T'] [NeZero n'] [NeZero m'] [NeZero l']

theorem tail (s : Q.Star) (j : Fin 6) (z : Sample k) (R : P.Residual → GroupQ) :
    Q.tail s j z (R ∘ F.residual) = P.tail (F.star s) j z R := by
  have a : Q.background (R ∘ F.residual) = P.background R ∘ F.bottom := funext (F.background R)
  rw [Mesh.tail,a,F.word]
  rfl

variable (y : P.Residual → Color)

theorem parameters (s : Q.Star) :
    Q.parameters s (B ∘ F.top) (y ∘ F.residual) = P.parameters (F.star s) B y := by
  funext j z
  simp only [Mesh.parameters,coefficients,F.put_origin,F.tail,F.pivot,F.target]
  rfl

theorem restored (L : Patch k) (a : Q.Slot) :
    Q.restored (B ∘ F.top) (Q.pivot (B ∘ F.top))
      (put (Q.origin (B ∘ F.top)) (y ∘ F.residual)) L a =
    P.restored B (P.pivot B) (put (P.origin B) y) L (F.slot a) := by
  have t := F.parameters B y a.1
  unfold Mesh.parameters at t
  simp only [Mesh.restored,perturbed,solves,t,F.pivot]
  rfl

theorem field (w : Window k) :
    Q.fields w (B ∘ F.top) (y ∘ F.residual) = P.fields w B y ∘ F.bottom := by
  funext e
  rw [Function.comp_apply]
  by_cases b : Q.routing.used e
  · rw [Q.fields_tree w _ b,P.fields_tree w _ ((F.used e).mp b)]
  by_cases u : Q.reserved e
  · obtain ⟨a,rfl⟩ := (Q.child_range _).mpr u
    simp only [Mesh.fields_pivot,F.childEdge,F.restored]
    rfl
  let f : Q.Residual := ⟨⟨e,b⟩,mt (Q.starLink_iff _).mp u⟩
  change Q.fields w (B ∘ F.top) (y ∘ F.residual) f.val.val =
    P.fields w B y (F.residual f).val.val
  rw [Q.fields_free,P.fields_free,F.origin]
  rfl

end MeshMorph

end KSVacuum.Haar.Forest.Rect.Mesh
