import KSVacuum.CoverKernelDeckMorph
import KSVacuum.VarianceSymmetryField
import KSVacuum.VarianceRootDeck
import KSVacuum.RectHessianForms

/-!
# Classical invariance under translated free coordinates in a repeated parent field
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Hessian Hessian.Cover
variable {k N M T n m l N' M' T' n' m' l' : ℕ}
variable {P : Mesh k N M T n m l} {Q : Mesh k N' M' T' n' m' l'}

namespace MeshTiling
variable (h : MeshTiling P Q)
variable [NeZero N] [NeZero M] [NeZero T] [NeZero n] [NeZero m] [NeZero l]
variable [NeZero N'] [NeZero M'] [NeZero T'] [NeZero n'] [NeZero m'] [NeZero l']

open Atlas TreeChart TreeChart.Series
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {d X Y : ℕ} {g f : Uneven.AxisMap d} {c B β γ α J A δ σ : ℝ}
    {D : Responses g f c} {G : Entries}
    (w : Window k) (V : Edge n m l → GroupQ)


theorem deck_fields (z : Vert n' m' l') (hz : h.parent.vertex z = 0) (x : Q.Scalar → ℝ) :
    Q.fields w (V ∘ h.parent.edge) (Q.bundle (x ∘ h.deck z hz)) =
      Q.fields w (V ∘ h.parent.edge) (Q.bundle x) ∘
        (fun e : Edge N' M' T' => (e.1+h.shift z,e.2)) := by
  have m := (h.deckMorph z hz).field (V ∘ h.parent.edge) (Q.bundle x) w
  rw [Function.comp_assoc,h.deck_top hz] at m
  exact m

theorem deck_energy (q₁ : g.Repeats N X) (q₂ : f.Repeats M Y)
    (grid : CompleteGrid g f c B β) (hc : 0 < c) (g₀ : RepeatingClassical N M T G)
    (σ : ℝ) (z : Vert n' m' l') (hz : h.parent.vertex z = 0) (x : Q.Scalar → ℝ) :
    Q.classical w D G σ (V ∘ h.parent.edge) (x ∘ h.deck z hz) =
      Q.classical w D G σ (V ∘ h.parent.edge) x := by
  simp only [Mesh.classical,Function.comp_apply,fiberEnergy]
  rw [h.deck_fields w V z hz]
  exact h.child.classicalEnergy_shift q₁ q₂ grid hc g₀ σ _ _ (h.shift_zero hz)

end MeshTiling

end KSVacuum.Haar.Forest.Rect.Mesh
