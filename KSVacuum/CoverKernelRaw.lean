import KSVacuum.CoverKernelBulk
import KSVacuum.CoverKernelDeckEnergy

/-!
# Exact physical lower-order root values on repeated field configurations
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Hessian Hessian.Cover
variable {k N M T n m l N' M' T' n' m' l' : ℕ}
variable {P : Mesh k N M T n m l} {Q : Mesh k N' M' T' n' m' l'}


open TreeChart TreeChart.Series

def RepeatingLower (N M T : ℕ) (G : Entries) : Prop :=
  ∀ j ∈ Icc 1 4, ∀ d ∈ Icc 2 (10-2*j), RepeatingEntry N M T (G j d)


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


theorem rawAction {H : Coefficient d} (b : RepeatingEntry N M T H)
    (v : Vert N' M' T') (x : P.Scalar → ℝ) :
    Q.rootAction w H (V ∘ h.parent.edge) v (x ∘ h.scalar) =
      P.rootAction w H V (h.child.vertex v) x := by
  have e : Q.fields w (V ∘ h.parent.edge) (Q.bundle (x ∘ h.scalar)) =
      P.fields w V (P.bundle x) ∘ h.child.edge := h.morph.field V (P.bundle x) w
  rw [rootAction,e]
  exact h.child.evaluate_project b _ v

theorem rawHaar (v : Q.Star ⊕ Q.Residual) (x : P.Scalar → ℝ) :
    Q.haarRoot w (V ∘ h.parent.edge) v (x ∘ h.scalar) =
      P.haarRoot w V (Sum.map h.star h.residual v) x := by
  rcases v with s|i
  · exact congrArg (Jets.starLog w) (h.morph.parameters V (P.bundle x) s)
  rfl

theorem raw_values (g₁ : RepeatingLower N M T G) (i : Q.RawRoot) (r : ℕ)
    (x : P.Scalar → ℝ) :
    Q.rawTerm w G (V ∘ h.parent.edge) i r (x ∘ h.scalar) =
      P.rawTerm w G V (h.raw i) r x := by
  rcases i with i|i
  · simp only [rawTerm,raw,Sum.map_inl,Sum.elim_inl]
    by_cases u : r ≤ 3
    · simp only [ite_eq_left u,interactionRoot]
      exact sum_congr rfl fun d hd => h.rawAction w V
        (g₁ (r+1) (mem_Icc.mpr ⟨by omega,by omega⟩) d hd) i x
    simp only [ite_eq_right u]
  simp only [rawTerm,raw,Sum.map_inr,Sum.elim_inr]
  by_cases u : r = 0
  · simp only [ite_eq_left u,h.rawHaar]
  simp only [ite_eq_right u]

end MeshTiling

end KSVacuum.Haar.Forest.Rect.Mesh
