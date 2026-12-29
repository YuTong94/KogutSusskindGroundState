import KSVacuum.CoverKernelPatch
import KSVacuum.CoverKernelTiledAction

/-!
# Local scalar stencils for each physical tensor contribution on lifted links
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

namespace Physical
open KSVacuum.Haar KSVacuum.Haar.Forest KSVacuum.Haar.Forest.Rect
open TreeChart TreeChart.Series
open KSVacuum.Uneven.Slab.Elliptic.Exhaustion
open Energy (Lattice)
open Sheets
variable {N M T k d r : ℕ} {α C D R : ℝ}

variable {L : Link → Type} {I : Type}
variable (f : ∀ e, L e → Lift I) (W : ∀ e, (L e → ℝ) → GroupQ)
variable (P : Coefficient d) (v : Energy.Lattice) (s : Slots d)


/-- Read only the links used by this monomial. Off the support the inputs are dummy zeros. -/
def crop (L : Link → Type) (x : Site) (r : ℕ) (e : Link) :
    (Inputs L x r → ℝ) →L[ℝ] (L e → ℝ) :=
  if h : Rect.Near r x e.1 then ContinuousLinearMap.pi fun a =>
    ContinuousLinearMap.proj (⟨⟨e,h⟩,a⟩ : Inputs L x r) else 0

def source (f : ∀ e, L e → Lift I) (x : Site) (r : ℕ) (a : Inputs L x r) :=
  f a.1.loc a.2

def read (W : ∀ e, (L e → ℝ) → GroupQ) (x : Site) (r : ℕ)
    (u : Inputs L x r → ℝ) (e : Link) :=
  W e (crop L x r e u)

def field (f : ∀ e, L e → Lift I) (W : ∀ e, (L e → ℝ) → GroupQ)
    (u : I → ℝ) (e : Link) := W e (sample (f e) u)

theorem read_agree (x : Site) (r : ℕ) (u : I → ℝ) :
    Agree x r (read W x r (sample (source f x r) u)) (field f W u) := by
  intro e h
  rw [read,field,crop,dite_eq_left h]
  rfl

abbrev Args (L : Link → Type) (v : Energy.Lattice) (s : Slots d) :=
  Inputs L (project 0 0 0 v) (reach v s)

def labels (f : ∀ e, L e → Lift I) (v : Energy.Lattice) (s : Slots d) (_ : Unit) :
    Args L v s → Lift I := source f (project 0 0 0 v) (reach v s)

def localTerm (W : ∀ e, (L e → ℝ) → GroupQ) (P : Coefficient d)
    (v : Energy.Lattice) (s : Slots d) (_ : Unit) (u : Args L v s → ℝ) : ℝ :=
  contribution P v (read W (project 0 0 0 v) (reach v s) u) s

theorem term_eq (u : I → ℝ) :
    action (labels f v s) (localTerm W P v s) u = contribution P v (field f W u) s := by
  rw [action,Fintype.sum_unique]
  exact contribution_local P v s (read_agree f W _ _ u)

theorem evaluate_eq (u : I → ℝ) :
    (∑' s, action (labels f v s) (localTerm W P v s) u) = evaluate P v (field f W u) :=
  tsum_congr fun s => term_eq f W P v s u

def replicate (f : ∀ e, L e → Lift I) (z : Grid.Sites r r r) (e : Link)
    (a : L e) : Lift (Copies I r) := (placed (f e a) z,0)

theorem repeated_term_eq (r : ℕ) [NeZero r] (u : Copies I r → ℝ) :
    repeated r (labels f v s) (localTerm W P v s) u =
      ∑ z : Grid.Sites r r r, contribution P v (field (replicate f z) W u) s := by
  rw [repeated,action,Fintype.sum_prod_type,Fintype.sum_unique]
  refine sum_congr rfl fun z _ => ?_
  exact contribution_local P v s (read_agree (replicate f z) W _ _ u)

end Physical

end KSVacuum.Hessian.Cover
