import KSVacuum.RectTreeSmooth

/-!
# Support of tree observations after nonlinear reconstruction
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.TreeChart

open Atlas
variable {k n m l r N M T : ℕ}
  (U : Edge N M T → GroupQ) (x : Vert N M T) (z : Fin 3 → ℤ) (i : Fin 3)

open Mesh Atlas.ArrayChart
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
variable (P : Mesh k N M T n m l) (w : Window k)
  {B C : Edge n m l → GroupQ} {y y' : P.Residual → Color}

theorem chi_local (b : Size z i r)
    (h : Agree (P.parentCell x) (r/k+10) B C)
    (a : P.Same (P.parentCell x) (r/k+6) y y') :
    chi x z i (P.fields w B y) = chi x z i (P.fields w C y') :=
  congrArg angle (loop_inside _ _ _ b (P.fields_around w h a))

theorem chi_family (d : ℕ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : E}
    {B : E → Edge n m l → GroupQ} {y : E → P.Residual → Color}
    (hb : ∀ e, FamilyAt u (fun t => B t e))
    (hy : ∀ e, ContDiffAt ℝ ω (fun t => y t e) u)
    (q : (B u,y u) ∈ P.domain w) :
    ContDiffAt ℝ d (fun t => chi x z i (P.fields w (B t) (y t))) u :=
  chi_smooth _ _ _ (P.fields_family hb hy w q) d

theorem free_smooth (d : ℕ) (b : Curvature B w.parent) (h : y ∈ coords w.free P.Residual) :
    ContDiffAt ℝ d (fun u => chi x z i (P.fields w B u)) y := by
  refine chi_family x z i P w d (B := fun _ => B) (y := id) (fun _ => .const _) ?_ ⟨b,h⟩
  exact contDiffAt_pi.mp contDiffAt_id

end KSVacuum.Haar.Forest.Rect.TreeChart
