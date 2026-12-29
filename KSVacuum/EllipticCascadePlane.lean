import KSVacuum.EllipticCascadeAxis

/-!
# The two spatial stencils, scalar map and three-component map compose
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate
variable {k N r l : ℕ} [NeZero N] {Q U : Slice N} {c t R : ℝ} {i : Fin 3}
variable {m p : ℕ} [NeZero m] [NeZero l] {g f : AxisMap k} {u v : AxisMap r}
  {a b : AxisMap p}
variable (h : Cascade g u a) (d : Cascade f v b)

namespace Cascade

variable (x : u.Repeats l N) (y : v.Repeats l N)
include h d x y

omit [NeZero m] in
theorem plane (i j : Bool) (U : Plane N) :
    Uneven.average g f i j N m U =
      Uneven.average a b i j l m (Uneven.average u v i j N l U) := by
  funext z w
  unfold Uneven.average
  rw [tensor_swap (a.read i l m)]
  have t (s : ZMod l) : a.read i l m (fun q =>
      tensor (u.read i N l) (v.read j N l) U q s) z =
      g.read i N m (fun q => v.read j N l (U q) s) z := by
    rw [h.read x]
    rfl
  simp_rw [t]
  rw [← tensor_swap (g.read i N m) (b.read j l m) (fun q => v.read j N l (U q)) z w]
  change g.read i N m (fun q => f.read j N m (U q) w) z = _
  simp_rw [d.read y]
  rfl

omit [NeZero m] in
theorem complex (i j : Bool) (U : CPlane N) :
    complexify (Uneven.average g f i j N m) U =
      complexify (Uneven.average a b i j l m) (complexify (Uneven.average u v i j N l) U) := by
  apply Uneven.parts <;> simp only [re_complexify,im_complexify,h.plane d x y]

omit [NeZero m] in
theorem channels (U : Channels N) :
    readout g f N m U = readout a b l m (readout u v N l U) := by
  funext i
  exact h.complex d x y (decide (i = 0)) (decide (i = 1)) (U i)

omit [NeZero m] in
theorem scalar (U : Nodes N) : M g f N m U = M a b l m (M u v N l U) := by
  apply (Slab.node m).injective
  rw [M_apply,M_apply,M_apply,map_smul,h.complex d x y,smul_smul,h.units,Nat.cast_mul,mul_comm]

omit [NeZero m] in
theorem field_map (U : Fields N) : L g f N m U = L a b l m (L u v N l U) := by
  apply (field m).injective
  rw [L_apply,L_apply,L_apply,map_smul,h.channels d x y,smul_smul,h.units,Nat.cast_mul,mul_comm]

omit [NeZero m] in
theorem stencils (i j : Bool) (U : Nodes N) : stencil g f N m i j U =
    stencil a b l m i j (stencil u v N l i j U) := by
  apply (Slab.node m).injective
  rw [stencil_apply,stencil_apply,stencil_apply,map_smul,h.complex d x y,smul_smul,h.units,
    Nat.cast_mul,mul_comm]

end Cascade

end KSVacuum.Uneven.Slab.Elliptic
