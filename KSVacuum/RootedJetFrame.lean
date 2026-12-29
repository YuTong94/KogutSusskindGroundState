import KSVacuum.RootedJetGradient
import KSVacuum.RootedJetProbe

/-!
# The exact additive frame on every period with a tree box
-/

noncomputable section
open Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace ENNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas TreeChart TreeChart.Series Linearized Real Finset
open Uneven.Slab.Elliptic.Exhaustion hiding origin project
open Energy.Flow hiding tip
variable {n m l R d : ℕ} [NeZero n] [NeZero m] [NeZero l]
  (v : Energy.Lattice) (A : Edge n m l → ℍ) (x : Vert n m l) (e : Edge n m l)
  (i j : Fin 3) (a : Index) (s : Linearized.Skew A) (fit : FitsWindow n m l R)

def treeFrame (x : Vert n m l) (A : Edge n m l → ℍ) (y : Vert n m l) : ℍ :=
  embed (colour (potential x (relative x y) A))

omit [NeZero n] [NeZero m] [NeZero l] in
theorem treeFrame_skew (y : Vert n m l) : (treeFrame x A y).re = 0 :=
  skew_embed _

def centredField (x : Vert n m l) (A : Edge n m l → ℍ) :=
  colourField A - colourField (gradQ (treeFrame x A))

omit [NeZero n] [NeZero m] [NeZero l] in
theorem centred_apply :
    centredField x A e j =
      colour (A e) j - (colour (potential x (relative x (tip e)) A) j -
        colour (potential x (relative x e.1) A) j) := by
  simp only [centredField,colourField,gradQ,Pi.sub_apply,treeFrame,colour_sub,colour_embed]

omit [NeZero n] [NeZero m] [NeZero l] in
include s in
theorem tree_read_zero (h : TreeEdge (displace v (Energy.Flow.origin a)) a.2.1) :
    readSlot n m l v (a,j) A = 0 := by
  have p := exponential_tangent (colourField A)
  rw [imaginary_colourField A s] at p
  have y := chi_deriv (project n m l v) (displace v (Energy.Flow.origin a)) a.2.1 p j
  simp only [zero_tree _ _ _ _ h,Pi.zero_apply] at y
  exact y.unique (hasDerivAt_const _ _)

include fit in
theorem centred_local (h : Near R (project n m l v) e.1) :
    readSlot n m l v (slotAt v (relative (project n m l v) e.1) e.2,j) A =
      centredField (project n m l v) A e j := by
  rcases e with ⟨y,i⟩
  let x := project n m l v
  change colour (circulation x (displace v (Energy.Flow.origin (slotAt v (relative x y) i))) i A) j = _
  rw [slotAt_origin,centred_apply,TreeChart.circulation,arrives]
  change _ = colour (A (y,i)) j - (colour (potential x (relative x (y + step i)) A) j -
    colour (potential x (relative x y) A) j)
  rw [relative_step x y i fit h,colour_sub,colour_add]
  ring

end KSVacuum.Haar.Forest.Rect.Mesh
