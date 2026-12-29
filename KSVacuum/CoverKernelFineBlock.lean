import KSVacuum.CoverKernelFineSlice

/-!
# Exact horizontal block including the zero-mean branch
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Slices

open scoped Quaternion
variable {k N T n l : ℕ} [NeZero n] [NeZero l]
  (P : Mesh k N N T n n l) (g : KSVacuum.Grid N n)
  (x : ∀ i, P.east.axis.t i = g.knot i)
  (y : ∀ i, P.north.axis.t i = g.knot i)
  (s : ∀ t, P.time.axis.t t = t*k)
  (U : Edge N N T → GroupQ) (v : Site) (t : ℤ) (i : Axis)
include x y

omit [NeZero l] in
theorem travel_read :
    P.travel (point n l v t) (axis i,false) = g.span v i := by
  cases i
  · change (P.east.length (v.1:ZMod n) : ℤ) = _
    rw [Partition.length_cast,x,x]
    exact Int.toNat_of_nonneg (g.span_pos v .x).le
  change (P.north.length (v.2:ZMod n) : ℤ) = _
  rw [Partition.length_cast,y,y]
  exact Int.toNat_of_nonneg (g.span_pos v .y).le

include s

theorem anchor_read :
    P.anchor (point n l v t) = point N T (g.anchor v) (t*k) := by
  simp only [Mesh.anchor,point,Grid.anchor,Partition.base_cast,x,y,s]

theorem word_read (a b : ℤ) :
    reprQ (P.word U a b (point n l v t) (axis i,false)) =
      KSVacuum.detour (read U (t*k)) (g.anchor v) i (g.span v i) (a,b) := by
  rw [Mesh.word,anchor_read P g x y s,travel_read P g x y]
  exact detour_read ..

theorem direct_read :
    reprQ (P.word U 0 0 (point n l v t) (axis i,false)) =
      g.straight (read U (t*k)) v i := by
  rw [Mesh.word,anchor_read P g x y s,travel_read P g x y,
    parallel_word _ _ _ _ _ _ (Or.inl ⟨rfl,rfl⟩)]
  exact walk_read ..

/-- No curvature or small-field condition is used. The fallback
transport in each implementation is the same forward straight word. -/
theorem read_block (e : g.pitch = k) :
    read (P.block U) t = g.block Profile.exactRule (read U (t*k)) := by
  subst k
  funext v i
  change Profile.exactRule.normalize (P.raw U (point n l v t) (axis i,false))
    (reprQ (P.word U 0 0 (point n l v t) (axis i,false))) = _
  apply congrArg₂ Profile.exactRule.normalize
  · rw [Mesh.raw,Grid.mean]
    apply congrArg avg
    funext a
    exact word_read P g x y s U v t i _ _
  exact direct_read P g x y s U v t i

end KSVacuum.Haar.Forest.Rect.Slices
