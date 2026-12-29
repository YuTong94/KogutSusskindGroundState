import KSVacuum.EllipticPeriodicFormStencil
import KSVacuum.EllipticBlockEntries

/-!
# The center of the weighted row is the parent of the observed link
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace PeriodicGrid

open Exhaustion
open Fin.CommRing
variable {T M l : ℕ} [NeZero N] [NeZero T]
  {B c α R t H : ℝ} {a : Fin 3} {S : Fin T → Slice N} {P Q U V : Slice N}
open Exhaustion.Energy
variable [NeZero M] [NeZero L] (h : N ∣ L) (q : M ∣ L)
variable {X Y : VectorField (Rect T N M) 2} {g f : AxisMap k}
variable {h : N ∣ L} {q : M ∣ L} {A : RectPath h q k c Y}
  [NeZero m] [NeZero l] {W : VectorField (Rect T m l) 2}
namespace Forms

variable {p r : ℕ} {u v : AxisMap r} {e w : AxisMap p}
  (hx : Cascade g u e) (hy : Cascade f v w)
  (i : Fin 3) (x y τ : ℤ)
open Blocking
variable [NeZero p] (h : N ∣ L) (q : M ∣ L)
  (J : VectorField (Rect (T*p) N M) 2) (t : Fin T)
  (F : Data (T*p) m l) (z : Site L)
  (lev : Level k r (p:ℝ)⁻¹) (hc : 0 < c)
variable {s b : ℕ} [NeZero s] [NeZero b]
  (D : Columns g f T s b N M c) (U : Columns u v (T*p) m l N M c)
  (G : Data T s b)
  (h₀ : g.Repeats s N) (h₁ : f.Repeats b M)
  (v₀ : u.Repeats m N) (v₁ : v.Repeats l M)
  (z₀ : ChannelLeast U (upper e w) G F)
variable {o : ℕ} [NeZero o] (j : ℕ)
variable (a₀ : Tiling u m L o) (a₁ : Tiling v l L o)
  (w₀ : e.Repeats s m) (w₁ : w.Repeats b l)
  (fam : Family g f s b N M c B α) (sf : scale c ≤ B) (r₀ : Rate B α)
  (i₀ : Plane m l) (C : ℝ)

omit [NeZero o] in
theorem representative_val (a : m ≤ o) (x : ZMod m) :
    ((↑(x.val:ℤ) : ZMod o)).val = x.val := by
  rw [Int.cast_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt (x.val_lt.trans_le a)]

include hx hy v₀ v₁ w₀ w₁ in
omit [NeZero p] [NeZero s] [NeZero b] in
theorem stencil_parent :
    inCell g f s b (projection h q
      ((tiled a₀ a₁).root ((i₀.1.val:ℤ),(i₀.2.val:ℤ)))) =
        inCell e w s b i₀ := by
  have f₀ : (tiled a₀ a₁).root ((i₀.1.val:ℤ),(i₀.2.val:ℤ)) =
      (↑(u.t i₀.1.val),↑(v.t i₀.2.val)) := by
    change Slab.anchor u v L ((↑(i₀.1.val:ℤ):ZMod o),(↑(i₀.2.val:ℤ):ZMod o)) = _
    rw [Slab.anchor,knot,knot,representative_val a₀.room,representative_val a₁.room]
  rw [f₀,project_int,inCell,inCell]
  change (cellIndex g s (knot u N i₀.1),cellIndex f b (knot v M i₀.2)) = _
  rw [hx.nested.index w₀,hy.nested.index w₁,cell_knot v₀,cell_knot v₁]

end Forms

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
