import KSVacuum.EllipticPeriodicFormNested
import KSVacuum.EllipticBlockDirect

/-!
# The exact scale factor on each assigned rectangular cell
-/

noncomputable section
open Finset Real
open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
namespace KSVacuum.Uneven.Slab.Elliptic.PeriodicGrid.Forms

variable {n b d k N m L : ℕ} {i j : ℤ}
open Exhaustion
open Fin.CommRing
variable {T M l : ℕ} [NeZero N] [NeZero T]
  {B c α R t H : ℝ} {a : Fin 3} {S : Fin T → Slice N} {P Q U V : Slice N}
open Exhaustion.Energy
variable [NeZero M] [NeZero L]
variable {X Y : VectorField (Rect T N M) 2} {g f : AxisMap k}
variable
  [NeZero m] [NeZero l] {W : VectorField (Rect T m l) 2}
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
variable (e₀ : e.Repeats s m) (w₀ : w.Repeats b l) (j₀ : Plane s b)

include hx hy hc v₀ v₁ h₀ h₁ z₀

theorem ChannelLeast.local_scale (Z : Finset (Site L)) :
    let V := track h q k c (D.lift G)
    let Y := track h q r c (U.lift F)
    cellEnergy k c Z (V (-t)) (V (-t-1)) = p * localAction r c Y t Z := by
  let Y := track h q r c (U.lift F)
  have w := Level.of_ratio g.large e.large hx.units
  have a := shrink_equality h q (U.lift F) hc (z₀.both hx hy F hc D U G h₀ h₁ v₀ v₁).2.1
  have b := z₀.compression hx hy h q F hc D U G h₀ h₁ v₀ v₁
  have d := slab_eq Y w hc a t
  dsimp only
  rw [← b.local_energy Z (-t),← pieces_local hc,(pieces r c Y t).local_minimum w hc
    (joins r c Y t) d,← mul_assoc,mul_inv_cancel₀ (by exact_mod_cast NeZero.ne p),one_mul]

include e₀ w₀ in
theorem ChannelLeast.cell_scale :
    D.assigned h q G j₀ (-t) =
      p * ∑ j ∈ range p, ∑ x ∈ region e w m l j₀, U.assigned h q F x (-address p t j) := by
  have y := z₀.local_scale hx hy h q t F hc D U G h₀ h₁ v₀ v₁
    (zone u v N M L (region e w m l j₀))
  simp only [U.group]
  rw [Columns.assigned,D.evaluate]
  change (cellPair k c _ _ _ _ _).re = _
  rw [cellPair_self,Complex.ofReal_re,nested_energy hx hy h q e₀ w₀ j₀]
  exact y

end KSVacuum.Uneven.Slab.Elliptic.PeriodicGrid.Forms
