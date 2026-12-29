import KSVacuum.EllipticPeriodicFormCoincidence
import KSVacuum.EllipticPeriodicFormEstimate

/-!
# Nested rectangular tiles agree after projection of the microscopic sites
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

include hx hy e₀ w₀

omit [NeZero s] [NeZero b] [NeZero p] in
theorem nested_region :
    region g f N M j₀ = part u v N M (region e w m l j₀) := by
  ext z
  unfold part region
  rw [mem_filter,mem_filter,mem_filter]
  simp only [Finset.mem_univ,true_and,inCell,hx.nested.index e₀,hy.nested.index w₀]

omit [NeZero s] [NeZero b] [NeZero p] in
theorem nested_pair {y : Nodes L} (a : Invariant h q y) :
    restrictedPair (tile g f N M L j₀) y y =
      restrictedPair (zone u v N M L (region e w m l j₀)) y y := by
  rw [restricted_sum,restricted_sum,tile,zone,sum_image (near_inj h q _ _ _).injOn,
    sum_image (pick_inj h q _ _ _ _).injOn,nested_region hx hy e₀ w₀]
  refine sum_congr rfl fun z _ => ?_
  rw [invariant_projection a
    ((project_near h q g f j₀ z).trans (pick_eq h q u v m l z).symm)]

omit [NeZero s] [NeZero b] [NeZero p] in
theorem nested_energy (X : VectorField (Rect T N M) 2) (d : Fin T) (c : ℝ) :
    let S := track h q k c X
    cellEnergy k c (tile g f N M L j₀) (S d) (S (d-1)) =
      cellEnergy k c (zone u v N M L (region e w m l j₀)) (S d) (S (d-1)) := by
  dsimp only
  apply Complex.ofReal_injective
  rw [← cellPair_self,← cellPair_self,cellPair,cellPair]
  refine congrArg (fun z : ℂ => (1/2:ℂ)*z) ?_
  apply intervalIntegral.integral_congr
  intro t _
  have i := nested_pair hx hy h q e₀ w₀ j₀
    (invariant_elec h q X k c t d (show (0:Fin 3) ≠ 2 by decide))
  have j := nested_pair hx hy h q e₀ w₀ j₀
    (invariant_elec h q X k c t d (show (1:Fin 3) ≠ 2 by decide))
  have a := nested_pair hx hy h q e₀ w₀ j₀ (invariant_mag h q X k c t d)
  simp only [Elliptic.cellDensity,i,j,a]

end KSVacuum.Uneven.Slab.Elliptic.PeriodicGrid.Forms
