import KSVacuum.EllipticPeriodicFormStencilSite

/-!
# Weighted circulation bound for any intermediate minimizer on the original rectangle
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

include hx hy hc v₀ v₁ z₀ a₀ a₁ h q w₀ w₁ D fam sf r₀ in
theorem ChannelLeast.control (hj : j < p) (ha : (τ:Fin (T*p)) = address p t j)
    (bC : 0 ≤ C) (fC : RowData G (-t) (inCell e w s b i₀) α C) :
    ‖spatialFace F τ i₀.1.val i₀.2.val‖ ≤ C * (cost29 B α * ((p:ℝ)⁻¹)^2 * loss (p:ℝ)⁻¹) ∧
    ∀ i, i ≠ 2 → ‖timeFace F τ i i₀.1.val i₀.2.val‖ ≤ C * (cost29 B α * ((p:ℝ)⁻¹)^2) := by
  have y := z₀.circulations hx hy i₀.1.val i₀.2.val τ h q t F hc D U G
    fam.east.toRepeats fam.north.toRepeats v₀ v₁ j a₀ a₁ hj ha
  have p₀ := stencil_parent hx hy h q v₀ v₁ a₀ a₁ w₀ w₁ i₀
  rw [← p₀] at fC
  have w := Level.of_ratio g.large e.large hx.units
  have u₀ := D.row_bound (tiled a₀ a₁) _ h q fam hc sf r₀ w (-t) G C bC fC
  obtain ⟨a,b⟩ := time_bounds hj
  constructor
  · rw [y.1]
    exact u₀.1 _ ⟨a,by linarith [w.radius]⟩
  intro i hi
  rw [y.2 i hi]
  exact u₀.2 i hi _ a b

end Forms

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
