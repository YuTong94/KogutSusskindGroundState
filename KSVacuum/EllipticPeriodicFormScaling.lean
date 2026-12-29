import KSVacuum.EllipticPeriodicFormRetained

/-!
# Scaling of the rectangular action under temporal compression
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

include hc lev

theorem shrink_comparison :
    (p:ℝ)⁻¹ * rectAction k c (shrink p J) ≤ rectAction r c J := by
  let L := N*M
  let : NeZero L := inferInstanceAs (NeZero (N*M))
  have h : N ∣ L := dvd_mul_right _ _
  have q : M ∣ L := dvd_mul_left _ _
  have a := Blocking.lower (track h q r c J) lev hc
  rw [shrink_action,track_energy h q k hc,track_energy h q r hc,mul_left_comm] at a
  exact le_of_mul_le_mul_left a (by exact_mod_cast count_pos h q : (0:ℝ) < (copies h q).card)

omit lev in
theorem shrink_equality
    (b : (p:ℝ)⁻¹ * rectAction k c (shrink p J) = rectAction r c J) :
    (p:ℝ)⁻¹ * energy k c (compress p (track h q r c J)) = energy r c (track h q r c J) := by
  rw [shrink_action,track_energy h q k hc,track_energy h q r hc,mul_left_comm,b]

omit lev

theorem expand_amount (lev : Level k r (p:ℝ)⁻¹) (X : VectorField (Rect T N M) 2)
    (e : ∀ t, (track h q r c J t).field = (Blocking.expand lev c (track h q k c X) t).field) :
    rectAction r c J = (p:ℝ)⁻¹ * rectAction k c X := by
  have a := energy_congr e r c
  rw [expand_energy _ _ _ hc,track_energy h q r hc,track_energy h q k hc,mul_left_comm (p:ℝ)⁻¹] at a
  exact mul_left_cancel₀ (by exact_mod_cast (count_pos h q).ne' :
    ((copies h q).card:ℝ) ≠ 0) a

end Forms

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
