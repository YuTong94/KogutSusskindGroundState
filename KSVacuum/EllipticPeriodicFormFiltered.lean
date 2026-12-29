import KSVacuum.EllipticPeriodicFormComposition

/-!
# Spatial readout commutes with keeping planes and averaging time density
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

def trim (p : ℕ) (C : Coeff) : Coeff := fun z =>
  let (t,i,x,y) := z
  if i = 2 then (p:ℂ)⁻¹ * ∑ j ∈ range p, C (t*p+j,i,x,y)
  else C (t*p,i,x,y)

theorem trim_inflate [NeZero p] (X : VectorField (Rect (T*p) N M) 2) :
    inflate (Energy.quotient T N M) (shrink p X) =
      trim p (inflate (Energy.quotient (T*p) N M) X) := by
  funext ⟨t,i,x,y⟩
  rw [shrink_on]
  have e (t x y : ℤ) : Energy.quotient (T*p) N M (t,x,y) = ((t:ZMod (T*p)),(x:ZMod N),(y:ZMod M)) := rfl
  simp only [trim,inflate,e,Int.cast_add,Int.cast_natCast]

theorem trim_read (g f : AxisMap k) (C : Coeff) :
    read g f (trim p C) = trim p (read g f C) := by
  funext ⟨t,i,x,y⟩
  by_cases hi : i = 2
  · simp only [Exhaustion.read,trim,hi,↓reduceIte]
    refine (row_sum g f 2 _ (x,y)).unique ?_
    refine ((hasSum_sum (s := range p) fun j _ =>
      row_sum g f 2 (planeAt C (t*p+j) 2) (x,y)).mul_left (p:ℂ)⁻¹).congr_fun ?_
    intro z
    simp only [planeAt,trim,↓reduceIte,Finset.mul_sum,mul_left_comm _ (p:ℂ)⁻¹]
  simp only [Exhaustion.read,trim,hi,↓reduceIte]
  apply congrArg (fun P => Exhaustion.spatial g f i P x y)
  funext r s
  simp only [planeAt,trim,hi,↓reduceIte]

include hx hy in
theorem compose_read (C : Coeff) :
    read g f C = read e w (read u v C) := by
  funext ⟨t,i,x,y⟩
  let A : Coeff := fun z => readC u v (decide (z.2.1 = 0)) (decide (z.2.1 = 1))
    (planeAt C z.1 z.2.1) z.2.2.1 z.2.2.2
  have eq : read u v C = (r:ℂ) • A := rfl
  rw [eq,read_smul]
  simp only [Exhaustion.read,Exhaustion.spatial,Pi.smul_apply,smul_eq_mul,compose_complex hx hy]
  rw [show (k:ℂ) = r*(p:ℂ) by exact_mod_cast hx.units,mul_assoc]
  rfl

end Forms

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
