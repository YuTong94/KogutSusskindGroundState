import KSVacuum.EllipticPeriodicFormChannel
import KSVacuum.EllipticBlockPacking

/-!
# Rectangular time compression on paths and prescribed fields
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

variable {p r : ℕ} [NeZero p]
open Blocking
variable (J : VectorField (Rect (T*p) N M) 2) (t : Fin T) (z : ZMod N × ZMod M)
variable (u v : AxisMap p) (F : Data (T*p) N M)

/-- Keep spatial links on the retained planes and average time density along each block. -/
def shrink (p : ℕ) [NeZero p] (J : VectorField (Rect (T*p) N M) 2) :
    VectorField (Rect T N M) 2 :=
  fun a => ⟨fun w =>
    let t := (ZMod.finEquiv T).symm w.1
    if a = 2 then
      (p:ℂ)⁻¹ * ∑ j ∈ range p, J a (ZMod.finEquiv _ (address p t j),w.2)
    else J a (ZMod.finEquiv _ (address p t 0),w.2),
    Memℓp.of_summable (expo 2) (hasSum_fintype _).summable⟩

theorem shrink_at (i : Fin 3) :
    shrink p J i (ZMod.finEquiv T t,z) =
      if i = 2 then (p:ℂ)⁻¹ * ∑ j ∈ range p, J i (ZMod.finEquiv _ (address p t j),z)
      else J i (ZMod.finEquiv _ (address p t 0),z) := by
  let x := (ZMod.finEquiv T).symm (ZMod.finEquiv T t)
  change (if i = 2 then (p:ℂ)⁻¹ * ∑ j ∈ range p, J i (ZMod.finEquiv _ (address p x j),z)
    else J i (ZMod.finEquiv _ (address p x 0),z)) = _
  rw [show x = t from RingEquiv.symm_apply_apply ..]

def upper (u v : AxisMap p) (F : Data (T*p) N M) : Coeff :=
  rectRead u v (shrink p (output F))

theorem shrink_output (i : Fin 3) :
    shrink p (output F) i (ZMod.finEquiv T t,z) =
      if i = 2 then (p:ℂ)⁻¹ * ∑ j ∈ range p, F (address p t j,i,z)
      else F (address p t 0,i,z) := by
  have e (j : Fin (T*p)) : output F i (ZMod.finEquiv _ j,z) = F (j,i,z) := by
    change F ((ZMod.finEquiv _).symm (ZMod.finEquiv _ j),i,z) = _
    rw [RingEquiv.symm_apply_apply]
  simp only [shrink_at,e]

theorem shrink_real :
    shrink p (output (realData F)) = realField (shrink p (output F)) := by
  funext a
  ext1
  funext w
  obtain ⟨d,x⟩ := w
  obtain ⟨t,rfl⟩ := (ZMod.finEquiv T).surjective d
  rw [realField_at,shrink_output,shrink_output]
  split
  · simp [realData,Complex.re_sum]
  · rfl

theorem upper_real : upper u v (realData F) = fun j => ((upper u v F j).re : ℂ) := by
  funext j
  rw [upper,shrink_real,read_real,upper]

end Forms

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
