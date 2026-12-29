import KSVacuum.EllipticPeriodicPulses
import KSVacuum.EllipticCoverEnergyShift

/-!
# Moving the pulse to the origin commutes with the actual readout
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
variable {g' f' : AxisMap k} {x y τ : ℤ}

def Based (g g' : AxisMap k) (x : ℤ) :=
  ∀ i a, g'.pos i a = g.pos (i+x) a - g.t x

theorem identity_based (x : ℤ) : Based identityAxis identityAxis x := by
  intro i a
  simp [identityAxis]

theorem pattern_based [NeZero b] (s : Pattern n) (hb : 0 < b) (x : ℤ) :
    Based (s.axis hb) ((Exhaustion.center s (b*x)).axis hb) x := by
  intro i a
  simp only [Pattern.axis,Pattern.spot,Exhaustion.center,mul_add]
  rw [show (b:ℤ)*x+(b*i+shift ((join b n).symm a).1) =
    b*i+b*x+shift ((join b n).symm a).1 by ring]
  abel

theorem Based.sample (w : Based g g' x) (u : ℤ → ℝ) (e : Bool) (i : ℤ) :
    g'.sample e (fun t => u (t+g.t x)) i = g.sample e u (i+x) := by
  cases e
  · simp only [AxisMap.sample,Bool.false_eq_true,↓reduceIte,AxisMap.M,w _ _,sub_add_cancel]
  simp only [AxisMap.sample,↓reduceIte,AxisMap.L,w _ _,segment,add_right_comm i 1 x,
    sub_sub_sub_cancel_right,add_right_comm (_ - g.t x) (_:ℕ) (g.t x),sub_add_cancel]

theorem Based.plane (w : Based g g' x) (u : Based f f' y) (W : PlaneR) (a b : Bool)
    (i j : ℤ) : readR g' f' a b (fun z t => W (z+g.t x) (t+f.t y)) i j =
      readR g f a b W (i+x) (j+y) := by
  simp only [readR,u.sample]
  exact w.sample (fun z => f.sample b (W z) (j+y)) a i

def base (g f : AxisMap k) (τ x y : ℤ) : Rect T N M :=
  Energy.quotient T N M (τ,g.t x,f.t y)

omit [NeZero T] [NeZero N] [NeZero M] in
theorem Based.constraint (w : Based g g' x) (u : Based f f' y)
    (Y : VectorField (Rect T N M) 2) (τ : ℤ) (z : Index) :
    rectRead g' f' (reposition (base g f τ x y) Y) z =
      rectRead g f Y (Energy.offset (τ,x,y) z) := by
  obtain ⟨t,i,j,l⟩ := z
  let D := planeAt (inflate (Energy.quotient T N M) Y) (t+τ) i
  have r : planeAt (inflate (Energy.quotient T N M) (reposition (base g f τ x y) Y)) t i =
      fun v w => D (v+g.t x) (w+f.t y) := by
    funext v w
    change Y i (Energy.quotient T N M (t,v,w) + Energy.quotient T N M (τ,g.t x,f.t y)) = _
    rw [← map_add]
    rfl
  change Exhaustion.spatial g' f' i _ j l = Exhaustion.spatial g f i D (j+x) (l+y)
  rw [r,Exhaustion.spatial,Exhaustion.spatial,readC,readC,w.plane u (fun z t => (D z t).re),
    w.plane u (fun z t => (D z t).im)]

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
