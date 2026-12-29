import KSVacuum.EllipticPeriodicFormSample
import KSVacuum.EllipticPeriodicFormProbe
import KSVacuum.EllipticRoute

/-!
# Outgoing paths on any common spatial lift of the rectangular torus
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

abbrev Routes (g f : AxisMap k) (T m l L : ℕ) :=
  ∀ (z : Rect T m l) (y : Site L), Route k (root g f L z.2) y

theorem routes_exist (g f : AxisMap k) (T m l L : ℕ) [NeZero L] : Nonempty (Routes g f T m l L) :=
  ⟨fun _ _ => (Route.connected (by have := g.large; omega) _ _).some⟩

variable (h : N ∣ L) (q : M ∣ L) (X : VectorField (Rect T N M) 2)
    (U : Signal (Rect T N M) 2) (t₀ : ZMod T)

def drawn (h : N ∣ L) (q : M ∣ L) (X : VectorField (Rect T N M) 2) (t₀ : ZMod T) : Fields L :=
  WithLp.toLp 2 fun j => X j.1 (t₀,projection h q j.2)

def potentialAt (h : N ∣ L) (q : M ∣ L) (U : Signal (Rect T N M) 2) (t₀ : ZMod T) : Nodes L :=
  WithLp.toLp 2 fun j => U (t₀,projection h q j)

omit [NeZero N] [NeZero M] [NeZero L] [NeZero T] in
theorem drawn_exact :
    drawn h q (exactForm (rectFrame T N M) k U) t₀ =
      gradientPair k (potentialAt h q U t₀) (potentialAt h q U (t₀+1)) := by
  ext ⟨a,x,y⟩
  change _ = component a L (gradientPair k (potentialAt h q U t₀) (potentialAt h q U (t₀+1))) (x,y)
  rcases show a = 0 ∨ a = 1 ∨ a = 2 by omega with rfl|rfl|rfl
  · rw [spatial_gradient _ _ _ (by decide : (0:Fin 3) ≠ 2)]
    change (k:ℂ) * (U ((t₀,projection h q (x,y))+(rectFrame T N M).x) -
      U (t₀,projection h q (x,y))) =
      k * (U (t₀,projection h q (x+1,y))-U (t₀,projection h q (x,y)))
    simp [rectFrame,Energy.image,axes,Energy.quotient,projection,ZMod.cast_add h,ZMod.cast_one h]
  · rw [spatial_gradient _ _ _ (by decide : (1:Fin 3) ≠ 2)]
    change (k:ℂ) * (U ((t₀,projection h q (x,y))+(rectFrame T N M).y) -
      U (t₀,projection h q (x,y))) =
      k * (U (t₀,projection h q (x,y+1))-U (t₀,projection h q (x,y)))
    simp [rectFrame,Energy.image,axes,Energy.quotient,projection,ZMod.cast_add q,ZMod.cast_one q]
  rw [time_gradient]
  change U ((t₀,projection h q (x,y))+(rectFrame T N M).time) - U (t₀,projection h q (x,y)) =
    U (t₀+1,projection h q (x,y))-U (t₀,projection h q (x,y))
  simp [rectFrame,Energy.image,axes,Energy.quotient,projection]

end Forms

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
