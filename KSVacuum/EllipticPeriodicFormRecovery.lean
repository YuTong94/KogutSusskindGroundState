import KSVacuum.EllipticPeriodicFormScaling
import KSVacuum.EllipticPeriodicFormSection

/-!
# Descent of an invariant spatial history to the rectangular torus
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

omit [NeZero M] [NeZero N] in
theorem track_unique {X Y : VectorField (Rect T N M) 2} (k : ℕ) (c : ℝ)
    (a : ∀ d, (track h q k c X d).field = (track h q k c Y d).field) : X = Y := by
  funext i
  ext1
  funext w
  obtain ⟨⟨t,z⟩,rfl⟩ := project_surj h q w
  obtain ⟨t,rfl⟩ := (clock_bijective T).surjective t
  exact congrArg (fun A => (A : Fields L) (i,z)) (a t)

theorem track_exists (r : ℕ) (c : ℝ) (V : Fin T → Slice L)
    (a : ∀ d i, Invariant h q (component i L (V d).field)) :
    ∃ X : VectorField (Rect T N M) 2, ∀ d, (track h q r c X d).field = (V d).field := by
  let σ := Equiv.ofBijective clock (clock_bijective T)
  let choose := pick (N := N) (M := M) identityAxis identityAxis 1 1 L
  have p : ∀ z, projection h q (choose z) = z := pick_eq h q _ _ _ _
  let X : VectorField (Rect T N M) 2 := fun i =>
    ⟨fun w => (V (σ.symm w.1)).field (i,choose w.2),
      Memℓp.of_summable (expo 2) (hasSum_fintype _).summable⟩
  refine ⟨X,fun d => ?_⟩
  apply PiLp.ext
  rintro ⟨i,z⟩
  change (V (σ.symm (σ d))).field (i,choose (projection h q z)) = (V d).field (i,z)
  rw [Equiv.symm_apply_apply]
  exact invariant_projection (a d i) (p _)

theorem rectangular_data (X : VectorField (Rect T N M) 2)
    (hx : g.Repeats m N) (hy : f.Repeats l M) :
    ∃ G : Data T m l, rectRead g f X = prescribed G := by
  refine ⟨fun z => ∑ w : Plane N M,
    (kernel g f (decide (z.2.1 = 0)) (decide (z.2.1 = 1)) z.2.2 w : ℂ) *
      X z.2.1 (ZMod.finEquiv T z.1,w),?_⟩
  funext ⟨t,i,x,y⟩
  rw [prescribed_at,map_intCast]
  exact rectangular_complex hx hy _ _ x y (fun w => X i (t,w))

end Forms

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
