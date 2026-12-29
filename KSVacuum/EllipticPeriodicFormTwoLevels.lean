import KSVacuum.EllipticPeriodicFormSubdivision

/-!
# Each color attains both successive minima on an unequal periodic grid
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

include hc h₀ h₁ in
theorem Columns.quotient_faces (z : GaugeEq T s b (rectRead g f X) (prescribed G))
    (j : rectAction k c X ≤ D.amount G) :
    EqualFaces (rectFrame T N M) k X (D.lift G) := by
  obtain ⟨Z,q⟩ := z
  let V := X - exactForm (rectFrame T N M) k (scalarLift g f N M Z)
  have a : rectRead g f V = rectRead g f (D.lift G) := by
    rw [D.read]
    exact (map_sub (sampleMap g f) X _).trans (by
      change rectRead g f X - rectRead g f _ = _
      rw [q,gradient_read h₀ h₁,coarseGrad,add_sub_cancel_right])
  have b : EqualFaces (rectFrame T N M) k V X := exact_faces_sub ..
  have r := ((D.dual G).minimum hc V a).2 (le_trans (same_action b c).le j)
  exact ⟨b.1.symm.trans r.1,b.2.1.symm.trans r.2.1,b.2.2.symm.trans r.2.2⟩

include hx hy hc z₀

omit hc in
theorem ChannelLeast.compressed :
    GaugeEq T s b (rectRead g f (shrink p (U.lift F))) (prescribed G) := by
  rw [combined hx hy _ _ (U.read F)]
  exact z₀.read

include v₀ v₁ in
theorem ChannelLeast.upper_bound :
    U.amount F ≤ (p:ℝ)⁻¹ * D.amount G := by
  obtain ⟨J,t,a⟩ := expansion_exists (Level.of_ratio g.large e.large hx.units) hc (D.lift G)
  obtain ⟨H,r⟩ := rectangular_data J v₀ v₁
  have i := combined hx hy J H r
  rw [t,D.read] at i
  exact (z₀.least H (i ▸ GaugeEq.refl _)).trans ((U.amount_le H hc r).trans_eq a)

include v₀ v₁ h₀ h₁ in
theorem ChannelLeast.both :
    U.amount F = (p:ℝ)⁻¹ * D.amount G ∧
    (p:ℝ)⁻¹ * rectAction k c (shrink p (U.lift F)) = U.amount F ∧
    EqualFaces (rectFrame T N M) k (shrink p (U.lift F)) (D.lift G) := by
  have z := z₀.compressed hx hy F U G
  have le := D.quotient_le G hc h₀ h₁ z
  have top := z₀.upper_bound hx hy F hc D U G v₀ v₁
  have bot := shrink_comparison (U.lift F) (Level.of_ratio g.large e.large hx.units) hc
  have u : (0:ℝ) < (p:ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast NeZero.pos p)
  have mid := mul_le_mul_of_nonneg_left le u.le
  exact ⟨top.antisymm (mid.trans bot),bot.antisymm (top.trans mid),
    D.quotient_faces hc G h₀ h₁ z (le_of_mul_le_mul_left (bot.trans top) u)⟩

end Forms

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
