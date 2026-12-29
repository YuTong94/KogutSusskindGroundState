import KSVacuum.RectBlockGauge

/-!
# Scalar vertex gradients and the three physical colour arrays
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Linearized

open Atlas TreeChart Multiplicative Mesh Finset
variable {k n m l r N M T X Y L : ℕ}
  (P : Mesh k N M T n m l) (x : Vert N M T) (v : Vert n m l) (a : Fin 3)
variable [NeZero N] [NeZero M] [NeZero T] [NeZero X] [NeZero Y] [NeZero L]
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open PeriodicGrid.Forms Fin.CommRing
open Exhaustion.Energy.Flow
variable {d : ℕ} {g f : AxisMap d} {c B α : ℝ} (D : Responses g f c)
  (grid : CompleteGrid g f c B α) (fam : PeriodicGrid.Family g f N M X Y c B α)
  (hc : 0 < c) (sf : scale c ≤ B) (r₀ : Rate B α)
  (U : PeriodicGrid.Forms.Columns g f T N M X Y c)
  (h : X ∣ L) (q : Y ∣ L) (A : Edge N M T → ℍ)
variable [NeZero n] [NeZero m] [NeZero l]
  (i : Fin 3) (e : Edge n m l) (z : Sample k) (φ : Vert N M T → ℍ)
open Exhaustion.Energy
variable (Z : Edge N M T → ℍ) (F : Fin 3 → Data T N M)

def atLabel (e : Edge N M T) : PeriodicGrid.Forms.Label T N M :=
  ((ZMod.finEquiv T).symm e.1.2.2,e.2,e.1.1,e.1.2.1)

def realize (F : Fin 3 → Data T N M) : Edge N M T → ℍ :=
  imaginary (fun e a => (F a (atLabel e)).re)

omit [NeZero N] [NeZero M] in
theorem realize_real : data (realize F) a = realData (F a) := by
  funext j
  simp only [realize,imaginary,data,atLabel,colour_embed,RingEquiv.symm_apply_apply,realData]

omit [NeZero N] [NeZero M] in
theorem realize_skew (e : Edge N M T) : (realize F e).re = 0 :=
  (exponential_tangent _).real_zero e

omit [NeZero N] [NeZero M] in
theorem data_atLabel (e : Edge N M T) :
    data A a (atLabel e) = (colour (A e) a : ℂ) := by
  simp only [data,atLabel,RingEquiv.apply_symm_apply]

theorem prescribed_injective : Function.Injective (prescribed (T := T) (m := N) (l := M)) := by
  intro F G h
  funext j
  have h₀ := congrFun h (j.1.val,j.2.1,j.2.2.1.val,j.2.2.2.val)
  simpa only [prescribed_at,Int.cast_natCast,Fin.cast_val_eq_self,ZMod.natCast_zmod_val] using h₀

theorem read_skew (s : ∀ e, (A e).re = 0) (e : Edge n m l) :
    (Linearized.read P A e).re = 0 := by
  have h := (block_tangent (exponential_tangent (colourField A)) P).real_zero e
  rwa [imaginary_colourField _ s] at h

omit [NeZero N] [NeZero M] in
theorem data_plus : data (A + Z) a = data A a + data Z a := by
  funext j
  simp [data,colour_add]

def colourPotential (φ : Vert N M T → ℍ) (a : Fin 3) (v : Rect T N M) : ℂ :=
  colour (φ (v.2.1,v.2.2,v.1)) a

theorem gradient_data : data (gradQ φ) a = gradients (colourPotential φ a) := by
  apply prescribed_injective
  funext ⟨t,i,x,y⟩
  rw [prescribed_at,prescribed_at,gradient_at]
  fin_cases i <;> simp [data,gradQ,tip,step,colourPotential,colour_sub]

end KSVacuum.Haar.Forest.Rect.Linearized
