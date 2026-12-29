import KSVacuum.EllipticPeriodicFormAmount

/-!
# Rectangular action with prescribed boundary data modulo vertex gradients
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

variable (D : Columns g f T m l N M c) (F : Data T m l)
  (hc : 0 < c) (h₀ : g.Repeats m N) (h₁ : f.Repeats l M)
  (h : N ∣ L) (q : M ∣ L)
variable {F₀ F₁ F₂ : Coeff}

def GaugeEq (T m l : ℕ) [NeZero T] [NeZero m] [NeZero l] (F G : Coeff) :=
  ∃ V : Rect T m l → ℂ, F = G + coarseGrad V

theorem GaugeEq.refl (F : Coeff) : GaugeEq T m l F F := by
  refine ⟨0,?_⟩
  funext ⟨t,a,x,y⟩
  simp only [Pi.add_apply,coarseGrad,prescribed_at,gradient_at]
  fin_cases a <;> simp

theorem GaugeEq.symm (v : GaugeEq T m l F₀ F₁) : GaugeEq T m l F₁ F₀ := by
  obtain ⟨U,z⟩ := v
  refine ⟨0-U,?_⟩
  have p : coarseGrad (0 : Rect T m l → ℂ) = 0 := by
    funext ⟨t,a,x,y⟩
    simp only [coarseGrad,prescribed_at,gradient_at]
    fin_cases a <;> simp
  rw [coarseGrad_sub,p,z]
  abel

theorem GaugeEq.trans (u : GaugeEq T m l F₀ F₁) (v : GaugeEq T m l F₁ F₂) :
    GaugeEq T m l F₀ F₂ := by
  obtain ⟨U,rfl⟩ := u
  obtain ⟨V,rfl⟩ := v
  exact ⟨V+U,by rw [coarseGrad_add,add_assoc]⟩

theorem GaugeEq.real (v : GaugeEq T m l F₀ F₁) :
    GaugeEq T m l (fun j => ((F₀ j).re : ℂ)) (fun j => ((F₁ j).re : ℂ)) := by
  obtain ⟨U,rfl⟩ := v
  refine ⟨fun j => (U j).re,?_⟩
  funext ⟨t,a,x,y⟩
  simp only [Pi.add_apply,coarseGrad,prescribed_at,gradient_at]
  fin_cases a <;> simp

include hc h₀ h₁

theorem Columns.quotient_le (r : GaugeEq T m l (rectRead g f X) (prescribed F)) :
    D.amount F ≤ rectAction k c X := by
  obtain ⟨U,u⟩ := r
  have w : rectRead g f (X - exactForm (rectFrame T N M) k (scalarLift g f N M U)) = prescribed F := by
    exact (map_sub (sampleMap g f) X _).trans (by
      change rectRead g f X - rectRead g f _ = _
      rw [u,gradient_read h₀ h₁,coarseGrad,add_sub_cancel_right])
  exact (D.amount_le _ hc w).trans_eq (same_action (exact_faces_sub ..) _)

theorem Columns.amount_eq {G : Data T m l} (r : GaugeEq T m l (prescribed F) (prescribed G)) :
    D.amount F = D.amount G :=
  le_antisymm (D.quotient_le F hc h₀ h₁ (X := D.lift G) (by rw [D.read]; exact r.symm))
    (D.quotient_le G hc h₀ h₁ (X := D.lift F) (by rw [D.read]; exact r))

end Forms

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
