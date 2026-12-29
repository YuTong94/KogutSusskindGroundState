import KSVacuum.EllipticPeriodicFormConnector

/-!
# The plain and connected constraints have identical attainable curvatures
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

variable (w : g.Repeats m N) (p : f.Repeats l M) (hc : 0 < c) {P : Routes g f T m l L}
  {F : Coeff}

variable {G : Type} [AddCommGroup G] {e : Energy.Frame G} {U V : VectorField G 2}

theorem exact_faces (e : Energy.Frame G) (k : ℕ) (U : VectorField G 2) (z : Signal G 2) :
    EqualFaces e k (U + exactForm e k z) U := by
  have t := vanishing e k one_pos _ (exact_zero e k 1 z).le
  have h : U + exactForm e k z - U = exactForm e k z := add_sub_cancel_left _ _
  rw [← h,x_sub,y_sub,magnetic_sub] at t
  exact ⟨sub_eq_zero.mp t.1,sub_eq_zero.mp t.2.1,sub_eq_zero.mp t.2.2⟩

theorem exact_faces_sub (e : Energy.Frame G) (k : ℕ) (U : VectorField G 2) (z : Signal G 2) :
    EqualFaces e k (U - exactForm e k z) U := by
  have t := exact_faces e k (U - exactForm e k z) z
  rw [sub_add_cancel] at t
  exact ⟨t.1.symm,t.2.1.symm,t.2.2.symm⟩

theorem same_action (r : EqualFaces e k U V) (c : ℝ) : Energy.action e k c U = Energy.action e k c V := by
  rw [Energy.action,Energy.action,Energy.diagonal,Energy.diagonal,r.1,r.2.1,r.2.2]

def ConnectedSolves (P : Routes g f T m l L) (F : Coeff) (A : RectPath h q k c Y) :=
  connected h q P Y = F ∧ ∀ (Z : VectorField (Rect T N M) 2) (D : RectPath h q k c Z),
    connected h q P Z = F → A.value ≤ D.value

omit [NeZero L] in
include w p in
theorem classes (P : Routes g f T m l L) (X : VectorField (Rect T N M) 2) :
    (∃ Z, rectRead g f Z = F ∧ EqualFaces (rectFrame T N M) k Z X) ↔
    ∃ Z, connected h q P Z = F ∧ EqualFaces (rectFrame T N M) k Z X := by
  constructor
  · rintro ⟨Z,r,e⟩
    have t : EqualFaces (rectFrame T N M) k (appended h q P Z) Z := exact_faces ..
    exact ⟨_,(appended_read h q Z w p P).trans r,t.1.trans e.1,t.2.1.trans e.2.1,t.2.2.trans e.2.2⟩
  rintro ⟨Z,r,e⟩
  have t : EqualFaces (rectFrame T N M) k (stripped h q P Z) Z := exact_faces_sub ..
  exact ⟨_,(stripped_read h q Z w p P).trans r,t.1.trans e.1,t.2.1.trans e.2.1,t.2.2.trans e.2.2⟩

end Forms

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
