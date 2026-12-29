import KSVacuum.EllipticPeriodicFormExcursion

/-!
# Connectors act by an output gradient and sample full time-dependent gauge changes at anchors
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

variable (h : N ∣ L) (q : M ∣ L) (X : VectorField (Rect T N M) 2)
    (U : Signal (Rect T N M) 2) (t₀ : ZMod T)
variable (w : g.Repeats m N) (p : f.Repeats l M) (P : Routes g f T m l L)

def coarseGrad (V : Rect T m l → ℂ) := prescribed (gradients V)

theorem coarseGrad_sub (V W : Rect T m l → ℂ) :
    coarseGrad (V-W) = coarseGrad V - coarseGrad W := by
  funext ⟨t,a,x,y⟩
  simp only [coarseGrad,prescribed_at,gradient_at,Pi.sub_apply]
  fin_cases a <;> simp <;> abel

theorem coarseGrad_add (V W : Rect T m l → ℂ) :
    coarseGrad (V+W) = coarseGrad V + coarseGrad W := by
  have r := coarseGrad_sub (V+W) W
  rw [add_sub_cancel_right] at r
  exact sub_eq_iff_eq_add.mp r.symm

def connected (h : N ∣ L) (q : M ∣ L) (P : Routes g f T m l L)
    (X : VectorField (Rect T N M) 2) :=
  rectRead g f X - coarseGrad (excursion h q P X)

def adjust (k : ℕ) (X : VectorField (Rect T N M) 2) (U : Signal (Rect T N M) 2) :=
  X + exactForm (rectFrame T N M) k U

omit [NeZero N] [NeZero M] [NeZero L] in
include w p in
theorem connected_adjust :
    connected h q P (adjust k X U) = connected h q P X + coarseGrad (rootValues g f m l U) := by
  have a : rectRead g f (adjust k X U) =
      rectRead g f X + coarseGrad (scalarMean g f m l U) := by
    exact (map_add (sampleMap g f) X _).trans
      (congrArg (rectRead g f X + ·) (exact_read _ U (mean_at w p U)))
  rw [connected,connected,a,adjust,excursion_add,excursion_exact h q U w p,coarseGrad_add,
    coarseGrad_sub]
  abel

def appended (h : N ∣ L) (q : M ∣ L) (P : Routes g f T m l L)
    (X : VectorField (Rect T N M) 2) := adjust k X (rootLift g f N M (excursion h q P X))

def stripped (h : N ∣ L) (q : M ∣ L) (P : Routes g f T m l L)
    (X : VectorField (Rect T N M) 2) :=
  X - exactForm (rectFrame T N M) k (scalarLift g f N M (excursion h q P X))

include w p

omit [NeZero L] in
theorem appended_read :
    connected h q P (appended h q P X) = rectRead g f X := by
  rw [appended,connected_adjust h q X _ w p,roots_onto w p,connected,sub_add_cancel]

omit [NeZero L] in
theorem stripped_read :
    rectRead g f (stripped h q P X) = connected h q P X := by
  refine (map_sub (sampleMap g f) X _).trans ?_
  exact congrArg (rectRead g f X - ·) (gradient_read w p _)

end Forms

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
