import KSVacuum.EllipticCoverDistance

/-!
# Periodic extension of the physical response column and its Lagrange multiplier
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace Exhaustion

open Fin.CommRing
variable {B c α R : ℝ} {z x y t : ℤ} {a i₀ : Fin 3} {σ : ℕ → ℕ}

abbrev Index := ℤ × Fin 3 × ℤ × ℤ
abbrev Coeff := Index → ℂ
abbrev Pair := Index → ℂ × ℂ

def potential (D : Pair) : Coeff := fun z => (D z).1
def multiplier (D : Pair) : Coeff := fun z => (D z).2
def planeAt (D : Coeff) (t : ℤ) (i : Fin 3) : PlaneC := fun x y => D (t,i,x,y)

def read (g f : AxisMap k) (D : Coeff) : Coeff :=
  fun z => spatial g f z.2.1 (planeAt D z.1 z.2.1) z.2.2.1 z.2.2.2

def unitAt (a : Fin 3) : Coeff := fun z => if z = (0,a,0,0) then 1 else 0

def repeatField {T : ℕ} [NeZero T] (V : Fin T → Fields N) : Coeff :=
  fun z => V (-(z.1:Fin T)) (z.2.1,z.2.2.1,z.2.2.2)

def origin (m : ℕ) (a : Fin 3) : Link m := (a,0,0)

variable [NeZero N] [NeZero m] {T : ℕ} [NeZero T] {g f : AxisMap k}
  (h : g.Regular m N) (h' : f.Regular m N) (hc : 0 < c) (e : scale c ≤ B) (a : Fin 3)

def data (T : ℕ) [NeZero T] : Pair :=
  fun z =>
    let A := columnResponse h h' hc e (origin m a) 0 (-(z.1:Fin T))
    (A.1 (z.2.1,z.2.2.1,z.2.2.2),A.2.1 (z.2.1,z.2.2.1,z.2.2.2))

theorem periodic (T : ℕ) [NeZero T] :
    read g f (potential (data h h' hc e a T)) =
      repeatField (fun d : Fin T => if d = 0 then pulse (origin m a) else 0) := by
  funext ⟨t,i,x,y⟩
  have u := sampled_feasible h h' hc e (origin m a) (-(t:Fin T))
  have w := congrArg (fun V : Fields m => V (i,x,y)) u
  exact (periodic_spatial h.toRepeats h'.toRepeats i
    (sampled h h' hc e (origin m a) 0 (-(t:Fin T))).field x y).symm.trans w

theorem uniform (T : ℕ) [NeZero T] (z : Index) : ‖data h h' hc e a T z‖ ≤ jointBound B := by
  obtain ⟨t,i,x,y⟩ := z
  have a₀ := fine_bound h h' hc e (origin m a) (i,x,y) 0 (-(t:Fin T))
  have a₁ := link_bound h h' hc e (origin m a) (i,x,y) 0 (-(t:Fin T))
  have pos := (scale_pos hc).trans_le e
  apply norm_prod_le_iff.mpr
  constructor
  · refine a₀.trans (mul_le_of_le_one_right (joint_nonneg B) (exp_le_one_iff.mpr ?_))
    have q : 0 < spatialExponent B := half_pos (spatialRate_pos pos)
    have r := timeRate_pos B
    have u := (PlaneGrid N).nonneg (anchor g f N (origin m a).2) (x,y)
    unfold profile
    exact neg_nonpos.mpr (by positivity)
  refine a₁.trans (mul_le_of_le_one_right (joint_nonneg B) (exp_le_one_iff.mpr ?_))
  exact neg_nonpos.mpr (mul_nonneg (joint_positive pos).le (travel_nonneg ..))

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
