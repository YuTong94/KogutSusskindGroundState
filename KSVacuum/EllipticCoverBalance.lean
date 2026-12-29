import KSVacuum.EllipticCoverOperator

/-!
# The repeated column solves the elastic equation at every lattice point
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace Exhaustion

variable [NeZero N] {a : Fin 3} {U : PlaneC} {c H : ℝ} {V : Coeff}
open Fin.CommRing
variable {T : ℕ} [NeZero T] {t x y : ℤ}

variable (S : Fin T → Slice N)

theorem periodic_normal (k : ℕ) (t : ℤ) :
    normal k (extend S) t = Walk.periodic (divPair k N
      (velocity k 0 (S (-(t:Fin T))) (S (-(t:Fin T)-1)))
      (velocity k 1 (S (-(t:Fin T))) (S (-(t:Fin T)-1)))) := by
  rw [normal,periodic_flux _ (by decide : (0:Fin 3) ≠ 2),periodic_flux _ (by decide : (1:Fin 3) ≠ 2),
    periodic_back (by decide : (0:Fin 3) ≠ 2),periodic_back (by decide : (1:Fin 3) ≠ 2)]
  rfl

theorem periodic_tangential (hc : 0 < c) (w : a ≠ 2) (t : ℤ)
    (h : Spatial k c a (S (-(t:Fin T)+1)) (S (-(t:Fin T))) (S (-(t:Fin T)-1))) :
    tangential k c (extend S) t a =
      Walk.periodic ((c:ℂ) • component a N (S (-(t:Fin T))).force) := by
  rw [tangential,periodic_flux _ w,periodic_flux _ w,periodic_stress _ hc,periodic_spin w,
    Int.cast_sub,Int.cast_one,show ∀ x : Fin T, -(x-1) = -x+1 from fun x => by abel,
    add_sub_cancel_right,periodic_sub,periodic_add,show _ = _ from h]

theorem periodic_elastic (hc : 0 < c)
    (d : ∀ j, Divergence k c (S j) (S (j-1)))
    (q : ∀ j a, a ≠ 2 → Spatial k c a (S (j+1)) (S j) (S (j-1))) :
    elastic k c (extend S) = repeatField (fun j => (S j).force) := by
  funext ⟨t,a,x,y⟩
  have p : (c:ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  simp only [elastic,repeatField]
  rw [div_eq_iff p,mul_comm]
  split
  · subst a
    rw [periodic_normal,show _ = _ from d (-(t:Fin T))]
    change -(-(c:ℂ) * _) = _
    rw [neg_mul,neg_neg]
    rfl
  next w =>
    rw [periodic_tangential S hc w t (q _ _ w)]
    rfl

variable {B : ℝ} [NeZero m] {g f : AxisMap k}
  (h : g.Regular m N) (h' : f.Regular m N) (hc : 0 < c) (e : scale c ≤ B) (a : Fin 3)

theorem finite_equation (T : ℕ) [NeZero T] :
    elastic k c (potential (data h h' hc e a T)) =
      repeatField (fun d : Fin T => physicalForce g f N m
        (columnResponse h h' hc e (origin m a) 0 d).2.1) :=
  periodic_elastic (sampled h h' hc e (origin m a) 0) hc
    (sampled_divergence h h' hc e (origin m a))
    (fun j _ w => sampled_spatial h h' hc e (origin m a) j w)

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
