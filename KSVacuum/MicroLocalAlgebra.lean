import KSVacuum.MicroLocalTame

/-!
# Closure of the locality estimates under the transport source operations
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler.Locality

open scoped Quaternion RealInnerProductSpace
open PW.Micro
variable {N M : ℕ} [NeZero N] [NeZero M]
open Finset Haar
variable {x y : Input N M} {r k l q C : ℝ}
variable {f g : Source N M} {a : SpatialSite N M} {D p : ℝ}

theorem Tame.sub (b : Tame r k q a C f) (d : Tame r k q a D g) :
    Tame r k q a (C+D) (fun x => f x - g x) := by
  refine ⟨add_nonneg b.nonneg d.nonneg,fun _ h => (b.smooth h).sub (d.smooth h),
    fun _ h => (norm_sub_le ..).trans (add_le_add (b.size h) (d.size h)),?_⟩
  intro x y n hx hy u
  rw [sub_sub_sub_comm,add_mul]
  exact (norm_sub_le ..).trans (add_le_add (b.osc hx hy u) (d.osc hx hy u))

theorem Tame.half (b : Tame r k q a C f) :
    Tame r k q a C (fun x => f x / 2) := by
  refine ⟨b.nonneg,fun _ h => (b.smooth h).div_const _,?_,?_⟩
  · intro x hx
    rw [norm_div,Complex.norm_ofNat]
    linarith [b.size hx,norm_nonneg (f x)]
  intro x y n hx hy u
  rw [← sub_div,norm_div,Complex.norm_ofNat]
  linarith [b.osc hx hy u,norm_nonneg (f x-f y)]

theorem Tame.three (h : 0 < q) : Tame r k q a 3 (fun _ : Input N M => 3) := by
  refine ⟨by norm_num,fun _ _ => contDiffAt_const,fun _ _ => by norm_num,?_⟩
  intro x y n _ _ _
  rw [sub_self,norm_zero]
  positivity

theorem Tame.sum {J : Type} {S : Finset J} {b : J → Source N M}
    (d : ∀ i ∈ S, Tame r k q a C (b i)) (t : 0 ≤ C) :
    Tame r k q a (S.card*C) (fun x => ∑ i ∈ S, b i x) := by
  refine ⟨by positivity,fun _ hx => ContDiffAt.sum (fun i hi => (d i hi).smooth hx),?_,?_⟩
  · intro x hx
    exact (norm_sum_le ..).trans ((sum_le_card_nsmul _ _ C
      (fun i hi => (d i hi).size hx)).trans_eq (nsmul_eq_mul ..))
  intro x y n hx hy u
  rw [← Finset.sum_sub_distrib,mul_assoc]
  exact (norm_sum_le ..).trans ((sum_le_card_nsmul _ _ (C*q^n)
    (fun i hi => (d i hi).osc hx hy u)).trans_eq (nsmul_eq_mul ..))

end KSVacuum.Physical.MicroEuler.Locality
