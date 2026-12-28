import KSVacuum.EllipticWork

/-!
# Exact energy of a time circle as the work of the physical force
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open scoped InnerProductSpace ComplexConjugate
open LinearMap
variable {k N : ℕ} [NeZero N] {q z : Triple} {c p t τ : ℝ} {D : ℂ}
variable {P Q U V : Slice N} {i : Fin 3}
variable {Q' U' : Slice N}
open MeasureTheory
variable {T : ℕ} [NeZero T] {S S' : Fin T → Slice N}

def ringPair (k : ℕ) (c : ℝ) (S' S : Fin T → Slice N) :=
  ∑ d, slabPair k c (S' d) (S' (d-1)) (S d) (S (d-1))

structure Stationary (k : ℕ) (c : ℝ) (S : Fin T → Slice N) : Prop where
  divergence : ∀ d, Divergence k c (S d) (S (d-1))
  spatial : ∀ d a, a ≠ 2 → Spatial k c a (S (d+1)) (S d) (S (d-1))

theorem paired_jump (h : ∀ a, a ≠ 2 → Spatial k c a P Q U) (v : Fields N) :
    pair2 (tangent v) (speed k c 1 P Q) -
    pair2 (tangent v) (speed k c 0 Q U) =
      (c:ℂ) * pair2 (tangent v) (tangent Q.force) := by
  rw [← pair2_right_sub,← pair2_right_smul,pair2]
  unfold speed
  rw [← (h 0 (by decide)).jump,← (h 1 (by decide)).jump]
  rfl

theorem local_work (h : ∀ a, a ≠ 2 → Spatial k c a P Q U) (P' Q' U' : Slice N) :
    work k c 1 P' Q' P Q - work k c 0 Q' U' Q U +
      (c:ℂ)*⟪component 2 N Q'.field,component 2 N Q.force⟫_ℂ =
      (c:ℂ)*⟪Q'.field,Q.force⟫_ℂ := by
  rw [work,work,path_zero,path_one,paired_jump h,← mul_add,pair2_field]

theorem Stationary.work (e : Stationary k c S) (hc : 0 < c) (S' : Fin T → Slice N) :
    2*(c:ℂ)*ringPair k c S' S =
      (c:ℂ)*∑ d, ⟪(S' d).field,(S d).force⟫_ℂ := by
  rw [ringPair,mul_sum,mul_sum]
  have w (d : Fin T) := work_identity hc (e.divergence d) (S' d) (S' (d-1))
  simp_rw [w]
  rw [sum_add_distrib,sum_sub_distrib,← Equiv.sum_comp (Equiv.addRight (1:Fin T))
    (fun d => Elliptic.work k c 1 (S' d) (S' (d-1)) (S d) (S (d-1)))]
  simp only [Equiv.coe_addRight,add_sub_cancel_right]
  rw [← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl fun d _ => local_work (e.spatial d) _ _ _

theorem Stationary.polarization (e : Stationary k c S) (hc : 0 < c) (S' : Fin T → Slice N) :
    ringPair k c S' S = (1/2:ℂ) * ∑ d, ⟪(S' d).field,(S d).force⟫_ℂ := by
  have h : (c:ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) h)
  rw [e.work hc]
  ring

theorem ring_shift (k : ℕ) (c : ℝ) (S' S : Fin T → Slice N) (j : Fin T) :
    ringPair k c (fun d => S' (d+j)) (fun d => S (d+j)) = ringPair k c S' S := by
  unfold ringPair
  conv_rhs => rw [← Equiv.sum_comp (Equiv.addRight j)]
  simp only [Equiv.coe_addRight,sub_add_eq_add_sub]

end KSVacuum.Uneven.Slab.Elliptic
