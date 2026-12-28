import KSVacuum.CircleQuotient

/-!
# Exact determinant for the tree and time-root quotient with an arbitrary twist
-/

noncomputable section
open MeasureTheory Finset
namespace KSVacuum.QuotientVolume

variable {N n m T d : ℕ}
open Haar Axis
variable (hn : 0 < N)

namespace Circle
variable (σ : Fin T → Fin T) (O : Twist T)

theorem based_tree (u : Data N T) (t : Fin T) (e : Edge N) (h : onTree e) (a : Fin 3) :
    based hn u t (target hn e) a = u (t,.inl e,a) := by
  obtain ⟨w,d⟩ := branch_parent hn e h
  have q : target hn e ≠ root hn := by rw [ne_eq,← depth_root hn]; omega
  rw [based,ite_eq_right q,w]

theorem lower_based {u : Data N T} {r : ℕ} (q : ∀ s, order hn s < r → u s = 0)
    (t : Fin T) (v : Sites N) (b : depth v < r) : based hn u t v = 0 := by
  unfold based
  split
  · rfl
  next h =>
    funext a
    apply q
    simp only [order,(parent_tree hn v h).1,↓reduceIte,(parent_tree hn v h).2]
    exact b

theorem depth_bound (v : Sites N) : depth v < 2*N+2 := by unfold depth; omega

theorem ranked : Ranked (chart hn σ O) (order hn) (fun _ => 1) := by
  rintro ⟨t,s,a⟩ u q
  rw [one_mul]
  cases s with
  | inl e =>
    by_cases h : onTree e
    · simp only [order,h,↓reduceIte] at q
      simp only [chart,LinearMap.coe_mk,AddHom.coe_mk,Pi.add_apply,pure,reserved,h,↓reduceIte,
        translate,based_tree hn u t e h,lower_based hn q t e.1 (by omega),Pi.zero_apply,
        zero_add,sub_zero]
    simp only [order,h,↓reduceIte] at q
    simp only [chart,LinearMap.coe_mk,AddHom.coe_mk,Pi.add_apply,pure,reserved,h,↓reduceIte,
      translate,lower_based hn q t _ (depth_bound _),Pi.zero_apply,sub_zero,add_zero]
  | inr v =>
    by_cases h : v = root hn
    · subst v
      simp [chart,pure,reserved,translate,based,constant]
    simp only [order,h,↓reduceIte] at q
    have z : constant hn u t a = 0 := q (t,.inr (root hn),a) (by simp)
    simp only [chart,LinearMap.coe_mk,AddHom.coe_mk,Pi.add_apply,pure,reserved,h,↓reduceIte,
      translate,lower_based hn q _ _ (depth_bound _),map_zero,Pi.zero_apply,sub_zero,z,add_zero]

theorem jacobian : (chart hn σ O).det = 1 := by
  rw [(ranked hn σ O).det,prod_const_one]

theorem volume_law : MeasurePreserving (chart hn σ O) volume volume :=
  preserving (jacobian hn σ O)

theorem unique : Function.Bijective (chart hn σ O) := by
  let e := (chart hn σ O).equivOfDetNeZero (by rw [jacobian]; norm_num)
  exact e.bijective

end Circle
end KSVacuum.QuotientVolume
