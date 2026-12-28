import KSVacuum.InterpolationCycle
import KSVacuum.QuadraticTensor

/-!
# Uniform bounds for the rectangular interpolation operators
-/

noncomputable section
open Finset
namespace KSVacuum.Uneven

variable {n k b m N : ℕ} {x y i j : ℤ}


namespace AxisMap
variable (g : AxisMap k)

theorem convex_sq {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (x y : ℝ) :
    (x+t*(y-x))^2 ≤ (1-t)*x^2 + t*y^2 := by
  linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) ht.1) (sq_nonneg (x-y))]

theorem fill_bound (e : Bool) (u : ℤ → ℝ) (a : g.t j ≤ x) (b : x < g.t (j+1)) :
    g.fill e u x ^ 2 ≤ u j ^ 2 + u (j+1) ^ 2 := by
  cases e
  · rw [g.fill_value u a b.le,delta]
    have q := g.fraction_range a b.le
    apply (convex_sq q _ _).trans
    linarith only [mul_nonneg q.1 (sq_nonneg (u j)),
      mul_nonneg (sub_nonneg.mpr q.2) (sq_nonneg (u (j+1)))]
  simp only [fill,↓reduceIte,g.cell_eq a b,mul_pow]
  have q := g.width_pos j
  have l : ((k:ℝ)/g.width j)^2 ≤ 1 := by
    exact pow_le_one₀ (by positivity) ((div_le_one q).mpr (g.width_ge j))
  linarith only [mul_le_mul_of_nonneg_right l (sq_nonneg (u j)),sq_nonneg (u (j+1))]

theorem fill_cell (e : Bool) (u : ℤ → ℝ) (j : ℤ) :
    segment (fun i => g.fill e u i ^ 2) (g.t j) (g.t (j+1)) ≤
      2*k*(u j ^ 2 + u (j+1) ^ 2) := by
  have w := (g.span j).2
  unfold segment
  refine le_trans (sum_le_sum fun i hi => g.fill_bound e u (j := j)
    (x := g.t j+i) (by omega) (by rw [mem_range] at hi; omega)) ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast (show (g.t (j+1)-g.t j).toNat ≤ 2*k by omega)

variable {g} [NeZero m] [NeZero N] (h : g.Repeats m N)
include h in
theorem interp_upper (e : Bool) : BoundedSq (g.interp e m N) (4*k) := by
  intro u
  have a : Function.Periodic (fun i => g.fill e (cycle u) i ^ 2) (N:ℤ) :=
    fun i => by simp only [h.fill_period e u i]
  change ∑ i : ZMod N, g.fill e (cycle u) i.val ^ 2 ≤ _
  rw [h.count a]
  refine le_trans (sum_le_sum fun i _ => g.fill_cell e (cycle u) i.val) ?_
  have z : ∑ i : ZMod m, u (i+1)^2 = ∑ i, u i^2 :=
    Equiv.sum_comp (Equiv.addRight 1) (fun i => u i^2)
  simp only [cycle,Int.cast_add,Int.cast_one,Int.cast_natCast,ZMod.natCast_zmod_val,← mul_sum,
    sum_add_distrib,z]
  exact le_of_eq (by ring)

def resample (g : AxisMap k) (e : Bool) (m N : ℕ) : (ZMod N → ℝ) →ₗ[ℝ] (ZMod N → ℝ) :=
  (g.interp e m N).comp (g.read e N m)

theorem resample_upper (a : g.Regular m N) (e : Bool) : BoundedSq (g.resample e m N) 12 := by
  intro u
  refine le_trans (interp_upper a.toRepeats e (g.read e N m u)) ?_
  linarith only [a.upper e u]

end AxisMap
end KSVacuum.Uneven
