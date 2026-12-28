import KSVacuum.InterpolationBound

/-!
# Controlling oscillation on three adjacent knot intervals
-/

noncomputable section
open Finset
namespace KSVacuum.Uneven

variable {n k b m N : ℕ} {x y i j : ℤ}


namespace AxisMap
variable (g : AxisMap k)

def sqDelta (u : ℤ → ℝ) (i : ℤ) := delta u i ^ 2
def window (j : ℤ) := Set.Icc (g.t (j-1)) (g.t (j+1+1))
def variation (u : ℤ → ℝ) (j : ℤ) :=
  6*k*segment (sqDelta u) (g.t (j-1)) (g.t (j+1+1))

theorem width_three (j : ℤ) : g.t (j+1+1) - g.t (j-1) ≤ 6*(k:ℤ) := by
  have u := (g.span (j-1)).2
  rw [sub_add_cancel] at u
  have v := (g.span j).2
  have w := (g.span (j+1)).2
  omega

theorem variation_pos (u : ℤ → ℝ) (j : ℤ) : 0 ≤ g.variation u j :=
  mul_nonneg (by positivity) (segment_nonneg (fun _ => sq_nonneg _) _ _)

theorem osc_up (u : ℤ → ℝ) (a : x ∈ g.window j) (b : y ∈ g.window j) (d : x ≤ y) :
    (u y - u x)^2 ≤ g.variation u j := by
  rw [← telescope _ d,variation]
  apply (segment_sq _ d).trans
  have l : ((y-x:ℤ):ℝ) ≤ 6*k := by
    have := g.width_three j
    exact_mod_cast (show y-x ≤ 6*(k:ℤ) from
      (sub_le_sub b.2 a.1).trans this)
  exact mul_le_mul l (segment_mono (u := sqDelta u) (fun _ => sq_nonneg _) a.1 d b.2)
    (segment_nonneg (fun _ => sq_nonneg _) _ _) (by positivity)

theorem osc (u : ℤ → ℝ) (a : x ∈ g.window j) (b : y ∈ g.window j) :
    (u y - u x)^2 ≤ g.variation u j := by
  rcases le_total x y with h|h
  · exact g.osc_up u a b h
  rw [sub_sq_comm]
  exact g.osc_up u b a h

theorem inner (a : g.t j ≤ x) (b : x < g.t (j+1)) : x ∈ g.window j :=
  ⟨(g.increasing.monotone (by omega)).trans a,b.le.trans (g.increasing.monotone (by omega))⟩

theorem positions (j : ℤ) (a : Draw k) :
    g.pos j a ∈ g.window j ∧ g.pos (j+1) a ∈ g.window j := by
  have s := g.inside j a
  have t := g.inside (j+1) a
  have q := g.ordered j a
  exact ⟨⟨s.1.le,(q.trans t.2).le⟩,⟨(s.1.trans q).le,t.2.le⟩⟩

theorem node_osc (u : ℤ → ℝ) (a : g.t j ≤ x) (b : x < g.t (j+1)) :
    (g.fill false (g.M u) x - u x)^2 ≤ g.variation u j := by
  have := g.large
  let : NeZero k := ⟨by omega⟩
  have v (i : ℤ) (e : ∀ r, g.pos i r ∈ g.window j) :
      (g.M u i - u x)^2 ≤ g.variation u j := by
    have d : g.M u i - u x = avg (fun r => u (g.pos i r) - u x) := by
      rw [M,avg_sub,avg_const]
    rw [d]
    exact (square_avg _).trans ((avg_mono fun r => g.osc u (g.inner a b) (e r)).trans_eq
      (avg_const _))
  have f := g.fraction_range a b.le
  rw [g.fill_value _ a b.le,delta,show g.M u j + g.fraction j x *
    (g.M u (j+1) - g.M u j) - u x = (g.M u j - u x) + g.fraction j x *
    ((g.M u (j+1) - u x) - (g.M u j - u x)) by ring]
  refine le_trans (convex_sq f _ _) ?_
  linarith only [mul_le_mul_of_nonneg_left (v j fun r => (g.positions j r).1)
    (sub_nonneg.mpr f.2),mul_le_mul_of_nonneg_left
    (v (j+1) fun r => (g.positions j r).2) f.1]

end AxisMap
end KSVacuum.Uneven
