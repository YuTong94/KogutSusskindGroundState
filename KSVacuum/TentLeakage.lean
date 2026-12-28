import KSVacuum.CombinedDraw

/-!
# Uniform bound on transmission to either neighboring knot

An arbitrary pattern contributes at most one percent of a nominal
interval of positional error when n ≥ 100.
-/

noncomputable section
open Finset
namespace KSVacuum.Uneven

variable {n k b m N : ℕ} {x y i j : ℤ}

namespace AxisMap
variable (g : AxisMap k)

def forward (j : ℤ) (a : Draw k) := rise k (g.pos j a - g.t j)

def back (j : ℤ) (a : Draw k) := 1 - rise k (g.pos j a - g.t (j-1))

def α (j : ℤ) := avg (g.forward j)

def β (j : ℤ) := avg (g.back j)

theorem forward_zero (a : Draw k) (h : 5*shift a ≤ 2*(k:ℤ)) :
    g.forward j a = 0 := by
  apply rise_zero g.large
  have e := g.close j a
  linarith [le_abs_self (g.pos j a - g.t j - shift a)]

theorem back_zero (a : Draw k) (h : -(2*(k:ℤ)) ≤ 5*shift a) :
    g.back j a = 0 := by
  rw [back,sub_eq_zero,eq_comm]
  apply rise_one g.large
  have m := (g.span (j-1)).1
  rw [sub_add_cancel] at m
  linarith [g.close j a,neg_le_abs (g.pos j a - g.t j - shift a)]

theorem alpha_bounds (j : ℤ) : g.α j ∈ Set.Icc (0:ℝ) (1/5) := by
  let : NeZero k := ⟨by have := g.large; omega⟩
  constructor
  · rw [← avg_const (ι := Draw k) (0:ℝ)]
    exact avg_mono (fun a => (rise_range g.large _).1)
  exact tail_bound g.large (fun _ => (rise_range g.large _).2) (g.forward_zero (j := j))

theorem beta_bounds (j : ℤ) : g.β j ∈ Set.Icc (0:ℝ) (1/5) := by
  let : NeZero k := ⟨by have := g.large; omega⟩
  constructor
  · rw [← avg_const (ι := Draw k) (0:ℝ)]
    exact avg_mono fun a => sub_nonneg.mpr (rise_range g.large _).2
  rw [β,← avg_reverse]
  refine tail_bound g.large (fun a => sub_le_self _ (rise_range g.large _).1) ?_
  intro a ha
  apply g.back_zero
  cases a
  simp only [shift,Prod.swap] at *
  omega

end AxisMap
end KSVacuum.Uneven
