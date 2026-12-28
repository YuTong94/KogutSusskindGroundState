import KSVacuum.RegularAxis

/-!
# The auxiliary piecewise linear and piecewise constant extensions
-/

noncomputable section
open Finset
namespace KSVacuum.Uneven

variable {n k b m N : ℕ} {x y i j : ℤ}


namespace AxisMap
variable (g : AxisMap k)

def width (j : ℤ) : ℝ := ((g.t (j+1) - g.t j : ℤ) : ℝ)
def fraction (j x : ℤ) : ℝ := ((x-g.t j : ℤ):ℝ) / g.width j

def fill (e : Bool) (u : ℤ → ℝ) (x : ℤ) : ℝ :=
  let j := g.cell x
  if e then (k:ℝ) / g.width j * u j
  else u j + g.fraction j x * delta u j

theorem width_ge (j : ℤ) : (k:ℝ) ≤ g.width j := by
  unfold width
  exact_mod_cast (g.span j).1

theorem width_pos (j : ℤ) : 0 < g.width j := by
  have := g.large
  exact lt_of_lt_of_le (by positivity) (g.width_ge j)

theorem fraction_range (a : g.t j ≤ x) (b : x ≤ g.t (j+1)) :
    g.fraction j x ∈ Set.Icc (0:ℝ) 1 := by
  rw [fraction]
  have w := g.width_pos j
  refine ⟨div_nonneg (by exact_mod_cast sub_nonneg.mpr a) w.le,(div_le_one w).mpr ?_⟩
  unfold width
  exact_mod_cast (show x - g.t j ≤ g.t (j+1) - g.t j by omega)

theorem fill_value (u : ℤ → ℝ) (a : g.t j ≤ x) (b : x ≤ g.t (j+1)) :
    g.fill false u x = u j + g.fraction j x * delta u j := by
  rcases b.eq_or_lt with rfl|h
  · have q : g.fraction j (g.t (j+1)) = 1 := div_self (g.width_pos j).ne'
    rw [q,fill,g.cell_knot]
    simp [fraction,delta]
  simp [fill,g.cell_eq a h]

theorem fill_gradient (u : ℤ → ℝ) (x : ℤ) :
    g.fill true (delta u) x = k * delta (g.fill false u) x := by
  obtain ⟨a,b⟩ := g.cell_spec x
  conv_rhs => rw [delta]
  rw [g.fill_value u (j := g.cell x) (by omega) (by omega),
    g.fill_value u a b.le]
  simp only [fill,↓reduceIte,fraction,Int.cast_sub,Int.cast_add,Int.cast_one]
  ring

end AxisMap
end KSVacuum.Uneven
