import KSVacuum.EllipticHistory

/-!
# Uniform estimates through every cyclic time slab for a link impulse
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open scoped InnerProductSpace ComplexConjugate
open LinearMap
variable {k m N : ℕ} [NeZero m] [NeZero N] {g f : AxisMap k}
variable {D : ℂ} {B c t α H : ℝ} (h : g.Regular m N) (p' : f.Regular m N)
  (a : Parameters D c t B)
variable {T : ℕ} {i j : Link m}
variable {β : ℝ} {z : Site N}
variable (hc : 0 < c) (e : scale c ≤ B)
variable (i : Link m)
variable [NeZero T]

def nearbyCost (B : ℝ) := boundaryCost B * exp 2
def columnCost (B : ℝ) := (magneticCost B + electricCost B) * nearbyCost B

theorem nearbyCost_nonneg (B : ℝ) : 0 ≤ nearbyCost B :=
  mul_nonneg (boundaryCost_nonneg _) (exp_pos _).le

theorem columnCost_nonneg (p : 0 < B) : 0 ≤ columnCost B :=
  mul_nonneg (add_nonneg (magneticCost_pos p).le (electricCost_pos p).le) (nearbyCost_nonneg _)

omit [NeZero T] in
theorem nearby_boundary (r : Rate B α) (l : α ≤ jointExponent B) (v : ColumnMass g m N)
    (b : ColumnMass f m N) (d j : Fin T) (w : timeDistance d ≤ timeDistance j + 2) :
    Boundary (sampled h p' hc e i 0 j) k α
      (nearbyCost B * exp (-α * timeDistance d)) (anchor g f N i.2) := by
  apply (sampled_boundary h p' hc e r l v b i 0 j).mono
  rw [nearbyCost,mul_assoc,← exp_add]
  apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr _) (boundaryCost_nonneg B)
  have q : (timeDistance d:ℝ) ≤ timeDistance j + 2 := by exact_mod_cast w
  linarith [mul_le_mul_of_nonneg_left q r.pos.le,r.bound.2]

def columnMagnetic (h : g.Regular m N) (p' : f.Regular m N) (hc : 0 < c) (e : scale c ≤ B)
    (i : Link m) (d : Fin T) (t : ℝ) :=
  let S := sampled h p' hc e i 0 (T := T)
  magnetic k c t (S d) (S (d-1))

def columnElectric (h : g.Regular m N) (p' : f.Regular m N) (hc : 0 < c) (e : scale c ≤ B)
    (i : Link m) (d : Fin T) (t : ℝ) (a : Fin 3) :=
  let S := sampled h p' hc e i 0 (T := T)
  electric k c t a (S (d+1)) (S d) (S (d-1)) (S (d-1-1))

theorem column_bounds (r : Rate B α) (l : α ≤ jointExponent B) (v : ColumnMass g m N)
    (b : ColumnMass f m N) (d : Fin T) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    let H := columnCost B * exp (-α * timeDistance d)
    let y := anchor g f N i.2
    Squares (columnMagnetic h p' hc e i d t) k α H y ∧
      ∀ a, Fine (columnElectric h p' hc e i d t a) k α H y := by
  have hk : 0 < k := lt_of_lt_of_le (by norm_num) g.large
  have w := period_lower h.toRepeats
  have j := (time_neighbor (d-1)).2
  have u := (time_neighbor (d-1-1)).2
  rw [sub_add_cancel] at j u
  have x := nearby_boundary h p' hc e i r l v b d
  have x₀ := x d (by omega)
  have xm := x (d+1) (by have := (time_neighbor d).1; omega)
  have x₁ := x (d-1) (by omega)
  have x₂ := x (d-1-1) (by omega)
  have z := sampled_jump h p' hc e i (d-1)
  dsimp only at z
  rw [sub_add_cancel] at z
  have p := mul_nonneg (nearbyCost_nonneg B) (exp_pos (-α * timeDistance d)).le
  dsimp only [columnCost]
  rw [mul_assoc]
  exact ⟨(magnetic_bound hk w r hc e ht xm x₀ x₁ x₂ (sampled_jump h p' hc e i d) z).mono
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (electricCost_pos r.positive).le) p),
    fun a => (electric_bound hk w r hc e ht xm x₀ x₁ x₂ a).mono
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (magneticCost_pos r.positive).le) p)⟩

end KSVacuum.Uneven.Slab.Elliptic
