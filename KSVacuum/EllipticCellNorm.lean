import KSVacuum.EllipticCellEntries

/-!
# The uniform weighted absolute norm of the assigned cell forms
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
variable [NeZero T] (i : Link m)

omit [NeZero m] [NeZero T] in
theorem trip_nonneg (x : Site m) (s : Source T m) : 0 ≤ trip x s := travel_nonneg ..

theorem trip_sum (p : 0 < α) (x : Site m) :
    ∑ s : Source T m, exp (-(α/2)*trip x s) ≤ shellPrice α := by
  rw [Fintype.sum_prod_type]
  exact travel_shell p x

theorem two_decay {x y : ℝ} (p : 0 ≤ α) (u : 0 ≤ x) (v : 0 ≤ y) :
    exp (α/2 * max x y) * (exp (-(α*x))*exp (-(α*y))) ≤
      exp (-(α/2)*x) * exp (-(α/2)*y) := by
  rw [← exp_add,← exp_add,← exp_add,exp_le_exp]
  have t : max x y ≤ x + y := max_le (le_add_of_nonneg_right v) (le_add_of_nonneg_left u)
  linarith [mul_le_mul_of_nonneg_left t p]

def cellNormCost (B α : ℝ) := cellConstant B * shellPrice α^2

theorem cellNormCost_nonneg (p : 0 < B) (α : ℝ) : 0 ≤ cellNormCost B α :=
  mul_nonneg (cellConstant_nonneg p) (sq_nonneg _)

theorem cell_norm (w : Rate B α) (u : α ≤ jointExponent B)
    (v : ColumnMass g m N) (b : ColumnMass f m N) (x : Site m) :
    ∑ s : Source T m, ∑ t : Source T m, exp (α/2 * max (trip x s) (trip x t)) *
      ‖assigned h p' hc e T x s t‖ ≤ cellNormCost B α := by
  have p := cellConstant_nonneg w.positive
  let A (s : Source T m) := exp (-(α/2)*trip x s)
  have hp : 0 ≤ ∑ s, A s := sum_nonneg fun _ _ => (exp_pos _).le
  have hu : ∑ s, A s ≤ shellPrice α := trip_sum w.pos x
  unfold cellNormCost
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hu 2) p)
  rw [sq, sum_mul]
  simp only [mul_sum]
  refine sum_le_sum fun s _ => sum_le_sum fun t _ => ?_
  apply (mul_le_mul_of_nonneg_left (assigned_bound h p' hc e w u v b x s t) (exp_pos _).le).trans
  rw [mul_assoc (cellConstant B),mul_left_comm]
  exact mul_le_mul_of_nonneg_left (two_decay w.pos.le (trip_nonneg x s) (trip_nonneg x t)) p

open scoped ComplexOrder

def CellEstimates (h : g.Regular m N) (p' : f.Regular m N) (hc : 0 < c) (e : scale c ≤ B)
    (γ C : ℝ) :=
  ∀ (T : ℕ) [NeZero T] (x : Site m),
    (assigned h p' hc e T x).PosSemidef ∧
    ∑ s : Source T m, ∑ t : Source T m, exp (γ * max (trip x s) (trip x t)) *
      ‖assigned h p' hc e T x s t‖ ≤ C

theorem cell_patterns {c₀ c₁ : ℝ} (h₀ : 0 < c₀) (h₁ : c₀ ≤ c₁) :
    ∃ γ C : ℝ, 0 < γ ∧ 0 ≤ C ∧
    ∀ {m N b n : ℕ} [NeZero m] [NeZero N] (s r : Pattern n) (hb : 0 < b)
      (hs : ∀ i : ℤ, s.p (i+b*m) = s.p i + N) (hr : ∀ i : ℤ, r.p (i+b*m) = r.p i + N)
      {c : ℝ} (q : c ∈ Set.Icc c₀ c₁),
      CellEstimates (s.regular hb hs) (r.regular hb hr) (h₀.trans_le q.1)
        (compact_parameters h₀ q 0).aspect γ C := by
  have p := h₀.trans_le h₁
  obtain ⟨α,w,u⟩ := boundary_rate (show 0 < 3/c₀+c₁ by positivity)
  refine ⟨α/2,_,half_pos w.pos,cellNormCost_nonneg w.positive α,?_⟩
  intro m N b n _ _ s r hb hs hr c q T _ x
  exact ⟨assigned_posSemidef ..,cell_norm _ _ _ _ w u (pattern_mass s hb hs) (pattern_mass r hb hr) x⟩

end KSVacuum.Uneven.Slab.Elliptic
