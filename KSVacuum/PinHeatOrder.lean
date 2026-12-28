import KSVacuum.PinFormOrder

/-!
# Pointwise comparison with the bare heat kernel

The statement includes gauge projection and holds almost everywhere
in both endpoints with respect to product Haar probability.
-/

noncomputable section
open MeasureTheory Filter Topology Real Set
open scoped InnerProductSpace
namespace KSVacuum.Transfer.Expansion
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  [MeasureTheory.IsSeparable μ] (e k : Expansion μ) {a b : ℝ}

theorem row_order (h : ∀ {f g : Space μ}, 0 ≤ f → 0 ≤ g →
    a*⟪e.op f,g⟫_ℝ ≤ b*⟪k.op f,g⟫_ℝ) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, a*e.row x y ≤ b*k.row x y := by
  have int (u : Expansion μ) (c : ℝ) (A : Set Ω) (hA : MeasurableSet A) :
      Integrable (fun x => ∫ y in A, c*u.row x y ∂μ) μ := by
    simp_rw [integral_const_mul]
    exact (((Lp.memLp _).integrable (by norm_num)).congr (u.mark_action hA)).const_mul _
  refine rectangle_ae (f := fun x y => a * e.row x y) (g := fun x y => b * k.row x y)
    (fun x => ((Lp.memLp (e.row x)).integrable (by norm_num)).const_mul a)
    (fun x => ((Lp.memLp (k.row x)).integrable (by norm_num)).const_mul b)
    (int e a) (int k b) ?_
  intro A B ha hb
  have r (u : Expansion μ) (c : ℝ) : (∫ x in A, ∫ y in B, c*u.row x y ∂μ ∂μ) =
      c*⟪u.op (mark μ hb),mark μ ha⟫_ℝ := by
    rw [u.rectangle ha hb]
    simp_rw [integral_const_mul]
  rw [r e a,r k b]
  exact h (mark_pos hb) (mark_pos ha)

end KSVacuum.Transfer.Expansion
namespace KSVacuum.Physical.Problem
open Haar Transfer
variable {N m : ℕ} (p : Problem N m) {t : ℝ}

def kernel (ht : 0 < t) := (p.heatExpansion ht 0).row

theorem kernel_pos (ht : 0 < t) : ∀ᵐ U ∂law N, ∀ᵐ V ∂law N, 0 ≤ p.kernel ht U V :=
  (p.heat_rows_positive ht 0).mono fun _ h => (Lp.coeFn_nonneg _).mpr h

theorem unshift (ht : 0 < t) (a : ℝ) (v w : RealSpace N) :
    ⟪(p.heatExpansion ht a).op v,w⟫_ℝ = exp (t*a) * ⟪(p.heatExpansion ht 0).op v,w⟫_ℝ := by
  rw [p.heat_pair,p.heat_pair ht 0,mul_zero,exp_zero,one_mul]

theorem kernel_bounds (ht : 0 < t) :
    ∀ᵐ U ∂law N, ∀ᵐ V ∂law N, p.kernel ht U V ∈
      Icc (exp (-t*p.shift) * p.bare.kernel ht U V) (p.bare.kernel ht U V) := by
  have l := Expansion.row_order (p.bare.heatExpansion ht 0) (p.heatExpansion ht 0)
    (a := exp (-t*p.shift)) (b := 1) (fun hf hg => by
      have k := p.semigroup_order p.order_shift ht le_rfl p.shift_nonneg hg hf
      rw [neg_zero,p.bare.unshift ht (-p.shift),mul_neg,← neg_mul] at k
      rwa [one_mul])
  have u := Expansion.row_order (p.heatExpansion ht 0) (p.bare.heatExpansion ht 0)
    (a := 1) (b := 1) (fun hf hg => by
      simpa only [neg_zero,one_mul] using
        p.bare.semigroup_order p.order_bare ht le_rfl le_rfl hg hf)
  filter_upwards [l,u] with U a b
  filter_upwards [a,b] with V x y
  simp only [one_mul] at x y
  exact ⟨x,y⟩

theorem shift_row (ht : 0 < t) (a : ℝ) :
    ∀ᵐ U ∂law N, ∀ᵐ V ∂law N,
      (p.heatExpansion ht a).row U V = exp (t*a) * p.kernel ht U V := by
  have l := Expansion.row_order (p.heatExpansion ht 0) (p.heatExpansion ht a)
    (a := exp (t*a)) (b := 1) (fun {_ _} _ _ => by rw [one_mul,p.unshift ht a])
  have u := Expansion.row_order (p.heatExpansion ht a) (p.heatExpansion ht 0)
    (a := 1) (b := exp (t*a)) (fun {_ _} _ _ => by rw [one_mul,p.unshift ht a])
  filter_upwards [l,u] with U b c
  filter_upwards [b,c] with V x y
  simp only [one_mul] at x y
  exact le_antisymm y x

end KSVacuum.Physical.Problem
