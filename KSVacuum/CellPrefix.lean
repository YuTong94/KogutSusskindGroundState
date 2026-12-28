import KSVacuum.RegressionIntegral

/-!
# Prefixes of the digitized Gaussian

Unused slots carry a default good digit. Values outside the grid are
flagged and no width restriction applies to those cells.
-/

noncomputable section
open ProbabilityTheory MeasureTheory Finset
open scoped InnerProductSpace NNReal
namespace KSVacuum.Initialization

variable {ι β : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace β]

structure Cells (β : Type) [MeasurableSpace β] (w : ℝ) where
  digit : ℝ → β
  label : Measurable digit
  centre : β → ℝ
  ok : β → Prop
  blank : β
  base : ok blank
  width : 0 ≤ w
  close : ∀ x, ok (digit x) → |x - centre (digit x)| ≤ w

def previous (s : Finset ι) : Submodule ℝ (EuclideanSpace ℝ ι) where
  carrier := {x | ∀ j ∉ s, x j = 0}
  add_mem' := by
    intro x y hx hy j hj
    simp [hx j hj,hy j hj]
  smul_mem' := by
    intro a x hx j hj
    simp [hx j hj]
  zero_mem' := by simp

omit [DecidableEq ι] in
theorem next_perp {i : ι} {s : Finset ι} (hi : i ∉ s) :
    EuclideanSpace.basisFun ι ℝ i ∈ (previous s)ᗮ := by
  rw [Submodule.mem_orthogonal']
  intro u hu
  rw [EuclideanSpace.basisFun_inner]
  exact hu i hi

theorem prev_proj {i : ι} {s : Finset ι} (hi : i ∈ s) (x : EuclideanSpace ℝ ι) :
    ((previous s).orthogonalProjectionOnto x).val i = x i := by
  have t : EuclideanSpace.basisFun ι ℝ i ∈ previous s := by
    intro j hj
    have hn : j ≠ i := by rintro rfl; contradiction
    simp [hn]
  have q := Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left
    (K := previous s) ⟨_,t⟩ x
  change ⟪EuclideanSpace.basisFun ι ℝ i,((previous s).orthogonalProjectionOnto x).val⟫_ℝ =
    ⟪EuclideanSpace.basisFun ι ℝ i,x⟫_ℝ at q
  simpa only [EuclideanSpace.basisFun_inner] using q

namespace Cells
variable {w : ℝ} (c : Cells β w)

def good (p : ι → β) := ∀ i, c.ok (p i)

def read (s : Finset ι) (x : EuclideanSpace ℝ ι) : ι → β :=
  fun i => if i ∈ s then c.digit (x i) else c.blank

omit [Fintype ι] in
theorem measurable_read (s : Finset ι) : Measurable (c.read s) := by
  apply Measurable.of_eval
  intro i
  unfold read
  by_cases h : i ∈ s
  · simp only [ite_eq_left h]
    exact c.label.comp (by fun_prop : Measurable (fun x : EuclideanSpace ℝ ι => x i))
  simp only [ite_eq_right h]
  exact measurable_const

theorem read_proj (s : Finset ι) (x : EuclideanSpace ℝ ι) :
    c.read s ((previous s).orthogonalProjectionOnto x).val = c.read s x := by
  ext i
  by_cases h : i ∈ s
  · simp only [read,ite_eq_left h,prev_proj h]
  · simp only [read,ite_eq_right h]

omit [Fintype ι] in
theorem read_insert (s : Finset ι) (x : EuclideanSpace ℝ ι) (i : ι) :
    c.read (insert i s) x = Function.update (c.read s x) i (c.digit (x i)) := by
  ext j
  by_cases h : j = i <;> simp [read,h,Function.update]

def decoded (s : Finset ι) (p : ι → β) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun j => if j ∈ s then c.centre (p j) else 0)

theorem decoded_close (s : Finset ι) (x : EuclideanSpace ℝ ι) (hg : c.good (c.read s x)) :
    ‖((previous s).orthogonalProjectionOnto x).val - c.decoded s (c.read s x)‖ ≤
      Real.sqrt (Fintype.card ι) * w := by
  have hw := c.width
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.norm_sq_eq,mul_pow,Real.sq_sqrt (by positivity)]
  apply (sum_le_card_nsmul _ _ (w^2) ?_).trans_eq
  · simp
  intro j _
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [Real.norm_eq_abs,PiLp.sub_apply]
  by_cases h : j ∈ s
  · have h' := hg j
    simp only [read,ite_eq_left h] at h'
    rw [prev_proj h]
    simpa [decoded,read,h] using c.close (x j) h'
  · have t : ((previous s).orthogonalProjectionOnto x).val j = 0 :=
      ((previous s).orthogonalProjectionOnto x).property j h
    rw [t]
    simpa [decoded,h] using hw

end Cells
end KSVacuum.Initialization
