import KSVacuum.Hodge

/-!
# Variance estimates in the two coordinates

Control the constant part of a link component by one pinned winding
plus the transverse gradient energy. The proof uses the exact row
average formula through every scale, with no assumption on Fourier weights.
-/

noncomputable section
namespace KSVacuum
namespace Hodge

variable {N M : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : Site → E} {A : Cochain E}

def slice (f : Site → E) (i : Axis) (j k : ℤ) := f (point i j k)

def rowTotal (N : ℕ) (f : Site → E) (i : Axis) (j : ℤ) := Cycle.sum N (slice f i j)

omit [InnerProductSpace ℝ E] [NormedAddCommGroup E] in
theorem slice_periodic (h : Periodic N f) (i : Axis) (j : ℤ) :
    Function.Periodic (slice f i j) (N:ℤ) := by
  intro k
  rw [slice, ← move_point, h]
  rfl

omit [InnerProductSpace ℝ E] in
theorem rowTotal_periodic (h : Periodic N f) (i : Axis) :
    Function.Periodic (rowTotal N f i) (N:ℤ) := by
  intro j
  simp only [rowTotal, Cycle.sum, slice, ← move_point_other, h _ i.other]

omit [InnerProductSpace ℝ E] in
theorem rowTotal_eq (N : ℕ) (A : Cochain E) (i : Axis) :
    rowTotal N (component A i) i = Linear.row N A i := by
  funext j
  rw [rowTotal, Cycle.sum_range, Linear.row, Linear.segment_sum]
  rfl

omit [InnerProductSpace ℝ E] in
theorem mass_slices (N : ℕ) (f : Site → E) (i : Axis) :
    mass N f = ∑ j : Fin N, Cycle.mass N (slice f i j.val) := by
  rw [mass, siteSum_rows N _ i]
  rfl

omit [InnerProductSpace ℝ E] in
theorem mass_longitudinal (N : ℕ) (f : Site → E) (i : Axis) :
    mass N (fwd i f) = ∑ j : Fin N, Cycle.dirichlet N (slice f i j.val) := by
  rw [mass_slices N _ i]
  simp only [Cycle.mass, Cycle.dirichlet, Cycle.diff, slice, fwd, move_point]

omit [InnerProductSpace ℝ E] in
theorem transverse_bound (N : ℕ) (f : Site → E) (i : Axis) :
    Cycle.dirichlet N (rowTotal N f i) ≤ N * mass N (fwd i.other f) := by
  rw [mass_slices N _ i, Cycle.dirichlet, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have e (k : ℤ) :
      Cycle.diff (rowTotal N f i) k = ∑ a : Fin N, fwd i.other f (point i k a.val) := by
    simp only [Cycle.diff, rowTotal, Cycle.sum, slice, fwd, move_point_other,
      Finset.sum_sub_distrib]
  rw [e]
  simpa only [Finset.card_univ, Fintype.card_fin, Cycle.mass, slice] using
    sq_norm_sum_le Finset.univ (fun k : Fin N => fwd i.other f (point i j.val k.val))

theorem slice_bound (hn : 0 < N) (h : Periodic N f) (i : Axis) (j : ℤ) :
    Cycle.mass N (slice f i j) ≤
      (N:ℝ)⁻¹ * ‖rowTotal N f i j‖^2 + (N:ℝ)^2/12 * Cycle.dirichlet N (slice f i j) := by
  have hp : (0:ℝ) < N := by exact_mod_cast hn
  refine (Cycle.poincare hn (slice_periodic h i j)).trans ?_
  rw [Cycle.mean, norm_smul_of_nonneg (by positivity), rowTotal]
  apply add_le_add_left
  field_simp
  exact le_rfl

theorem strip_variance (hn : 0 < N) (h : Periodic N f) (i : Axis) :
    mass N f ≤ (N:ℝ)⁻¹ * Cycle.mass N (rowTotal N f i) +
      (N:ℝ)^2/12 * mass N (fwd i f) := by
  rw [mass_slices N f i, mass_longitudinal N f i, Cycle.mass, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun _ _ => slice_bound hn h i _)

theorem square_variance (hn : 0 < N) (h : Periodic N f) (i : Axis) :
    mass N f ≤ ‖Cycle.mean N (rowTotal N f i)‖^2 + (N:ℝ)^2/12 * gradientEnergy N f := by
  have hp : (0:ℝ) < N := by exact_mod_cast hn
  have ht := Cycle.poincare hn (rowTotal_periodic h i)
  have h1 := ht.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (transverse_bound N f i) (by positivity : 0 ≤ (N:ℝ)^2/12)))
  have h2 : (N:ℝ)⁻¹ * Cycle.mass N (rowTotal N f i) ≤
      ‖Cycle.mean N (rowTotal N f i)‖^2 + (N:ℝ)^2/12 * mass N (fwd i.other f) := by
    rw [inv_mul_le_iff₀ hp]
    exact h1.trans_eq (by ring)
  refine (strip_variance hn h i).trans ((add_le_add h2 le_rfl).trans_eq ?_)
  cases i <;> simp only [gradientEnergy, Axis.other] <;> ring

theorem row_deviation (hn : 0 < N) (h : Periodic N f) (i : Axis) (j : ℤ) :
    ‖rowTotal N f i j - Cycle.mean N (rowTotal N f i)‖^2 ≤
      (N:ℝ)^2/12 * mass N (fwd i.other f) := by
  apply (Cycle.pointwise hn (rowTotal_periodic h i) j).trans
  exact (mul_le_mul_of_nonneg_left (transverse_bound N f i)
    (by positivity : 0 ≤ (N:ℝ)/12)).trans_eq (by ring)

theorem mean_sq_le {ι : Type*} [Fintype ι] [Nonempty ι] {F : ι → E} {z : E} {C : ℝ}
    (h : ∀ a, ‖F a - z‖^2 ≤ C) : ‖avg F - z‖^2 ≤ C := by
  have hc : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have e := avg_energy (fun i => F i - z)
  rw [avg_sub, avg_const] at e
  apply le_of_mul_le_mul_left _ hc
  apply e.trans
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

theorem pin_preserves_ball (r : Plan N M) (ha : Periodic N A) {i : Axis} {z : E} {C : ℝ}
    (h : ∀ j, ‖Linear.row N A i j - z‖^2 ≤ C) :
    ‖Linear.B r A i - z‖^2 ≤ C := by
  induction r generalizing A with
  | done =>
    have e := h 0
    simpa [Linear.row, transverse, Linear.B, Linear.reduce] using e
  | step s tail ih =>
    have : NeZero s.pitch := ⟨s.pitch_pos.ne'⟩
    apply ih (Linear.block_periodic s ha)
    intro j
    rw [Linear.row_block s ha]
    exact mean_sq_le (fun _ => h _)

theorem B_deviation (r : Plan N M) (hn : 0 < N) (h : Periodic N A) (i : Axis) :
    ‖Linear.B r A i - Cycle.mean N (rowTotal N (component A i) i)‖^2 ≤
      (N:ℝ)^2/12 * mass N (fwd i.other (component A i)) := by
  apply pin_preserves_ball r h
  rw [← rowTotal_eq]
  exact row_deviation hn (periodic_component h i) i

end Hodge
end KSVacuum
