import KSVacuum.RectBranchTerm

/-!
# The full classical list and all positive-order correction terms
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas TreeChart TreeChart.Series Hessian Hessian.Coordinates Jets Metric Finset
variable {k n m l r N M T : ℕ}
  {V W : Edge n m l → GroupQ} {X Y : Edge n m l → Color}
  (w : Window k) {ε δ : ℝ}
variable (P : Mesh k N M T n m l) (x : Vert N M T)
  [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
  {d : ℕ} {α C J R : ℝ}
  (q : Bounds w (r+1) C)
  {u : P.Scalar → ℝ} (b : Curvature V (w.parent/2)) (h : ‖u‖ ≤ w.core)
  (g : ‖X‖ ≤ w.parentRadius)

open ArrayChart Uneven.Slab.Elliptic.Exhaustion.Energy.Flow
variable {g₀ f : Uneven.AxisMap d} {c γ K σ z A₀ : ℝ}
  {D : Responses g₀ f c} {H : Entries} (s : Series.Admissible H α A₀) (p : 0 < α)
  (a : Assignment D γ J K) (lγ : 0 < γ)

include q b h g s p

theorem force_higher_terms :
    ForceCost r (∑ i ∈ Icc 3 10, P.jointTerm w (H 0 i) V) (X,u)
      (higherCost k (r+1) α C A₀) := by
  apply ForceCost.sum (Icc 3 10) (D := fun i => termCost k (r+1) i α C A₀)
  intro i hi
  obtain ⟨x,y⟩ := mem_Icc.mp hi
  have t := s 0 i (by unfold Local.Listed; omega) (by simp; omega)
  exact P.force_term w q b h g t p (tensor_nonneg t)

include a lγ in
theorem force_classical (hσ : |σ| ≤ 1) :
    ForceCost r (Function.uncurry (fun Y => P.classical w D H σ (shiftedParent V Y))) (X,u)
      (classicalCost k (r+1) α C A₀ γ J) := by
  have t := tensor_bound a lγ
  have y := P.force_higher_terms w q b h g s p
  have e : Function.uncurry (fun Y => P.classical w D H σ (shiftedParent V Y)) =
      P.jointTerm w (tensor D) V + σ • ∑ i ∈ Icc 3 10, P.jointTerm w (H 0 i) V := by
    funext z
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,jointTerm_apply,
      tensor_term a lγ]
    rfl
  rw [e]
  exact (P.force_term w q b h g t lγ (tensor_nonneg t)).add
    ((y.scale σ).mono (mul_le_of_le_one_left y.nonneg hσ))

theorem force_corrections (hz : |z| ≤ 1) :
    ForceCost r (fun y : P.Joint =>
      corrections H z (P.fields w (shiftedParent V y.1) (P.bundle y.2))) (X,u)
      (correctionCost k (r+1) α C A₀) := by
  have e : (fun y : P.Joint => corrections H z (P.fields w (shiftedParent V y.1) (P.bundle y.2))) =
      ∑ t ∈ Icc 1 4, z^(t-1) • ∑ i ∈ Icc 2 (10-2*t), P.jointTerm w (H t i) V := by
    funext y
    simp only [corrections,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,jointTerm_apply]
  rw [e]
  apply ForceCost.sum (Icc 1 4)
    (D := fun t => ∑ i ∈ Icc 2 (10-2*t), termCost k (r+1) i α C A₀)
  intro t ht
  obtain ⟨x,y⟩ := mem_Icc.mp ht
  have e₀ := ForceCost.sum (r := r) (z := (X,u)) (Icc 2 (10-2*t))
    (D := fun i => termCost k (r+1) i α C A₀)
    (H := fun i => P.jointTerm w (H t i) V) (by
      intro i hi
      obtain ⟨e,f⟩ := mem_Icc.mp hi
      have z₀ := s t i (by unfold Local.Listed; omega) (by simp; omega)
      exact P.force_term w q b h g z₀ p (tensor_nonneg z₀))
  refine (e₀.scale (z^(t-1))).mono (mul_le_of_le_one_left e₀.nonneg ?_)
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) hz

end KSVacuum.Haar.Forest.Rect.Mesh
