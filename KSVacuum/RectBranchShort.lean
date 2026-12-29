import KSVacuum.RectBranchList

/-!
# Joint derivatives of sums of finite-range density terms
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

def inParentChart (V : Edge n m l → GroupQ)
    (F : (Edge n m l → GroupQ) → (P.Scalar → ℝ) → ℝ) (t : P.Joint) :=
  F (shiftedParent V t.1) t.2

include p in
theorem force_short {S : Type} [Fintype S] {loc : S → Vert n m l}
    {U : S → (Edge n m l → GroupQ) → (P.Scalar → ℝ) → ℝ}
    (y : ∀ j, P.Short (loc j) w (r+1) C (U j))
    (t : ∀ j, ContDiffAt ℝ (↑(r+1 : ℕ)) (P.inParentChart V (U j)) (X,u))
    (e : ∀ j, ‖iteratedFDeriv ℝ (r+1) (P.inParentChart V (U j)) (X,u)‖ ≤ C)
    (m₀ : 0 ≤ C) (r₀ : 0 ≤ R)
    (v : ∀ i, ∑ j, Real.exp (-α*P.siteDist (loc j) i) ≤ R) :
    ForceCost r (∑ j, P.inParentChart V (U j)) (X,u) (shortCost α C R) := by
  refine ⟨?_,by unfold shortCost; positivity,fun i => ?_⟩
  · simpa only [← Finset.sum_apply] using ContDiffAt.sum (s := univ) (fun j _ => t j)
  rw [tagged_sum i univ (fun j _ => t j)]
  refine (norm_sum_le _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (v i) (show 0 ≤ C * Real.exp (96*α) by positivity)))
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  by_cases h : 4 < P.siteDist (loc j) i
  · have z : ∀ (a : Edge n m l → Color) (x y : P.Scalar → ℝ),
        (∀ k, k ≠ i → x k = y k) →
        P.inParentChart V (U j) (a,x) = P.inParentChart V (U j) (a,y) := by
      intro a x z hx
      apply (y j).local_eq (fun _ _ => rfl)
      intro f hf
      funext m
      apply hx (f,m)
      rintro rfl
      exact h.not_ge ((torus_iff _ _).mpr hf)
    rw [tagged_zero i (t j) z,norm_zero]
    positivity
  · rw [mul_assoc,← Real.exp_add]
    refine ((tagged_bound i (t j)).trans (e j)).trans (le_mul_of_one_le_right m₀
      (Real.one_le_exp ?_))
    have d : (P.siteDist (loc j) i : ℝ) ≤ 4 := by exact_mod_cast le_of_not_gt h
    nlinarith

end KSVacuum.Haar.Forest.Rect.Mesh
