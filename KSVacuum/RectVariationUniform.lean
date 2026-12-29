import KSVacuum.RectVariationChange

/-!
# Uniform Lipschitz majorants in the parent coordinates for the full rooted sum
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
  {d : ℕ} {α C J R : ℝ} {A : Coefficient d}
  (q : Bounds w (r+1) C)
  {u : P.Scalar → ℝ} (b : Curvature V (w.parent/2)) (h : ‖u‖ ≤ w.core)
  (g : ‖X‖ ≤ w.parentRadius)
  (s : Controlled A α J) (p : 0 < α) (c : 0 ≤ J)
variable (g' : ‖Y‖ ≤ w.parentRadius) (j : Fin r → P.Scalar) (i : Fin r)

structure Stable (w : Window k) (r : ℕ) (α B : ℝ)
    (F : (Edge n m l → GroupQ) → (P.Scalar → ℝ) → ℝ) : Prop where
  nonneg : 0 ≤ B
  smooth : ∀ {V u}, Curvature V w.parent → ‖u‖ ≤ w.core → ContDiffAt ℝ r (F V) u
  change : ∀ {V u X Y}, Curvature V (w.parent/2) → ‖u‖ ≤ w.core →
    ‖X‖ ≤ w.parentRadius → ‖Y‖ ≤ w.parentRadius → ∀ j : Fin r → P.Scalar,
    |entry (F (shiftedParent V X)) u j - entry (F (shiftedParent V Y)) u j| ≤
      B * Real.exp (-(4*α)*diameter P.scalarGrid j) * ‖X-Y‖

include q s p c in
theorem term_stable [NeZero r] :
    P.Stable w r α (termCost k (r+1) d α C J)
      (fun V y => term A (P.fields w V (P.bundle y))) := by
  have l₁ : 0 ≤ rootCost k (r+1) d α C J := rootCost_nonneg c
  have h₀ := P.term_decay (jetBound w r) s p c
  have z := P.term_decay q s p c
  refine ⟨z.nonneg,h₀.smooth,?_⟩
  intro V u X Y b h g g' j
  have e (Z) (t : ‖Z‖ ≤ w.parentRadius) :
      entry (fun y => term A (P.fields w (shiftedParent V Z) (P.bundle y))) u j =
        ∑ x, entry (P.rootAction w A (shiftedParent V Z) x) u j :=
    entry_total j (fun x => P.root_smooth x w (jetBound w r) (shifted_ok w b t) h s p c)
  rw [e X g,e Y g',← sum_sub_distrib]
  let B := rootCost k (r+1) d α C J * Real.exp (-(4*α)*diameter P.scalarGrid j) * ‖X-Y‖
  refine le_trans (sum_entries (B := B) (by unfold B; positivity) (P.root_sum p (j 0))
    (fun x => P.parent_weight w x q b h g s p c g' j 0)) ?_
  unfold B
  unfold termCost
  exact le_of_eq (by ring)

end KSVacuum.Haar.Forest.Rect.Mesh
