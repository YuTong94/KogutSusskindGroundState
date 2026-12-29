import KSVacuum.RectHessianWeights

/-!
# A volume-independent estimate for every positive-order derivative of an extensive term
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas
variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (x : Vert N M T) (v : Vert n m l)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
open Hessian Cube.Matrix Finset
open TreeChart TreeChart.Series Hessian.Coordinates Atlas.ArrayChart Metric Jets
variable {w : Window k} {α C J R B β : ℝ}
  {V W : Edge n m l → GroupQ} {u : P.Scalar → ℝ}
  {F H : (Edge n m l → GroupQ) → (P.Scalar → ℝ) → ℝ}

structure Decays (w : Window k) (r : ℕ) (α B : ℝ)
    (F : (Edge n m l → GroupQ) → (P.Scalar → ℝ) → ℝ) : Prop where
  nonneg : 0 ≤ B
  smooth : ∀ {V u}, Curvature V w.parent → ‖u‖ ≤ w.core → ContDiffAt ℝ r (F V) u
  bound : ∀ {V u}, Curvature V w.parent → ‖u‖ ≤ w.core → ∀ j : Fin r → P.Scalar,
    |entry (F V) u j| ≤ B * Real.exp (-(4*α)*diameter P.scalarGrid j)
  exterior : ∀ {V W u}, Curvature V w.parent → Curvature W w.parent → ‖u‖ ≤ w.core →
    ∀ (j : Fin r → P.Scalar) (i : Fin r) (L : ℕ), Agree (P.location (j i)) L V W →
    |entry (F V) u j - entry (F W) u j| ≤ 2 * B * Real.exp (-(4*α)*diameter P.scalarGrid j - α*L)

theorem sum_entries {A : Type} [Fintype A] {D : A → ℝ} {f : A → ℝ} (s : 0 ≤ B)
    (c : ∑ i, D i ≤ R) (h : ∀ i, |f i| ≤ B * D i) : |∑ i, f i| ≤ B * R :=
  (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ => h i)).trans
    ((mul_sum _ _ _).ge.trans (mul_le_mul_of_nonneg_left c s)))

def termCost (k r d : ℕ) (α C J : ℝ) := rootCost k r d α C J * cellCost k α

theorem term_decay [NeZero r] {d : ℕ} {A : Coefficient d} (q : Bounds w r C)
    (s : Controlled A α J) (p : 0 < α) (c : 0 ≤ J) :
    P.Decays w r α (termCost k r d α C J)
      (fun V y => term A (P.fields w V (P.bundle y))) := by
  have pos : 0 ≤ rootCost k r d α C J := rootCost_nonneg c
  have e (V : Edge n m l → GroupQ) (u : P.Scalar → ℝ) (b : Curvature V w.parent)
      (h : ‖u‖ ≤ w.core) (j : Fin r → P.Scalar) :
      entry (fun y => term A (P.fields w V (P.bundle y))) u j =
        ∑ x, entry (P.rootAction w A V x) u j :=
    entry_total j (fun x => P.root_smooth x w q b h s p c)
  refine ⟨mul_nonneg pos (mul_nonneg (by positivity) (price_nonneg (by norm_num) (by positivity) _)),
    ?_,?_,?_⟩
  · intro V u b h
    exact ContDiffAt.sum (f := P.rootAction w A V)
      (fun x _ => P.root_smooth x w q b h s p c)
  · intro V u b h j
    rw [e V u b h j,termCost,mul_right_comm]
    exact sum_entries (by positivity) (P.root_sum p (j 0))
      (fun x => P.labeled_weight x w q b h s p c j 0)
  intro V W u b b' h j i L t
  rw [e V u b h j,e W u b' h j,← sum_sub_distrib,termCost,← mul_assoc,mul_right_comm]
  exact sum_entries (by positivity) (P.root_sum p (j i))
    (fun x => P.exterior_weight x w q b h s p c j i L b' t)

end KSVacuum.Haar.Forest.Rect.Mesh
