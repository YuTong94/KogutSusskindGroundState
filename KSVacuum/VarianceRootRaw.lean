import KSVacuum.VarianceRootLower
import KSVacuum.VarianceRootSpatial

/-!
# Uniform derivative estimates for every original interaction root through order eight
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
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
  (b : Curvature V w.parent) (h : ‖u‖ ≤ w.core) (q : Bounds w r C) (p : 0 < α)
open Perturbed.Variance
variable {G : Entries} {A : ℝ} (s₀ : Series.Admissible G α A)

def interactionPrice (w : Window k) (α A : ℝ) (i : ℕ) :=
  ∑ d ∈ Icc 2 (10-2*(i+1)), boundedOrders (actionPrice w d α A) 8

def rawPrice (w : Window k) (α A : ℝ) :=
  boundedOrders (interactionPrice w α A) 3 + boundedOrders (densityPrice w α) 8

theorem rawPrice_nonneg (w : Window k) (α A : ℝ) : 0 ≤ rawPrice w α A :=
  add_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _)

theorem labeled_total {v : P.Scalar} {S : Finset ℕ} {F : ℕ → (P.Scalar → ℝ) → ℝ}
    {Y : ℕ → ℝ} (a : ∀ d ∈ S, Test u 8 (attenuate P.scalarGrid α v) (Y d) (F d)) :
    Test u 8 (attenuate P.scalarGrid α v) (∑ d ∈ S, Y d) (fun z => ∑ d ∈ S, F d z) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact Test.constant (by simp) (fun _ => (exp_pos _).le)
  | @insert j S e ih =>
    have q := ih fun k hk => a k (mem_insert_of_mem hk)
    simp only [sum_insert e]
    exact (a j (mem_insert_self ..)).add q

include b h p s₀

theorem interaction_test {i : ℕ} (hi : i ≤ 3) :
    Test u 8 (attenuate P.scalarGrid (16*α) (P.representative (P.parentCell x)))
      (interactionPrice w α A i) (P.interactionRoot w G V (i+1) x) := by
  apply P.labeled_total (S := Icc 2 (10-2*(i+1)))
    (Y := fun d => boundedOrders (actionPrice w d α A) 8)
    (F := fun d => P.rootAction w (G (i+1) d) V x)
  intro d hd
  rw [mem_Icc] at hd
  have a := s₀ (i+1) d (by unfold Local.Listed; omega) (by simp)
  exact P.action_test x b h p a 8

theorem raw_test (a : P.RawRoot) (i : ℕ) :
    Test u 8 (attenuate P.scalarGrid (16*α) (P.rawLabel a))
      (rawPrice w α A) (P.rawTerm w G V a i) := by
  have q := rawPrice_nonneg w α A
  cases a with
  | inl x =>
    simp only [rawTerm,Sum.elim_inl]
    split
    · rename_i e
      exact (P.interaction_test x b h p s₀ e).weaken le_rfl le_rfl
        ((order_le e (interactionPrice w α A)).trans
          (le_add_of_nonneg_right (sum_nonneg fun _ _ => abs_nonneg _)))
    exact Test.constant (by rwa [abs_zero]) (fun _ => (exp_pos _).le)
  | inr a =>
    simp only [rawTerm,Sum.elim_inr]
    split
    · have l := (P.density_test b h p 8 a).scale (-1)
      rw [abs_neg,abs_one,one_mul] at l
      exact l.weaken le_rfl le_rfl
        (le_add_of_nonneg_left (sum_nonneg fun _ _ => abs_nonneg _))
    exact Test.constant (by rwa [abs_zero]) (fun _ => (exp_pos _).le)

end KSVacuum.Haar.Forest.Rect.Mesh
