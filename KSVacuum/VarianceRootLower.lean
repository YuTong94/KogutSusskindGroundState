import KSVacuum.VarianceRootLabel

/-!
# Recovery of the lower coefficients from child, star, and free-link roots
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

abbrev RawRoot := Vert N M T ⊕ P.Star ⊕ P.Residual

def interactionRoot (w : Window k) (G : Entries) (V : Edge n m l → GroupQ) (j : ℕ)
    (x : Vert N M T) (u : P.Scalar → ℝ) :=
  ∑ d ∈ Icc 2 (10-2*j), P.rootAction w (G j d) V x u

def rawTerm (w : Window k) (G : Entries) (V : Edge n m l → GroupQ) : P.RawRoot → Fields P.Scalar :=
  Sum.elim (fun x i => if i ≤ 3 then P.interactionRoot w G V (i+1) x else fun _ => 0)
    (fun t i => if i = 0 then fun y => (-1) * P.haarRoot w V t y else fun _ => 0)

def rawCell : P.RawRoot → Vert n m l :=
  Sum.elim P.parentCell P.haarCell

def rawLabel (a : P.RawRoot) : P.Scalar := P.representative (P.rawCell a)

theorem interaction_total (G : Entries) (V : Edge n m l → GroupQ) (w : Window k) (j : ℕ)
    (u : P.Scalar → ℝ) :
    ∑ x, P.interactionRoot w G V j x u = P.interaction G V w j u := by
  unfold interactionRoot
  rw [sum_comm]
  rfl

include b h in
theorem raw_total (G : Entries) (i : ℕ) :
    ∑ t, P.rawTerm w G V t i u = P.lowerTerms G V w i u := by
  rw [Fintype.sum_sum_type]
  by_cases hi : i = 0
  · subst i
    have a : P.logVolume w V u = P.logJac V w u := rfl
    simp only [rawTerm,Sum.elim_inl,Sum.elim_inr,lowerTerms,ite_true,Nat.zero_le,
      P.interaction_total]
    rw [← mul_sum,P.haar_sum b h,a,neg_one_mul,sub_eq_add_neg]
  by_cases l : i ≤ 3
  · simp only [rawTerm,Sum.elim_inl,Sum.elim_inr,lowerTerms,ite_eq_right hi,ite_eq_left l,
      sum_const_zero,add_zero,P.interaction_total]
  simp only [rawTerm,Sum.elim_inl,Sum.elim_inr,lowerTerms,ite_eq_right hi,ite_eq_right l,
    sum_const_zero,add_zero]

end KSVacuum.Haar.Forest.Rect.Mesh
