import KSVacuum.RectBulkExtensive
import KSVacuum.MorseInputs

/-!
# Locality and exterior estimates for each interaction order of the untransformed action
-/

noncomputable section
open Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace ENNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas
variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (x : Vert N M T) (v : Vert n m l)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
open Hessian Cube.Matrix Finset
open StarBlock Atlas.ArrayChart
variable (H : Vert n m l → GroupQ) (V : Edge n m l → GroupQ) (U : Edge N M T → GroupQ)
  (s : P.Star) (a : P.Slot) (e : P.Residual) (j : Fin 6)
  (w : Window k) (y : P.Residual → Color)
open TreeChart TreeChart.Series Hessian.Coordinates Metric
open Uneven.Slab.Elliptic.Exhaustion.Energy.Flow
variable {d : ℕ} {g f : Uneven.AxisMap d} {c α γ J K σ A : ℝ}
  {D : Responses g f c} {G : Entries} (s₀ : Series.Admissible G α A) (p : 0 < α)
  (a₀ : Assignment D γ J K) (lγ : 0 < γ) (t : ClassicalSymmetry G) (b : Curvature V w.parent)
  (u : P.Scalar → ℝ)
variable (hσ : |σ| ≤ 1) {L R ε : ℝ}
  (T₀ : P.Scalar → Vert n m l → GroupQ) (e₀ : 0 ≤ ε)
variable {B β z E : ℝ} {X Y : ℕ} (q₁ : g.Repeats N X) (q₂ : f.Repeats M Y)
  (grid : CompleteGrid g f c B β) (hc : 0 < c)
  (cells : Assignment D γ J (8192*B)) (bB : 0 < B)
variable {δ : ℝ} (b₀ : Curvature V δ) (i : P.Scalar)
variable (size : FitsWindow n m l (depthAt w α A γ J B))
  (small : δ ≤ curvatureLimit w α A γ J B)

attribute [local irreducible] totalCost supplementCost forceLimit tolerance
open Real
open Perturbed.Variance
open Jets
variable {ε C C₀ D₀ : ℝ}

def orderCost (k r j : ℕ) (α A C : ℝ) :=
  ∑ i ∈ Icc 2 (10-2*j), termCost k r i α C A

include s₀ p in
theorem interaction_decay [NeZero r] (h : Bounds w r C) {j : ℕ} (hj : j ∈ Icc 1 4) :
    P.Decays w r α (orderCost k r j α A C) (fun V => P.interaction G V w j) := by
  apply Decays.sum (Icc 2 (10-2*j))
    (D := fun i => termCost k r i α C A)
    (U := fun i V u => Series.term (G j i) (P.fields w V (P.bundle u)))
  intro i hi
  rw [mem_Icc] at hj hi
  have a := s₀ j i (by unfold Local.Listed; omega) (by simp; omega)
  exact P.term_decay h a p (tensor_nonneg a)

include s₀ p in
theorem first_decay [NeZero r] (h : Bounds w r C) :
    P.Decays w r α (orderCost k r 1 α A C + volumeCost k r α C)
      (fun V => P.lowerTerms G V w 0) := by
  have e : (fun V => P.lowerTerms G V w 0) =
      fun V u => P.interaction G V w 1 u + (-1)*P.logVolume w V u := by
    funext V u
    simp [lowerTerms,logJac,logVolume,sub_eq_add_neg]
  rw [e]
  have a := (P.interaction_decay w s₀ p h (by decide : 1 ∈ Icc 1 4)).add
    ((P.volume_decay h p).scale (-1))
  simpa only [abs_neg,abs_one,one_mul] using a

def powerCost (w : Window k) (α A : ℝ) (r i : ℕ) :=
  if i = 0 then orderCost k r 1 α A (jetConstant w r) + volumeCost k r α (jetConstant w r)
  else orderCost k r (i+1) α A (jetConstant w r)

include s₀ p in
theorem power_decay [NeZero r] {i : ℕ} (e : i ≤ 3) :
    P.Decays w r α (powerCost w α A r i) (fun V => P.lowerTerms G V w i) := by
  by_cases a : i = 0
  · subst i
    simpa only [powerCost,ite_true] using P.first_decay w s₀ p (jetBound w r)
  simp only [lowerTerms,powerCost,ite_eq_right a,ite_eq_left e]
  exact P.interaction_decay w s₀ p (jetBound w r) (by rw [mem_Icc]; omega)

end KSVacuum.Haar.Forest.Rect.Mesh
