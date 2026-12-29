import KSVacuum.RectHomotopyObservable
import KSVacuum.RectHomotopyCost
import KSVacuum.VarianceSymmetryExterior
import KSVacuum.LocalJetIntegralBounds
import KSVacuum.RectMarginRates

/-!
# Exponential exterior estimate for the assigned stationary value at each parent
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
open Jets
variable {ε C C₀ D₀ : ℝ}

attribute [local irreducible] freeRadius curvatureLimit zLimit cubeRadius chargeWidth
open Linearized
variable (Z : Edge n m l → Color) (h : ℝ)
variable {X₀ : Edge n m l → Color}
  (sδ : δ ≤ curvatureLimit w α A γ J B/2)
  (hX : ‖X₀‖ ≤ chartRadius w α A γ J B)
  (hs : σ ∈ Set.Ioo (0:ℝ) 1)
variable {τ H₀ : ℝ} {F : Coefficient r} (hF : Controlled F τ H₀) (hp : 0 < τ)
variable (W : Edge n m l → GroupQ) {S : ℕ}
  (eV : Curvature V (curvatureLimit w α A γ J B/2))
  (eW : Curvature W (curvatureLimit w α A γ J B/2))
  {μ : ℝ} (pm : 0 < μ) (um : μ ≤ influenceRate w α A γ J B)
  (am : μ ≤ α) (gm : μ ≤ γ)
  (o : Agree (P.parentCell x) S V W)

def pathChangeCost (w : Window k) (α A γ J B : ℝ) :=
  ∑ r ∈ Icc 3 10, observableCost w r α A (saddleChangeCost w α A γ J B)

def childChangeCost (w : Window k) (α A γ J B : ℝ) :=
  observableCost w 2 γ (3*exp γ*J) (saddleChangeCost w α A γ J B) + pathChangeCost w α A γ J B

def classicalRootCost (w : Window k) (α A γ J B : ℝ) :=
  ((k:ℝ)+1)^3 * |childChangeCost w α A γ J B|

def classicalRootRate (w : Window k) (α A γ J B : ℝ) :=
  min α (min γ (influenceRate w α A γ J B))

attribute [local irreducible] observableCost saddleChangeCost influenceRate

include P s₀ p lγ cells bB in
theorem classicalRootRate_pos : 0 < classicalRootRate w α A γ J B :=
  lt_min p (lt_min lγ (P.rate_positive w s₀ p lγ cells bB))

include s₀ p lγ cells bB size t q₁ q₂ grid hc eV eW pm um am o

include hσ in
theorem path_change :
    |P.pathRoot w α A γ J B D G V x σ - P.pathRoot w α A γ J B D G W x σ| ≤
      pathChangeCost w α A γ J B * exp (-μ*S) := by
  rw [pathRoot,pathRoot,higherAt,higherAt,← sum_sub_distrib,pathChangeCost,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  obtain ⟨u,v⟩ := mem_Icc.mp hi
  have j := s₀ 0 i (by unfold Local.Listed; omega) (by simp; omega)
  exact P.saddle_observable x V w s₀ p lγ t hσ q₁ q₂ grid hc cells bB size j p
    W eV eW pm um o (by linarith)

theorem path_integral_change :
    |(∫ s in (0:ℝ)..1, P.pathRoot w α A γ J B D G V x s) -
      (∫ s in (0:ℝ)..1, P.pathRoot w α A γ J B D G W x s)| ≤
      pathChangeCost w α A γ J B * exp (-μ*S) := by
  have q := half_le_self (curvatureLimit_pos bB w α A γ J).le
  have h (Z : Edge n m l → GroupQ) (z : Curvature Z (curvatureLimit w α A γ J B/2)) :
      IntervalIntegrable (P.pathRoot w α A γ J B D G Z x) MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    exact P.pathRoot_cont x Z w s₀ p lγ t q₁ q₂ grid hc cells bB z size q
  rw [← intervalIntegral.integral_sub (h V eV) (h W eW)]
  apply integral_absolute
  intro s hs
  exact P.path_change x V w s₀ p lγ t ((abs_of_nonneg hs.1).trans_le hs.2)
    q₁ q₂ grid hc cells bB size W eV eW pm um am o

include gm in
theorem child_change :
    |P.childValue w α A γ J B D G V x - P.childValue w α A γ J B D G W x| ≤
      childChangeCost w α A γ J B * exp (-μ*S) := by
  have h := P.saddle_observable x V w s₀ p lγ t (σ := 0) (by norm_num) q₁ q₂ grid hc cells
    bB size (tensor_bound cells lγ) lγ W eV eW pm um o (by linarith)
  rw [tensor_evaluates _ cells lγ,tensor_evaluates _ cells lγ] at h
  rw [childValue,childValue,add_sub_add_comm,childChangeCost,add_mul]
  exact (abs_add_le _ _).trans (add_le_add h
    (P.path_integral_change x V w s₀ p lγ t q₁ q₂ grid hc cells bB size W eV eW pm um am o))

omit eV eW pm um am o in
theorem classical_root_exterior :
    ExteriorAt (P.parentValue w α A γ J B D G) (curvatureLimit w α A γ J B/2)
      (classicalRootRate w α A γ J B) (classicalRootCost w α A γ J B) := by
  intro v S V W a b l
  have r := P.classicalRootRate_pos w s₀ p lγ cells bB
  have h (x : Vert N M T) (hx : P.parentCell x = v) :=
    P.child_change x V w s₀ p lγ t q₁ q₂ grid hc cells bB size W a b r
      ((min_le_right ..).trans (min_le_right ..)) (min_le_left ..)
      ((min_le_right ..).trans (min_le_left ..)) (hx.symm ▸ l : Agree (P.parentCell x) S V W)
  rw [parentValue,parentValue,gather,gather,← sum_sub_distrib,classicalRootCost,← neg_mul]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply (sum_le_sum (fun x hx => h x (mem_filter.mp hx).2)).trans
  rw [sum_const,nsmul_eq_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (le_abs_self _)
    (Nat.cast_nonneg _)).trans (mul_le_mul_of_nonneg_right (P.gather_count v) (abs_nonneg _))) (exp_pos _).le

end KSVacuum.Haar.Forest.Rect.Mesh
