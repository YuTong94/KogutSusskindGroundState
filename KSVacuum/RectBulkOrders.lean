import KSVacuum.RectBulkVolume

/-!
# The four lower order interactions including the fiber log Jacobian at order zero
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

def interaction (G : Entries) (V : Edge n m l → GroupQ) (w : Window k)
    (j : ℕ) (u : P.Scalar → ℝ) :=
  ∑ d ∈ Finset.Icc 2 (10-2*j), Series.term (G j d) (P.fields w V (P.bundle u))

def logJac (V : Edge n m l → GroupQ) (w : Window k) (u : P.Scalar → ℝ) :=
  Real.log (P.jacobi w.star P.pivot P.origin (V,P.bundle u))

def lowerTerms (G : Entries) (V : Edge n m l → GroupQ) (w : Window k) : Fields P.Scalar :=
  fun i => if i = 0 then fun u => P.interaction G V w 1 u - P.logJac V w u
    else if i ≤ 3 then P.interaction G V w (i+1) else (fun _ => 0)

theorem lower_terms (G : Entries) (z : ℝ) :
    cubic z (P.lowerTerms G V w) u =
      corrections G z (P.fields w V (P.bundle u)) - P.logJac V w u := by
  have e : Finset.Icc 1 4 = ({1,2,3,4} : Finset ℕ) := by decide
  rw [corrections,e]
  have b (j : ℕ) :
      (∑ d ∈ Finset.Icc 2 (10-2*j), Series.term (G j d) (P.fields w V (P.bundle u))) =
        P.interaction G V w j u := rfl
  simp_rw [b]
  norm_num [cubic,lowerTerms]
  ring

theorem integrand (G : Entries) (D : Responses g f c) (z : ℝ)
    (d : 0 < P.jacobi w.star P.pivot P.origin (V,P.bundle u)) :
    exp (-P.classical w D G 1 V u / z - cubic z (P.lowerTerms G V w) u) =
    P.jacobi w.star P.pivot P.origin (V,P.bundle u) *
      exp (-Series.action D G z (P.fields w V (P.bundle u))) := by
  rw [P.lower_terms,logJac,Series.action,classical,Function.comp_apply,fiberEnergy]
  rw [show ∀ x y a : ℝ, -x/z-(y-log a) = log a + -(z⁻¹*x+y) from
    fun x y a => by rw [div_eq_mul_inv]; ring,exp_add,exp_log d]

end KSVacuum.Haar.Forest.Rect.Mesh
