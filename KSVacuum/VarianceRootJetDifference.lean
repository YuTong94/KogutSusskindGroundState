import KSVacuum.VarianceRootProfileCost
import KSVacuum.RectHomotopyCost

/-!
# Exact triangular dependence of the individual parent Taylor derivatives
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
open StarBlock Atlas.ArrayChart
variable (H : Vert n m l → GroupQ) (V : Edge n m l → GroupQ) (U : Edge N M T → GroupQ)
  (s : P.Star) (e : P.Residual) (j : Fin 6)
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
open Perturbed.Variance.Roots
variable {F : Entries} {o : ℕ}
variable {X₀ : Edge n m l → Color}
  (sδ : δ ≤ curvatureLimit w α A γ J B/2)
  (hX : X₀ ∈ ball 0 (chartRadius w α A γ J B))
  (hY : u ∈ ball 0 (sampleClip w α A γ J B/2))

variable (s₁ : Series.Admissible F α A) (a : RowsThrough o G F) (ho : o ≤ 3)

def directProfilePrice (w : Window k) (α A γ J B : ℝ) (o n : ℕ) :=
  ((k:ℝ)+1)^3 * |mixedComp (mixedActionPrice w α A o) (graphPrice w α A γ J B) n|

attribute [local irreducible] chartRadius freeRadius curvatureLimit mixedActionPrice graphPrice

include a t in
theorem RowsThrough.symmetry : ClassicalSymmetry F := by
  intro d hd
  have e := mem_Icc.mp hd
  rw [← a 0 (Nat.zero_le _) d (by unfold Local.Listed; omega) (by simp; omega)]
  exact t d hd

include s₀ p lγ cells bB b₀ size sδ t q₁ q₂ grid hc s₁ ho

theorem directProfile_cost (u₀ : ‖X₀‖ ≤ chartRadius w α A γ J B) :
    Costed (directProfilePrice w α A γ J B o) X₀
      (P.directProfile w α A γ J B D G F V o v) := by
  have q := P.graph_cost V w s₀ p lγ t (σ := 1) (by simp) q₁ q₂ grid hc cells bB
    b₀ size sδ u₀
  have y := P.raised_core V w s₀ p lγ t (σ := 1) (by simp) q₁ q₂ grid hc cells bB
    b₀ size sδ u₀
  have z := Costed.finsetBound
    (f := fun x X => P.directRow w α A γ J B D G F (shiftedParent V X) o x)
    (B := mixedComp (mixedActionPrice w α A o) (graphPrice w α A γ J B))
    (univ.filter (fun x => P.parentCell x = v))
    (fun x _ => q.comp (P.mixed_interaction x V w s₁ p (b₀.mono (parent_half w sδ))
      y (u₀.trans (chartRadius_lt ..).le) ho))
  exact z.mono fun _ => (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)).trans
    (mul_le_mul_of_nonneg_right (P.gather_count v) (abs_nonneg _))

include a in
theorem profile_difference (r : ℕ) :
    iteratedFDeriv ℝ r (P.parentProfile w α A γ J B D G V o v) 0 -
      iteratedFDeriv ℝ r (P.parentProfile w α A γ J B D F V o v) 0 =
    iteratedFDeriv ℝ r (P.directProfile w α A γ J B D G G V o v) 0 -
      iteratedFDeriv ℝ r (P.directProfile w α A γ J B D G F V o v) 0 := by
  have u : ‖(0 : Edge n m l → Color)‖ ≤ chartRadius w α A γ J B / 2 := by
    rw [norm_zero]
    exact (half_pos (chartRadius_pos bB w α A γ J)).le
  have y := u.trans (half_le_self (chartRadius_pos bB w α A γ J).le)
  have q := P.profile_jet v V w s₀ p lγ t q₁ q₂ grid hc cells bB b₀ size a ho
    (sδ.trans_lt (half_lt_self (curvatureLimit_pos bB w α A γ J))) r
  have g := P.parentProfile_cost v V w s₀ p lγ t q₁ q₂ grid hc cells bB b₀ size sδ u ho
  have f := P.parentProfile_cost v V w s₁ p lγ (a.symmetry t) q₁ q₂ grid hc cells bB b₀ size sδ u ho
  have h := P.directProfile_cost v V w s₀ p lγ t q₁ q₂ grid hc cells bB b₀ size sδ s₀ ho y
  have l := P.directProfile_cost v V w s₀ p lγ t q₁ q₂ grid hc cells bB b₀ size sδ s₁ ho y
  rw [iteratedFDeriv_sub_apply (g.smooth.of_le (by simp)) (f.smooth.of_le (by simp)),
    iteratedFDeriv_sub_apply (h.smooth.of_le (by simp)) (l.smooth.of_le (by simp))] at q
  exact q

end KSVacuum.Haar.Forest.Rect.Mesh
