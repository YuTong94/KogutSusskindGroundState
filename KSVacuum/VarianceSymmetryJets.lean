import KSVacuum.VarianceSymmetryTree
import KSVacuum.VarianceSymmetryOrders

/-!
# Isotropy of the normalized parent jets on every finite lifted box
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas StarBlock Atlas.ArrayChart
open TreeChart TreeChart.Series Hessian.Coordinates
open Uneven.Slab.Elliptic.Exhaustion.Energy.Flow
open Perturbed.Variance
variable {k n m l N M T : ℕ}
variable (P : Mesh k N M T n m l)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
variable (H : Vert n m l → GroupQ) (V : Edge n m l → GroupQ) (w : Window k)
variable {d : ℕ} {g f : Uneven.AxisMap d} {c α γ J A : ℝ}
  {D : Responses g f c} {G : Entries} (s₀ : Series.Admissible G α A) (p : 0 < α)
  (lγ : 0 < γ) (t : ClassicalSymmetry G) (s₁ : LowerSymmetry G)
variable {B β : ℝ} {X Y : ℕ} (q₁ : g.Repeats N X) (q₂ : f.Repeats M Y)
  (grid : CompleteGrid g f c B β) (hc : 0 < c)
  (cells : Assignment D γ J (8192*B)) (bB : 0 < B)
variable {δ : ℝ} (b₀ : Curvature V δ)
  (size : FitsWindow n m l (depthAt w α A γ J B))
  (small : δ ≤ curvatureLimit w α A γ J B)
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow

/-- The physical parent root in independent angle variables about the identity. -/
def orderChart (w : Window k) (α A γ J B : ℝ) (D : Responses g f c)
    (G : Entries) (j : ℕ) (v : Energy.Lattice) (X : Edge n m l → Color) :=
  P.parentOrder w α A γ J B D G (shiftedParent 1 X) j (project n m l v)

/-- Finite-volume Taylor extraction with tree slots omitted. -/
def parentJets (w : Window k) (α A γ J B : ℝ) (D : Responses g f c)
    (G : Entries) (L : ℕ) : Entries :=
  fun j => jetTensor (treePick n m l L) (P.orderChart w α A γ J B D G j)

/-- Changing the small parameter from z to kz multiplies the order j array by k^(1-j). -/
def rescaledJets (w : Window k) (α A γ J B : ℝ) (D : Responses g f c)
    (G : Entries) (L : ℕ) : Entries :=
  fun j r v q => ((k : ℝ) / (k : ℝ)^j) * P.parentJets w α A γ J B D G L j r v q

theorem Isotropic.scale {r : ℕ} {U : Coefficient r} (h : Isotropic U) (s : ℝ) :
    Isotropic (fun v q => s * U v q) := by
  intro v e X g
  have a (Y : Fin r → Color) :
      colourSum (fun v q => s * U v q) v e Y = s * colourSum U v e Y := by
    simp only [colourSum,mul_sum,mul_assoc]
  rw [a,a,h v e X g]

variable (L : ℕ)
attribute [local irreducible] totalCost supplementCost forceLimit tolerance
include s₀ p lγ t s₁ q₁ q₂ grid hc cells bB size

theorem parentJets_isotropic (j : ℕ) (hj : j ≤ 4) (r : ℕ) :
    Isotropic (P.parentJets w α A γ J B D G L j r) :=
  jetTensor_isotropic _ _ _ (fun v => P.parentOrder_germ w s₀ p lγ t s₁ q₁ q₂ grid hc cells bB size j hj (project n m l v))

theorem parentJets_linear (j : ℕ) (hj : j ≤ 4) :
    P.parentJets w α A γ J B D G L j 1 = 0 :=
  jetTensor_linear _ _ (fun v => P.parentOrder_germ w s₀ p lγ t s₁ q₁ q₂ grid hc cells bB size j hj (project n m l v))

theorem rescaledJets_isotropic (j : ℕ) (hj : j ≤ 4) (r : ℕ) :
    Isotropic (P.rescaledJets w α A γ J B D G L j r) :=
  (P.parentJets_isotropic w s₀ p lγ t s₁ q₁ q₂ grid hc cells bB size L j hj r).scale ((k : ℝ) / (k : ℝ)^j)

theorem rescaledJets_symmetry :
    ClassicalSymmetry (P.rescaledJets w α A γ J B D G L) ∧
    LowerSymmetry (P.rescaledJets w α A γ J B D G L) := by
  have a := P.rescaledJets_isotropic w s₀ p lγ t s₁ q₁ q₂ grid hc cells bB size L
  exact ⟨fun r _ => a 0 (by decide) r, fun j hj r _ => a j (mem_Icc.mp hj).2 r⟩

theorem rescaledJets_linear (j : ℕ) (hj : j ≤ 4) :
    P.rescaledJets w α A γ J B D G L j 1 = 0 := by
  funext v q
  simp only [rescaledJets,P.parentJets_linear w s₀ p lγ t s₁ q₁ q₂ grid hc cells bB size L j hj,
    Pi.zero_apply,mul_zero]

end KSVacuum.Haar.Forest.Rect.Mesh
