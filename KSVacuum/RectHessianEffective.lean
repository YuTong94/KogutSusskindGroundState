import KSVacuum.RectHessianDensity

/-!
# The marked derivative estimates for the actual conditional action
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
  {F H₀ : (Edge n m l → GroupQ) → (P.Scalar → ℝ) → ℝ}
open Uneven.Slab.Elliptic.Exhaustion.Energy.Flow
variable {d : ℕ} {g f : Uneven.AxisMap d} {c γ K σ z A : ℝ}
  {D : Responses g f c} {H : Entries} (s : Series.Admissible H α A) (p : 0 < α)
  (a : Assignment D γ J K) (lγ : 0 < γ) (q : Bounds w r C)

def supplement (w : Window k) (H : Entries) (z : ℝ)
    (V : Edge n m l → GroupQ) (u : P.Scalar → ℝ) :=
  corrections H z (P.fields w V (P.bundle u)) - P.logVolume w V u

def supplementCost (k r : ℕ) (α C A : ℝ) :=
  correctionCost k r α C A + volumeCost k r α C

def totalCost (k r : ℕ) (α C A γ J : ℝ) :=
  classicalCost k r α C A γ J + supplementCost k r α C A

theorem effective_eq (e : z ≠ 0) :
    P.effective w D H z = (fun V u => P.classical w D H 1 V u + z * P.supplement w H z V u) := by
  funext V u
  exact split_energy P w z e V (P.bundle u)

variable [NeZero r]
include q s p

theorem supplement_decay (hz : |z| ≤ 1) :
    P.Decays w r α (supplementCost k r α C A) (P.supplement w H z) := by
  have t := (P.correction_decay s p q hz).add ((P.volume_decay q p).scale (-1))
  have e : P.supplement w H z = fun V u =>
      corrections H z (P.fields w V (P.bundle u)) + -1 * P.logVolume w V u := by
    funext V u
    simp only [supplement,sub_eq_add_neg,neg_one_mul]
  rw [e,supplementCost]
  simpa only [abs_neg,abs_one,one_mul] using t

include a lγ in
theorem effective_decay (hz : |z| ≤ 1) (e : z ≠ 0) :
    P.Decays w r (min α γ) (totalCost k r α C A γ J) (P.effective w D H z) := by
  rw [P.effective_eq e]
  have b := P.supplement_decay s p q hz
  exact (P.classical_decay s p a lγ q (σ := 1) (by simp)).add
    ((b.scale z).mono (min_le_left _ _) (mul_le_of_le_one_left b.nonneg hz))

theorem perturbation_decay (hz : |z| ≤ 1) (e : z ≠ 0) :
    P.Decays w r α (|z| * supplementCost k r α C A)
      (fun V u => P.effective w D H z V u - P.classical w D H 1 V u) := by
  simp only [P.effective_eq e,add_sub_cancel_left]
  exact (P.supplement_decay s p q hz).scale z

end KSVacuum.Haar.Forest.Rect.Mesh
