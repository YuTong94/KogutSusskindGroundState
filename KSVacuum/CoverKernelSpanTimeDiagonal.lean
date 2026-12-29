import KSVacuum.CoverKernelSpanTimeRow
import KSVacuum.VarianceSymmetryParityRows

/-!
# The cover diagonal preserves the full single-layer time period
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas TreeChart TreeChart.Series Linearized
open Uneven
open Uneven.Slab.Elliptic.Exhaustion hiding origin project
open Energy.Flow
open scoped Quaternion
variable {k n m l N M T : ℕ} {P : Mesh k N M T n m l}
  {u z : Energy.Lattice}
open Hessian.Coordinates
variable {n₀ m₀ l₀ X₀ Y₀ X Y d : ℕ}
  [NeZero N] [NeZero M] [NeZero T] [NeZero n] [NeZero m] [NeZero l]
  [NeZero X] [NeZero Y]
  {g f : AxisMap d} {c B β γ J α A : ℝ} {D : Responses g f c}
  (w : Window k) (s : P.StepData g f X Y c B β)
  (p : 0 < α) (lγ : 0 < γ) (cells : Assignment D γ J (8192*B))
  (size : FitsWindow n m l (depthAt w α A γ J B)) (pA : 0 ≤ A)

attribute [local irreducible] freeRadius curvatureLimit zLimit cubeRadius chargeWidth
attribute [local irreducible] childPrice parentPrice higherPrice chartRadius
open Filter
attribute [local irreducible] responseLimit

include s p lγ cells size pA

variable {r : ℕ} {F : Coefficient r} (rep : RepeatingEntry N M 1 F)
include rep

theorem StepData.shifted_action (x t : Energy.Lattice) (q : Slots r) :
    let z := Energy.stride k N M t
    let u := Energy.stride 1 n m t
    slotAction (P.responseLimit w α A γ J B D (x+z)) (F (x+z)) (offsetSlots u r q) =
      slotAction (P.responseLimit w α A γ J B D x) (F x) q := by
  intro z u
  unfold slotAction
  rw [← (offsetSlots z r).tsum_eq
    (fun I => F (x+z) I * Local.kernel (P.responseLimit w α A γ J B D (x+z)) I (offsetSlots u r q))]
  apply tsum_congr
  intro I
  have e : F (x+z) (offsetSlots z r I) = F x I := by
    simpa only [z,Energy.stride,Nat.cast_one,mul_one] using rep x (t.1*k,t.2) I
  exact congrArg₂ (· * ·) e (prod_congr rfl fun j _ =>
    s.moved_row w p lγ cells size pA x t (I j) (q j))

/-- A shift of one parent time unit is a shift of k child units. This
holds for every coefficient degree, without a summability assumption. -/
theorem StepData.repeating_diagonal (j : ℕ) :
    RepeatingEntry n m 1 ((P.coverStep w α A γ J B D).diagonal j F) := by
  intro v t I
  let z := Energy.stride k N M t
  let u := Energy.stride 1 n m t
  have h : TimeMove P u z := P.time_move s.grids.time t
  unfold CoverTransfer.diagonal
  apply congrArg (fun a : ℝ => (k:ℝ) / (k:ℝ)^j * a)
  symm
  refine sum_bij (fun x _ => x+z) (fun x hx => (h.children x v).mpr hx)
    (fun x _ y _ e => add_right_cancel e) ?_ ?_
  · intro y hy
    refine ⟨y-z,(h.children (y-z) v).mp ?_,sub_add_cancel _ _⟩
    rw [sub_add_cancel]
    exact hy
  intro x _
  exact (s.shifted_action w p lγ cells size pA rep x t I).symm

/-- The parity average does not change the transported diagonal. -/
theorem StepData.parity_diagonal (j : ℕ) :
    parityEntry ((P.coverStep w α A γ J B D).diagonal j F) =
      (P.coverStep w α A γ J B D).diagonal j F := by
  have h := (s.repeating_diagonal w p lγ cells size pA rep j).slide reverseLayer
  have e : Energy.stride 1 n m reverseLayer = reverseLayer := by simp [Energy.stride,reverseLayer]
  rw [e] at h
  funext v I
  rw [parityEntry,h]
  ring

end KSVacuum.Haar.Forest.Rect.Mesh
