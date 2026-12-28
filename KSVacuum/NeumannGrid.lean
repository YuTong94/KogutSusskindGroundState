import KSVacuum.NeumannWindow
import KSVacuum.HessianWeights

/-!
# Uniform control of mean displacement from exponential locality and shell growth
-/

noncomputable section
open MeasureTheory Set Finset Real
namespace KSVacuum.Neumann

variable {I : Type} [DecidableEq I] [Fintype I]

open Hessian Cube.Matrix
variable {B D : Box I} {P : Potential I} {m : I → ℝ} {G : Hessian.Grid I}
  {α c M r V u : ℝ} {k : ℕ}

/-- Curvature and exponential row and column bounds throughout the domain. -/
def Regular (B : Box I) (P : Potential I) (G : Hessian.Grid I) (α c M : ℝ) : Prop :=
  ∀ x ∈ B.carrier, Localized G α c M (_root_.Matrix.of (P.jac x))

namespace Regular
variable (h : Regular B P G α c M)
include h

theorem restrict (e : D.carrier ⊆ B.carrier) : Regular D P G α c M :=
  fun x hx => h x (e hx)

theorem lower (x : I → ℝ) (hx : x ∈ B.carrier) : Lower (P.hess x) c :=
  swap_lower (h x hx).positive

theorem mean (hr : 0 < r) (hm : m ∈ B.carrier) (hz : ∀ i, P.A i m = 0)
    (growth : G.Growth V k) (hv : 0 ≤ V) (i : I) :
    c/2 * (B.avg (r⁻¹ • P.U) (coord i) - m i)^2 ≤ r * price V (4 * decay α c M) k := by
  let s := decay α c M
  have hp : 0 < s := (h m hm).range.1
  let w := fun j => -s*G.d i j
  have hs : ∑ j, exp (w j)^2 ≤ price V (4*s) k := by
    apply le_trans _ (growth.shell hv (by positivity : 0 < 4*s) i)
    refine sum_le_sum fun j _ => le_of_eq ?_
    rw [pow_two, ← exp_add]
    unfold w
    congr 1
    ring
  exact mean_square hr hm hz (half_pos (h m hm).gap) i (by simp [w, Hessian.Grid.zero]) hs
    (fun x hx => (h x hx).weighted i)

theorem mean_window (hr : 0 < r) (hm : m ∈ B.carrier) (hz : ∀ i, P.A i m = 0)
    (growth : G.Growth V k) (hv : 0 ≤ V) (hu : 0 < u)
    (small : r * price V (4 * decay α c M) k ≤ c/2 * (u/4)^2) (i : I) :
    |B.avg (r⁻¹ • P.U) (coord i) - m i| ≤ u/4 := by
  have e := (h.mean hr hm hz growth hv i).trans small
  exact le_of_sq_le_sq (by rw [sq_abs]; exact le_of_mul_le_mul_left e (half_pos (h m hm).gap))
    (by positivity)

theorem truncated (hm : m ∈ B.carrier) (hu : 0 < u) (s : Set I) :
    Regular (Box.truncate hm hu s) P G α c M := by
  apply h.restrict
  rw [Box.truncate_box]
  exact inter_subset_left

end Regular

omit [DecidableEq I] [Fintype I] in
theorem center_mem (hm : m ∈ B.carrier) (hu : 0 < u) (s : Set I) :
    m ∈ (Box.truncate hm hu s).carrier := by
  rw [Box.truncate_box]
  exact ⟨hm, fun i _ => by simp [hu.le]⟩

end KSVacuum.Neumann
