import KSVacuum.VarianceRootMatrixCost
import KSVacuum.VarianceRootSpectral

/-!
# Operator derivatives of compact resolvent integrals
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance.Roots

open Hessian Hessian.Coordinates
variable {E F H Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {z : E} {n r : ℕ}
  {u v : E → F} {p : E → H} {f g : E → ℝ}
  {K L M : ℕ → ℝ} {A B C D : ℝ}
open Matrix
open scoped MatrixOrder
variable {I : Type} [Fintype I] {Q P : E → Mat I} {S : Set E}
variable [DecidableEq I] {G : Hessian.Grid I} {V α c U : ℝ} {k : ℕ}
  (geo : G.Growth V k) (v₀ : 0 ≤ V) (q : Localized G α c U (Q z))
  (s : IsOpen S) (e : z ∈ S) (h : ∀ y ∈ S, ContDiffAt ℝ ∞ (fun y => linear (Q y)) y)
  (u₀ : ∀ y ∈ S, (Q y).PosDef) (a : Costed K z (fun y => linear (Q y)))


theorem op_smooth_inverse (d : ContDiffAt ℝ ∞ (fun y => linear (Q y)) z)
    (p : (Q z).det ≠ 0) : ContDiffAt ℝ ∞ (fun y => linear (Q y)⁻¹) z := by
  have f : ContDiffAt ℝ ∞ (fun y => (Q y).det) z := by
    apply Atlas.det_smooth
    intro i j
    exact ((readOp i j).contDiff.contDiffAt.comp z d).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => (read_linear ..).symm)
  apply ((linear_inverse (isUnit_iff_ne_zero.mpr p)).1.contDiffAt_map_inverse.comp z d).congr_of_eventuallyEq
  filter_upwards [f.continuousAt.eventually_ne p] with y hy
  exact (linear_inverse (isUnit_iff_ne_zero.mpr hy)).2.symm

theorem op_one : ‖linear (1 : Mat I)‖ ≤ 1 := by
  rw [op_id]
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ => by rw [one_mul]; exact le_rfl

def resolventCost (K : ℕ → ℝ) (V α c U : ℝ) (k : ℕ) :=
  reciprocalCost (fun n => 1 * K n + 1 * 1) (bill V α c U k)

include geo v₀ q in
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem op_pencil_bound {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (l : 1 ≤ a+b) :
    ‖linear (pencil (Q z) a b)⁻¹‖ ≤ bill V α c U k := by
  have r : 0 ≤ 2 / margin c := div_nonneg (by norm_num) (margin_pos q.gap).le
  have y := geo.bound v₀ q.range.1 r (q.uniform_entry ha hb l)
  exact ContinuousLinearMap.opNorm_le_bound _ (q.bill_nonneg v₀ k)
    (y.1.norm (half_pos q.range.1).le (q.bill_nonneg v₀ k))

include geo v₀ q s e h u₀ a in
theorem op_path_cost {a₁ b₁ : ℝ → ℝ} (d : Hessian.Path a₁ b₁)
    (da : ContDiff ℝ ∞ a₁) (db : ContDiff ℝ ∞ b₁)
    (l : ∀ t ∈ Set.Icc (0:ℝ) 1, a₁ t ≤ 1 ∧ b₁ t ≤ 1) :
    Costed (resolventCost K V α c U k) z (fun y =>
      linear (Hessian.integral (fun t => (pencil (Q y) (a₁ t) (b₁ t))⁻¹))) := by
  apply cost_integral s e
  · intro y hy t ht
    obtain ⟨ha,hb,hc⟩ := d.positive t ht
    apply op_smooth_inverse (Q := fun r : E × ℝ => pencil (Q r.1) (a₁ r.2) (b₁ r.2))
      _ (pencil_nonsingular (u₀ y hy) ha hb hc)
    simp only [pencil,op_add,op_scale]
    exact ((da.contDiffAt.comp (y,t) contDiffAt_snd).smul
      ((h y hy).comp (y,t) contDiffAt_fst)).add
        ((db.contDiffAt.comp (y,t) contDiffAt_snd).smul contDiffAt_const)
  · intro t ht
    obtain ⟨ha,hb,hc⟩ := d.positive t ht
    have p : ∀ᶠ y in 𝓝 z, (pencil (Q y) (a₁ t) (b₁ t)).det ≠ 0 := by
      filter_upwards [s.mem_nhds e] with y hy
      exact pencil_nonsingular (u₀ y hy) ha hb hc
    apply Costed.matrix_inverse (Q := fun y => pencil (Q y) (a₁ t) (b₁ t))
      (K := fun n => 1 * K n + 1 * 1) _ p (op_pencil_bound geo v₀ q ha hb hc)
    simp only [pencil,op_add,op_scale]
    exact (a.smul _ (by rw [abs_of_nonneg ha]; exact (l t ht).1)).add
      ((Costed.constant _ op_one).smul _ (by rw [abs_of_nonneg hb]; exact (l t ht).2))

end KSVacuum.Perturbed.Variance.Roots
