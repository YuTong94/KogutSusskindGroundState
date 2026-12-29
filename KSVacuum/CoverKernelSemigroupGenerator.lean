import KSVacuum.CoverKernelSemigroupStep
import KSVacuum.CoverKernelSemigroupFree

/-!
# Strong consistency of a symmetric electric and magnetic time step
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro.Evolution
open Haar Tensor

open Scalar
variable {N : ℕ} (hn : 0 < N) {a s : ℝ} (ha : 0 < a) (hs : 0 < s)
  (V : Scalar N) (p : ∀ U, 0 ≤ V U) {v w : Hilbert N}
variable {r : ℝ} {d : ℕ → ℝ} (h : ∀ k, 0 < d k)
  (hd : Tendsto d atTop (𝓝 0))

/-- The eigen-equation tested only against individual finite-spin states. -/
def IsLevel (a : ℝ) (V : Scalar N) (r : ℝ) (v : Hilbert N) : Prop :=
  ∀ n (i : Multi N n), coeff i (r • v - a⁻¹ • Scalar.action V v) =
    ((a*(PW.energy i/2):ℝ):ℂ) * coeff i v

theorem two_halves (a : ℝ) (v : Hilbert N) :
    Scalar.action (halfField a V) v + Scalar.action (halfField a V) v = a⁻¹ • Scalar.action V v := by
  rw [halfField,action_scale,← add_smul]
  congr 1
  rw [mul_inv]
  ring

theorem split_step (v : Hilbert N) :
    let K := kick (halfField a V) s
    let E := electric (mul_pos ha hs)
    s⁻¹ • (v-K v) + K (s⁻¹ • (v-E v)) + K (E (s⁻¹ • (v-K v))) =
      s⁻¹ • (v-advance ha hs V v) := by
  dsimp only
  rw [advance_apply,ContinuousLinearMap.map_smul_of_tower,LinearMap.map_smul_of_tower,
    ContinuousLinearMap.map_smul_of_tower,map_sub,map_sub,map_sub,← smul_add,← smul_add]
  abel

include hn hd in
theorem step_derivative (e : IsLevel a V r v) :
    Tendsto (fun k => (d k)⁻¹ • (v - advance ha (h k) V v)) atTop (𝓝 (r • v)) := by
  let A := halfField a V
  have b := kick_derivative A h hd v
  have c := kick_zero A hd (free_derivative hn ha h hd e)
  have t : Tendsto (fun k => a * d k) atTop (𝓝 0) := by
    simpa only [mul_zero] using hd.const_mul a
  have q := kick_zero A hd (electric_limit hn (fun k => mul_pos ha (h k)) t b)
  have l := (b.add c).add q
  rw [show Scalar.action A v + (r • v - a⁻¹ • Scalar.action V v) + Scalar.action A v = r • v from by
    rw [← two_halves V a v]; unfold A; abel] at l
  exact l.congr' (Eventually.of_forall fun k => split_step ha (h k) V v)

end KSVacuum.Physical.PW.Micro.Evolution
