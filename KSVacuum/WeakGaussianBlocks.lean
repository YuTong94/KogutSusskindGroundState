import KSVacuum.WeakGaussianFubini
import KSVacuum.WeakGaussianChain

/-!
# Eliminating all time variables between consecutive retained planes
-/

noncomputable section
open Real Finset MeasureTheory
open scoped Classical ENNReal
namespace KSVacuum.Weak.Gaussian

open Oscillator Oscillator.Mesh Haar
variable {N M n k K m : ℕ} (hn : 0 < N) (r : Plan N M)
  {σ δ α x : ℝ} (Ω : GroupQ)


theorem continuous_turn : Continuous (turn hn r Ω) := by
  unfold turn induced expand
  fun_prop

theorem continuous_P : Continuous (P hn r) := by
  have h : P hn r = fun z =>
      let y := expand (basis hn r 0) z
      inner ℝ y (pinOperator hn r y) / 2 := by
    funext z
    dsimp only
    rw [pinOperator_energy]
    rfl
  rw [h]
  have := (pinOperator hn r).continuous_of_finiteDimensional
  unfold expand
  fun_prop

theorem measurable_next (i : Fin n) :
    Measurable (fun z : Fin n → Mesh.Vector N => next (turn hn r Ω) z i) := by
  unfold next
  by_cases h : i.val+1 = n
  · simp only [ite_eq_left h]
    exact (continuous_turn hn r Ω).measurable.comp (measurable_pi_apply _)
  simp only [ite_eq_right h]
  exact measurable_pi_apply _

abbrev Split (N n k : ℕ) := (Fin n → Mesh.Vector N) × (Fin n → Fin k → Mesh.Vector N)

def product (σ δ α : ℝ) (z : Split N n k) : ℝ :=
  (∏ i, string hn r σ 0 (z.1 i) (next (turn hn r Ω) z.1 i) (z.2 i)) *
    exp (-(α*δ)*∑ i, P hn r (z.1 i))

theorem product_measurable (hs : 0 < σ) (δ α : ℝ) :
    Measurable (product (n := n) (k := k) hn r Ω σ δ α) := by
  have p := (continuous_P hn r).measurable
  have q : Measurable (fun z : Split N n k =>
      ∏ i, string hn r σ 0 (z.1 i) (next (turn hn r Ω) z.1 i) (z.2 i)) := by
    apply Finset.measurable_fun_prod
    intro i _
    exact string_meas hn r ((measurable_pi_apply i).comp measurable_fst)
      ((measurable_next hn r Ω i).comp measurable_fst)
      ((measurable_pi_apply i).comp measurable_snd) hs
  exact q.mul (show Measurable (fun z : Split N n k =>
    exp (-(α*δ)*∑ i, P hn r (z.1 i))) by fun_prop)

theorem inside (hs : 0 < σ) (z : Fin n → Mesh.Vector N) :
    Integrable (fun w : Fin n → Fin k → Mesh.Vector N =>
      ∏ i, string hn r σ 0 (z i) (next (turn hn r Ω) z i) (w i)) ∧
    (∫ w : Fin n → Fin k → Mesh.Vector N,
      ∏ i, string hn r σ 0 (z i) (next (turn hn r Ω) z i) (w i)) =
    ∏ i, transfer hn r ((k+1)*σ) 0 (z i) (next (turn hn r Ω) z i) := by
  let f := fun (i : Fin n) (u : Fin k → Mesh.Vector N) =>
    string hn r σ 0 (z i) (next (turn hn r Ω) z i) u
  refine ⟨Integrable.fintype_prod (μ := fun _ => volume) (f := f)
    (fun _ => (free_interval hn r hs _ _ _).1),?_⟩
  rw [integral_fintype_prod_volume_eq_prod f]
  exact prod_congr rfl fun _ _ => (free_interval hn r hs _ _ _).2

end KSVacuum.Weak.Gaussian
