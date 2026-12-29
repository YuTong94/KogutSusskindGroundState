import KSVacuum.RegularDensity

/-!
# An extensive bound on the logarithmic error in the regular integral
-/

noncomputable section
open Finset Real MeasureTheory Metric
namespace KSVacuum.Hessian
open Cube.Matrix Matrix Perturbed
open scoped MatrixOrder NNReal

variable {I J : Type} [Fintype I] [Fintype J]
variable {α C c η M a b L U V B : ℝ} {k : ℕ}
variable {G : Grid I} {R z : ℝ}
  {Q : (I → ℝ) → Mat I} {E : (I → ℝ) → ℝ} {F : (I → ℝ) → (I → ℝ)}
  {A W : (I → ℝ) → ℝ} {S : Set (I → ℝ)}
variable [DecidableEq I] {u : I → ℝ}

def accurate (E A W : (I → ℝ) → ℝ) (S : Set (I → ℝ)) (a z : ℝ) :=
  let Z := ∫ w, Perturbed.weight z W w
  let U := ∫ x in S, exp (-E x/z - A x)
  0 < U ∧ 0 < Z ∧
    0 ≤ -log U - (E 0/z - log Z) ∧
    -log U - (E 0/z - log Z) ≤ 4*Fintype.card I*Scales.tail (a^2/4) z

theorem Family.local_mass (h : Family G α c M V k R L Q)
    (s : Small V α c M k L R)
    (e : ∀ x ∈ closedBall 0 R, E x = E 0 + (∑ i, (chart Q x i)^2)/2)
    (m : MeasurableSet S) (t : S ⊆ closedBall 0 R) (l : ∀ᵐ w ∂MeasureTheory.volume.restrict (chart Q '' S),
      W w = transformed A (chart Q) R w)
    (w : Potential B W) (hz : 0 < z) (ha : 0 < a)
    (r : closedBall 0 (width b z) ⊆ S) (v : 2*rootCost V α c M k*a ≤ b)
    (j : 4*B*z ≤ width a z) (p : loss z (width a z) ≤ 1/2) :
    accurate E A W S a z := by
  have i := h.contains s hz t r v
  obtain ⟨o,g,d⟩ := w.restrict hz (width_pos ha hz).le j p i
  rw [margin_loss hz] at d
  unfold accurate
  dsimp only
  rw [h.local_density s e m t l z]
  refine ⟨mul_pos (exp_pos _) o,w.positive hz,?_⟩
  rw [log_mul (exp_pos _).ne' o.ne',log_exp,neg_div]
  constructor <;> linarith

theorem Family.regular_mass (h : Family G α c M V k R L Q)
    (s : Small V α c M k L R)
    (e : ∀ x ∈ closedBall 0 R, E x = E 0 + (∑ i, (chart Q x i)^2)/2)
    (m : MeasurableSet S) (t : S ⊆ closedBall 0 R) (l : Extends Q R A W)
    (w : Potential B W) (hz : 0 < z) (ha : 0 < a)
    (r : closedBall 0 (width b z) ⊆ S) (v : 2*rootCost V α c M k*a ≤ b)
    (j : 4*B*z ≤ width a z) (p : loss z (width a z) ≤ 1/2) :
    accurate E A W S a z := by
  have u := Filter.Eventually.filter_mono (ae_mono (Measure.restrict_mono
    (Set.image_mono (f:=chart Q) t) le_rfl)) l
  exact h.local_mass s e m t u w hz ha r v j p

end KSVacuum.Hessian
