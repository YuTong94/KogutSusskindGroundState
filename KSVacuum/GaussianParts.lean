import KSVacuum.ScoreDerivative

/-!
# Integration by parts for a tilted product Gaussian
-/

noncomputable section
open Finset Real MeasureTheory
namespace KSVacuum.Perturbed

variable {I : Type} [Fintype I] [DecidableEq I]
variable {z L R a : ℝ} {V : (I → ℝ) → ℝ} {x : I → ℝ} {s : Finset I} {i : I}
variable {S T : Set (I → ℝ)}

variable {P D H : (I → ℝ) → ℝ} {v : ℝ}

def expectation (z v : ℝ) (V P : (I → ℝ) → ℝ) := moment z V P v / mass z V v

theorem product_derivative (p : Direction i P H) (h : Direction i V D) (z v : ℝ) :
    Direction i (evaluated z V P v)
      (fun x => evaluated z V H v x - evaluated z V (fun y => y i * P y) v x / z -
        v * evaluated z V (fun y => P y * D y) v x) := by
  intro x t
  have e := (p x t).mul (h.score z v x t)
  unfold tilted at e
  unfold evaluated
  convert e using 1
  dsimp only
  ring

theorem integration_by_parts (p : Direction i P H) (h : Direction i V D)
    (cp : Continuous P) (ch : Continuous H) (c : Continuous V) (cd : Continuous D)
    (hz : 0 < z) (hp : Integrable (evaluated z V P v))
    (hh : Integrable (evaluated z V H v))
    (hx : Integrable (evaluated z V (fun x => x i * P x) v))
    (hd : Integrable (evaluated z V (fun x => P x * D x) v)) :
    expectation z v V (fun x => x i * P x) =
      z * expectation z v V H - z*v*expectation z v V (fun x => P x * D x) := by
  have l := product_derivative p h z v
  have g := l.vanish (by unfold evaluated weight; fun_prop) hp
    ((hh.sub (hx.div_const z)).sub (hd.const_mul v))
  have b := integral_sub (hh.sub (hx.div_const z)) (hd.const_mul v)
  simp only [Pi.sub_apply] at b
  rw [b] at g
  rw [integral_sub hh (hx.div_const z),integral_div,integral_const_mul] at g
  change moment z V H v - moment z V (fun x => x i * P x) v / z -
    v * moment z V (fun x => P x * D x) v = 0 at g
  have b := (div_eq_iff hz.ne').mp
    (show moment z V (fun x => x i * P x) v / z =
      moment z V H v - v * moment z V (fun x => P x * D x) v by linarith)
  unfold expectation
  rw [b]
  ring

end KSVacuum.Perturbed
