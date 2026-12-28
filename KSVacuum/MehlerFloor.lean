import KSVacuum.MehlerStep

/-!
# A frequency floor after a discrete pin

Conjugating the pin by the Mehler width can mix free modes. The free
action pays for this change on every vector, uniformly in N.
-/

noncomputable section
open Real Finset
namespace KSVacuum.Oscillator.Mesh
open Hodge LinearMap
open scoped InnerProductSpace

variable {N M m : ℕ} (hn : 0 < N) (r : Plan N M)
  {δ α x y : ℝ}

theorem pin_shift (u v : Space N) :
    pinMass r (field hn u) ≤ 6/5*pinMass r (field hn v) +
      6*pinMass r (field hn (v-u)) := by
  have h (i : Axis) := shifted_square (wind hn r i u) (wind hn r i v)
  have a (i : Axis) : wind hn r i v - wind hn r i u = wind hn r i (v-u) := (map_sub _ _ _).symm
  simp only [a] at h
  change ‖wind hn r .x u‖^2 + ‖wind hn r .y u‖^2 ≤
    6/5*(‖wind hn r .x v‖^2 + ‖wind hn r .y v‖^2) +
    6*(‖wind hn r .x (v-u)‖^2 + ‖wind hn r .y (v-u)‖^2)
  linarith only [h .x,h .y]

theorem pin_ceiling (hm : 1 < m) (v : Space N) :
    pinMass (Plan.manuscript m hm N).2 (field hn v) ≤ 32*m*‖v‖^2 := by
  rw [← field_norm hn v,pinMass,totalMass,mul_add]
  exact add_le_add (Linear.B_uniform m hm hn (field_periodic hn v) .x)
    (Linear.B_uniform m hm hn (field_periodic hn v) .y)

def Fine (m : ℕ) (δ : ℝ) := δ ≤ 1 ∧ 96*m*δ^2 ≤ 1

theorem step_cost {F P Q k : ℝ} (hF : 0 ≤ F) (hP : 0 ≤ P)
    (hk : 0 ≤ k) (h : Q ≤ 6/5*P + 6*k*F) (he : 3*k*δ^2 ≤ 1)
    (ha : 0 ≤ α) (hu : α ≤ 1) :
    2*F + δ^2*α*Q ≤ 4*(F + α*δ^2/2*P) := by
  have e : 3*k*δ^2*α ≤ 1 :=
    (mul_le_of_le_one_right (by positivity) hu).trans he
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ δ^2*α from by positivity),
    mul_le_mul_of_nonneg_right e hF,mul_nonneg (mul_nonneg ha (sq_nonneg δ)) hP]

theorem lower_form (hm : 1 < m) (hd : 0 < δ) (hf : Fine m δ)
    (ha : 1/2 ≤ α) (hu : α ≤ 1) (v : Space N) :
    let p := (Plan.manuscript m hm N).2
    cosh (δ*(2/5))*‖v‖^2 ≤ ⟪v,step hn p δ α v⟫_ℝ := by
  intro p
  let F := ⟪v,free hn p δ v⟫_ℝ - ‖v‖^2
  let w := spread hn p δ v
  have he : pinMass p (field hn (w-v)) ≤ 32*m*F :=
    (pin_ceiling hn hm _).trans
      (mul_le_mul_of_nonneg_left (spread_error hn p hd v) (by positivity))
  have k := step_cost (δ := δ) (k := 32*m) (sub_nonneg.mpr (free_ge hn p δ v))
    (pinMass_nonneg p (field hn w)) (by positivity)
    (show pinMass p (field hn v) ≤ _ from
      (pin_shift hn p v w).trans (by unfold F at he; linarith only [he]))
    (by linarith only [hf.2]) (by linarith : 0 ≤ α) hu
  have a := coercive p hn (field_periodic hn v) (field_orthogonal hn _) (by linarith : 0 ≤ α) hu
  rw [field_norm] at a
  have b := free_control hn p hd v
  rw [stiffness] at a b
  rw [step_form]
  dsimp only [w] at k
  linarith only [mul_le_mul_of_nonneg_right (cosh_small hd hf.1) (sq_nonneg ‖v‖),
    mul_le_mul_of_nonneg_left a (sq_nonneg δ),k,b,
    mul_le_mul_of_nonneg_right ha (mul_nonneg (sq_nonneg δ) (sq_nonneg ‖v‖))]

end KSVacuum.Oscillator.Mesh
