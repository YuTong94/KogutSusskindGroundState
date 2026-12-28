import KSVacuum.MeshIntegral
import KSVacuum.MeshComparison

/-!
# An exact pin factor on each retained time

The twist at closure preserves the pin. Thus the two endpoint half
costs give one ordinary insertion at the first time.
-/

noncomputable section
open Real Finset
namespace KSVacuum.Oscillator.Mesh
open Hodge LinearMap
open scoped InnerProductSpace

variable {N M m : ℕ} (hn : 0 < N) (r : Plan N M)
  {δ α x y : ℝ}

open Haar MeasureTheory
variable {t : ℝ} {n : ℕ}

def P (x : Vector N) := potential hn r (expand (basis hn r 0) x)

theorem P_invariant (g : GroupQ) (x : Vector N) :
    P hn r (induced (basis hn r 0) (Colour.rotation hn g) x) = P hn r x := by
  let b := basis hn r 0
  have h : expand b (induced b (Colour.rotation hn g) x) = Colour.rotation hn g (expand b x) :=
    expand_unique _ _ _ fun _ => rfl
  rw [P,P,potential,potential,h,Colour.rotated,Colour.pin]

theorem string_pin (δ α : ℝ) (x y : Vector N) (z : Fin n → Vector N) :
    string hn r δ α x y z = string hn r δ 0 x y z *
      exp (-(α*δ) * ((P hn r x+P hn r y)/2 + ∑ i, P hn r (z i))) := by
  induction n generalizing x with
  | zero =>
    simp only [string,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    rw [split_transfer,mul_comm _ (transfer hn r δ 0 x y),mul_assoc,← exp_add]
    unfold P
    congr 2
    ring
  | succ n ih =>
    rw [string,string,ih,split_transfer,Fin.sum_univ_succ]
    have e : -(α*δ)*((P hn r x+P hn r y)/2+(P hn r (z 0)+∑ i, P hn r (Fin.tail z i))) =
        -(α*δ/2)*P hn r x + -(α*δ/2)*P hn r (z 0) +
        -(α*δ)*((P hn r (z 0)+P hn r y)/2+∑ i, P hn r (Fin.tail z i)) := by ring
    simp only [Fin.tail] at e ⊢
    rw [e,exp_add,exp_add]
    unfold P
    ring

theorem twist_pin (δ α : ℝ) (g : GroupQ) (z : Fin (n+1) → Vector N) :
    twisted hn r δ α g z = twisted hn r δ 0 g z *
      exp (-(α*δ)*∑ i, P hn r (z i)) := by
  rw [twisted,twisted,string_pin,P_invariant,Fin.sum_univ_succ,add_self_div_two]
  rfl

def inserted (δ α : ℝ) (n : ℕ) :=
  ∫ g, (∫ z : Fin (n.pred+1) → Vector N, twisted hn r δ 0 g z *
    exp (-(α*δ)*∑ i, P hn r (z i))) ∂probability

theorem inserted_eq (δ α : ℝ) (n : ℕ) : inserted hn r δ α n = integral hn r δ α n := by
  unfold inserted integral
  simp_rw [twist_pin hn r δ α]

theorem log_eq (hm : 1 < m) (hd : 0 < δ) (hf : Fine m δ)
    (ha : 1/2 ≤ α) (hu : α ≤ 1) (n : ℕ) :
    Weak.gaussianLog hn hm n δ α =
      log (inserted hn (Plan.manuscript m hm N).2 δ α n) := by
  have k (i : Index N) := lt_of_lt_of_le (by norm_num : (0:ℝ) < 2/5)
    (floor hn hm hd hf ha hu i)
  rw [Weak.gaussianLog,inserted_eq,sampled_eq hn _ hd (by linarith) k]

end KSVacuum.Oscillator.Mesh
