import KSVacuum.VarianceRootPolynomial
import KSVacuum.LocalJetMatrix

/-!
# Retaining the distinguished site in a Laplacian or ordered gradient contraction
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance.Roots

variable {I : Type} [Fintype I] {x : I → ℝ} {f g : (I → ℝ) → ℝ}
  {p : (I → ℝ) → I → ℝ} {i : I} {U A : Fields I} {r s n : ℕ}
open Hessian Hessian.Coordinates
variable {G : Hessian.Grid I} {B C V α β : ℝ} {d t : ℕ}
  (geo : G.Growth V d) (v : 0 ≤ V) (e : 0 < α)

theorem finite_root {J : Type} {F : J → (I → ℝ) → ℝ} {S : Finset J}
    (h : ∀ j ∈ S, Test x n (attenuate G α i) B (F j)) :
    Test x n (attenuate G α i) (S.card*B) (fun y => ∑ j ∈ S, F j y) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [card_empty,Nat.cast_zero,zero_mul,sum_empty]
    exact Test.constant (by simp) (fun _ => (exp_pos _).le)
  | @insert j S a ih =>
    have b := ih fun k hk => h k (mem_insert_of_mem hk)
    have z := (h j (mem_insert_self ..)).add b
    simp only [sum_insert a,card_insert_of_notMem a,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    rwa [add_comm (_ * B)]

theorem root_sub (a : Test x n (attenuate G α i) B f)
    (b : Test x n (attenuate G α i) C g) :
    Test x n (attenuate G α i) (B+C) (fun y => f y - g y) := by
  simpa only [abs_neg,abs_one,one_mul,neg_one_mul,sub_eq_add_neg] using a.add (b.scale (-1))

def rootPairCost (V α B C : ℝ) (d n : ℕ) := 2^n*B*C*price V (α/2) d

include geo v e

theorem root_lap (a : Test x (n+2) (attenuate G α i) B f) :
    Test x n (attenuate G (α/4) i) (B*price V α d) (lap f) := by
  have u : ∑ j, B*attenuate G (α/2) i j ≤ B*price V α d := by
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (geo.shell v e i) a.pos
  apply Test.total (A := fun j => grad j (grad j f)) _ u
  intro j
  exact ((a.separate j).derivative j).weaken (by linarith) le_rfl le_rfl

theorem root_pair_price (b : 0 ≤ B) (c : 0 ≤ C) (i : I) (n : ℕ) :
    (∑ j, 2^n*(B*attenuate G (α/2) i j)*(C*exp (α/4*G.d i j))) ≤
      rootPairCost V α B C d n := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (geo.shell v (half_pos e) i)
    (by positivity : 0 ≤ 2^n*B*C))
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  have y : attenuate G (α/2) i j * exp (α/4*G.d i j) = exp (-(α/2/2)*G.d i j) := by
    rw [attenuate,← exp_add]
    congr 1
    ring
  rw [← y]
  exact le_of_eq (by ring)

theorem root_pair (a : Test x (n+1) (attenuate G α i) B f) (b : Spatial G α (n+1) C x g) :
    Test x n (attenuate G (α/4) i) (rootPairCost V α B C d n) (join f g) := by
  apply Test.total (A := fun j y => grad j f y * grad j g y)
    _ (root_pair_price geo v e a.pos b.pos i n)
  intro j
  have y := (a.separate j).weaken (by linarith : α/4 ≤ α/2) le_rfl le_rfl
  have u := (b.anchored le_rfl j).weaken (by linarith : α/4 ≤ α) le_rfl le_rfl
  exact y.product (u.move (by positivity) i)

end KSVacuum.Perturbed.Variance.Roots
