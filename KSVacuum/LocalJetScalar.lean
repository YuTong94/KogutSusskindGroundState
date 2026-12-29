import KSVacuum.LocalJetComposition

/-!
# A scalar extensive observable composed with a localized vector map
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Hessian.Coordinates

open Perturbed.Variance
variable {I : Type} [Fintype I] {x : I → ℝ} {n r s : ℕ}
  {f g : (I → ℝ) → ℝ} {B C A V α β : ℝ} {w : I → ℝ}
  {G : Grid I}
variable {i j : I} (p : 0 < α) {F : (I → ℝ) → I → ℝ}
  (geo : G.Growth V s) (hV : 0 ≤ V)

def scalarRate (α : ℝ) (n : ℕ) := min (α/4) (composeRate α n) / 2
def scalarCost (V α B C : ℝ) (s n : ℕ) := 2^n*(composeCost V α C s n*B)*C*price V (α/2) s

include p in
theorem scalar_rate (n : ℕ) : 0 < scalarRate α n :=
  half_pos (lt_min (by positivity) (compose_rate p n).1)

include p geo hV
variable (c : 0 ≤ C)
include c

theorem scalar_cost (b : 0 ≤ B) (n : ℕ) (i : I) (m : β ≤ α/4) :
    (∑ j, 2^n*(composeCost V α C s n*B)*(C*attenuate G (α/2) j i)*exp (β*G.d i j)) ≤
      scalarCost V α B C s n := by
  have u := zero_le_one.trans (compose_cost p hV c n (s := s))
  unfold scalarCost
  apply le_trans _ (mul_le_mul_of_nonneg_left (geo.shell hV (half_pos p) i) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  have l : attenuate G (α/2) j i * exp (β*G.d i j) ≤ exp (-(α/2/2)*G.d i j) := by
    rw [attenuate_symm,attenuate,← exp_add,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right m (G.nonneg i j)]
  exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left l
    (by positivity : 0 ≤ 2^n*(composeCost V α C s n*B)*C))

theorem Spatial.compose (a : Spatial G α (n+1) B (F x) f)
    (u : VectorTest G α (n+1) C x F) :
    Spatial G (scalarRate α n) (n+1) (scalarCost V α B C s n) x (f ∘ F) := by
  let β := min (α/4) (composeRate α n)
  have e : 0 ≤ β := (lt_min (by positivity : 0 < α/4) (compose_rate p n).1).le
  have b := a.pos
  have q := zero_le_one.trans (compose_cost p hV c n (s := s))
  have v := price_nonneg hV (half_pos p) s
  refine Spatial.assemble (α := β) (a.smooth.comp x u.smooth)
    (by unfold scalarCost; positivity) ?_
  intro i
  apply Test.congr _ (grad_chain a.smooth u.smooth i)
  apply Test.total _ (scalar_cost (β := β) p geo hV c b n i (min_le_left ..))
  intro j
  have t := (a.anchored (r := n) le_rfl j).compose p geo hV c
    (u.weaken le_rfl (Nat.le_succ n))
  have w := ((u j).separate i).weaken
    ((show β ≤ α/4 from min_le_left ..).trans (by linarith : α/4 ≤ α/2)) le_rfl le_rfl
  exact ((t.weaken (min_le_right ..) le_rfl le_rfl).product w).move e i

end KSVacuum.Hessian.Coordinates
