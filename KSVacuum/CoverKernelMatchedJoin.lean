import KSVacuum.CoverKernelMatchedGather
import KSVacuum.VarianceRootExteriorPair

/-!
# Joining a local derivative to the derivative of the complete finite sum
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

namespace Compare
variable {I J X Y : Type}
    {G : Grid I} {H : Grid J} {p : J → I} {q : Y → X}
    {ρ : X → I} {σ : Y → J} {L S M R α β B C D V E : ℝ}
    {i : I} {j : J} {d : ℕ}

open Coordinates Perturbed.Variance
variable [Fintype I] [Fintype J]
    {f : (I → ℝ) → ℝ} {g : (J → ℝ) → ℝ}
    {x : I → ℝ} {y : J → ℝ}

open Perturbed.Variance.Roots
variable [Fintype X] [Fintype Y]

variable (h : Correspondence G H p q ρ σ L V D d)
    (a : 0 < α) (b : 0 < β) (t : α ≤ β)
    (r : 0 < R) (s : 0 ≤ B) (c : 0 ≤ C)


def joinPrice (V β B C R E M : ℝ) (d : ℕ) :=
  sumPrice (B*E) (slopeCost B C R*E+B*M) (price V β d)

include h b r s c in
theorem Correspondence.join_nonneg (e : 0 ≤ E) (m : 0 ≤ M) :
    0 ≤ joinPrice V β B C R E M d :=
  sumPrice_nonneg (mul_nonneg s e)
    (add_nonneg (mul_nonneg (slope_nonneg s c r) e) (mul_nonneg s m))
    (price_nonneg h.volume b d)

variable {f' : (I → ℝ) → ℝ} {g' : (J → ℝ) → ℝ}
include h a b t r s c

theorem Correspondence.pair (u : LocalTest G β B (p j) f) (v : LocalTest H β B j g)
    (m : Similar H p j L R α C f g)
    (e₀ : 0 ≤ E) (m₀ : 0 ≤ M)
    (u' : ∀ x i, |grad i f' x| ≤ E) (v' : ∀ y i, |grad i g' y| ≤ E)
    (m' : ∀ S, 0 ≤ S → 2*S ≤ L → ∀ x y, Aligned H p j S (R/2) x y →
      ∀ i, H.d j i < S/2 → |grad (p i) f' x - grad i g' y| ≤ M * exp (-(α/16)*S)) :
    Similar H p j L (R/2) (α/32) (joinPrice V β B C R E M d)
      (Perturbed.Variance.join f f') (Perturbed.Variance.join g g') := by
  intro S z e x y l
  have w := slope_nonneg s c r
  rw [show -(α/32)*S = -(α/8/2)*(S/2) by ring]
  refine h.scalar.contract j (fun i => grad i f x * grad i f' x)
    (fun i => grad i g y * grad i g' y)
    b.le (by linarith only [a,t] : α/8 ≤ β) (div_nonneg z zero_le_two)
    (by linarith only [z,e]) (mul_nonneg s e₀)
    (add_nonneg (mul_nonneg w e₀) (mul_nonneg s m₀))
    (h.left.shell h.volume b _) (h.right.shell h.volume b _) ?_ ?_ ?_
  · intro i
    rw [abs_mul,mul_right_comm B]
    exact mul_le_mul ((u x).charged i).value (u' x i) (abs_nonneg _) (by positivity)
  · intro i
    rw [abs_mul,mul_right_comm B]
    exact mul_le_mul ((v y).charged i).value (v' y i) (abs_nonneg _) (by positivity)
  intro i hi
  have r₁ := m.gradient h.separated r a.le c z e
    (show H.d j i < S from hi.trans_le (half_le_self z))
    (fun z => (u z).plain.mono (by norm_num)) (fun z => (v z).plain.mono (by norm_num)) l
  have r₂ := relax w le_rfl
    (mul_le_mul_of_nonneg_right (show -(α/2) ≤ -(α/16) by linarith only [a]) z) r₁
  apply (split_product s r₂ (u' x (p i)) ((v y).derivative i).value
    (m' S z e x y l i hi)).trans_eq
  rw [show -(α/8)*(S/2) = -(α/16)*S by ring]
  ring

end Compare

end KSVacuum.Hessian.Cover
