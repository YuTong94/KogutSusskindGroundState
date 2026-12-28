import KSVacuum.CompressedTerms

/-!
# A uniform 2α diameter estimate from the α radius estimate

Both the possible roots and the differentiated paths can have polynomial
multiplicity. The estimate does not depend on a translation group.
-/

noncomputable section
open Finset Real
namespace KSVacuum.Local

variable {i j k m n r : ℕ} {p α C : ℝ}
open scoped Classical
variable {A B H X Y Z : Type}

variable {U V W : Level}
variable {I Ω Ξ : Type} {b c : ℝ}
namespace Block
variable {P : Block I A Ω} {Q : Block I B Ξ}
variable [Fintype Ω] {F : Tensor U k} {x : Ω → U.roots} {f : Ω → Legs U.links k}

namespace Expansion
variable (h : P.Expansion x f F C p m)
include h

theorem shell (l : Bounded α F b) (hb : 0 ≤ b) (hc : 0 ≤ C) (ha : 0 < α)
    (hp : 5 ≤ p) (a : A) (i : I) (n : ℕ) :
    ∑ w ∈ P.slice x f a i n, P.bill (2*α) w ≤ fixedPrice α C m * b * exp (-α/10)^n := by
  let s := P.slice x f a i n
  let z := C*(1+(n:ℝ))^m
  let e := exp (2*α*(2*n/p+C))
  have ez : 0 ≤ e := (exp_pos _).le
  have zz : 0 ≤ z := by unfold z; positivity
  have one (y : U.roots) : exp (α*n) * (∑ w ∈ s with x w = y, P.bill (2*α) w) ≤ e*z*b := by
    rw [← sum_fiberwise _ f,mul_sum]
    apply le_trans _ (mul_le_mul_of_nonneg_left (l y) (mul_nonneg ez zz))
    rw [size,mul_sum]
    exact sum_le_sum fun u _ => h.term hc ha a i n y u
  have e₁ : ∀ w ∈ s, x w ∈ s.image x := fun w hw => mem_image_of_mem x hw
  apply le_of_mul_le_mul_left _ (exp_pos (α*n))
  rw [← sum_fiberwise_of_maps_to e₁,mul_sum]
  calc
    _ ≤ ∑ _ ∈ s.image x, e*z*b := sum_le_sum fun y _ => one y
    _ = ((s.image x).card:ℝ) * (e*z*b) := by simp
    _ ≤ z * (e*z*b) := mul_le_mul_of_nonneg_right (h.count a i n) (by positivity)
    _ = z^2 * e * b := by ring
    _ ≤ _ := by
      convert mul_le_mul_of_nonneg_right (compression ha hp C m n) hb using 1
      ring

theorem bound (l : Bounded α F b) (hb : 0 ≤ b) (hc : 0 ≤ C) (ha : 0 < α)
    (hp : 5 ≤ p) :
    P.Bound (2*α) (fixedPrice α C m * b * (1-exp (-α/10))⁻¹) := by
  intro a i
  unfold pinned
  rw [← sum_filter]
  apply radial_sum _ (rAt x f) _ (exp_pos _).le (exp_lt_one_iff.mpr (by linarith))
    (mul_nonneg (fixedPrice_nonneg ha C m) hb)
  exact h.shell l hb hc ha hp a i

end Expansion
end Block
end KSVacuum.Local
