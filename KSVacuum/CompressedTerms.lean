import KSVacuum.CompressionLoss

/-!
# One source coefficient and its possible differentiated paths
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

def rAt (x : Ω → U.roots) (f : Ω → Legs U.links k) (w : Ω) :=
  radius (U.dist (x w)) (f w)

def slice (P : Block I A Ω) (x : Ω → U.roots) (f : Ω → Legs U.links k)
    (a : A) (i : I) (n : ℕ) :=
  (univ.filter fun w => P.pos w a = i).filter (fun w => rAt x f w = n)

structure Expansion (P : Block I A Ω) (x : Ω → U.roots) (f : Ω → Legs U.links k)
    (F : Tensor U k) (C p : ℝ) (m : ℕ) : Prop where
  compress : ∀ w, P.diam w ≤ 2*(rAt x f w:ℝ)/p+C
  count : ∀ a i n, (((P.slice x f a i n).image x).card:ℝ) ≤ C*(1+(n:ℝ))^m
  copies : ∀ y u, (∑ w ∈ univ.filter (fun w => x w = y ∧ f w = u), |P.mass w|) ≤
    C*(1+(radius (U.dist y) u:ℝ))^m*|F y u|

namespace Expansion
variable (h : P.Expansion x f F C p m)
include h

theorem term (hc : 0 ≤ C) (ha : 0 < α) (a : A) (i : I) (n : ℕ)
    (y : U.roots) (u : Legs U.links k) :
    let s := (P.slice x f a i n).filter fun w => x w = y
    exp (α*n) * (∑ w ∈ s with f w = u, P.bill (2*α) w) ≤
      (exp (2*α*(2*n/p+C)) * (C*(1+(n:ℝ))^m)) * (weight α (U.dist y) u * |F y u|) := by
  intro s
  let W := s.filter fun w => f w = u
  have a₁ (w : Ω) (hw : w ∈ W) :
      rAt x f w = n ∧ x w = y ∧ f w = u := by
    obtain ⟨q,g⟩ := mem_filter.mp hw
    obtain ⟨t,z⟩ := mem_filter.mp q
    exact ⟨(mem_filter.mp t).2,z,g⟩
  by_cases z : W.Nonempty
  · obtain ⟨w,hw⟩ := z
    obtain ⟨l,a₂,a₃⟩ := a₁ w hw
    rw [rAt,a₂,a₃] at l
    have g : (∑ v ∈ W, |P.mass v|) ≤ C*(1+(n:ℝ))^m*|F y u| := by
      apply le_trans (b := ∑ v ∈ univ.filter (fun v => x v = y ∧ f v = u), |P.mass v|)
      · apply sum_le_sum_of_subset_of_nonneg
        · exact fun v hv => mem_filter.mpr ⟨mem_univ _,(a₁ v hv).2⟩
        exact fun _ _ _ => abs_nonneg _
      simpa only [l] using h.copies y u
    have d : ∑ v ∈ W, P.bill (2*α) v ≤ exp (2*α*(2*n/p+C)) * (C*(1+(n:ℝ))^m*|F y u|) := by
      apply le_trans _ (mul_le_mul_of_nonneg_left g (exp_pos _).le)
      rw [mul_sum]
      apply sum_le_sum
      intro v hv
      have t := h.compress v
      rw [(a₁ v hv).1] at t
      unfold bill
      gcongr
    apply le_trans (mul_le_mul_of_nonneg_left d (exp_pos _).le)
    rw [weight,l]
    exact le_of_eq (by ring)
  change exp _ * (∑ w ∈ W, P.bill _ w) ≤ _
  rw [not_nonempty_iff_eq_empty.mp z,sum_empty,mul_zero]
  unfold weight
  positivity

end Expansion
end Block
end KSVacuum.Local
