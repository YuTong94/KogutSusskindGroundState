import KSVacuum.FacePolynomial
import KSVacuum.ConfigurationSymmetry
import KSVacuum.ProductBasis

/-!
# Substituting products of links and inverse links into a spin cutoff
-/

noncomputable section
open Finset
open scoped InnerProductSpace Quaternion
namespace KSVacuum.Physical.Tensor
open Haar Test

abbrev PathMap (N : ℕ) := C(Config N,GroupQ)
variable {N k n : ℕ} {F G : PathMap N}

def project (e : Edge N) : PathMap N := ⟨fun U => U e,continuous_apply e⟩

def substitute (F : PathMap N) : Functions₁ →ₗ[ℂ] Functions N where
  toFun f := f.comp F
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def Degree (F : PathMap N) (k : ℕ) := ∀ a : ℍ, substitute F (letter a) ∈ cut N k

theorem Degree.mono (h : Degree F k) (hk : k ≤ n) : Degree F n :=
  fun a => cut_mono hk (h a)

theorem trivial_degree (N : ℕ) : Degree (1 : PathMap N) 0 :=
  fun a => scalar_mem N 0 (letter a 1)

theorem edge_degree (e : Edge N) : Degree (project e) 1 := fun a => coord_mem e a

theorem Degree.mul (h : Degree F k) (t : Degree G n) : Degree (F*G) (k+n) := by
  intro a
  have e : substitute (F*G) (letter a) = ∑ i,
      substitute F (letter (frame4 i)) * substitute G (letter (star (frame4 i)*a)) := by
    ext1 U
    rw [sum_apply]
    change (⟪a,reprQ (F U * G U)⟫_ℝ:ℂ) = _
    rw [map_mul,Poly.expand_product,Complex.ofReal_sum]
    apply sum_congr rfl
    intro i _
    rw [Complex.ofReal_mul]
    rfl
  rw [e]
  exact Submodule.sum_mem _ fun _ _ => cut_mul (h _) (t _)

theorem Degree.inv (h : Degree F k) : Degree (F⁻¹) k := by
  intro a
  have e : substitute F⁻¹ (letter a) = substitute F (letter (star a)) := by
    ext1 U
    change (⟪a,star (reprQ (F U))⟫_ℝ:ℂ) = (⟪star a,reprQ (F U)⟫_ℝ:ℂ)
    rw [inner_star_right]
  rw [e]
  exact h _

theorem cut_product {ι : Type} (s : Finset ι) (f : ι → Functions N) (d : ι → ℕ)
    (h : ∀ i, f i ∈ cut N (d i)) : ∏ i ∈ s, f i ∈ cut N (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [one_mem]
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi]
    exact cut_mul (h i) ih

theorem cut_power {f : Functions N} (h : f ∈ cut N n) (d : ℕ) :
    f^d ∈ cut N (n*d) := by
  induction d with
  | zero => simp [one_mem]
  | succ d ih =>
    rw [pow_succ,Nat.mul_succ]
    exact cut_mul ih h

theorem Degree.substitution (h : Degree F k) {f : Functions₁} (t : f ∈ polys n) :
    substitute F f ∈ cut N (k*n) := by
  induction t using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨d,hd,rfl⟩ := hy
    have e : substitute F (power d) =
        ∏ i, substitute F (letter (frame4 i)) ^ d i := by
      ext1 U
      change power d (F U) = _
      simp only [power,prod_apply,pow_apply]
      rfl
    rw [e]
    have t := cut_product univ _ _ fun i => cut_power (h (frame4 i)) (d i)
    rw [← mul_sum] at t
    exact cut_mono (Nat.mul_le_mul_left _ hd) t
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha

end KSVacuum.Physical.Tensor
