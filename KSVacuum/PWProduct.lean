import KSVacuum.PWIntegrate

/-!
# Product and conjugation rules for the single-link cutoffs
-/

noncomputable section
open Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.PW
open Haar

set_option maxRecDepth 8000

open Tensor Test
variable {n m : ℕ}

theorem power_add (u v : Fin 4 → ℕ) : power (u+v) = power u * power v := by
  simp only [power,Pi.add_apply,pow_add,prod_mul_distrib]

theorem power_times (u : Fin 4 → ℕ) (hu : ∑ i, u i ≤ m) {g : Functions₁} (hg : g ∈ polys n) :
    power u * g ∈ polys (m+n) := by
  induction hg using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨v,hv,rfl⟩ := hy
    refine Submodule.subset_span ⟨u+v,?_,(power_add _ _).symm⟩
    simp only [Pi.add_apply,sum_add_distrib]
    exact Nat.add_le_add hu hv
  | zero => simp
  | add a b _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ha

theorem polys_mul {f g : Functions₁} (hf : f ∈ polys m) (hg : g ∈ polys n) :
    f*g ∈ polys (m+n) := by
  induction hf using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨u,hu,rfl⟩ := hy
    exact power_times u hu hg
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ha

theorem polys_star {f : Functions₁} (hf : f ∈ polys n) : star f ∈ polys n := by
  induction hf using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨u,hu,rfl⟩ := hy
    have e : star (power u) = power u := by
      ext1 q
      change conj (power u q) = power u q
      simp only [power,prod_apply,pow_apply,map_prod,map_pow]
      refine prod_congr rfl fun i _ => ?_
      rw [show conj (letter (frame4 i) q) = letter (frame4 i) q from Complex.conj_ofReal _]
    rw [e]
    exact Submodule.subset_span ⟨u,hu,rfl⟩
  | zero => simp
  | add a b _ _ ha hb => rw [star_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [star_smul]; exact Submodule.smul_mem _ _ ha

theorem expand_bracket {f : Functions₁} (hf : f ∈ polys n) (q : GroupQ) :
    f q = ∑ i : Idx n, bracket (phi i) f * phi i q := by
  obtain ⟨c,h⟩ := Tensor.expand hf
  have e (i : Idx n) : bracket (phi i) f = c i := by
    rw [bracket]
    simp_rw [h,mul_sum]
    rw [integral_finsetSum _ (fun _ _ => Quadrature.Hopf.int_compact (by fun_prop))]
    simp_rw [mul_comm (conj _) (c _ * _),mul_assoc (c _) _ (conj _),integral_const_mul,phi_ortho]
    simp
  simp_rw [e]
  exact h q

end KSVacuum.Physical.PW
