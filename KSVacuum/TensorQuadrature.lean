import KSVacuum.LinkQuadrature
import KSVacuum.PolynomialWaves

/-!
# Exactness on the lattice

The node weights and the integrals factor in precisely the same way
on box monomials. Extend by linearity to all words of bounded degree.
-/

noncomputable section
open MeasureTheory Finset
open scoped InnerProductSpace Quaternion
namespace KSVacuum.Quadrature
open Physical Physical.Test Haar

variable {N d : ℕ}

theorem box_eval (r : Box N d) (U : Config N) :
    boxWord r U = ∏ e, (moments d (U e) (fun i => r (e,i)):ℂ) := by
  rw [boxWord,monomial,prod_apply,Fintype.prod_prod_type]
  simp only [pow_apply,coord_eval,moments,position,Complex.ofReal_prod,
    Complex.ofReal_pow]

namespace Rule
variable (R : Rule d)

def sample (f : Config N → ℂ) := ∑ i : R.Label N, (R.mass i:ℂ) * f (R.config i)

theorem box_integral (r : Box N d) :
    ∫ U, boxWord r U ∂law N = R.sample (boxWord r) := by
  let g (e : Edge N) (q : GroupQ) := (moments d q (fun i => r (e,i)):ℂ)
  have k (e : Edge N) : ∫ q, g e q ∂probability =
      ∑ i, (R.weight i:ℂ) * g e (R.node i) := R.exact_complex _
  simp_rw [box_eval]
  change ∫ U, ∏ e, g e (U e) ∂law N = _
  rw [integral_fintype_prod_eq_prod (E := fun _ : Edge N => GroupQ) g]
  simp_rw [k]
  rw [Fintype.prod_sum,sample]
  refine sum_congr rfl fun i _ => ?_
  rw [prod_mul_distrib,mass,Complex.ofReal_prod,box_eval]
  rfl

theorem integrate {f : Functions N} (hf : f ∈ cut N d) :
    ∫ U, f U ∂law N = R.sample f := by
  have h := box_bound N d hf
  have int (v : Functions N) : Integrable v (law N) :=
    v.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  clear hf
  induction h using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨r,rfl⟩ := hy
    exact R.box_integral _
  | zero => simp [sample]
  | add a b _ _ ha hb =>
    simp only [add_apply,integral_add (int a) (int b),ha,hb,sample,
      mul_add,sum_add_distrib]
  | smul c a _ ha =>
    simp only [smul_apply,smul_eq_mul,integral_const_mul,ha,sample,
      mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _

end Rule
end KSVacuum.Quadrature
