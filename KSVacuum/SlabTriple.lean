import KSVacuum.SlabStiffness

/-!
# The three-component symbol, in forward-difference phases
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab

variable {x y p c t : ℝ}
open scoped ComplexConjugate

abbrev Triple := Fin 3 → ℂ

def square (z : Triple) := ‖z 0‖^2 + ‖z 1‖^2 + ‖z 2‖^2
def momentum (q : Triple) := √(‖q 0‖^2 + ‖q 1‖^2)
def dot (q z : Triple) := conj (q 0)*z 0 + conj (q 1)*z 1 + conj (q 2)*z 2

def spatial (q z : Triple) := q 0*z 1 - q 1*z 0
def timeX (q z : Triple) := q 2*z 0 - q 0*z 2
def timeY (q z : Triple) := q 2*z 1 - q 1*z 2

def electric (q z : Triple) := ‖timeX q z‖^2 + ‖timeY q z‖^2
def magnetic (q z : Triple) := ‖spatial q z‖^2

def form (c t : ℝ) (q z : Triple) :=
  c⁻¹ * electric q z + stiffness c (momentum q) t * magnetic q z

theorem square_pos (z : Triple) : 0 ≤ square z := by unfold square; positivity
theorem momentum_sq (q : Triple) : momentum q ^ 2 = ‖q 0‖^2 + ‖q 1‖^2 :=
  Real.sq_sqrt (by positivity)

theorem dot_self (q : Triple) : dot q q = (square q : ℂ) := by
  simp only [dot,square,Complex.sq_norm,Complex.ofReal_add,Complex.normSq_eq_conj_mul_self]

theorem lagrange (q z : Triple) :
    square q * square z = ‖dot q z‖^2 + electric q z + magnetic q z := by
  apply Complex.ofReal_injective
  simp only [square,dot,electric,magnetic,spatial,timeX,timeY,
    Complex.sq_norm,Complex.ofReal_add,Complex.ofReal_mul,Complex.normSq_eq_conj_mul_self,
    map_sub,map_mul,map_add,starRingEnd_self_apply]
  ring

theorem orthogonal (q z : Triple) (h : dot q z = 0) (b : ℂ) :
    square (z + b • q) = square z + ‖b‖^2 * square q := by
  have a : dot q (z + b • q) = b * square q := by
    rw [← dot_self]
    simp only [dot,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at *
    linear_combination h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add,Complex.ofReal_mul,← dot_self,← dot_self]
  have s : dot (z + b • q) (z + b • q) = dot z z + b * conj (dot q z) +
      conj b * dot q (z + b • q) := by
    simp only [dot,Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_add,map_mul,starRingEnd_self_apply]
    ring
  rw [s,h,map_zero,mul_zero,add_zero,a,Complex.sq_norm,
    Complex.normSq_eq_conj_mul_self]
  ring

theorem form_invariant (q z : Triple) (b : ℂ) :
    form c t q (z + b • q) = form c t q z := by
  have a : ∀ i j, q i * (z+b • q) j - q j * (z+b • q) i = q i*z j - q j*z i := by
    intro i j
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  simp only [form,electric,magnetic,timeX,timeY,spatial,a]

end KSVacuum.Uneven.Slab
