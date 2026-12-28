import KSVacuum.PWProduct
import KSVacuum.PWUnitary

/-!
# The two controlled substitutions needed for the tree pullback
-/

noncomputable section
open Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.PW
open Haar

set_option maxRecDepth 8000

open Tensor
variable {N n m k : ℕ}

/-- True gives the left action, false the inverse right action. -/
def shear (b : Bool) (u v : GroupQ) := if b then u*v else v*u⁻¹

@[fun_prop] theorem continuous_shear (b : Bool) : Continuous (Function.uncurry (shear b)) := by
  cases b
  · exact continuous_snd.mul continuous_fst.inv
  · exact continuous_fst.mul continuous_snd

def targetLabel (b : Bool) (j : Idx n) (t : At j.1.val) : Idx n :=
  if b then ⟨j.1,t,j.2.2⟩ else ⟨j.1,j.2.1,t⟩

def controlLabel (b : Bool) (j : Idx n) (t : At j.1.val) : Idx n :=
  ⟨j.1,if b then j.2.1 else j.2.2,t⟩

def functionAt (b : Bool) (j : Idx n) (t : At j.1.val) : Functions₁ :=
  if b then phi (controlLabel b j t) else star (phi (controlLabel b j t))

def control (b : Bool) (j : Idx n) (t : At j.1.val) :=
  ((Real.sqrt ((j.1.val:ℝ)+1):ℂ)⁻¹) • functionAt b j t

theorem control_mem (b : Bool) (j : Idx n) (t : At j.1.val) :
    control b j t ∈ polys n := by
  apply Submodule.smul_mem
  unfold functionAt
  split
  · exact phi_mem _
  · exact polys_star (phi_mem _)

theorem control_left (j : Idx n) (t : At j.1.val) (u : GroupQ) :
    control true j t u = spin u j.2.1 t := by
  change (Real.sqrt ((j.1.val:ℝ)+1):ℂ)⁻¹ * psi j.2.1 t u = _
  rw [psi_spin,inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr (by positivity))]

theorem control_right (j : Idx n) (t : At j.1.val) (u : GroupQ) :
    control false j t u = spin u⁻¹ t j.2.2 := by
  change (Real.sqrt ((j.1.val:ℝ)+1):ℂ)⁻¹ * conj (psi j.2.2 t u) = _
  rw [psi_spin,spin_inv,map_mul,Complex.conj_ofReal,
    inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr (by positivity))]

theorem shear_phi (b : Bool) (j : Idx n) (u v : GroupQ) :
    phi j (shear b u v) =
    ∑ t : At j.1.val, control b j t u * phi (targetLabel b j t) v := by
  cases b
  · change psi j.2.1 j.2.2 (v*u⁻¹) =
      ∑ t : At j.1.val, control false j t u * psi j.2.1 t v
    simp only [control_right,psi_spin,spin_mul,mul_sum]
    exact sum_congr rfl fun i _ => by ring
  · change psi j.2.1 j.2.2 (u*v) =
      ∑ t : At j.1.val, control true j t u * psi t j.2.2 v
    simp only [control_left,psi_spin,spin_mul,mul_sum]
    exact sum_congr rfl fun i _ => by ring

end KSVacuum.Physical.PW
