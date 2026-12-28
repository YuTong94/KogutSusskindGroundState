import KSVacuum.FiniteHamiltonian
import KSVacuum.CrossTerm
import KSVacuum.FormTransfer

/-!
# The discarded block of a spin projection

Projection is the adjoint of the Hilbert-space inclusion, restricted
to the form domain. Only the electric energy estimate on its complement
depends on the choice of spins.
-/

noncomputable section
open scoped InnerProductSpace
namespace KSVacuum.Physical
open ContinuousLinearMap

variable {N m : ℕ} {hn : 0 < N} {hm : 1 < m} {j : Sector}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  (U : E →ₗᵢ[ℂ] States hn j)

attribute [local instance] complete

def projection : States hn j →ₗ[ℂ] E :=
  (adjoint (inclusion U).toContinuousLinearMap).toLinearMap.comp (domain hn j).subtype

def kept (v : States hn j) := U (projection U v)

def dropped (v : States hn j) := v - kept U v

theorem recombine (v : States hn j) : kept U v + dropped U v = v := add_sub_cancel _ _

theorem projection_inner (v : States hn j) (w : E) :
    ⟪w,projection U v⟫_ℂ = ⟪U w,v⟫_ℂ :=
  adjoint_inner_right (inclusion U).toContinuousLinearMap w v.val

theorem projection_left (v : E) : projection U (U v) = v :=
  DFunLike.congr_fun (inclusion U).adjoint_comp_self v

theorem dropped_orthogonal (v : States hn j) (w : E) : ⟪U w,dropped U v⟫_ℂ = 0 := by
  rw [dropped,kept,inner_sub_right,← projection_inner,U.inner_map_map,sub_self]

theorem pythagoras (v : States hn j) :
    ‖projection U v‖^2 + ‖dropped U v‖^2 = ‖v‖^2 := by
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
    (dropped_orthogonal U v (projection U v))
  rw [show U (projection U v) + dropped U v = v from recombine U v,U.norm_map] at h
  simpa only [sq] using h.symm

theorem project_le (v : States hn j) : ‖projection U v‖^2 ≤ ‖v‖^2 := by
  linarith [pythagoras U v,sq_nonneg ‖dropped U v‖]

def SpinFloor (J : ℝ) := ∀ v,
  casimir (kept U v) + J^2*‖dropped U v‖^2 ≤ casimir v

def threshold (N : ℕ) (x₀ J ζ : ℝ) := x₀*J^2/2 - budget N x₀ ^ 2/ζ

variable {U} {x u x₀ J ζ a b r t : ℝ}
  {h : TwoLevels (States hn j) a b} {k : TwoLevels E r t}

def SpinFloor.transfer (f : SpinFloor U J) (hx₀ : 0 < x₀) (hx : x₀ ≤ x)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hζ : 0 < ζ) (hf : h.form = form hn hm j x u)
    (hk : k.form = energy U hm x u) :
    FormTransfer h k 1 (threshold N x₀ J ζ) ζ where
  map := projection U
  contraction := project_le U
  bound v := by
    have he : casimir (kept U v) + J^2*‖dropped U v‖^2 ≤
        casimir (kept U v + dropped U v) := by rw [recombine]; exact f v
    have e := lower_block hx₀ hx hu hu' hm hζ _ _ he
    rw [recombine,kept,U.norm_map] at e
    rw [hf,hk,energy,one_mul,threshold,← pythagoras U v,add_sub_cancel_left]
    linarith only [e,mul_nonneg hζ.le (sq_nonneg ‖dropped U v‖)]

def liftTransfer (hf : h.form = form hn hm j x u) (hk : k.form = energy U hm x u) :
    FormTransfer k h 1 b 0 where
  map := U.toLinearMap
  contraction v := le_of_eq (congrArg (·^2) (U.norm_map v))
  bound v := by
    change 1*h.form (U v) + b*(‖v‖^2 - ‖U v‖^2) ≤ _
    rw [hf,hk,energy,U.norm_map]
    simp

end KSVacuum.Physical
