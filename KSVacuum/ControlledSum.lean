import KSVacuum.Leakage

/-!
# Controlled selection on a finite work register

The larger space is a finite orthogonal sum of copies of the system
space. Selection acts on copy i by its indicated unitary.
-/

noncomputable section
open ContinuousLinearMap Finset
open scoped InnerProductSpace
namespace KSVacuum.LCU

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {ι : Type} [Fintype ι]

abbrev Work (ι E : Type) [Fintype ι] [NormedAddCommGroup E] :=
  PiLp 2 (fun _ : ι => E)

def controlled (u : ι → E →L[ℂ] E) : Work ι E →ₗ[ℂ] Work ι E where
  toFun v := WithLp.toLp 2 fun i => u i (v i)
  map_add' v w := by ext i; exact map_add (u i) _ _
  map_smul' c v := by ext i; exact map_smul (u i) _ _

variable [FiniteDimensional ℂ E]

def select (u : ι → E →L[ℂ] E) := (controlled u).toContinuousLinearMap

omit [CompleteSpace E] in
theorem select_at (u : ι → E →L[ℂ] E) (v : Work ι E) (i : ι) :
    select u v i = u i (v i) := rfl

theorem select_star (u : ι → E →L[ℂ] E) :
    star (select u) = select (fun i => star (u i)) := by
  ext1 v
  apply ext_inner_left ℂ
  intro w
  rw [star_eq_adjoint,adjoint_inner_right,PiLp.inner_apply,PiLp.inner_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [select_at,select_at,star_eq_adjoint,adjoint_inner_right]

theorem selected {u : ι → E →L[ℂ] E} (h : ∀ i, u i ∈ unitary (E →L[ℂ] E)) :
    select u ∈ unitary (Work ι E →L[ℂ] Work ι E) := by
  rw [_root_.Unitary.mem_iff,select_star]
  constructor
  · ext v i
    exact DFunLike.congr_fun (h i).1 (v i)
  · ext v i
    exact DFunLike.congr_fun (h i).2 (v i)

end KSVacuum.LCU
