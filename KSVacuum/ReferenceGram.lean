import KSVacuum.SystemPair

/-!
# A positive reference matrix independent of temporal angle
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab

variable {x y p c t : ℝ}
open scoped ComplexConjugate

variable {k m N : ℕ} [NeZero m] [NeZero N] {g f : AxisMap k}
    (h : g.Regular m N) (p' : f.Regular m N)

open scoped InnerProductSpace
open LinearMap

variable {D : ℂ} {B : ℝ} (a : Parameters D c t B)

variable {D' : ℂ} {t' : ℝ} (a' : Parameters D' c t' B) {τ σ : ℝ}

def mainGram (k : ℕ) (c : ℝ) (N : ℕ) [NeZero N] : Fields N →ₗ[ℂ] Fields N :=
  LinearMap.id + (adjoint (A k 0 c 1 N)).comp (A k 0 c 1 N) +
    (G k 0 N).comp (adjoint (G k 0 N))

def gram (k : ℕ) (c : ℝ) (N m : ℕ) [NeZero N] : System N m →ₗ[ℂ] System N m :=
  (mainGram k c N).prodMap LinearMap.id

def quadratic (k : ℕ) (c : ℝ) (v : System N m) :=
  ‖v.1‖^2 + ‖A k 0 c 1 N v.1‖^2 + ‖adjoint (G k 0 N) v.1‖^2 + ‖v.2.1‖^2 + ‖v.2.2‖^2

def graph (k : ℕ) (c : ℝ) (v : System N m) := √(quadratic k c v)

theorem graph_nonneg (v : System N m) : 0 ≤ graph k c v := sqrt_nonneg _

theorem graph_sq (v : System N m) : graph k c v^2 = quadratic k c v :=
  Real.sq_sqrt (by unfold quadratic; positivity)

theorem main_pair (x y : Fields N) :
    ⟪x,mainGram k c N y⟫_ℂ =
      ⟪x,y⟫_ℂ + ⟪A k 0 c 1 N x,A k 0 c 1 N y⟫_ℂ +
      ⟪adjoint (G k 0 N) x,adjoint (G k 0 N) y⟫_ℂ := by
  simp only [mainGram,LinearMap.add_apply,LinearMap.id_apply,LinearMap.comp_apply,
    inner_add_right,adjoint_inner_right (A k 0 c 1 N),adjoint_inner_left]

theorem gram_pair (v w : System N m) :
    bracket v (gram k c N m w) =
      ⟪v.1,w.1⟫_ℂ + ⟪A k 0 c 1 N v.1,A k 0 c 1 N w.1⟫_ℂ +
      ⟪adjoint (G k 0 N) v.1,adjoint (G k 0 N) w.1⟫_ℂ +
      ⟪v.2.1,w.2.1⟫_ℂ + ⟪v.2.2,w.2.2⟫_ℂ := by
  change ⟪v.1,mainGram k c N w.1⟫_ℂ + ⟪v.2.1,w.2.1⟫_ℂ + ⟪v.2.2,w.2.2⟫_ℂ = _
  rw [main_pair]

theorem gram_self (v : System N m) : bracket v (gram k c N m v) = (graph k c v:ℂ)^2 := by
  rw [← Complex.ofReal_pow,graph_sq,gram_pair,quadratic]
  simp only [Complex.ofReal_add,Complex.ofReal_pow,inner_self_eq_norm_sq_to_K]
  rfl

theorem gram_symm (v w : System N m) :
    bracket v (gram k c N m w) = bracket (gram k c N m v) w := by
  rw [← bracket_symm w]
  simp only [gram_pair,map_add,inner_conj_symm]

end KSVacuum.Uneven.Slab
