import KSVacuum.SaddleEstimate

/-!
# Uniform invertibility in the dual of the slab energy space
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

variable {Y : Fields N} {l : Fields m} {u : Nodes m} {X : ℝ}

include h p' a

theorem solution_bound {x : Fields N} {b : Fields m} {z : Nodes m}
    (hx : 0 ≤ X) (r : dual k D c t X x)
    (s : saddle g f D c t N m (Y,l,u) = (x,b,z)) :
    W k D c t Y + ‖l‖ + ‖u‖ ≤ inverseBound B * (X + ‖b‖ + ‖z‖) := by
  change (row g f D c t Y l u,L g f N m Y,-M g f N m (residual g f D Y u)) = _ at s
  obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj s |>.imp_right Prod.mk.inj
  exact estimate h p' a hx r

theorem saddle_injective : Function.Injective (saddle g f D c t N m) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  rintro ⟨Y,l,u⟩ q
  have j := solution_bound h p' a (x := 0) (b := 0) (z := 0) le_rfl dual_zero q
  simp only [norm_zero,add_zero,mul_zero,W] at j
  have s : ‖Y‖ + ‖l‖ + ‖u‖ ≤ 0 := by
    linarith only [j,norm_nonneg (A k D c t N Y),norm_nonneg (adjoint (G k D N) Y)]
  have b : ‖Y‖ = 0 ∧ ‖l‖ = 0 ∧ ‖u‖ = 0 := by
    constructor
    · linarith [norm_nonneg Y,norm_nonneg l,norm_nonneg u]
    constructor <;> linarith [norm_nonneg Y,norm_nonneg l,norm_nonneg u]
  simp only [norm_eq_zero] at b
  rw [b.1,b.2.1,b.2.2]
  rfl

theorem saddle_bijective : Function.Bijective (saddle g f D c t N m) :=
  ⟨saddle_injective h p' a,LinearMap.injective_iff_surjective.mp (saddle_injective h p' a)⟩

def solve (h : g.Regular m N) (p' : f.Regular m N) (a : Parameters D c t B) :
    System N m ≃ₗ[ℂ] System N m :=
  (LinearEquiv.ofBijective (saddle g f D c t N m) (saddle_bijective h p' a)).symm

theorem solve_eq (v : System N m) : saddle g f D c t N m (solve h p' a v) = v :=
  (LinearEquiv.ofBijective (saddle g f D c t N m)
    (saddle_bijective h p' a)).apply_symm_apply v

theorem solve_bound (x : Fields N) (b : Fields m) (z : Nodes m) (hx : 0 ≤ X)
    (r : dual k D c t X x) :
    let v := solve h p' a (x,b,z)
    W k D c t v.1 + ‖v.2.1‖ + ‖v.2.2‖ ≤ inverseBound B * (X + ‖b‖ + ‖z‖) := by
  intro v
  exact solution_bound h p' a hx r (Y := v.1) (l := v.2.1) (u := v.2.2) (solve_eq h p' a _)

end KSVacuum.Uneven.Slab
