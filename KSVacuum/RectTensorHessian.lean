import KSVacuum.RectTensorLimit
import KSVacuum.RectJetEnergy
import KSVacuum.RectJetLine

/-!
# Flat Fréchet gradient and exact Hessian of every interpolated classical energy
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.TreeChart.Series

open Atlas Linearized Multiplicative
variable {k n m l r N M T : ℕ}
  (x : Vert N M T) (z : Fin 3 → ℤ) (i : Fin 3)
  {U : ℝ → Edge N M T → GroupQ} {A : Edge N M T → ℍ}
  (h : Tangent U A)
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
open Energy (Lattice)
variable (v u : Energy.Lattice) (e : Index) (a : Fin 3)
variable [NeZero N] [NeZero M] [NeZero T]
variable {g f : Uneven.AxisMap k} {c γ J K B δ : ℝ} {D : Responses g f c}
open Finset Real
variable {d L : ℕ} {α C : ℝ}
variable {V W : Edge N M T → GroupQ} (I : Slots d) {F : Coefficient d}
open Mesh Local
variable {G : Entries} (b : Admissible G α C) (p : 0 < α)
  {X Y : ℕ} {β : ℝ} (r₁ : g.Repeats N X) (r₂ : f.Repeats M Y)
  (j : CompleteGrid g f c B β) (hc : 0 < c)
variable [NeZero n] [NeZero m] [NeZero l]
  (P : Mesh L N M T n m l) (w : Window L) (Z : P.Residual → Color)
  (s : ℝ) (cells : Assignment D γ J (8192*B)) (bB : 0 < B) (lγ : 0 < γ)
open Jets
include b p cells lγ

theorem smooth_classical (r : ℕ) :
    ContDiffAt ℝ r (fiberEnergy P w D G s 1) 0 := by
  refine classical_family b p cells lγ P w (V := fun _ => 1) (y := id)
    (fun e => .const _) ?_ (P.trivial_mem w) s r
  exact contDiffAt_pi.mp contDiffAt_id

theorem gradient_zero : fderiv ℝ (fiberEnergy P w D G s 1) 0 = 0 := by
  ext Z
  have h := (smooth_classical b p P w s cells lγ 1).differentiableAt (by norm_num)
  have q := (hasDerivAt_id (0:ℝ)).smul_const Z
  simp only [id_eq,one_smul] at q
  exact (h.hasFDerivAt.comp_hasDerivAt_of_eq 0 q (zero_smul ℝ Z).symm).unique
    (fiber_rate b p P w Z s cells lγ)

include r₁ r₂ j hc bB

theorem hessian_identity :
    fderiv ℝ (fderiv ℝ (fiberEnergy P w D G s 1)) 0 Z Z =
      2 * leading D (Linearized.velocity P w Z) :=
  (hessian_limit (smooth_classical b p P w s cells lγ 2) Z (fiber_zero P w s)
    (fiber_rate b p P w Z s cells lγ) (fiber_limit b p r₁ r₂ j hc P w Z s cells bB lγ).2).2

theorem hessian_gap :
    2 * gapConstant L B * euclidean P Z ≤
      fderiv ℝ (fderiv ℝ (fiberEnergy P w D G s 1)) 0 Z Z := by
  rw [hessian_identity b p r₁ r₂ j hc P w Z s cells bB lγ,mul_assoc]
  exact mul_le_mul_of_nonneg_left (leading_gap r₁ r₂ j hc P w Z cells bB) (by norm_num)

end KSVacuum.Haar.Forest.Rect.TreeChart.Series
