import KSVacuum.RectJetAction
import KSVacuum.RectFamilyDensity

/-!
# The rescaled energy including the exact Jacobian on the admitted domain
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Jets

open Finset
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {A : Type} [NormedRing A] [NormedAlgebra ℝ A]
    {n r : ℕ} {C D K L : ℝ}
open Atlas
variable {U V : E → GroupQ}
open TreeChart TreeChart.Series
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {N M T k d : ℕ} [NeZero N] [NeZero M] [NeZero T]
  {u : E} {W : E → Edge N M T → GroupQ}
  (h : ∀ i, FamilyAt u (fun t => W t i))
  {α γ J R c : ℝ} {P : Coefficient d} {g f : Uneven.AxisMap k} {Y : Responses g f c}
  {H : Entries} (s : Admissible H α R) (p : 0 < α)
  (a : Assignment Y γ J K) (l : 0 < γ)
open Mesh
variable {L₀ m l₀ b₀ : ℕ} [NeZero m] [NeZero l₀] [NeZero b₀]
  (P₀ : Mesh L₀ N M T m l₀ b₀) (w : Window L₀)
  {V : E → Edge m l₀ b₀ → GroupQ} {y : E → P₀.Residual → Color}
  (hV : ∀ e, FamilyAt u (fun t => V t e)) (hy : ∀ e, ContDiffAt ℝ ω (fun t => y t e) u)
  (b₁ : (V u,y u) ∈ P₀.domain w)

def energy (Y : Responses g f c) (H : Entries) (z : ℝ)
    (V : Edge m l₀ b₀ → GroupQ) (y : P₀.Residual → Color) :=
  z * Series.action Y H z (P₀.fields w V y) -
    z * Real.log (P₀.jacobi w.star P₀.pivot P₀.origin (V,y))

theorem split_energy (z : ℝ) (q : z ≠ 0)
    (V : Edge m l₀ b₀ → GroupQ) (y : P₀.Residual → Color) :
    energy P₀ w Y H z V y = fiberEnergy P₀ w Y H 1 V y +
      z * (corrections H z (P₀.fields w V y) -
        Real.log (P₀.jacobi w.star P₀.pivot P₀.origin (V,y))) := by
  rw [energy,Series.action,fiberEnergy,mul_add,← mul_assoc,mul_inv_cancel₀ q,one_mul,
    mul_sub,add_sub_assoc]

include s p a l hV hy b₁

theorem classical_family (σ : ℝ) (n : ℕ) :
    ContDiffAt ℝ n (fun t => fiberEnergy P₀ w Y H σ (V t) (y t)) u :=
  classical_smooth (P₀.fields_family hV hy w b₁) s p a l σ n

theorem energy_family (z : ℝ) (n : ℕ) :
    ContDiffAt ℝ n (fun t => energy P₀ w Y H z (V t) (y t)) u :=
  (contDiffAt_const.mul (action_smooth (P₀.fields_family hV hy w b₁) s p a l z n)).sub
    (contDiffAt_const.mul (P₀.log_density_family hV hy w b₁ n))

end KSVacuum.Haar.Forest.Rect.Jets
