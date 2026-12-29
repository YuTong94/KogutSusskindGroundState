import KSVacuum.RootedJetTiling
import KSVacuum.RootedJetResponse

/-!
# Exact response to repeated parent angles from the repeated stationary field
-/

noncomputable section
open Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace ENNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas TreeChart TreeChart.Series Linearized Real Finset
open Uneven.Slab.Elliptic.Exhaustion hiding origin project
open Energy.Flow
variable {N M T N' M' T' n m l n' m' l' k : ℕ}
  {P : Mesh k N M T n m l} {Q : Mesh k N' M' T' n' m' l'}
  [NeZero N] [NeZero M] [NeZero T] [NeZero N'] [NeZero M'] [NeZero T']
  [NeZero n] [NeZero m] [NeZero l] [NeZero n'] [NeZero m'] [NeZero l']
  {L : (Edge n m l → Color) →ₗ[ℝ] (Edge N M T → ℍ)}
  {L' : (Edge n' m' l' → Color) →ₗ[ℝ] (Edge N' M' T' → ℍ)}
  (h : ParentTiling N M T N' M' T') (u : ParentTiling n m l n' m' l')
variable (w : Window k) {d : ℕ} {g f : Uneven.AxisMap d} {c α γ J A B β : ℝ}
  {D : Responses g f c} {X Y : ℕ} (p : 0 < α) (lγ : 0 < γ)
  (q₁ : g.Repeats N X) (q₂ : f.Repeats M Y)
  (grid : CompleteGrid g f c B β) (hc : 0 < c)
  (cells : Assignment D γ J (8192*B)) (bB : 0 < B)
  (size : FitsWindow n m l (depthAt w α A γ J B))
  (pA : 0 ≤ A)
attribute [local irreducible] totalCost supplementCost forceLimit tolerance
attribute [local irreducible] curvatureLimit freeRadius cubeRadius

include p lγ q₁ q₂ grid hc cells bB size pA

theorem response_path (P : Mesh k N M T n m l) (Z : Edge n m l → Color) :
    Tangent (fun s => P.saddleField w α A γ J B D 0 0 (exponential Z s))
      (P.responseLift w α A γ J B D Z) := by
  have a := P.stationary_tangent w (absent_admissible α pA) p lγ absent_symmetric
    (σ := 0) (by norm_num) q₁ q₂ grid hc cells bB size (exponential_tangent Z)
  rw [colourField_imaginary] at a
  exact a

theorem MeshTiling.response (a : MeshTiling P Q) :
    CopiesLift a.child a.parent (P.responseLift w α A γ J B D) (Q.responseLift w α A γ J B D) := by
  intro Z
  obtain ⟨_,r₁⟩ := MeshTiling.lift_period q₁ a.child.east
  obtain ⟨_,r₂⟩ := MeshTiling.lift_period q₂ a.child.north
  have y := response_path w p lγ q₁ q₂ grid hc cells bB size pA P Z
  have z := response_path w p lγ r₁ r₂ grid hc cells bB (a.parent.fits size) pA Q (a.parent.angles Z)
  apply z.eq_of_near (a.child.tangent y)
  filter_upwards [(exponential_tangent Z).small (curvatureLimit_pos bB w α A γ J)] with s hs
  have g₀ : RepeatingClassical N M T 0 := fun _ _ _ _ _ => rfl
  exact a.saddleField w (exponential Z s) q₁ q₂ grid hc g₀ (absent_admissible α pA)
    p lγ cells absent_symmetric bB hs size le_rfl 0 (by norm_num)

end KSVacuum.Haar.Forest.Rect.Mesh
