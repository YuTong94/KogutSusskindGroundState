import KSVacuum.CoverKernelSpanTimeTangent
import KSVacuum.VarianceRootDeck

/-!
# Deck translations preserve the physical quadratic minimum
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas TreeChart TreeChart.Series Linearized
open Uneven
open Uneven.Slab.Elliptic.Exhaustion hiding origin project
open Energy.Flow
open scoped Quaternion
variable {k n m l N M T : ℕ} {P : Mesh k N M T n m l}
  {u z : Energy.Lattice}
open Filter Topology

variable {n₀ m₀ l₀ X Y d : ℕ} [NeZero N] [NeZero M] [NeZero T]
  {g f : AxisMap d} {c B β γ J K : ℝ} {D : Responses g f c}
  (a : ParentTiling n₀ m₀ l₀ N M T)
  (q₁ : g.Repeats n₀ X) (q₂ : f.Repeats m₀ Y)
  (grid : CompleteGrid g f c B β) (hc : 0 < c)
  (cells : Assignment D γ J K) (lγ : 0 < γ)
  (zero : a.vertex (project N M T z) = 0)

include q₁ q₂ grid hc cells lγ zero

/-- Pass exact deck invariance of the classical energy to the quadratic
coefficient at the trivial connection. -/
theorem ParentTiling.leading_shift {A : Edge N M T → ℍ} (sk : Linearized.Skew A) :
    leading D (A ∘ movedEdge N M T z) = leading D A := by
  have p := exponential_tangent (colourField A)
  rw [imaginary_colourField _ sk] at p
  have b := classical_limit (moved_tangent z p) cells lγ
  apply tendsto_nhds_unique b
  apply (classical_limit p cells lγ).congr'
  refine Eventually.of_forall fun t => ?_
  exact congrArg ((t⁻¹^2:ℝ) * ·)
    (a.classicalPart_shift (exponential (colourField A) t) q₁ q₂ grid hc
      (project N M T z) zero).symm

variable [NeZero n] [NeZero m] [NeZero l]

/-- Translate a minimizer. To test minimality, move the arbitrary competitor
back to the old coordinates. No uniqueness of the minimizing field is used. -/
theorem TimeMove.least (b : TimeMove P u z) {R : Edge n m l → Color}
    {A : Edge N M T → ℍ} (h : LeastLift P D R A) :
    LeastLift P D (R ∘ movedEdge n m l u) (A ∘ movedEdge N M T z) := by
  refine ⟨fun e => h.1 _,?_,?_⟩
  · rw [b.read h.1,h.2.1]
    rfl
  intro Y s r
  let H := Y ∘ movedEdge N M T (-z)
  have e : H ∘ movedEdge N M T z = Y := by
    funext i
    simp only [H,Function.comp_apply,movedEdge_cancel]
  have sk : Linearized.Skew H := fun _ => s _
  have cr : Linearized.read P H = imaginary R := by
    have v := b.read sk
    rw [e,r] at v
    funext i
    obtain ⟨j,rfl⟩ := movedEdge_surj n m l u i
    exact (congrFun v j).symm
  have c₀ := a.leading_shift q₁ q₂ grid hc cells lγ zero sk
  rw [e] at c₀
  rw [c₀,a.leading_shift q₁ q₂ grid hc cells lγ zero h.1]
  exact h.2.2 H sk cr

end KSVacuum.Haar.Forest.Rect.Mesh
