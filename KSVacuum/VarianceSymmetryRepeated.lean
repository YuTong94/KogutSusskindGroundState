import KSVacuum.VarianceSymmetryField
import KSVacuum.VarianceSymmetryMultiplicity
import KSVacuum.VarianceRootDeck

/-!
# Exact scaling of the classical energy under period replication
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

variable {k N M T n m l N' M' T' n' m' l' : ℕ}
variable {P : Mesh k N M T n m l} {Q : Mesh k N' M' T' n' m' l'}

namespace MeshTiling
variable (h : MeshTiling P Q)

variable [NeZero N] [NeZero M] [NeZero T] [NeZero n] [NeZero m] [NeZero l]
variable [NeZero N'] [NeZero M'] [NeZero T'] [NeZero n'] [NeZero m'] [NeZero l']

open Atlas TreeChart TreeChart.Series
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {d X Y : ℕ} {g f : Uneven.AxisMap d} {c B β γ α J A δ σ : ℝ}
    {D : Responses g f c} {G : Entries}
    (w : Window k) (V : Edge n m l → GroupQ)

theorem fields (x : P.Scalar → ℝ) :
    Q.fields w (V ∘ h.parent.edge) (Q.bundle (x ∘ h.scalar)) =
      P.fields w V (P.bundle x) ∘ h.child.edge :=
  h.morph.field V (P.bundle x) w

variable (q₁ : g.Repeats N X) (q₂ : f.Repeats M Y)
    (grid : CompleteGrid g f c B β) (hc : 0 < c) (g₀ : RepeatingClassical N M T G)
variable (U : Edge N M T → GroupQ)

include q₁ q₂ grid hc in
theorem quadratic_sum :
    classicalPart D (U ∘ h.child.edge) = h.degree * classicalPart D U := by
  rw [classicalPart,classicalPart,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  refine Eq.trans ?_ (h.child_sum (fun x => D.value (root x) (datum (root x) U a)))
  exact sum_congr rfl fun x _ => h.child.datum_project q₁ q₂ grid hc U x a

theorem term_sum {r : ℕ} {H : Coefficient r} (p : RepeatingEntry N M T H) :
    Series.term H (U ∘ h.child.edge) = h.degree * Series.term H U := by
  rw [Series.term,Series.term]
  refine Eq.trans ?_ (h.child_sum (fun x => evaluate H (root x) U))
  exact sum_congr rfl fun x _ => h.child.evaluate_project p U x

include g₀ in
theorem higher_sum : higher G (U ∘ h.child.edge) = h.degree * higher G U := by
  rw [higher,higher,mul_sum]
  exact sum_congr rfl fun r hr => h.term_sum U (g₀ r hr)

include q₁ q₂ grid hc g₀ in
theorem classical (σ : ℝ) (x : P.Scalar → ℝ) :
    Q.classical w D G σ (V ∘ h.parent.edge) (x ∘ h.scalar) =
      h.degree * P.classical w D G σ V x := by
  simp only [Mesh.classical,Function.comp_apply,fiberEnergy,h.fields w V x,classicalEnergy]
  rw [h.quadratic_sum q₁ q₂ grid hc,h.higher_sum g₀,mul_add,mul_left_comm σ]

end MeshTiling

end KSVacuum.Haar.Forest.Rect.Mesh
