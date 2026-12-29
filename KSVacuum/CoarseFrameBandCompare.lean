import KSVacuum.CoarseFrameBandPins
import KSVacuum.RectNeumannRemote
import KSVacuum.NeumannCompare

/-!
# The Hessian comparison on the two physical sets of scalar pins
-/

noncomputable section
open Finset
open scoped Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh.Band

open Atlas
variable {k n m l r R N M T : ℕ}
  [NeZero N] [NeZero M] [NeZero T] [NeZero n] [NeZero m] [NeZero l]
  (P : Mesh k N M T n m l) (w : Window k)
open Neumann Metric Real

variable {d : ℕ} {B L U : Edge n m l → GroupQ}
  {α c m₀ C R₀ A z : ℝ} {D : Box P.Scalar} {F Q W : Potential P.Scalar}
  {f : (Edge n m l → GroupQ) → (P.Scalar → ℝ) → ℝ}

theorem compares (g : Room k T l r R d)
    (a : Curvature B w.parent) (a₁ : Curvature L w.parent) (a₂ : Curvature U w.parent)
    (e₁ : B ∘ read n m l R false = L ∘ read n m l R false)
    (e₂ : B ∘ read n m l R true = U ∘ read n m l R true)
    (h : D.carrier ⊆ closedBall 0 w.core)
    (v : Presents D F (f B)) (v₁ : Presents D Q (f L)) (v₂ : Presents D W (f U))
    (q : P.Decays w 1 α C f) (p : 0 < α) (u : 0 < z) (b : 0 ≤ R₀)
    (t : ∀ i, D.hi i - D.lo i ≤ R₀) (depth : 2*(A*log (1/z)) ≤ (d:ℝ))
    (m : Neumann.Regular D F P.scalarGrid (2*α) c m₀)
    (m₁ : Neumann.Regular D Q P.scalarGrid (2*α) c m₀)
    (m₂ : Neumann.Regular D W P.scalarGrid (2*α) c m₀) :
    Comparison (rightPins P r) (leftPins P r) D F Q W P.scalarGrid
      (2*α) c m₀ (2*C) R₀ (multiplicity k * 8) 3 (A*log (1/z)) z := by
  have depth' : 2*(A*log (1/z)) ≤ ((d+4:ℕ):ℝ) :=
    depth.trans (Nat.cast_le.mpr (by omega))
  have dp : A*log (1/z) ≤ (d:ℝ) := by linarith only [depth,Nat.cast_nonneg (α := ℝ) d]
  refine ⟨m,m₁,m₂,(P.volume 0).2,by positivity,u,mul_nonneg zero_le_two q.nonneg,b,t,?_,?_,?_⟩
  · exact fun i => q.agreement p a a₁ (pin_agree P g e₁ i.property) depth' h v v₁
  · exact fun j => q.agreement p a a₂ (pin_agree P g e₂ j.property) depth' h v v₂
  exact fun i j => dp.trans (separated P g i j)

end KSVacuum.Haar.Forest.Rect.Mesh.Band
