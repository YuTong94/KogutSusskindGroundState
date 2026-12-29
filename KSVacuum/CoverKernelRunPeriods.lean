import KSVacuum.CoverKernelRunBridge
import KSVacuum.RootedJetGridInvariant
import KSVacuum.VarianceSymmetryConsistency

/-!
# Tensor and scalar comparison across arbitrary periods
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms
variable {k N M T n m l N' M' T' n' m' l' : ℕ}

variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
  [NeZero n'] [NeZero m'] [NeZero l'] [NeZero N'] [NeZero M'] [NeZero T']
  {P : Mesh k N M T n m l} {Q : Mesh k N' M' T' n' m' l'}
  {c B β α A γ J z : ℝ} {X Y X' Y' : ℕ} {G : Entries}

attribute [local irreducible] totalCost supplementCost forceLimit tolerance curvatureLimit

/-- Equality of the tensor list and of the scalar per parent site for
any two boxes representing the same covering arrays. -/
theorem common_periods (w : Window k) (u v : AxisResponses c) (e : u = v)
    (x : P.east.axis = Q.east.axis) (y : P.north.axis = Q.north.axis)
    (r : P.time.axis = Q.time.axis)
    (q₁ : u.g.Repeats N X) (q₂ : u.f.Repeats M Y)
    (q₁' : v.g.Repeats N' X') (q₂' : v.f.Repeats M' Y')
    (grid : CompleteGrid u.g u.f c B β) (hc : 0 < c)
    (g₀ : RepeatingOutputs N M T G) (g₀' : RepeatingOutputs N' M' T' G)
    (s₀ : Series.Admissible G α A) (p : 0 < α) (lγ : 0 < γ)
    (cells : Assignment u.D γ J (8192*B)) (t : ClassicalSymmetry G) (bB : 0 < B)
    (s₁ : LowerSymmetry G)
    (size : FitsWindow n m l (depthAt w α A γ J B))
    (size' : FitsWindow n' m' l' (depthAt w α A γ J B)) (hz : 0 < z) (uz : z ≤ 1) :
    P.parityEntries w α A γ J B u.D G = Q.parityEntries w α A γ J B v.D G ∧
    P.coverScalar w α A γ J B u.D G z / Fintype.card (Vert n m l) =
      Q.coverScalar w α A γ J B v.D G z / Fintype.card (Vert n' m' l') := by
  subst v
  let a := P.copiesAlong_tiling n' m' l'
  let b := P.common_tiling Q x y r
  have h := a.cover_consistency w q₁ q₂ grid hc g₀.classical s₀ p lγ cells t bB
    g₀.lower s₁ size hz uz
  have d := b.cover_consistency w q₁' q₂' grid hc g₀'.classical s₀ p lγ cells t bB
    g₀'.lower s₁ size' hz uz
  refine ⟨congrArg parityMean (h.1.trans d.1.symm),?_⟩
  trans (P.copiesAlong n' m' l').coverScalar w α A γ J B u.D G z /
      Fintype.card (Vert (n*n') (m*m') (l*l'))
  · rw [h.2,a.degree_parent,mul_div_mul_left _ _ a.degree_pos.ne']
  rw [d.2,b.degree_parent,mul_div_mul_left _ _ b.degree_pos.ne']

end KSVacuum.Haar.Forest.Rect.Mesh
