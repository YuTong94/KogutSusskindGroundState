import KSVacuum.VarianceSymmetryScalarOrbit
import KSVacuum.VarianceSymmetryAgreement

/-!
# Cover data are independent of repeated periods, and the scalar scales with their index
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
variable {d X Y : ℕ} {g f : Uneven.AxisMap d} {c B β γ α J A : ℝ}
    {D : Responses g f c} {G : Entries} (w : Window k)
variable (q₁ : g.Repeats N X) (q₂ : f.Repeats M Y)
    (grid : CompleteGrid g f c B β) (hc : 0 < c) (g₀ : RepeatingClassical N M T G)
variable (s₀ : Series.Admissible G α A) (p : 0 < α) (lγ : 0 < γ)
    (cells : Assignment D γ J (8192*B))
variable (t : ClassicalSymmetry G) (bB : 0 < B) (g₁ : RepeatingLower N M T G) (s₁ : LowerSymmetry G)
  (size : FitsWindow n m l (depthAt w α A γ J B))
attribute [local irreducible] totalCost supplementCost forceLimit tolerance
attribute [local irreducible] freeRadius curvatureLimit zLimit cubeRadius chargeWidth
include q₁ q₂ grid hc g₀ s₀ p lγ cells t bB g₁ s₁ size

attribute [local irreducible] orderRate orderPrice rootJetPrice rootJetExterior rootJetRate

variable {z : ℝ}

theorem cover_consistency (hz : 0 < z) (uz : z ≤ 1) :
    P.coverEntries w α A γ J B D G = Q.coverEntries w α A γ J B D G ∧
    Q.coverScalar w α A γ J B D G z = h.degree * P.coverScalar w α A γ J B D G z := by
  obtain ⟨_,r₁⟩ := lift_period q₁ h.child.east
  obtain ⟨_,r₂⟩ := lift_period q₂ h.child.north
  have q := h.parent.fits size
  have a := P.physical_limits w s₀ p lγ t s₁ q₁ q₂ grid hc cells bB size g₀ g₁ hz uz
  have b := Q.physical_limits w s₀ p lγ t s₁ r₁ r₂ grid hc cells bB q (g₀.tiled h.child)
    (g₁.tiled h.child) hz uz
  have v := order_range (P := P) w 1 q₁ q₂ grid hc s₀ p lγ cells t bB (trivial n m l) size
    (curvatureLimit_pos bB w α A γ J).le
  have c := P.physical_bounds w s₀ p lγ t q₁ q₂ grid hc cells bB size
  have p₀ := replicationRate_pos c.rate v.1
  have u (i : ℕ) := replicated_values (P := P) w q₁ q₂ grid hc g₀ g₁ s₀ p lγ cells t bB size i (h.aligned i)
  constructor
  · apply limitEntries_eq_of_close (E := replicaPrice w α A γ J B (orderPrice w α A γ J B))
      p₀ a.1 b.1
    intro i
    exact (h.aligned i).entries_close w (P.replica_bounds w s₀ p lγ t q₁ q₂ grid hc cells bB size i)
      (Q.replica_bounds w s₀ p lγ t r₁ r₂ grid hc cells bB q i) (u i) v.1
      (replica_fits i) le_rfl le_rfl
  symm
  apply limit_equal_of_exp
    (E := h.degree * (4*|orderPrice w α A γ J B| * Fintype.card (Vert n m l) / z))
    p₀ (a.2.2.const_mul h.degree) b.2.2
  apply Eventually.of_forall
  intro i
  have d := (h.aligned i).scalar_close w P (u i) c.rate v.1 c.curvature hz uz
  simp only [replicatedScalar,h.repeated_scale w q₁ q₂ grid hc g₀ s₀ p lγ cells t bB g₁ size (Q.replica_tiling i) z]
  rw [← mul_sub,abs_mul,abs_of_pos h.degree_pos,mul_assoc h.degree]
  exact mul_le_mul_of_nonneg_left d h.degree_pos.le

end MeshTiling

end KSVacuum.Haar.Forest.Rect.Mesh
