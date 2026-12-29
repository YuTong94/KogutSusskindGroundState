import KSVacuum.RootedJetReplica

/-!
# Convergence of the two tensor lists from the nested values alone
-/

noncomputable section
open Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace ENNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas
variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (x : Vert N M T) (v : Vert n m l)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
open Hessian Cube.Matrix Finset
open StarBlock Atlas.ArrayChart
variable (H : Vert n m l → GroupQ) (V : Edge n m l → GroupQ) (U : Edge N M T → GroupQ)
  (w : Window k) (y : P.Residual → Color)
open TreeChart TreeChart.Series Hessian.Coordinates Metric
open Uneven.Slab.Elliptic.Exhaustion.Energy.Flow
variable {d : ℕ} {g f : Uneven.AxisMap d} {c α γ J K σ A : ℝ}
  {D : Responses g f c} {G : Entries} (s₀ : Series.Admissible G α A) (p : 0 < α)
  (a₀ : Assignment D γ J K) (lγ : 0 < γ) (t : ClassicalSymmetry G) (b : Curvature V w.parent)
  (u : P.Scalar → ℝ)
variable (hσ : |σ| ≤ 1) {L R ε : ℝ}
  (T₀ : P.Scalar → Vert n m l → GroupQ) (e₀ : 0 ≤ ε)
variable {B β z E : ℝ} {X Y : ℕ} (q₁ : g.Repeats N X) (q₂ : f.Repeats M Y)
  (grid : CompleteGrid g f c B β) (hc : 0 < c)
  (cells : Assignment D γ J (8192*B)) (bB : 0 < B)
variable {δ : ℝ} (b₀ : Curvature V δ) (i : P.Scalar)
variable (size : FitsWindow n m l (depthAt w α A γ J B))
  (small : δ ≤ curvatureLimit w α A γ J B)

attribute [local irreducible] totalCost supplementCost forceLimit tolerance
open Real
open Uneven.Slab.Elliptic.Exhaustion hiding origin project
variable {j : ℕ} {F : Coefficient r} {R₀ : Energy.Lattice → Series.Slot → Series.Slot → ℝ}
  (pA : 0 ≤ A) (symm : SlotSymmetry G) (gs : LowerSymmetry G)
  (per : RepeatingOutputs N M T G)
attribute [local irreducible] freeRadius curvatureLimit zLimit cubeRadius chargeWidth
attribute [local irreducible] childPrice parentPrice higherPrice chartRadius
attribute [local irreducible] parentExteriorRate parentExteriorCost

variable {S : ℕ} {ν U : ℝ}

include s₀ p lγ t q₁ q₂ grid hc cells bB size

theorem ReplicaValues.jet_limit (e : P.ReplicaValues w α A γ J B D G S ν U) (u : 0 < ν) :
    EntryLimit atTop (P.replicatedJets w α A γ J B D G)
      (P.coverEntries w α A γ J B D G) := by
  have c := P.physical_bounds w s₀ p lγ t q₁ q₂ grid hc cells bB size
  have y := P.replica_bounds w s₀ p lγ t q₁ q₂ grid hc cells bB size
  have hv : 0 < rootJetRate w α A γ J B := c.rate
  refine compare_limit (E := replicaPrice w α A γ J B U) (replicationRate_pos hv u)
    (tendsto_id : Tendsto (id : ℕ → ℕ) atTop atTop) ?_
  filter_upwards [e.nested] with i h
  filter_upwards [h,eventually_ge_atTop i] with j v b
  exact (P.replica_nested b).entries_close w (y i) (y j) (v b) u (replica_fits i) le_rfl b

include symm per in
theorem cover_equation (hr : r ∈ rowDegrees j)
    (lim₀ : P.RowConvergence w α A γ J B D R₀)
    (e : P.ReplicaValues w α A γ J B D G S ν U) (u : 0 < ν)
    {S' : ℕ} {ν' U' : ℝ}
    (e' : P.ReplicaValues w α A γ J B D (lowerEntries j r G) S' ν' U') (u' : 0 < ν') :
    P.coverEntries w α A γ J B D G j r =
      (P.rowTransfer R₀).diagonal j (G j r) +
      P.coverEntries w α A γ J B D (lowerEntries j r G) j r :=
  P.cover_recursion w s₀ p lγ t q₁ q₂ grid hc cells bB size symm per hr lim₀
    (e.jet_limit P w s₀ p lγ t q₁ q₂ grid hc cells bB size u)
    (e'.jet_limit P w (lower_admissible j r s₀) p lγ (lower_symmetric j r t)
      q₁ q₂ grid hc cells bB size u')

open MeshTiling
attribute [local irreducible] orderRate orderPrice

include per in
theorem physical_jet_limit :
    EntryLimit atTop (P.replicatedJets w α A γ J B D G) (P.coverEntries w α A γ J B D G) := by
  have h := replica_values (P := P) w q₁ q₂ grid hc per.classical per.lower s₀ p lγ cells t bB size
    (size.mono (Nat.zero_le _))
  have e := order_range (P := P) w 1 q₁ q₂ grid hc s₀ p lγ cells t bB (trivial n m l) size
    (curvatureLimit_pos bB w α A γ J).le
  exact h.jet_limit P w s₀ p lγ t q₁ q₂ grid hc cells bB size e.1

include symm per in
theorem physical_equation (hr : r ∈ rowDegrees j)
    (lim₀ : P.RowConvergence w α A γ J B D R₀) :
    P.coverEntries w α A γ J B D G j r =
      (P.rowTransfer R₀).diagonal j (G j r) +
      P.coverEntries w α A γ J B D (lowerEntries j r G) j r :=
  P.cover_recursion w s₀ p lγ t q₁ q₂ grid hc cells bB size symm per hr lim₀
    (P.physical_jet_limit w s₀ p lγ t q₁ q₂ grid hc cells bB size per)
    (P.physical_jet_limit w (lower_admissible j r s₀) p lγ (lower_symmetric j r t)
      q₁ q₂ grid hc cells bB size (per.truncate j r))

end KSVacuum.Haar.Forest.Rect.Mesh
