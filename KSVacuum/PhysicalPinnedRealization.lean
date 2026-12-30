import KSVacuum.PhysicalPinnedMoments
import KSVacuum.PhysicalPinnedCompression
import KSVacuum.PhysicalPinnedSpatial

/-!
# Identification of the Hamiltonian by its spin coefficients and finite compressions
-/

noncomputable section
open Filter Topology Finset MeasureTheory
open scoped InnerProductSpace ComplexConjugate LinearPMap
namespace KSVacuum.Physical.FixedBox.Casimir

open UniformGap (Domain Space includeState)
open Poly Tensor
open PW.Micro.Evolution (coeff)
open Fundamental (matrixLaw coordinates magneticSum)
variable {N m : ℕ} [NeZero N] {hm : 1 < m} {x u : ℝ}

omit [NeZero N] in
theorem spin_energy {n : ℕ} (i : Multi N n) :
    PW.energy i = ∑ e, ((PW.profile i e : ℝ)/2) * ((PW.profile i e : ℝ)/2 + 1) := by
  apply sum_congr rfl
  intro e _
  rw [Test.weight]
  ring

theorem spin_equation (d : Resolution hm N x u) (hx : 0 < x) (v y : Space N) :
    (v,y) ∈ d.hamiltonian.graph ↔ ∀ n (i : Multi N n),
      coeff i y.val = (x:ℂ)/2 *
        (((∑ e, ((PW.profile i e : ℝ)/2) * ((PW.profile i e : ℝ)/2 + 1) : ℝ) : ℂ) *
          coeff i v.val) + coeff i (multiplier (NeZero.pos N) hm x u v.val) := by
  rw [coefficient_equation d hx]
  simp only [spin_energy]

/-- All three descriptions specify the same unbounded operator. The core
uses finite-spin inputs, the coefficient equation tests all tensor modes,
and the convergence test uses the actual compressed matrices. -/
def Realization (hm : 1 < m) (x u : ℝ) (H : Space N →ₗ.[ℂ] Space N) : Prop :=
  closure (finiteGraph hm N x u) = (H.graph : Set (Space N × Space N)) ∧
    (∀ v, v ∈ H.domain ↔ ∃ k : Space N, SpinAction v k) ∧
    (∀ v : Space N, v.val ∈ domain (NeZero.pos N) .physical ↔
      ∃ C : ℝ, ∀ n, (∑ i : Multi N n, PW.energy i * ‖coeff i v.val‖^2) ≤ C) ∧
    (∀ v : Space N, v ∈ H.domain ↔
      ∃ C : ℝ, ∀ n, (∑ i : Multi N n, (PW.energy i)^2 * ‖coeff i v.val‖^2) ≤ C) ∧
    (∀ v y : Space N, (v,y) ∈ H.graph ↔ ∀ n (i : Multi N n),
      coeff i y.val = (x:ℂ)/2 *
        (((∑ e, ((PW.profile i e : ℝ)/2) * ((PW.profile i e : ℝ)/2 + 1) : ℝ) : ℂ) *
          coeff i v.val) + coeff i (multiplier (NeZero.pos N) hm x u v.val)) ∧
    (∀ v : Hilbert N, ∀ᵐ V ∂matrixLaw N,
      coordinates N (multiplier (NeZero.pos N) hm x u v) V =
        (((2*(N:ℝ)^2 * magneticSum V + u * Spatial.windingPin hm V)/x : ℝ) : ℂ) *
          coordinates N v V) ∧
    ∀ v y, (v,y) ∈ H.graph ↔ Tendsto (finiteOutput hm x u v) atTop (𝓝 y)

theorem realization (d : Resolution hm N x u) (hx : 0 < x) :
    Realization hm x u d.hamiltonian :=
  ⟨core d hx,operator_domain d hx,form_domain,operator_moment d hx,
    spin_equation d hx,Spatial.action_ae hm x u,graph_limit d hx⟩

theorem Realization.unique {H K : Space N →ₗ.[ℂ] Space N}
    (h : Realization hm x u H) (k : Realization hm x u K) : H = K :=
  LinearPMap.eq_of_eq_graph (SetLike.ext' (h.1.symm.trans k.1))

end KSVacuum.Physical.FixedBox.Casimir
