import KSVacuum.PhysicalPinnedBand
import KSVacuum.PhysicalPinnedSum

/-!
# The physical operator is the graph closure of its action on finite spins
-/

noncomputable section
open Filter Topology Finset
open scoped InnerProductSpace ComplexConjugate LinearPMap
namespace KSVacuum.Physical.FixedBox.Casimir

open UniformGap (Domain Space includeState)
open Poly Tensor
open PW.Micro.Evolution (coeff mode)
variable {N m : ℕ} [NeZero N] {hm : 1 < m} {x u : ℝ}

/-- Insert a finite-spin physical vector in the invariant Hilbert space. -/
def insertBand {n : ℕ} (a : band (NeZero.pos N) .physical n) : Space N :=
  includeState (embed (NeZero.pos N) .physical n a)

/-- The kinetic part acts inside each finite band. The multiplication
potential is applied without a projection on the output. -/
def finiteGraph (hm : 1 < m) (N : ℕ) [NeZero N] (x u : ℝ) : Set (Space N × Space N) :=
  {p | ∃ (n : ℕ) (a : band (NeZero.pos N) .physical n), p =
    (insertBand a, ((x:ℂ)/2) • insertBand (kinetic (embed (NeZero.pos N) .physical n) a)
      + potential hm x u (insertBand a))}

theorem limit_in_core (hm : 1 < m) (x u : ℝ) {v k : Space N} (h : BandAction v k) :
    (v, ((x:ℂ)/2) • k + potential hm x u v) ∈ closure (finiteGraph hm N x u) := by
  have a := (limit v).prodMk_nhds (((limit k).const_smul ((x:ℂ)/2)).add
    (((potential hm x u).continuous.tendsto v).comp (limit v)))
  apply mem_closure_of_tendsto a
  apply Eventually.of_forall
  intro n
  refine ⟨n,part n v,?_⟩
  rw [h n]
  rfl

/-- The finite-spin graph is a core, with no cut on the actual pin.
Both inclusions use the same potential and the same physical sector. -/
theorem core (d : Resolution hm N x u) (hx : 0 < x) :
    closure (finiteGraph hm N x u) = (d.hamiltonian.graph : Set (Space N × Space N)) := by
  apply Set.Subset.antisymm
  · apply closure_minimal _ d.closed
    rintro p ⟨n,a,rfl⟩
    exact (graph_sum d hx _ _).mpr ⟨_,finite_action a,rfl⟩
  rintro ⟨v,y⟩ hy
  obtain ⟨k,hk,rfl⟩ := (graph_sum d hx v y).mp hy
  exact limit_in_core hm x u hk.band_action

theorem graph_bands (d : Resolution hm N x u) (hx : 0 < x) (v y : Space N) :
    (v,y) ∈ d.hamiltonian.graph ↔
      ∃ k : Space N, BandAction v k ∧ y = ((x:ℂ)/2) • k + potential hm x u v := by
  constructor
  · intro h
    obtain ⟨k,g,rfl⟩ := (graph_sum d hx v y).mp h
    exact ⟨k,g.band_action,rfl⟩
  rintro ⟨k,g,rfl⟩
  have e := limit_in_core hm x u g
  rw [core d hx] at e
  exact e

end KSVacuum.Physical.FixedBox.Casimir
