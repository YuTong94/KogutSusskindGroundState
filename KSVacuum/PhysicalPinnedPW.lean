import KSVacuum.PhysicalPinnedCore
import KSVacuum.PhysicalPinnedSpin

/-!
# The full Peter–Weyl equation characterizes the Hamiltonian graph
-/

noncomputable section
open Filter Topology Finset
open scoped InnerProductSpace ComplexConjugate LinearPMap
namespace KSVacuum.Physical.FixedBox.Casimir

open UniformGap (Domain Space includeState)
open Poly Tensor
open PW.Micro.Evolution (coeff mode)
variable {N m : ℕ} [NeZero N] {hm : 1 < m} {x u : ℝ}

/-- The electric image is specified by every tensor mode at every spin
bound. The interaction remains a genuine multiplication operator. -/
theorem graph_spin (d : Resolution hm N x u) (hx : 0 < x) (v y : Space N) :
    (v,y) ∈ d.hamiltonian.graph ↔ ∃ k : Space N, SpinAction v k ∧
      y = ((x:ℂ)/2) • k + potential hm x u v := by
  rw [graph_bands d hx]
  simp only [band_iff_spin]

theorem operator_domain (d : Resolution hm N x u) (hx : 0 < x) (v : Space N) :
    v ∈ d.hamiltonian.domain ↔ ∃ k : Space N, SpinAction v k := by
  rw [LinearPMap.mem_domain_iff]
  constructor
  · rintro ⟨y,h⟩
    obtain ⟨k,hk,_⟩ := (graph_spin d hx v y).mp h
    exact ⟨k,hk⟩
  rintro ⟨k,hk⟩
  exact ⟨_,(graph_spin d hx v _).mpr ⟨k,hk,rfl⟩⟩

/-- All positive couplings and all pin strengths share one operator domain,
even when the subdivision ratio changes. -/
theorem common_domain {m' : ℕ} {hm' : 1 < m'} {x' u' : ℝ}
    (d : Resolution hm N x u) (e : Resolution hm' N x' u')
    (hx : 0 < x) (hx' : 0 < x') : d.hamiltonian.domain = e.hamiltonian.domain := by
  ext v
  exact (operator_domain d hx v).trans (operator_domain e hx' v).symm

/-- The exact Kogut–Susskind graph in product Haar coordinates.
The mode of spin n/2 on one link contributes n(n+2)/4. -/
theorem coefficient_equation (d : Resolution hm N x u) (hx : 0 < x) (v y : Space N) :
    (v,y) ∈ d.hamiltonian.graph ↔ ∀ n (i : Multi N n),
      coeff i y.val = (x:ℂ)/2 * ((PW.energy i : ℂ) * coeff i v.val) +
        coeff i (multiplier (NeZero.pos N) hm x u v.val) := by
  rw [graph_spin d hx]
  constructor
  · rintro ⟨k,hk,rfl⟩ n i
    change ⟪mode i, ((x:ℂ)/2) • k.val + multiplier (NeZero.pos N) hm x u v.val⟫_ℂ = _
    rw [inner_add_right,inner_smul_right,← hk n i]
    rfl
  intro h
  have p : (x:ℂ)/2 ≠ 0 := div_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne') (by norm_num)
  refine ⟨((x:ℂ)/2)⁻¹ • (y - potential hm x u v),?_,by rw [smul_inv_smul₀ p,sub_add_cancel]⟩
  intro n i
  change ⟪mode i, ((x:ℂ)/2)⁻¹ • (y.val - multiplier (NeZero.pos N) hm x u v.val)⟫_ℂ = _
  rw [inner_smul_right,inner_sub_right]
  change ((x:ℂ)/2)⁻¹ * (coeff i y.val - coeff i (multiplier (NeZero.pos N) hm x u v.val)) = _
  rw [h n i,add_sub_cancel_right,inv_mul_cancel_left₀ p]

end KSVacuum.Physical.FixedBox.Casimir
