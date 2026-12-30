import KSVacuum.PhysicalPinnedPW
import KSVacuum.PhysicalPinnedFirstMoment
import KSVacuum.PhysicalPinnedSecondMoment

/-!
# The form and operator domains as spin moment conditions

The partial sums use the complete product basis at each finite cutoff.
They increase over the nested bands. The condition for the operator
domain involves the square of the sum of the link Casimirs.
-/

noncomputable section
open Filter Topology Finset
open scoped InnerProductSpace LinearPMap
namespace KSVacuum.Physical.FixedBox.Casimir

open UniformGap (Domain Space includeState)
open Poly Tensor
open PW.Micro.Evolution (coeff)
open scoped Resolution
variable {N m : ℕ} [NeZero N] {hm : 1 < m} {x u : ℝ}

/-- The first moment equals the sum of the squared derivative norms. -/
theorem first_moment (v : Domain N) :
    Tendsto (fun n => ∑ i : Multi N n, PW.energy i * ‖coeff i v.val‖^2)
      atTop (𝓝 (casimir v)) := by
  apply (probe_limit v).congr
  exact fun n => probe_spin (includeState v) n

private theorem kinetic_cauchy {v : Space N} {C : ℝ}
    (h : ∀ n, (∑ i : Multi N n, (PW.energy i)^2 * ‖coeff i v.val‖^2) ≤ C) :
    CauchySeq (kineticSection v) := by
  let f := fun n => ‖kineticSection v n‖^2
  have increasing : Monotone f := by
    intro j n hj
    exact sub_nonneg.mp ((sq_nonneg _).trans_eq (kinetic_diff v hj))
  have bounded : BddAbove (Set.range f) :=
    ⟨C,Set.forall_mem_range.mpr fun n => (kinetic_moment v n).trans_le (h n)⟩
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨j,hj⟩ := Metric.cauchySeq_iff'.mp
    (tendsto_atTop_ciSup increasing bounded).cauchySeq (ε^2) (by positivity)
  refine ⟨j,fun n hn => ?_⟩
  have a := hj n hn
  rw [Real.dist_eq,abs_lt] at a
  rw [dist_eq_norm]
  have b : ‖kineticSection v n - kineticSection v j‖^2 < ε^2 :=
    (kinetic_diff v hn).trans_lt a.2
  nlinarith

theorem SpinAction.kinetic_section {v k : Space N} (h : SpinAction v k) (n : ℕ) :
    kineticSection v n = sectionAt n k := by
  rw [kineticSection,(band_iff_spin v k).mpr h n]
  rfl

/-- The second spin moment equals the squared norm of the electric image. -/
theorem SpinAction.second_moment {v k : Space N} (h : SpinAction v k) :
    Tendsto (fun n => ∑ i : Multi N n, (PW.energy i)^2 * ‖coeff i v.val‖^2)
      atTop (𝓝 (‖k‖^2)) := by
  apply ((limit k).norm.pow 2).congr
  intro n
  exact (congrArg (fun z => ‖z‖^2) (h.kinetic_section n).symm).trans (kinetic_moment v n)

/-- A physical vector lies in the full Hamiltonian domain exactly when
the partial second moments of the electric energy are uniformly bounded. -/
theorem operator_moment (d : Resolution hm N x u) (hx : 0 < x) (v : Space N) :
    v ∈ d.hamiltonian.domain ↔
      ∃ C : ℝ, ∀ n, (∑ i : Multi N n, (PW.energy i)^2 * ‖coeff i v.val‖^2) ≤ C := by
  constructor
  · intro h
    obtain ⟨k,hk⟩ := (operator_domain d hx v).mp h
    refine ⟨‖k‖^2,fun n => ?_⟩
    rw [← kinetic_moment,hk.kinetic_section]
    exact pow_le_pow_left₀ (norm_nonneg _) ((space N n).norm_starProjection_apply_le k.val) _
  rintro ⟨C,h⟩
  obtain ⟨k,hk⟩ := cauchySeq_tendsto_of_complete (kinetic_cauchy h)
  have a := (limit v).prodMk_nhds ((hk.const_smul ((x:ℂ)/2)).add
    (((potential hm x u).continuous.tendsto v).comp (limit v)))
  have e : (v, ((x:ℂ)/2) • k + potential hm x u v) ∈ closure (finiteGraph hm N x u) := by
    apply mem_closure_of_tendsto a
    exact Eventually.of_forall fun n => ⟨n,part n v,rfl⟩
  rw [core d hx] at e
  exact LinearPMap.mem_domain_iff.mpr ⟨_,e⟩

end KSVacuum.Physical.FixedBox.Casimir
