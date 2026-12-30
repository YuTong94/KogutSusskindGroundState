import KSVacuum.PhysicalPinnedIsolation
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# The physical spacing is exactly the distance to the remaining spectrum
-/

noncomputable section
open scoped InnerProductSpace LinearPMap
namespace KSVacuum.Physical.FixedBox.Resolution

variable {N m : ℕ} [NeZero N] {hm : 1 < m} {x u : ℝ} (d : Resolution hm N x u)

theorem spectral_level (i : ℕ) : (d.S.level i : ℂ) ∈ d.hamiltonian.resolventSetᶜ := by
  rw [d.spectrum]
  exact ⟨i,rfl⟩

/-- The first two real spectral points are attained. The strict variational
gap ensures the second point really is distinct from the first. -/
theorem least_levels (gap : E₀ hm N x u < E₁ hm N x u) :
    IsLeast {t : ℝ | (t:ℂ) ∉ d.hamiltonian.resolventSet} (E₀ hm N x u) ∧
    IsLeast {t : ℝ | (t:ℂ) ∉ d.hamiltonian.resolventSet ∧ t ≠ E₀ hm N x u}
      (E₁ hm N x u) := by
  rw [d.lowest.1,d.lowest.2] at gap ⊢
  have classify (t : ℝ) (h : (t:ℂ) ∉ d.hamiltonian.resolventSet) :
      ∃ i, d.S.level i = t := by
    obtain ⟨i,e⟩ := Set.ext_iff.mp d.spectrum (t:ℂ) |>.mp h
    exact ⟨i,Complex.ofReal_injective e⟩
  refine ⟨⟨d.spectral_level 0,?_⟩,⟨⟨d.spectral_level 1,gap.ne'⟩,?_⟩⟩
  · intro t h
    obtain ⟨i,rfl⟩ := classify t h
    exact d.S.ordered (Nat.zero_le i)
  rintro t ⟨h,ne⟩
  obtain ⟨i,rfl⟩ := classify t h
  exact d.S.ordered (Nat.one_le_iff_ne_zero.mpr fun e => ne (congrArg d.S.level e))

/-- The distance uses the complement of the complex resolvent set, with
only the lowest energy removed. It is attained at the first excitation. -/
theorem spectral_distance (gap : E₀ hm N x u < E₁ hm N x u) :
    Metric.infDist (E₀ hm N x u : ℂ)
      (d.hamiltonian.resolventSetᶜ \ {(E₀ hm N x u : ℂ)}) = E₁ hm N x u - E₀ hm N x u := by
  rw [d.lowest.1,d.lowest.2] at gap ⊢
  let rest := d.hamiltonian.resolventSetᶜ \ {(d.S.level 0 : ℂ)}
  have mem : (d.S.level 1 : ℂ) ∈ rest :=
    ⟨d.spectral_level 1,fun e => gap.ne' (Complex.ofReal_injective e)⟩
  apply le_antisymm
  · apply (Metric.infDist_le_dist_of_mem mem).trans
    rw [dist_comm,dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr gap.le)]
  apply (Metric.le_infDist (show rest.Nonempty from ⟨_,mem⟩)).mpr
  rintro z ⟨hz,hn⟩
  rw [d.spectrum] at hz
  obtain ⟨i,rfl⟩ := hz
  have hi : i ≠ 0 := by
    rintro rfl
    exact hn rfl
  rw [dist_comm,dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr (d.S.ordered (Nat.zero_le i)))]
  exact sub_le_sub (d.S.ordered (Nat.one_le_iff_ne_zero.mpr hi)) le_rfl

end KSVacuum.Physical.FixedBox.Resolution
