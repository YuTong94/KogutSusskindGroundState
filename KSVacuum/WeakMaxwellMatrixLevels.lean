import KSVacuum.WeakMaxwellMatrixKinetic

/-!
# Spectral expansions and variational levels in matrix coordinates
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Physical.FixedBox.Fundamental

open UniformGap.MatrixModel Haar
open scoped ComplexConjugate InnerProductSpace
variable {N m : ℕ}

section Transport
variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (e : H ≃ₗᵢ[ℂ] K) {P : H → ℝ} {Q : K → ℝ} (same : ∀ v, Q (e v) = P v)

include same

theorem levels_first : Variational.first Q = Variational.first P := by
  apply congrArg sSup
  apply Set.ext
  intro c
  simp only [Set.mem_ofPred]
  constructor
  · intro h v
    simpa only [e.norm_map,same] using h (e v)
  · intro h z
    obtain ⟨v,rfl⟩ := e.surjective z
    rw [e.norm_map,same]
    exact h v

theorem levels_second : Variational.second Q = Variational.second P := by
  apply congrArg sSup
  apply Set.ext
  intro c
  simp only [Set.mem_ofPred]
  constructor
  · rintro ⟨w,h⟩
    obtain ⟨u,rfl⟩ := e.surjective w
    refine ⟨u,fun v hv => ?_⟩
    simpa only [e.norm_map,same] using h (e v) (by rw [e.inner_map_map,hv])
  · rintro ⟨u,h⟩
    refine ⟨e u,fun z hz => ?_⟩
    obtain ⟨v,rfl⟩ := e.surjective z
    rw [e.inner_map_map] at hz
    rw [e.norm_map,same]
    exact h v hz

def transportSpectrum {ι : Type} {level : ι → ℝ} (d : SpectralForm H P level) :
    SpectralForm K Q level where
  v := e ∘ d.v
  orth := d.orth.comp_linearIsometryEquiv e
  norm z := by
    obtain ⟨v,rfl⟩ := e.surjective z
    simpa only [Function.comp_apply,e.inner_map_map,e.norm_map] using d.norm v
  energy z := by
    obtain ⟨v,rfl⟩ := e.surjective z
    simpa only [Function.comp_apply,e.inner_map_map,same] using d.energy v

end Transport

variable [NeZero N] (hm : 1 < m)

theorem matrix_first (x u : ℝ) :
    Variational.first (matrixEnergy hm N x u) = E₀ hm N x u :=
  levels_first (physicalEquiv N) (matrixEnergy_eq hm x u)

theorem matrix_second (x u : ℝ) :
    Variational.second (matrixEnergy hm N x u) = E₁ hm N x u :=
  levels_second (physicalEquiv N) (matrixEnergy_eq hm x u)

theorem matrix_gap (x u : ℝ) :
    Variational.gap (matrixEnergy hm N x u) = gap (NeZero.pos N) hm x u := by
  rw [Variational.gap,matrix_second,matrix_first,difference]

end KSVacuum.Physical.FixedBox.Fundamental
