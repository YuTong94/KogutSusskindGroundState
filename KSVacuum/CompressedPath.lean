import KSVacuum.SpinComparison
import KSVacuum.UniformGap

/-!
# One finite space for both ramps

The error budget is ζ = g ν² / 10. The bound on the omitted electric
energy and the low kinetic trial need only be checked once.
-/

noncomputable section
open Module
namespace KSVacuum.Physical

variable {N m : ℕ} {hn : 0 < N} {hm : 1 < m} {j : Sector}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {U : E →ₗᵢ[ℂ] States hn j} {x u x₀ X J ζ g ν : ℝ}

def compressionError (g ν : ℝ) := g*ν^2/10

theorem AnalyticData.expansion (d : AnalyticData hm X) (n : Size N)
    (hx : 0 < x) (hx' : x ≤ X) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    HasExpansion n.pos hm x u := by
  obtain ⟨c⟩ := d.compact x hx hx'
  have hp : (x,u) ∈ rectangle x X := ⟨⟨le_rfl,hx'⟩,hu,hu'⟩
  rcases lt_or_ge N c.K with h|h
  · exact (c.finite n h _ hp).imp fun _ e => e.1
  · exact (c.bands n h _ hp).imp fun _ e => e.1

theorem SpinFloor.low_levels (f : SpinFloor U J) (l : LowTrial U) (hd : 2 ≤ finrank ℂ E)
    (hx₀ : 0 < x₀) (hx : x₀ ≤ x) (hx' : x ≤ X) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hζ : 0 < ζ) (hJ : budget N x₀ + 3*X/2 ≤ threshold N x₀ J ζ)
    {S : HeatSpectrum} (d : Diagonal hn hm j x u S) :
    Comparison (S.level 0) (S.level 1) (Variational.first (energy U hm x u))
      (Variational.second (energy U hm x u)) ζ := by
  obtain ⟨k,hk,_⟩ := compressed_levels U hm x u hd
  exact f.compare l hx₀ hx hx' hu hu' hζ hJ (h := d.discrete) (k := k) rfl hk

theorem SpinFloor.ground (f : SpinFloor U J) (l : LowTrial U) (hd : 2 ≤ finrank ℂ E)
    (hx₀ : 0 < x₀) (hx : x₀ ≤ x) (hx' : x ≤ X) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hg : 0 < g) (hν : 0 < ν) (hν' : ν ≤ 1)
    (hJ : budget N x₀ + 3*X/2 ≤ threshold N x₀ J (compressionError g ν))
    {S : HeatSpectrum} (d : Diagonal hn hm j x u S) (hs : g ≤ S.gap) :
    g/2 ≤ Variational.gap (energy U hm x u) ∧
    ∃ (v : E) (z : ℂ), ‖v‖ = 1 ∧ ‖z‖ = 1 ∧
      compressed U hm x u v = (Variational.first (energy U hm x u):ℂ) • v ∧
      ‖z • d.v 0 - U v‖^2 ≤ ν^2/5 := by
  have hζ : 0 < compressionError g ν := by unfold compressionError; positivity
  have cmp := f.low_levels l hd hx₀ hx hx' hu hu' hζ hJ d
  have e : compressionError g ν ≤ g/10 := by
    unfold compressionError
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hg.le
      (pow_le_one₀ hν.le hν')) (by norm_num)
  refine ⟨(show g/2 ≤ g-compressionError g ν by linarith).trans (cmp.gap hs),?_⟩
  obtain ⟨k,hk,hk₀,_⟩ := compressed_levels U hm x u hd
  obtain ⟨z,hz,he⟩ := compression_angle (h := d.discrete) (k := k) rfl hk hg hs cmp.upper
  exact ⟨k.ground,z,k.unit,hz,hk₀,he.trans_eq (by unfold compressionError; field_simp; ring)⟩

theorem compressed_path (d : AnalyticData hm X) (n : Size N) (p : PathBound hm X g)
    {U : E →ₗᵢ[ℂ] States n.pos .physical} (f : SpinFloor U J) (l : LowTrial U)
    (hd : 2 ≤ finrank ℂ E) (hx₀ : 0 < x₀) (hν : 0 < ν) (hν' : ν ≤ 1)
    (hJ : budget N x₀ + 3*X/2 ≤ threshold N x₀ J (compressionError g ν))
    (hx : x₀ ≤ x) (hx' : x ≤ X) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (path : u = 1 ∨ x = X) : g/2 ≤ Variational.gap (energy U hm x u) := by
  obtain ⟨S,⟨q⟩⟩ := d.expansion n (hx₀.trans_le hx) hx' hu hu'
  have he : g ≤ S.gap := by
    rw [← gap_eq n.pos hm q]
    rcases path with rfl|rfl
    · exact p.first n (hx₀.trans_le hx) hx'
    · exact p.second n hu hu'
  exact (f.ground l hd hx₀ hx hx' hu hu' p.positive hν hν' hJ q he).1

end KSVacuum.Physical
