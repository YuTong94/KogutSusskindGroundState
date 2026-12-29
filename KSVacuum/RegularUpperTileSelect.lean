import KSVacuum.RegularUpperTileFailed

/-!
# Maximization over shifted grids and an estimate for any subset of tiles
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

namespace MicroSlice.Tile.Local

variable {A B C a b c k N M T n m l : ℕ}

variable {X Y d i j : ℕ} [NeZero X] [NeZero Y] {ζ R β : ℝ}
  {t : GridRun X Y ζ R β d}

namespace Layout

variable (W : Layout t k i) (hk : 0 < k) (θ : ℝ)

def Cap (ν : Measure (t.level 0).Links) (P : ℝ) :=
  0 ≤ P ∧ ∀ o : Offset, ν.real (W.full hk θ o) ≤ P^W.count

theorem max_exists (ν : Measure (t.level 0).Links) :
    ∃ (P : ℝ) (o : Offset), W.Cap hk θ ν P ∧ ν.real (W.full hk θ o) = P^W.count := by
  obtain ⟨o,_,h⟩ := exists_max_image univ (fun o => ν.real (W.full hk θ o)) univ_nonempty
  let P := (ν.real (W.full hk θ o)) ^ (1/(W.count:ℝ))
  have p : 0 ≤ P := rpow_nonneg measureReal_nonneg _
  have n : 0 < W.count := lt_of_lt_of_le (by decide) W.count_large
  have e : P^W.count = ν.real (W.full hk θ o) := by
    unfold P
    rw [← rpow_mul_natCast measureReal_nonneg,
      div_mul_cancel₀ _ (by positivity : (W.count:ℝ) ≠ 0),rpow_one]
  exact ⟨P,o,⟨p,fun v => (h v (mem_univ _)).trans_eq e.symm⟩,e.symm⟩

abbrev law (t : GridRun X Y ζ R β d) (z : ℝ) :=
  sampleLaw (t.level 0).N (t.level 0).M (t.level 0).T z ζ

variable {z P : ℝ} (pz : 0 < z) (pc : 0 < ζ) (h : 36*(z*ζ) ≤ 1)
  (u : W.Cap hk θ (law t z) P)
include pz pc h u

theorem subset (o : Offset) (S : Finset W.Idx) {D : Set (t.level 0).Links}
    (e : ∀ U ∈ D, ∀ v ∈ S, W.extract o v U ∈ (Program.uniform hk i).bad θ) :
    (law t z).real D ≤ P^S.card := by
  let H := (Program.uniform hk i).bad θ
  let f := fun v : W.Idx => if v ∈ S then H else Set.univ
  let E := W.east.upper o.1
  let F := W.north.upper o.2.1
  let G := W.time.upper o.2.2
  have : IsProbabilityMeasure (law t z) := sample_probability pz pc h
  have g : D ⊆ occurs E.point F.point G.point f := by
    intro U w v
    unfold f
    split
    · exact e U w v ‹_›
    exact Set.mem_univ _
  have b (v) : MeasurableSet (f v) := by
    unfold f
    split
    · exact Program.bad_measurable ..
    exact MeasurableSet.univ
  refine (measureReal_mono (μ := law t z) g).trans
    (selected E F G pz pc h b S u.1 ?_)
  intro v hv
  rw [show f v = H from ite_eq_left hv]
  exact u.2 o

end Layout

end MicroSlice.Tile.Local

end KSVacuum.Haar.Forest.Rect.Mesh
