import KSVacuum.EndpointSchedule

/-!
# From the warm circuit to the mean-overlap hypothesis

A warm output at distance .02 from the uncut vacuum has more than
.9 weight on the energy label singled out by the spectral theorem.
This remains true for ε = 1 in the final cutoff bound.
-/

noncomputable section
namespace KSVacuum.Physical.Poly.Endpoint
open Measurement Simulation

variable {N m n S : ℕ} {hn : 0 < N} {hm : 1 < m} {x g ε : ℝ}
  (f : Endpoint hn hm x g ε n)

def asPhysical : States hn .physical := ⟨f.vacuum.val,f.vacuum.property,f.physical⟩

theorem ground_phase {A : HeatSpectrum} (v : Diagonal hn hm .physical x 0 A)
    (hl : 0 < gap hn hm x 0) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ c • (v.v 0).val = f.vacuum.val := by
  rw [gap_eq hn hm v] at hl
  have e : v.discrete.form f.asPhysical = A.level 0 :=
    f.bottom.trans (Variational.spectrum v).1
  obtain ⟨c,hc,t⟩ := v.discrete.simple (sub_pos.mp hl) (w := f.asPhysical) f.unit e
  exact ⟨c,hc,congrArg Subtype.val t⟩

theorem overlap (he : ε ≤ 1) {z : band hn .full n} (hz : ‖z‖ = 1)
    (h : pureDistance f.vacuum.val z.val ≤ 1/50) :
    9/10 ≤ weight (f.spectrum.basis f.spectrum.o) z := by
  let v := f.spectrum.basis f.spectrum.o
  have hv : ‖v.val‖ = 1 := f.spectrum.unit _
  have a := (PhaseClose.of_pure (E := Hilbert N) (v := f.vacuum.val) f.unit hv f.cutoff).symm
  have b := PhaseClose.of_pure (E := Hilbert N) (v := f.vacuum.val) f.unit hz h
  have e : pureDistance v.val z.val ≤ 3/10 := by
    apply ((a.trans b).pure hv hz).trans
    linarith
  change Real.sqrt (1-weight v z) ≤ 3/10 at e
  linarith [(Real.sqrt_le_iff.mp e).2]

def warm (u : band hn .full n) (hu : 2/3 ≤ ‖u‖^2) (hu' : ‖u‖ ≤ 1) (ne : u ≠ 0) :
    Ensemble Unit (band hn .full n) where
  law := ⟨fun _ => 1,fun _ => zero_le_one,by simp⟩
  state _ := unitVector u
  unit _ := unitVector_unit ne
  flag := ‖u‖^2
  lower := hu
  upper := pow_le_one₀ (norm_nonneg _) hu'

theorem from_warm (he : ε ≤ 1) {u : band hn .full n}
    (hu : 2/3 ≤ ‖u‖^2) (hu' : ‖u‖ ≤ 1) (ne : u ≠ 0)
    (h : pureDistance f.vacuum.val (unitVector u).val ≤ 1/50) :
    9/10 ≤ (warm u hu hu' ne).overlap (f.spectrum.basis f.spectrum.o) := by
  simpa [warm,Ensemble.overlap,Law.mean] using f.overlap he (unitVector_unit ne) h

end KSVacuum.Physical.Poly.Endpoint
