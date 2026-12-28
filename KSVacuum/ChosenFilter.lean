import KSVacuum.RatioSearch

/-!
# Lattice endpoint filtering after ranking all candidates

The selected warm ensemble includes all the flags and estimates.
A common detector and spin cutoff suffice for every candidate.
-/

noncomputable section
namespace KSVacuum.Physical.Poly.Endpoint
open Measurement Simulation
attribute [local instance] Physical.complete
set_option maxRecDepth 8000
local instance (priority := high) (S : ℕ) : DecidableEq (Choice S) := Classical.typeDecidableEq _

variable {N m n S p : ℕ} {hn : 0 < N} {hm : 1 < m} {x g ε : ℝ}
  (f : Endpoint hn hm x g ε n)

theorem enough_mass (he : ε ≤ 1) {u : band hn .full n}
    (hu : 999/1000 ≤ ‖u‖^2) (ne : u ≠ 0)
    (h : pureDistance f.vacuum.val (unitVector u).val ≤ 1/50) :
    91/100 ≤ weight (f.spectrum.basis f.spectrum.o) u := by
  let v := f.spectrum.basis f.spectrum.o
  have hv : ‖v.val‖ = 1 := f.spectrum.unit _
  have hz : ‖(unitVector u).val‖ = 1 := by change ‖unitVector u‖ = 1; exact unitVector_unit ne
  have a := (PhaseClose.of_pure (E := Hilbert N) (v := f.vacuum.val) f.unit hv f.cutoff).symm
  have b := PhaseClose.of_pure (E := Hilbert N) (v := f.vacuum.val) f.unit hz h
  have t : pureDistance v.val (unitVector u).val ≤ 29/100 :=
    ((a.trans b).pure hv hz).trans (by linarith)
  change Real.sqrt (1-weight v (unitVector u)) ≤ 29/100 at t
  have p : 1-(29/100:ℝ)^2 ≤ weight v (unitVector u) := by linarith [(Real.sqrt_le_iff.mp t).2]
  rw [← Branches.normalized_mass,Branches.normalized,ite_eq_right ne]
  exact le_trans (by norm_num) (mul_le_mul hu p (by norm_num) (sq_nonneg _))

variable [Nonempty (Choice S)]
  (u : Choice S → band hn .full n) (hu : ∀ i, ‖u i‖ ≤ 1)

def Ranked (p : ℕ) (u : Choice S → band hn .full n) (hu : ∀ i, ‖u i‖ ≤ 1) :=
  ∃ hM : 0 < window N n S x,
    let c := f.spectrum.contest (Fourier.detector hM (bandwidth N n x)) (searchBits S) u hu
    (∃ hp : 2/3 ≤ Trial.flag c, f.Filtered (Trial.chosen c hp) S p) ∧
    ∀ {β : Type} [Fintype β] (w : Choice S → Trial β (band hn .full n)),
      (∀ j, Spectrum.Close (f.spectrum.basis f.spectrum.o) (c j) (w j) (4*Simulation.perturb S)) →
        ∃ hp : 2/3 ≤ Trial.flag w, f.Filtered (Trial.chosen w hp) S p

theorem ranked_filter (hx : 0 < x) (hS : 10 ≤ S) (hg : 4*resolution S < g/2)
    (he : (1/2:ℝ)^p ≤ ε) (he' : ε ≤ 1) (i : Choice S)
    (h : 91/100 ≤ weight (f.spectrum.basis f.spectrum.o) (u i)) : f.Ranked p u hu := by
  have hs : 2 ≤ S := by omega
  obtain ⟨hm,hM,_⟩ := window_bounds hx hs N n
  have t : 1 ≤ (S:ℝ) := by exact_mod_cast (by omega : 1 ≤ S)
  have hb := bandwidth_one N n hx
  have ht := zero_lt_one.trans_le t
  have hd : 0 < resolution S := by unfold resolution; positivity
  have hd' : resolution S ≤ bandwidth N n x := (div_le_self zero_le_one t).trans hb
  let D := Fourier.detector hm (bandwidth N n x)
  let v := f.spectrum.basis f.spectrum.o
  let c := f.spectrum.contest D (searchBits S) u hu
  have acc (j) : D.Accurate (f.spectrum.energy j) (resolution S) :=
    Fourier.accuracy hm (zero_lt_one.trans_le hb) hd hd' hM (f.spectrum.bounds j).1
      (f.spectrum.bounds j).2
  have main {β : Type} [Fintype β] (w : Choice S → Trial β (band hn .full n))
      (k : ∀ j, Spectrum.Close v (c j) (w j) (4*Simulation.perturb S)) :
      ∃ hp : 2/3 ≤ Trial.flag w, f.Filtered (Trial.chosen w hp) S p := by
    obtain ⟨hp,e⟩ := f.spectrum.selected D u hu acc (bits_bound hs) (mistake_le hs)
      (by linarith) i h (search_budget hS) w k
    exact ⟨hp,f.lattice_filter _ hx hs hg he he' e⟩
  refine ⟨hm,main c ?_,@main⟩
  have h₀ : 0 ≤ 4*Simulation.perturb S := by unfold Simulation.perturb; positivity
  exact fun _ => ⟨fun _ => sub_le_self _ h₀,fun _ => le_add_of_nonneg_right h₀⟩

end KSVacuum.Physical.Poly.Endpoint
