import KSVacuum.EndpointWarm

/-!
# High-precision filtering for the concrete lattice compression

The success event is independent of the binary effect used to
compare the output with the full-space vacuum. The resolution and
window depend only on known parameters.
-/

noncomputable section
namespace KSVacuum.Physical.Poly.Endpoint
open Measurement Simulation
attribute [local instance] Physical.complete

variable {N m n S p : ℕ} {hn : 0 < N} {hm : 1 < m} {x g ε : ℝ}
  {α : Type} [Fintype α]
  (f : Endpoint hn hm x g ε n) (w : Ensemble α (band hn .full n))

def Filtered (S p : ℕ) :=
  ∃ hM : 0 < window N n S x, Nonempty (Protocol f.spectrum w hM p ε) ∧
    ∀ r : Protocol f.spectrum w hM p ε, ∀ D : Effect (Hilbert N),
      let out := r.report (resolution S) (D.restrictTo (band hn .full n).subtypeₗᵢ)
      2/3 ≤ out.pass ∧ |out.conditional - D.value f.vacuum.val| ≤ ε

theorem lattice_filter (hx : 0 < x) (hS : 2 ≤ S) (hg : 4*resolution S < g/2)
    (he : (1/2:ℝ)^p ≤ ε) (he' : ε ≤ 1)
    (h : 9/10 ≤ w.overlap (f.spectrum.basis f.spectrum.o)) :
    f.Filtered w S p := by
  obtain ⟨hm,hM,_⟩ := window_bounds hx hS N n
  have t : 1 ≤ (S:ℝ) := by exact_mod_cast (by omega : 1 ≤ S)
  have hb := bandwidth_one N n hx
  have a : 0 < (S:ℝ) := zero_lt_one.trans_le t
  have hd : 0 < resolution S := by unfold resolution; positivity
  have hd' : resolution S ≤ bandwidth N n x := (div_le_self zero_le_one t).trans hb
  have u : 0 ≤ ε := le_trans (by positivity) he
  refine ⟨hm,⟨Protocol.ideal f.spectrum w hm p u⟩,fun r D => ?_⟩
  exact r.output (zero_lt_one.trans_le hb) hd hd' hM hg h he he'
    (band hn .full n).subtypeₗᵢ f.unit f.cutoff D

def WarmOutput (S p : ℕ) (u : band hn .full n) :=
  ∃ (hu : 2/3 ≤ ‖u‖^2) (hu' : ‖u‖ ≤ 1) (ne : u ≠ 0), f.Filtered (warm u hu hu' ne) S p

theorem apply_warm (hx : 0 < x) (hS : 2 ≤ S) (hg : 4*resolution S < g/2)
    (he : (1/2:ℝ)^p ≤ ε) (he' : ε ≤ 1) {u : band hn .full n}
    (hu : 2/3 ≤ ‖u‖^2) (hu' : ‖u‖ ≤ 1) (ne : u ≠ 0)
    (h : pureDistance f.vacuum.val (unitVector u).val ≤ 1/50) :
    f.WarmOutput S p u :=
  ⟨hu,hu',ne,f.lattice_filter _ hx hS hg he he' (f.from_warm he' hu hu' ne h)⟩

end KSVacuum.Physical.Poly.Endpoint
