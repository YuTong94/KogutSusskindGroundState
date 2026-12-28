import KSVacuum.PhysicalTilt
import KSVacuum.TrotterTrace
import KSVacuum.Refinement
import KSVacuum.RingSlice

/-!
# Physical rings at every step of dyadic refinement
-/

noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical
open Haar Insertion Transfer Real Scalar

variable {N m : ℕ} (p : Problem N m)

namespace Problem

variable {t δ τ : ℝ} (ht : 0 < t) (hd : 0 < δ) {v w : RealSpace N}

open TimeRing
variable {α : ℝ} {l : ℕ}


open KSVacuum.Dyadic

theorem count_time (δ : ℝ) (l j : ℕ) :
    ((2^j*l:ℕ):ℝ) * mesh δ j = l*δ := by
  simp only [mesh,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  field_simp

theorem count_pos (hl : 0 < l) (j : ℕ) : 0 < 2^j*l := by positivity

include hd in
theorem refined_step (ha : 0 ≤ α) (hl : 0 < l) (j : ℕ) :
    InsertionStep (l*δ) (mesh δ j) α
      (p.meanAt (mesh δ j) α (2^j*l) (force p.pos p.hm p.x))
      (log (p.inserted (mesh δ j) α (2^j*l)))
      (log (p.inserted (mesh δ (j+1)) α (2^(j+1)*l))) := by
  have h := p.insertion_step (mesh_pos hd j) ha (count_pos hl j)
  rw [count_time] at h
  rw [show mesh δ (j+1) = mesh δ j / 2 by rw [mesh,mesh,pow_succ,div_div],
    pow_succ',mul_assoc]
  exact h

def rings (hl : 0 < l) (hd : 0 < δ) : Rings (l*δ) δ p.u (p.spectrum.logZ (l*δ)) where
  L j := log (p.bare.inserted (mesh δ j) p.u (2^j*l))
  half j := log (p.bare.inserted (mesh δ j) (p.u/2) (2^j*l))
  P j := p.bare.meanAt (mesh δ j) p.u (2^j*l) (pinFunction p.pos p.hm p.x)
  M j := p.bare.meanAt (mesh δ j) p.u (2^j*l) (force p.pos p.hm p.x)
  step := p.bare.refined_step hd p.hu hl
  halfStep j := ⟨_,p.bare.refined_step hd (div_nonneg p.hu (by norm_num)) hl j⟩
  tilt j := by
    have h := p.bare.strength (mesh_pos hd j) p.hu (count_pos hl j)
    rw [count_time] at h
    exact h
  limit := p.dyadic_limit l hl hd

theorem log_first (hl : 0 < l) :
    (p.rings hl hd).L 0 = log (p.bare.inserted δ p.u l) ∧
    (p.rings hl hd).half 0 = log (p.bare.inserted δ (p.u/2) l) := by
  simp only [rings,mesh,pow_zero,div_one,one_mul,and_self]

theorem slice_upper (e : t = l*δ) (i : Fin l) (D : Set (Config N)) :
    (p.pathLaw hd l).real ((fun z => z i) ⁻¹' D) ≤ (p.sliceLaw ht).real D := by
  have h := Measure.le_map_apply (μ := p.pathLaw hd l) (measurable_pi_apply i).aemeasurable D
  rw [p.single_slice ht hd e] at h
  exact ENNReal.toReal_mono (measure_ne_top _ _) h

end Problem
end KSVacuum.Physical
