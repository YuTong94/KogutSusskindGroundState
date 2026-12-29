import KSVacuum.CompactSliceSample
import KSVacuum.RegularUpperCompactRaw
import KSVacuum.RegularUpperCompactFrame

/-!
# Uniform compact joining costs with a common normalization on both histories
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice.Parameters

open Physical Uneven.Slab Uneven.Slab.Elliptic FixedStop Real
variable {m N J : ℕ} {c x₀ X x y z ρ ε C : ℝ} (p : Parameters m c)
variable {p} {s : p.Cutoffs x₀ X J ρ}

def weight (p : Parameters m c) (X z ρ : ℝ) := FixedStop.raw m p.positive z (ceilLength X c) p.α p.A (scale c) p.β ρ p.H

namespace Cutoffs

variable (s)

def pathError := max (p.weight X s.z ρ) (p.weight X s.z 1)

def costs {D d : ℝ} (u : 0 ≤ D) (v : 0 < d) : Bands.Costs where
  E := p.tracePrice X s.y
  B := log 2
  b := 0
  D := bill m s.z (ceilLength X c)
  U := s.pathError + p.tracePrice X s.z
  V := s.pathError + p.tracePrice X s.z
  C := D
  volume := ceilLength X c ^ 3
  cutoff := s.z
  c := d
  hC := u
  hvol := pow_nonneg (ceil_pos X p.time).le 3
  hc := v

theorem discarded {D d : ℝ} (u : 0 ≤ D) (v : 0 < d) :
    p.loss X J ρ * s.z ≤ Microscopic.tolerance (s.costs u v) x₀ :=
  s.rare.trans_eq (required_eq (s.costs u v) rfl)

theorem Sample.frame (a : s.Sample N x) (e : 1 ≤ C) (v : ρ ≤ strict C)
    (f : 400*s.z ≤ ρ * floorLength x₀ c ^ 2) :
    FrameBudget a.short.q (2*(a.k*m^(a.long.j-a.short.j))) (cells (threshold ρ a.short.b))
      C (threshold ρ a.short.b) (threshold 1 a.short.b) (FixedStop.spare m s.z)
        (bill m s.z (ceilLength X c)) :=
  a.lift.frame s.tight.zone a.lower a.upper (by decide : 2 ≤ 2) (by decide)
    e s.tight.positive v f

end Cutoffs

theorem framed (p : Parameters m c) (h : 0 < x₀) (g : 200 ≤ J) (v : 0 < ρ)
    {Q : ℝ → Prop} (q : Weak.small Q) :
    ∃ s : p.Cutoffs x₀ X J ρ, 400*s.z ≤ ρ * floorLength x₀ c ^ 2 ∧ Q s.z :=
  p.cutoffs h g v ((frame_zone h p.time v).and q)

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice.Parameters
