import KSVacuum.MicroTransportRestricted

/-!
# Characteristic composition and smoothness domains along real trajectories
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

open scoped Quaternion RealInnerProductSpace
open PW.Micro
variable {N M : ℕ} [NeZero N] [NeZero M]
variable {r : ℝ} {x : Input N M}

structure Characteristic (r : ℝ) (x : Input N M) : Prop where
  small : Small r
  domain : x ∈ admissibleSet N M r
  along : ∀ t : I, track r x t ∈ admissibleSet N M r
  compose : ∀ a b : I, track r (track r x a) b = track r x (a*b)

theorem Interior.characteristic {A B : RealField N M} {ν : Charges N M}
    (h : Interior r A B ν) : Characteristic r (physicalInput A B ν) := by
  refine ⟨h.small,h.toNear.domain,fun a => ?_,h.compose_track⟩
  rw [h.toNear.lift_track]
  exact (h.near_along a).domain

theorem Characteristic.segment (k : Characteristic r x) (a : I) :
    Characteristic r (track r x a) := by
  refine ⟨k.small,k.along a,fun b => ?_,fun b c => ?_⟩
  · rw [k.compose]
    exact k.along _
  rw [k.compose,k.compose,k.compose,mul_assoc]

end KSVacuum.Physical.MicroEuler
