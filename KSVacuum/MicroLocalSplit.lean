import KSVacuum.MicroLocalAgree

/-!
# Restriction of the Dirichlet iteration to one component
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler.Locality

open scoped Quaternion RealInnerProductSpace
open PW.Micro
variable {N M : ℕ} [NeZero N] [NeZero M]
open Finset Haar
variable {x y : Input N M} {r k l q C : ℝ}
variable {v w : Path N M} {a : SpatialSite N M} {m n : ℕ}
variable (e : SpatialEdge N M)

theorem split_primitive (w : Path N M) :
    split (primitive w) e = primitive (split w e) := by
  apply ContinuousMap.ext
  intro t
  let L : Field N M →L[ℝ] Biquat := ContinuousLinearMap.proj e
  exact (L.intervalIntegral_comp_comm
    ((extend_cont w).intervalIntegrable (μ := MeasureTheory.volume) 0 (t:ℝ))).symm

theorem split_position (A : Field N M) (w : Path N M) :
    split (position A w) e = position (A e) (split w e) := by
  rw [position,position,← split_primitive]
  rfl

theorem split_velocity (A B : Field N M) (w : Path N M) :
    split (velocity A B w) e = velocity (A e) (B e) (split w e) := by
  rw [velocity,velocity,correction,correction,← split_primitive,← split_primitive]
  rfl

theorem split_pack (u : Lines N M) : split (pack u) e = u e := by
  apply ContinuousMap.ext
  intro t
  rw [split,unpack_apply,pack_apply]

theorem split_iteration (x : Input N M) (w : Path N M) :
    split (iteration x w) e =
      velocity (x.1 e) (x.2.1 e)
        (acceleration x.2.2 (split (position x.1 w)) (split w) e) := by
  unfold iteration update
  rw [split_velocity,force,split_pack]

end KSVacuum.Physical.MicroEuler.Locality
