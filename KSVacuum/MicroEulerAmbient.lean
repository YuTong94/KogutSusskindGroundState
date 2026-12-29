import KSVacuum.MicroEulerSlice

/-!
# Real ambient quaternion equation for the radius-two metric
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

open scoped Quaternion RealInnerProductSpace
open PW.Micro
variable {N M : ℕ}

def upperQ (u : RealField N M) (x : SpatialSite N M) (i : Axis) : ℍ :=
  u (x,i.other) * u (x + spatialStep i.other,i) * star (u (x + spatialStep i,i.other))

def lowerQ (u : RealField N M) (x : SpatialSite N M) (i : Axis) : ℍ :=
  star (u (x,i.other)) * u (x,i) * u (x + spatialStep i,i.other)

def incident (s : Charges N M) (u : RealField N M) (e : SpatialEdge N M) : ℍ :=
  let x := e.1 - spatialStep e.2.other
  s e.1 • upperQ u e.1 e.2 + s x • lowerQ u x e.2

def radial (s : Charges N M) (u v : RealField N M) (e : SpatialEdge N M) : ℝ :=
  ⟪incident s u e, u e⟫ - ⟪v e,v e⟫

def ambient (s : Charges N M) (u v : RealField N M) (e : SpatialEdge N M) : ℍ :=
  radial s u v e • u e - incident s u e

variable [NeZero N] [NeZero M]
  (s : Charges N M) (u v : RealPath N M) (e : SpatialEdge N M) (t : I)

theorem include_incident :
    includeQ (incident s (u t) e) =
    staple (weights s) (split (post liftField u)) e t := by
  simp only [incident,upperQ,lowerQ,map_add,includeQ_smul,map_mul,includeQ_star,
    staple,weights,forward,backward,_root_.add_apply,_root_.smul_apply,_root_.mul_apply,
    flipL_apply,split,unpack_apply,post_apply,liftField_apply]

theorem include_ambient :
    includeQ (ambient s (u t) (v t) e) =
      force (weights s) (post liftField u) (post liftField v) t e := by
  simp only [force,pack_apply,acceleration,magnetic,_root_.sub_apply,dot_smul,
    ← include_incident,split,unpack_apply,post_apply,liftField_apply,bilinear_real]
  rw [ambient,radial,sub_smul,map_sub,map_sub,includeQ_smul,includeQ_smul]
  abel

def realForce (s : Charges N M) (u v : RealPath N M) :=
  post dropField (force (weights s) (post liftField u) (post liftField v))

theorem realForce_apply : realForce s u v t e = ambient s (u t) (v t) e := by
  rw [realForce,post_apply,dropField_apply,← include_ambient,projectQ_include]

theorem lift_realForce :
    post liftField (realForce s u v) = force (weights s) (post liftField u) (post liftField v) := by
  apply ContinuousMap.ext
  intro t
  funext e
  rw [post_apply,liftField_apply,realForce_apply,include_ambient]

end KSVacuum.Physical.MicroEuler
