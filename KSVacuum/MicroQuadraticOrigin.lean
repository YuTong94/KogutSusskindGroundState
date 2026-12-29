import KSVacuum.MicroQuadraticSmooth
import KSVacuum.MicroEulerSigma

/-!
# The stationary branch at trivial endpoints has constant path and zero velocity
-/

noncomputable section
open Filter Topology Metric Finset MeasureTheory
open scoped Quaternion RealInnerProductSpace unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler
open PW.Micro Haar
variable {N M : ℕ} [NeZero N] [NeZero M]

variable {r c : ℝ} {ν : Charges N M}

omit [NeZero N] [NeZero M] in
theorem incident_unit (ν : Charges N M) (e : SpatialEdge N M) :
    incident ν 1 e = (ν e.1 + ν (e.1 - spatialStep e.2.other)) • (1:ℍ) := by
  simp only [incident,upperQ,lowerQ,Pi.one_apply,star_one,one_mul,add_smul]

theorem rest (ν : Charges N M) : Solves 1 1 (realForce ν) 1 0 := by
  have p : realForce ν 1 0 = 0 := by
    apply ContinuousMap.ext
    intro t
    funext e
    rw [realForce_apply]
    change ambient ν 1 0 e = 0
    simp only [ambient,radial,incident_unit,real_inner_smul_left,Pi.one_apply,Pi.zero_apply,
      real_inner_self_eq_norm_sq,norm_one,norm_zero,one_pow,zero_pow (by decide : 2 ≠ 0),
      mul_one,sub_zero,sub_self]
  refine ⟨rfl,rfl,fun t => hasDerivWithinAt_const (t:ℝ) I (1 : RealField N M),?_⟩
  rw [p]
  exact fun t => hasDerivWithinAt_const (t:ℝ) I (0 : RealField N M)

theorem Near.constant (h : Near r (1 : RealField N M) 1 ν) :
    trajectory r (1 : RealField N M) 1 ν = 1 ∧ tangent r (1 : RealField N M) 1 ν = 0 :=
  h.only (rest ν) (by rw [map_zero,norm_zero]; exact h.small.pos.le)

theorem near_unit (u : Short r) (p : 0 < c) (d : c < r) :
    Near r (1 : RealField N M) 1 (uniform N M (c^2)) :=
  physical_near u p d (fun _ => norm_one) (fun _ => norm_one)
    (by rw [sub_self,norm_zero,mul_zero]; exact div_pos u.pos (by norm_num))

theorem root_at_unit (u : Short r) (p : 0 < c) (d : c < r) (x : SpatialSite N M) :
    rootPrincipal r c 1 1 x = 0 := by
  obtain ⟨a,b⟩ := (near_unit (N := N) (M := M) u p d).constant
  have q : squarePath x 1 = 0 := by
    apply ContinuousMap.ext
    intro t
    change (1:ℍ)*1 - 1*1 = 0
    exact sub_self _
  simp [rootPrincipal,siteAction,a,b,q,squareTrack]

end KSVacuum.Physical.MicroEuler
