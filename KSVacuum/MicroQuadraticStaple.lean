import KSVacuum.MicroQuadraticColor

/-!
# Differential of the two staples meeting a given spatial link
-/

noncomputable section
open Filter Topology Metric Finset MeasureTheory
open scoped Quaternion RealInnerProductSpace unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler
open PW.Micro Haar
variable {N M : ℕ} [NeZero N] [NeZero M]

section
omit [NeZero N] [NeZero M]

def upperD (u : RealField N M) (x : SpatialSite N M) (i : Axis) :=
  u (x,i.other) + u (x + spatialStep i.other,i) + star (u (x + spatialStep i,i.other))

def lowerD (u : RealField N M) (x : SpatialSite N M) (i : Axis) :=
  star (u (x,i.other)) + u (x,i) + u (x + spatialStep i,i.other)

def incidentD (c : ℝ) (u : RealField N M) (e : SpatialEdge N M) :=
  c^2 • upperD u e.1 e.2 + c^2 • lowerD u (e.1 - spatialStep e.2.other) e.2

variable {p : ℝ → RealField N M} {P : RealField N M}
  (d : HasDerivAt p P 0) (h : p 0 = 1)

include d h

theorem upper_derivative (x : SpatialSite N M) (i : Axis) :
    HasDerivAt (fun t => upperQ (p t) x i) (upperD P x i) 0 := by
  have r (e : SpatialEdge N M) := hasDerivAt_pi.mp d e
  have b : HasDerivAt (fun t => star (p t (x + spatialStep i,i.other)))
      (star (P (x + spatialStep i,i.other))) 0 :=
    qReverse.hasFDerivAt.comp_hasDerivAt 0 (r _)
  apply (((r (x,i.other)).mul (r (x + spatialStep i.other,i))).mul b).congr_deriv
  simp only [h,Pi.mul_apply,Pi.one_apply,star_one,mul_one,one_mul,upperD]

theorem lower_derivative (x : SpatialSite N M) (i : Axis) :
    HasDerivAt (fun t => lowerQ (p t) x i) (lowerD P x i) 0 := by
  have r (e : SpatialEdge N M) := hasDerivAt_pi.mp d e
  have b : HasDerivAt (fun t => star (p t (x,i.other))) (star (P (x,i.other))) 0 :=
    qReverse.hasFDerivAt.comp_hasDerivAt 0 (r _)
  apply ((b.mul (r (x,i))).mul (r (x + spatialStep i,i.other))).congr_deriv
  simp only [h,Pi.mul_apply,Pi.one_apply,star_one,mul_one,one_mul,lowerD]

theorem incident_derivative (c : ℝ) (e : SpatialEdge N M) :
    HasDerivAt (fun t => incident (uniform N M (c^2)) (p t) e) (incidentD c P e) 0 :=
  ((upper_derivative d h e.1 e.2).const_smul (c^2)).add
    ((lower_derivative d h (e.1 - spatialStep e.2.other) e.2).const_smul (c^2))

end

omit [NeZero N] [NeZero M] in
theorem shade_force (a : Fin 3) (c : ℝ) (u : RealField N M) (e : SpatialEdge N M) :
    (c^2 + c^2) • shade a (u e) - shade a (incidentD c u e) =
      curlForce c (colorField a u) e := by
  rcases e with ⟨x,i⟩
  cases i <;>
    simp only [incidentD,upperD,lowerD,curlForce,planeCurl,Axis.other,sub_add_cancel,
      colorField_at,map_add,map_smul,shade_star,add_smul,smul_add,smul_sub,smul_neg] <;>
    abel

end KSVacuum.Physical.MicroEuler
