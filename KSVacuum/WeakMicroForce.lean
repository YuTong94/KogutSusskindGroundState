import KSVacuum.WeakGaussianCoordinates

/-!
# The transverse stiffness operator as a pointwise spatial curl force
-/

noncomputable section
open Filter Topology Finset Real MeasureTheory
open scoped Classical Quaternion unitInterval
namespace KSVacuum.Weak.Gaussian.Micro

open Hodge Oscillator Axis LinearMap

variable {N M : ℕ} (hn : 0 < N) (r : Plan N M) {A B : Links}

/-- The adjoint difference of the face curl in both link directions. -/
def force : Links →ₗ[ℝ] Links where
  toFun A v := fun
    | .x => Hodge.back y (curl A) v
    | .y => -Hodge.back x (curl A) v
  map_add' A B := by
    funext v i
    cases i <;> simp only [Hodge.back,curl,fwd,component,Pi.add_apply] <;> abel
  map_smul' t A := by
    funext v i
    cases i <;> simp only [Hodge.back,curl,fwd,component,Pi.smul_apply,RingHom.id_apply,
      smul_neg,smul_sub]

theorem curl_periodic (h : Periodic N A) : Periodic N (curl A) := by
  intro v i
  rw [curl,curl,periodic_fwd (periodic_component h y),periodic_fwd (periodic_component h x)]

theorem curl_angle (h : Angular A) (v : Site) : (curl A v).re = 0 := by
  simp [curl,fwd,component,h _ _]

theorem force_periodic (h : Periodic N A) : Periodic N (force A) := by
  intro v i
  funext j
  cases j
  · exact periodic_back (curl_periodic h) y v i
  · exact congrArg Neg.neg (periodic_back (curl_periodic h) x v i)

theorem force_angle (h : Angular A) : Angular (force A) := by
  intro v i
  cases i <;> simp [force,Hodge.back,curl_angle h]

include hn in
theorem force_parts (ha : Periodic N A) (hb : Periodic N B) :
    inner ℝ (sampleSpace N B) (sampleSpace N (force A)) = pairing N (curl B) (curl A) := by
  have e : pairing N (curl B) (curl A) =
      pairing N (fwd x (component B y)) (curl A) -
      pairing N (fwd y (component B x)) (curl A) := by
    simp only [pairing,curl,inner_sub_left,siteSum,sum_sub_distrib]
  rw [e,pairing_parts hn (periodic_component hb y) (curl_periodic ha),
    pairing_parts hn (periodic_component hb x) (curl_periodic ha),sample_inner]
  change _ + pairing N (component B y) (fun u => -Hodge.back x (curl A) u) = _
  simp only [pairing,inner_neg_right,siteSum,sum_neg_distrib]
  rw [sub_neg_eq_add,add_comm]
  rfl

theorem curl_grad (φ : Frame) : curl (Linear.gradient φ) = 0 := by
  funext v
  simp only [curl,fwd,component,Linear.gradient,move_swap v x y 1 1,Pi.zero_apply]
  abel

include hn in
theorem force_orthogonal (ha : Periodic N A) : Orthogonal N (force A) := by
  intro φ hφ
  rw [← sample_inner,force_parts hn ha (Linear.periodic_gradient hφ),curl_grad]
  simp [pairing,siteSum]

theorem field_force (u : Space N) :
    field hn (adjoint (face hn) (face hn u)) = force (field hn u) := by
  have p := field_periodic hn u
  obtain ⟨v,e⟩ := field_all hn (force_periodic p) (force_angle (field_angular hn u))
    (force_orthogonal hn p)
  rw [← e]
  apply congrArg (field hn)
  apply ext_inner_left ℝ
  intro w
  have k := force_parts hn p (field_periodic hn w)
  rw [← e,field_sample,field_sample] at k
  rw [adjoint_inner_right,PiLp.inner_apply]
  exact k.symm

theorem field_stiffness (u : Space N) :
    field hn (stiffnessMap hn r 0 u) = (N:ℝ)^2 • force (field hn u) := by
  simp only [stiffnessMap,zero_smul,add_zero,LinearMap.smul_apply,LinearMap.comp_apply,
    map_smul,field_force]

end KSVacuum.Weak.Gaussian.Micro
