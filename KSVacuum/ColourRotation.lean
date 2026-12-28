import KSVacuum.SampledEnergy
import KSVacuum.QuaternionHaar

/-!
# Simultaneous colour conjugation on the transverse lattice space
-/

noncomputable section
open Real Finset
open scoped Quaternion InnerProductSpace
namespace KSVacuum.Oscillator.Colour
open Hodge Haar

variable {N M L : ℕ} (hn : 0 < N) (r : Plan N M)
  (g : GroupQ) (v : Space N)

def turn (g : GroupQ) : ℍ →ₗᵢ[ℝ] ℍ where
  toFun z := reprQ g * z * star (reprQ g)
  map_add' z w := by simp only [mul_add,add_mul]
  map_smul' c z := by rw [mul_smul_comm,smul_mul_assoc,RingHom.id_apply]
  norm_map' z := by
    change ‖reprQ g*z*star (reprQ g)‖ = _
    rw [norm_mul,norm_mul,Quaternion.norm_star,repr_unit,one_mul,mul_one]

theorem turn_re (z : ℍ) : (turn g z).re = z.re := by
  have k : star (reprQ g) * reprQ g = 1 := g.property.1
  have e (a b : ℍ) : (a*b).re = (b*a).re := by
    rw [Quaternion.re_mul,Quaternion.re_mul]
    ring
  change (reprQ g*z*star (reprQ g)).re = _
  rw [e,← mul_assoc,k,one_mul]

def act (g : GroupQ) (A : Links) : Links := fun u i => turn g (A u i)

theorem block (s : Grid N L) (A : Links) :
    Linear.block s (act g A) = act g (Linear.block s A) := by
  have h (v : Site) (i : Axis) (k : ℤ) :
      Linear.line (act g A) v i k = turn g (Linear.line A v i k) := by
    unfold Linear.line
    split <;> simp only [Linear.segment_sum,map_neg,map_sum,act]
  funext v i
  change Linear.block _ _ _ _ = turn g _
  simp only [Linear.block,avg,Linear.detour,Linear.connector,h,map_smul,map_sum,map_add,map_sub]

theorem period (A : Links) (i : Axis) : Linear.B r (act g A) i = turn g (Linear.B r A i) := by
  induction r generalizing A with
  | done => simp only [Linear.B,Linear.reduce,Linear.segment_sum,map_sum,act]
  | step s t ih =>
    change Linear.B t (Linear.block s (act g A)) i = turn g (Linear.B t (Linear.block s A) i)
    rw [block,ih]

theorem belongs : sampleSpace N (act g (field hn v)) ∈ transverse N := by
  have per : Periodic N (act g (field hn v)) :=
    fun u i => congrArg (fun a : Axis → ℍ => fun j => turn g (a j)) (field_periodic hn v u i)
  have ang : Angular (act g (field hn v)) :=
    fun u i => (turn_re g _).trans (field_angular hn v u i)
  have ort : Orthogonal N (act g (field hn v)) := by
    apply (orthogonal_iff hn per).mpr
    intro u
    have e := (orthogonal_iff hn (field_periodic hn v)).mp (field_orthogonal hn v) u
    simpa only [divergence,back,component,act,map_sub,map_add,map_zero] using congrArg (turn g) e
  obtain ⟨w,h⟩ := field_all hn per ang ort
  rw [← h,field_sample]
  exact w.property

def rotation : Space N →ₗᵢ[ℝ] Space N where
  toFun u := ⟨_,belongs hn g u⟩
  map_add' u w := by
    apply Subtype.ext
    apply PiLp.ext
    intro i
    simp only [sampleSpace,WithLp.ofLp_toLp,act,map_add,Pi.add_apply,Submodule.coe_add,PiLp.add_apply]
  map_smul' c u := by
    apply Subtype.ext
    apply PiLp.ext
    intro i
    simp only [sampleSpace,WithLp.ofLp_toLp,act,map_smul,Pi.smul_apply,
      Submodule.coe_smul_of_tower,PiLp.smul_apply,RingHom.id_apply]
  norm_map' u := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖sampleSpace N (act g (field hn u))‖^2 = _
    rw [sample_norm,← field_norm hn u]
    simp only [totalMass,mass,component,act,LinearIsometry.norm_map]

theorem rotated : field hn (rotation hn g v) = act g (field hn v) := by
  exact cover_sample hn (A := act g (field hn v)) (fun u i =>
    congrArg (fun a : Axis → ℍ => fun j => turn g (a j)) (field_periodic hn v u i))

end KSVacuum.Oscillator.Colour
