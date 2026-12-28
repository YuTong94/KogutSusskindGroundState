import KSVacuum.ConstantModes

/-!
# Kernel of the free Hessian

The previous embedding accounts for the whole kernel. The proof works
directly on the periodic lattice by telescoping along coordinate lines.
-/

noncomputable section
open scoped Quaternion
open Finset Module
namespace KSVacuum.Oscillator
open Axis Hodge
variable {N M : ℕ} (hn : 0 < N) (r : Plan N M)

include hn in
theorem const_of_zero {f : Site → ℍ} (h : Periodic N f) (he : gradientEnergy N f = 0)
    (v : Site) : f v = f 0 := by
  obtain ⟨ex,ey⟩ := (add_eq_zero_iff_of_nonneg (mass_nonneg _ _) (mass_nonneg _ _)).mp he
  have hk (u : Site) (i : Axis) (n : ℕ) : f (move u i n) = f u := by
    have hz : ∀ t, fwd i f t = 0 := by
      apply (mass_zero hn (periodic_fwd h i)).mp
      cases i
      · exact ex
      · exact ey
    rw [← sub_eq_zero,← axis_telescope]
    simp [hz]
  rw [← h.restrict hn v]
  simpa [move,liftSite] using (hk (move 0 x (residue hn v.1).val) y (residue hn v.2).val).trans
    (hk 0 x (residue hn v.1).val)

theorem field_injective : Function.Injective (field hn) := by
  intro u v he
  apply Subtype.ext
  simpa only [field_sample] using congrArg (sampleSpace N) he

theorem face_zero_const (z : Six) : face hn (embed hn z) = 0 := by
  ext1 v
  change curl (field hn (embed hn z)) (liftSite v) = 0
  rw [embed_field]
  simp [curl,fwd,component,flat]

theorem ker_face : LinearMap.ker (face hn) = LinearMap.range (embed hn) := by
  ext u
  rw [LinearMap.mem_ker,LinearMap.mem_range]
  constructor
  · intro he
    have hp := field_periodic hn u
    have e := orthogonal_energy hn hp (field_orthogonal hn u)
    rw [← face_energy hn u,he,norm_zero,zero_pow (by decide : 2 ≠ 0)] at e
    obtain ⟨ex,ey⟩ := (add_eq_zero_iff_of_nonneg
      (gradientEnergy_nonneg _ _) (gradientEnergy_nonneg _ _)).mp e
    obtain ⟨z,hz⟩ := realize_const hn (field_angular hn u 0)
    refine ⟨z,field_injective hn ?_⟩
    rw [hz]
    funext v i
    symm
    cases i
    · exact const_of_zero hn (periodic_component hp x) ex v
    · exact const_of_zero hn (periodic_component hp y) ey v
  · rintro ⟨z,rfl⟩
    exact face_zero_const hn z

theorem free_ker : LinearMap.ker (stiffnessMap hn r 0) = LinearMap.range (embed hn) := by
  rw [← ker_face hn]
  ext u
  rw [LinearMap.mem_ker,LinearMap.mem_ker]
  constructor
  · intro he
    have e := form hn r 0 u
    rw [he,inner_zero_right,stiffness,zero_mul,add_zero,← face_energy hn u] at e
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp e.symm).resolve_left (by positivity)))
  · intro he
    rw [stiffnessMap,zero_smul,add_zero,LinearMap.smul_apply,LinearMap.comp_apply,he,
      map_zero,smul_zero]

theorem free_nullity : finrank ℝ (LinearMap.ker (stiffnessMap hn r 0)) = 6 := by
  rw [free_ker,LinearMap.finrank_range_of_inj
    (show Function.Injective (embed hn) from (constantEmbedding hn).injective),six_rank]

end KSVacuum.Oscillator
