import KSVacuum.UnitaryPath

/-!
# From a projection estimate to transport of pure states

The output vector has pure-state trace distance at most the projection
error from the target line. Aligning the phase also gives a norm bound.
-/

noncomputable section
open Module
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Adiabatic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {z v : E} {δ : ℝ}

theorem line_distance (hv : ‖v‖ = 1) (hz : ‖z‖ = 1) :
    pureDistance v z = ‖line v z - z‖ := by
  have k : ‖line v z-z‖^2 = 1-‖⟪v,z⟫_ℂ‖^2 := by
    rw [norm_sub_sq (𝕜 := ℂ),line_apply,norm_smul,hv,hz,inner_smul_left,
      RCLike.conj_mul,← RCLike.ofReal_pow,RCLike.ofReal_re]
    ring
  rw [pureDistance,← k,Real.sqrt_sq (norm_nonneg _)]

theorem phase_bound (hv : ‖v‖ = 1) (hz : ‖z‖ = 1) (h : pureDistance v z ≤ δ) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ‖c • v - z‖ ≤ 2*δ := by
  refine ⟨_,phase_unit ⟪v,z⟫_ℂ,?_⟩
  have e := phase_distance_le hv hz
  have p := pureDistance_nonneg v z
  rw [line_distance hv hz] at h p
  have b : 1-‖⟪v,z⟫_ℂ‖^2 ≤ δ^2 := by
    have a := line_distance hv hz
    rw [← a,pureDistance,Real.sqrt_le_iff] at h
    exact h.2
  nlinarith [norm_nonneg (KSVacuum.phase ⟪v,z⟫_ℂ • v - z)]

variable [CompleteSpace E] [FiniteDimensional ℂ E]
  {H U V : ℝ → E →L[ℂ] E} {x : ℝ → E} {a : ℝ → ℝ} {T g b M K : ℝ}

theorem UnitaryPath.distance (u : UnitaryPath H T U) (hv : ‖v‖ = 1) (hz : ‖z‖ = 1)
    (h : ‖back U 1 * line v * U 1 - line z‖ ≤ δ) :
    pureDistance v (U 1 z) ≤ δ := by
  have hi : 1 ∈ interval := ⟨zero_le_one,le_rfl⟩
  let F := back U 1 * line v * U 1 - line z
  have p : line z z = z := by rw [line_apply,inner_self_eq_norm_sq_to_K,hz]; simp
  have e : U 1 (F z) = line v (U 1 z) - U 1 z := by
    change U 1 (back U 1 (line v (U 1 z)) - line z z) = _
    rw [map_sub,p]
    change (U 1 * back U 1) (line v (U 1 z)) - _ = _
    rw [u.right hi]
    rfl
  rw [line_distance hv ((u.isometry hi _).trans hz),← e,u.isometry hi]
  exact (F.le_opNorm z).trans (by rw [hz,mul_one]; exact h)

theorem vector_transport (hg : 0 < g) (ht : 0 < T)
    (f : ∀ y ∈ interval, IsGround (H y) (a y) g (x y))
    (d : RampData H V b M K) (u : UnitaryPath H T U) :
    pureDistance (x 1) (U 1 (x 0)) ≤ loss T g⁻¹ b M K :=
  u.distance (f _ ⟨zero_le_one,le_rfl⟩).unit (f _ ⟨le_rfl,zero_le_one⟩).unit
    (finite_transport hg ht f d u.evolution)

theorem transport_exists (hg : 0 < g) (ht : 0 < T)
    (f : ∀ y ∈ interval, IsGround (H y) (a y) g (x y))
    (d : RampData H V b M K) :
    ∃ U, UnitaryPath H T U ∧ pureDistance (x 1) (U 1 (x 0)) ≤ loss T g⁻¹ b M K := by
  obtain ⟨U,u⟩ := unitary_path_exists T d.continuous (fun y hy => (f y hy).symm)
  exact ⟨U,u,vector_transport hg ht f d u⟩

end KSVacuum.Adiabatic
