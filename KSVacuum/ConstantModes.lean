import KSVacuum.NormalModes

/-!
# The six constant modes

Embed six real coordinates isometrically in the actual angular
transverse space. Every constant angular field is in the image and
the linear winding returns the two input colours.
-/

noncomputable section
open scoped Quaternion
open Finset Module
namespace KSVacuum.Oscillator
open Hodge Axis
variable {N M : ℕ} (hn : 0 < N)

abbrev Six := EuclideanSpace ℝ (Axis × Fin 3)

theorem six_rank : finrank ℝ Six = 6 := by
  rw [finrank_euclideanSpace]
  decide

def color (i : Axis) : Six →ₗ[ℝ] ℍ where
  toFun z := ⟨0,z (i,0),z (i,1),z (i,2)⟩
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

theorem color_norm (z : Six) : ‖color x z‖^2 + ‖color y z‖^2 = ‖z‖^2 := by
  have e (i : Axis) : ‖color i z‖^2 = ∑ j : Fin 3, z (i,j)^2 := by
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    simp [color,Fin.sum_univ_three]
  rw [e,e,EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  change _ = ∑ i ∈ ({x,y} : Finset Axis), ∑ j : Fin 3, ‖z (i,j)‖^2
  rw [sum_insert (by simp), sum_singleton]
  simp [Real.norm_eq_abs]

def flat (N : ℕ) (z : Six) : Links := fun _ i => (N:ℝ)⁻¹ • color i z

include hn
theorem const_orthogonal (z : Axis → ℍ) : Orthogonal N (fun _ => z) := by
  apply (orthogonal_iff hn (fun _ _ => rfl)).mpr
  intro v
  simp [divergence,back,component]

theorem flat_mem (z : Six) : sampleSpace N (flat N z) ∈ transverse N := by
  have ha : Angular (flat N z) := by
    intro v i
    simp [flat,color]
  obtain ⟨u,h⟩ := field_all hn (A := flat N z) (fun _ _ => rfl) ha (const_orthogonal hn _)
  rw [← h,field_sample]
  exact u.property

def embed : Six →ₗ[ℝ] Space N where
  toFun z := ⟨_,flat_mem hn z⟩
  map_add' z w := by
    apply Subtype.ext
    ext1 i
    change (N:ℝ)⁻¹ • color i.1 (z+w) = (N:ℝ)⁻¹ • color i.1 z + (N:ℝ)⁻¹ • color i.1 w
    rw [map_add,smul_add]
  map_smul' c z := by
    apply Subtype.ext
    ext1 i
    change (N:ℝ)⁻¹ • color i.1 (c • z) = c • (N:ℝ)⁻¹ • color i.1 z
    rw [map_smul, smul_comm]

theorem embed_field (z : Six) : field hn (embed hn z) = flat N z :=
  cover_sample hn (A := flat N z) (fun _ _ => rfl)

theorem embed_norm (z : Six) : ‖embed hn z‖ = ‖z‖ := by
  have e (i : Axis) : mass N (component (flat N z) i) = ‖color i z‖^2 := by
    simp only [mass,siteSum,component,flat,sum_const,card_univ,Sites,Fintype.card_prod,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,norm_smul,Real.norm_of_nonneg
        (show (0:ℝ) ≤ (N:ℝ)⁻¹ by positivity)]
    field_simp
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← field_norm hn,embed_field,totalMass,e,e,color_norm]

def constantEmbedding : Six →ₗᵢ[ℝ] Space N := ⟨embed hn,embed_norm hn⟩

theorem winding_const (r : Plan N M) (z : Six) (i : Axis) :
    wind hn r i (embed hn z) = color i z := by
  change Linear.B r (field hn (embed hn z)) i = _
  rw [embed_field]
  exact Linear.B_period_units r hn (fun j => color j z) _

theorem const_pin (r : Plan N M) (u : Space N) (z : Six) :
    pinMass r (field hn (embed hn z + u)) =
      ‖color x z + wind hn r x u‖^2 + ‖color y z + wind hn r y u‖^2 := by
  change ‖wind hn r x (embed hn z + u)‖^2 + ‖wind hn r y (embed hn z + u)‖^2 = _
  rw [map_add,map_add,winding_const,winding_const]

theorem realize_const {q : Axis → ℍ} (hq : ∀ i, (q i).re = 0) :
    ∃ z : Six, field hn (embed hn z) = fun _ => q := by
  let z : Six := WithLp.toLp 2 (fun j => ![(q j.1).imI,(q j.1).imJ,(q j.1).imK] j.2)
  have he (i : Axis) : color i z = q i := by ext <;> simp [z,color,hq]
  refine ⟨(N:ℝ) • z, ?_⟩
  rw [embed_field]
  funext v i
  rw [flat,map_smul,he,inv_smul_smul₀ (show (N:ℝ) ≠ 0 by positivity)]

end KSVacuum.Oscillator
