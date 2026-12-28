import KSVacuum.UniformOscillator
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# The actual transverse oscillator in box units

Form the orthogonal complement inside the imaginary quaternion links,
then assemble the Hessian as a sum of adjoint squares. The kernel of
the free stiffness is allowed to be nontrivial.
-/

noncomputable section
open scoped Quaternion
namespace KSVacuum.Oscillator
open Axis Hodge LinearMap
variable {N M : ℕ}

def imaginary (N : ℕ) : Submodule ℝ (LinkSpace N) where
  carrier := {v | ∀ i, (v i).re = 0}
  zero_mem' _ := rfl
  add_mem' {u v} hu hv i := by
    change (u i + v i).re = 0
    simp [hu i,hv i]
  smul_mem' c v hv i := by
    change (c • v i).re = 0
    simp [hv i]

def transverse (N : ℕ) : Submodule ℝ (LinkSpace N) := imaginary N ⊓ (gradSpace N)ᗮ

abbrev Space (N : ℕ) := ↥(transverse N)

def field (hn : 0 < N) : Space N →ₗ[ℝ] Links := (cover hn).comp (transverse N).subtype

variable (hn : 0 < N)

theorem field_angular (u : Space N) : Angular (field hn u) :=
  fun v i => u.property.1 (i,residue hn v.1,residue hn v.2)

theorem field_periodic (u : Space N) : Periodic N (field hn u) := cover_periodic hn u.val

theorem field_sample (u : Space N) : sampleSpace N (field hn u) = u.val := sample_cover hn u.val

theorem field_orthogonal (u : Space N) : Orthogonal N (field hn u) := by
  apply transverse_of_orthogonal (field_angular hn u)
  rw [field_sample]
  exact u.property.2

theorem field_norm (u : Space N) : totalMass N (field hn u) = ‖u‖^2 := by
  rw [← sample_norm,field_sample]
  rfl

theorem field_all {A : Links} (hp : Periodic N A) (ha : Angular A) (ho : Orthogonal N A) :
    ∃ u : Space N, field hn u = A := by
  have h : sampleSpace N A ∈ transverse N := by
    constructor
    · exact fun i => ha (liftSite i.2) i.1
    apply (Submodule.mem_orthogonal (gradSpace N) _).mpr
    rintro _ ⟨φ,hφ,_,rfl⟩
    rw [sample_inner]
    exact ho φ hφ
  exact ⟨⟨_,h⟩,cover_sample hn hp⟩

abbrev Faces (N : ℕ) := PiLp 2 (fun _ : Sites N => ℍ)

def face : Space N →ₗ[ℝ] Faces N where
  toFun u := WithLp.toLp 2 fun v => curl (field hn u) (liftSite v)
  map_add' u v := by
    ext1 i
    simp only [map_add,PiLp.add_apply,curl,fwd,component,Pi.add_apply]
    abel
  map_smul' c u := by
    ext1 i
    simp only [map_smul,PiLp.smul_apply,curl,fwd,component,Pi.smul_apply,
      RingHom.id_apply,smul_sub]

def wind (r : Plan N M) (i : Axis) : Space N →ₗ[ℝ] ℍ where
  toFun u := Linear.B r (field hn u) i
  map_add' _ _ := by rw [map_add, Linear.B_add]
  map_smul' _ _ := by rw [map_smul, Linear.B_smul]; rfl

theorem face_energy (u : Space N) : ‖face hn u‖^2 = mass N (curl (field hn u)) := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  simp only [face,coe_mk,AddHom.coe_mk,WithLp.ofLp_toLp,
    real_inner_self_eq_norm_sq,mass,siteSum]

def pinOperator (r : Plan N M) : Space N →ₗ[ℝ] Space N :=
  (adjoint (wind hn r x)).comp (wind hn r x) + (adjoint (wind hn r y)).comp (wind hn r y)

def stiffnessMap (r : Plan N M) (α : ℝ) : Space N →ₗ[ℝ] Space N :=
  (N:ℝ)^2 • (adjoint (face hn)).comp (face hn) + α • pinOperator hn r

theorem symmetric (r : Plan N M) (α : ℝ) : (stiffnessMap hn r α).IsSymmetric :=
  ((isSymmetric_adjoint_comp_self _).smul (by simp)).add
    (((isSymmetric_adjoint_comp_self _).add (isSymmetric_adjoint_comp_self _)).smul (by simp))

theorem pinOperator_energy (r : Plan N M) (u : Space N) :
    inner ℝ u (pinOperator hn r u) = pinMass r (field hn u) := by
  simp only [pinOperator,LinearMap.add_apply,LinearMap.comp_apply,inner_add_right,
    adjoint_inner_right,real_inner_self_eq_norm_sq]
  rfl

theorem form (r : Plan N M) (α : ℝ) (u : Space N) :
    inner ℝ u (stiffnessMap hn r α u) = stiffness r α (field hn u) := by
  rw [stiffnessMap,LinearMap.add_apply,inner_add_right,LinearMap.smul_apply,
    LinearMap.smul_apply,LinearMap.comp_apply,real_inner_smul_right,real_inner_smul_right,
    adjoint_inner_right,real_inner_self_eq_norm_sq,face_energy,pinOperator_energy,stiffness]

end KSVacuum.Oscillator
