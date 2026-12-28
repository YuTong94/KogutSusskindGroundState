import KSVacuum.TreeMap
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Inverting the linear tree map

On the finite torus we project off the subspace of angular gradients.
The residual angular data have exactly one representative orthogonal
to gradients, with a contractive inverse in the sum-of-squares metric.
-/

noncomputable section
open scoped Quaternion
namespace KSVacuum
open Hodge Axis Linear

abbrev LinkSpace (N : ℕ) := PiLp 2 (fun _ : Axis × Sites N => ℍ)

def sampleSpace (N : ℕ) (A : Links) : LinkSpace N :=
  WithLp.toLp 2 (fun j => A (liftSite j.2) j.1)

theorem sample_inner (N : ℕ) (A B : Links) :
    inner ℝ (sampleSpace N A) (sampleSpace N B) =
    pairing N (component A x) (component B x) + pairing N (component A y) (component B y) := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  change ∑ i ∈ ({x,y} : Finset Axis), ∑ v : Sites N, inner ℝ (A (liftSite v) i) (B (liftSite v) i) = _
  rw [Finset.sum_insert (by simp), Finset.sum_singleton]
  rfl

theorem sample_norm (N : ℕ) (A : Links) :
    ‖sampleSpace N A‖^2 = totalMass N A := by
  rw [← real_inner_self_eq_norm_sq, sample_inner, pairing_self, pairing_self]
  rfl

def gradSpace (N : ℕ) : Submodule ℝ (LinkSpace N) where
  carrier := {z | ∃ φ : Site → ℍ, Periodic N φ ∧ (∀ v, (φ v).re = 0) ∧
    sampleSpace N (gradient φ) = z}
  zero_mem' := by
    refine ⟨0, fun _ _ => rfl, fun _ => rfl, ?_⟩
    ext j
    all_goals simp [sampleSpace, gradient]
  add_mem' := by
    rintro _ _ ⟨φ,hp,hq,rfl⟩ ⟨ψ,hr,hs,rfl⟩
    refine ⟨φ+ψ, fun v i => by simp [hp v i, hr v i], fun v => by simp [hq v,hs v], ?_⟩
    apply PiLp.ext
    intro j
    change φ _ + ψ _ - (φ _ + ψ _) = (_ - _) + (_ - _)
    abel
  smul_mem' := by
    rintro c _ ⟨φ,hp,hq,rfl⟩
    refine ⟨c • φ, fun v i => by simp [hp v i], fun v => by simp [hq v], ?_⟩
    apply PiLp.ext
    intro j
    change c • φ _ - c • φ _ = c • (_ - _)
    rw [smul_sub]

theorem inner_im_left {z : ℍ} (h : z.re = 0) (w : ℍ) :
    inner ℝ w.im z = inner ℝ w z := by
  simp [Quaternion.inner_def, h]

theorem transverse_of_orthogonal {N : ℕ} {A : Links} (ha : Angular A)
    (ho : sampleSpace N A ∈ (gradSpace N)ᗮ) : Orthogonal N A := by
  intro ψ hp
  let φ : Site → ℍ := fun v => (ψ v).im
  have hφ : Periodic N φ := fun v i => congrArg Quaternion.im (hp v i)
  have h := (Submodule.mem_orthogonal _ _).mp ho _
    (show sampleSpace N (gradient φ) ∈ gradSpace N from ⟨φ, hφ, fun _ => rfl, rfl⟩)
  rw [sample_inner] at h
  have e (i : Axis) : pairing N (component (gradient φ) i) (component A i) =
      pairing N (component (gradient ψ) i) (component A i) := by
    simp only [pairing, component, gradient, φ, ← Quaternion.im_sub, inner_im_left (ha _ _)]
  rwa [e, e] at h

theorem transverse_projection {N : ℕ} {R : Links} (hr : Periodic N R) (ha : Angular R) :
    ∃ A : Links, Periodic N A ∧ Angular A ∧ Orthogonal N A ∧
      ∃ φ, Periodic N φ ∧ R = gradient φ + A := by
  let S := gradSpace N
  obtain ⟨φ,hp,hq,he⟩ := S.starProjection_apply_mem (sampleSpace N R)
  let A := R - gradient φ
  have hper : Periodic N A := by
    intro v i
    simp only [A, Pi.sub_apply, hr v i, periodic_gradient hp v i]
  have hang : Angular A := by
    intro v i
    simp [A, gradient, hq, ha v i]
  refine ⟨A,hper,hang,transverse_of_orthogonal hang ?_,φ,hp,?_⟩
  · have he' : sampleSpace N A = sampleSpace N R - S.starProjection (sampleSpace N R) := by
      rw [← he]
      rfl
    rw [he']
    exact Submodule.sub_starProjection_mem_orthogonal _
  · exact (add_sub_cancel _ _).symm

theorem treeMap_injective {N : ℕ} (hn : 0 < N) {A D : Links}
    (ha : Orthogonal N A) (hd : Orthogonal N D)
    (hp : Periodic N A) (hq : Periodic N D) (he : treeMap hn A = treeMap hn D) :
    A = D := by
  have ho : Orthogonal N (A-D) := by
    intro φ hφ
    have e (i : Axis) : pairing N (component (gradient φ) i) (component (A-D) i) =
        pairing N (component (gradient φ) i) (component A i) -
        pairing N (component (gradient φ) i) (component D i) := by
      simp only [component, pairing, Pi.sub_apply, inner_sub_right, siteSum, Finset.sum_sub_distrib]
    rw [e, e]
    linarith [ha φ hφ, hd φ hφ]
  have hper : Periodic N (A-D) := by
    intro v i
    simp only [Pi.sub_apply, hp v i, hq v i]
  by_contra h
  have k := (totalMass_pos hn hper (sub_ne_zero.mpr h)).trans_le (mass_treeMap_lower hn ho)
  rw [map_sub, he, sub_self] at k
  simp [totalMass, mass, component, siteSum] at k

/-- The inverse of B₀ is orthogonal projection after extension by zero.
Residual arrays are characterized as fixed points of linear tree fixing. -/
theorem treeMap_inverse {N : ℕ} (hn : 0 < N) {R : Links} (hr : Periodic N R)
    (ha : Angular R) (hf : treeMap hn R = R) :
    ∃! A : Links, Periodic N A ∧ Angular A ∧ Orthogonal N A ∧ treeMap hn A = R ∧
      totalMass N A ≤ totalMass N R ∧ totalMass N R ≤ 50 * (N:ℝ)^4 * totalMass N A := by
  obtain ⟨A,hp,hq,ho,φ,hφ,he⟩ := transverse_projection hr ha
  have e : treeMap hn A = R := by
    have k := congrArg (treeMap hn) he
    rwa [hf, map_add, treeMap_gradient hn hφ, zero_add, eq_comm] at k
  have h₁ := mass_treeMap_lower hn ho
  have h₂ := mass_treeMap_upper hn hp
  rw [e] at h₁ h₂
  refine ⟨A, ⟨hp,hq,ho,e,h₁,h₂⟩, ?_⟩
  rintro D ⟨hd,_,hd',hd'',_⟩
  exact treeMap_injective hn hd' ho hd hp (hd''.trans e.symm)

end KSVacuum
