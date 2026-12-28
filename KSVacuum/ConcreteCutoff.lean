import KSVacuum.GaugeBands

/-!
# Concrete spin cutoffs in either sector

Projection of a physical state is again physical. In particular the
whole-Hilbert-space estimate applies to its discarded component,
without an extra term from projecting to gauge invariants.
-/

noncomputable section
open Module
open scoped InnerProductSpace
namespace KSVacuum.Physical.Poly
open Haar Test
attribute [local instance] complete

variable {N n : ℕ} {hn : 0 < N} {j : Sector}

def band (hn : 0 < N) (j : Sector) (n : ℕ) := space N n ⊓ domain hn j

instance finite_band (hn : 0 < N) (j : Sector) (n : ℕ) : FiniteDimensional ℂ (band hn j n) :=
  Submodule.finiteDimensional_of_le (show band hn j n ≤ space N n from inf_le_left)

theorem band_dimension (hn : 0 < N) (j : Sector) (n : ℕ) :
    finrank ℂ (band hn j n) ≤ (n+1)^(8*N^2) :=
  (Submodule.finrank_mono (show band hn j n ≤ space N n from inf_le_left)).trans (dimension N n)

def embed (hn : 0 < N) (j : Sector) (n : ℕ) : band hn j n →ₗᵢ[ℂ] States hn j where
  toFun v := ⟨v.val,v.property.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

theorem embed_bound (v : band hn j n) :
    casimir (embed hn j n v) ≤ ceiling N n * ‖v‖^2 :=
  encode_bound hn (⟨v.val,v.property.1⟩ : space N n)

theorem project_domain (n : ℕ) {v : Hilbert N} (hv : v ∈ domain hn j) :
    (space N n).starProjection v ∈ domain hn j := by
  have s := smooth_of_mem hn ((space N n).orthogonalProjectionOnto v).property
  cases j with
  | full => exact s
  | physical => exact ⟨s,project_fixed n hv.2⟩

theorem embed_projection (n : ℕ) (v : States hn j) :
    (space N n).starProjection v.val = (kept (embed hn j n) v).val := by
  have k : (band hn j n).starProjection v.val = (space N n).starProjection v.val :=
    Submodule.eq_starProjection_of_mem_orthogonal
      ⟨((space N n).orthogonalProjectionOnto v.val).property,project_domain n v.property⟩
      (Submodule.orthogonal_le (show band hn j n ≤ space N n from inf_le_left)
        (Submodule.sub_starProjection_mem_orthogonal _))
  rw [← k]
  apply Submodule.eq_starProjection_of_mem_orthogonal (projection (embed hn j n) v).property
  exact (Submodule.mem_orthogonal _ _).mpr fun u hu =>
    dropped_orthogonal (embed hn j n) v ⟨u,hu⟩

theorem in_cutoff (n : ℕ) (v : States hn j) :
    (kept (embed hn j n) v).val ∈ space N n :=
  (projection (embed hn j n) v).property.1

theorem outside (n : ℕ) (v : States hn j) :
    (dropped (embed hn j n) v).val ∈ (space N n)ᗮ := by
  change v.val - (kept (embed hn j n) v).val ∈ _
  rw [← embed_projection]
  exact Submodule.sub_starProjection_mem_orthogonal _

def asFull (v : States hn j) : States hn .full := ⟨v.val,smooth v⟩

theorem split_orthogonal {v w : States hn j} (h : v.val ∈ space N n)
    (o : w.val ∈ (space N n)ᗮ) : electric w v = 0 :=
  electric_orthogonal (v := asFull v) (w := asFull w) h o

theorem split_sector (n : ℕ) (v : States hn j) :
    casimir (kept (embed hn j n) v) + casimir (dropped (embed hn j n) v) = casimir v := by
  rw [← electric_split (split_orthogonal (in_cutoff n v) (outside n v)),recombine]

theorem sector_floor {v : States hn j} (h : v.val ∈ (space N n)ᗮ) :
    weight (n+1) * ‖v‖^2 ≤ casimir v := floor (v := asFull v) h

theorem spin_bound (hn : 0 < N) (j : Sector) (n : ℕ) :
    SpinFloor (embed hn j n) ((n:ℝ)/2) := by
  intro v
  exact le_trans (add_le_add_right ((mul_le_mul_of_nonneg_right (half_sq n) (sq_nonneg _)).trans
    (sector_floor (outside n v))) _) (split_sector n v).le

end KSVacuum.Physical.Poly
