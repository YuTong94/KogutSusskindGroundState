import KSVacuum.Digitization

/-!
# Regrouping the three retained digits of each link

Drop the tail slots and reinterpret the surviving amplitudes as one
register per free edge. This is a contraction on the full register.
-/

noncomputable section
open Finset
namespace KSVacuum.Initialization
open Haar

abbrev Cell (S : ℕ) := Fin 3 → Fin (grid S)
abbrev Clean (N S : ℕ) := Free N → Cell S

variable {N S : ℕ}

def store (p : Clean N S) : Record N S := fun i => (p i.1 i.2).castSucc

theorem store_injective : Function.Injective (store (N := N) (S := S)) := by
  intro p q h
  ext i j
  exact congrArg (@Fin.val (grid S+1)) (congrFun h (i,j))

def clean : EuclideanSpace ℂ (Record N S) →ₗ[ℂ] EuclideanSpace ℂ (Clean N S) where
  toFun v := WithLp.toLp 2 fun p => v (store p)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem clean_norm (v : EuclideanSpace ℂ (Record N S)) : ‖clean v‖ ≤ ‖v‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  have k := sum_le_sum_of_subset_of_nonneg (f := fun p => ‖v p‖^2)
    (subset_univ (univ.image store)) (fun _ _ _ => sq_nonneg _)
  rw [sum_image store_injective.injOn] at k
  exact k

theorem clean_dist (v u : EuclideanSpace ℂ (Record N S)) :
    ‖clean v - clean u‖ ≤ ‖v-u‖ := by rw [← map_sub]; exact clean_norm _

theorem stored_good {p : Record N S} (hS : 2 ≤ S) :
    (Cells.uniform (grid_pos hS)).good p ↔ ∃ q, store q = p := by
  constructor
  · intro h
    exact ⟨fun i j => ⟨(p (i,j)).val,h (i,j)⟩,by ext i; rfl⟩
  rintro ⟨q,rfl⟩ i
  exact (q i.1 i.2).isLt

theorem kept_norm_eq (hS : 2 ≤ S) (p : Law (Record N S)) :
    let v := p.kept (Cells.uniform (grid_pos hS)).good
    ‖clean v‖ = ‖v‖ := by
  intro v
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  have t := sum_subset (f := fun a => ‖v a‖^2) (subset_univ (univ.image store))
  rw [sum_image store_injective.injOn] at t
  apply t
  intro a _ ha
  have k : ¬ (Cells.uniform (grid_pos hS)).good a := by
    rw [stored_good hS]
    simpa using ha
  simp [v,Law.kept,k]

end KSVacuum.Initialization
