import KSVacuum.Average
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Prod

/-!
# The spatial average as a weighted sum over integer offsets
-/

noncomputable section
open Finset
namespace KSVacuum.Physical.FixedBox.Spatial

/-- Include both endpoints in each direction. Their tent weights vanish. -/
def offsets (d : ℕ) : Finset Site :=
  Icc (-(d : ℤ)) (d : ℤ) ×ˢ Icc (-(d : ℤ)) (d : ℤ)

/-- Group the independent draws by their offset. The formula also holds
at zero pitch, when both sides vanish. -/
theorem tent_average {E : Type*} [AddCommGroup E] [Module ℝ E] (d : ℕ) (f : Site → E) :
    avg (fun s : Sample d => f (offset s)) =
      ∑ p ∈ offsets d, (tent d p.1 * tent d p.2) • f p := by
  have h : ∀ s ∈ (univ : Finset (Sample d)), offset s ∈ offsets d := by
    intro s _
    obtain ⟨a,b⟩ := offset_support s
    rw [offsets,Finset.mem_product,Finset.mem_Icc,Finset.mem_Icc]
    omega
  rw [avg,← sum_fiberwise_of_maps_to' h f,Finset.smul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_const,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,← tent_law d p,
    Fintype.card_subtype (fun s : Sample d => offset s = p),div_eq_inv_mul]

end KSVacuum.Physical.FixedBox.Spatial
