import KSVacuum.CoverImages

/-!
# Rescaling a gapped positive symbol into a strict contraction
-/

noncomputable section
open Finset Real Filter Topology
namespace KSVacuum.CircleLog
open Uneven.Slab

variable {T U n : ℕ} {α b c a M s t : ℝ} {f g : ℝ → ℂ}
variable {I : Type} [Fintype I] [DecidableEq I]
variable {R S : ℝ → Matrix I I ℂ} {A : Matrix I I ℂ}
open Matrix
open scoped Pointwise

def normalize (b : ℝ) (A : Square I) := 1 - b⁻¹ • A

omit [Fintype I] in
theorem normalize_herm (h : A.IsHermitian) (b : ℝ) :
    (normalize b A).IsHermitian :=
  isHermitian_one.sub (h.smul (show IsSelfAdjoint b⁻¹ from star_trivial _))

theorem normalize_eigenvalues (h : A.IsHermitian) (hb : 0 < b)
    (e : ∀ i, a ≤ h.eigenvalues i ∧ h.eigenvalues i ≤ b) (i : I) :
    |(normalize_herm h b).eigenvalues i| ≤ 1-a/b := by
  let : Nonempty I := ⟨i⟩
  have q := (normalize_herm h b).eigenvalues_mem_spectrum_real i
  have z : spectrum ℝ (normalize b A) =
      ({1} : Set ℝ) - (b⁻¹ • Set.range h.eigenvalues) := by
    rw [← h.spectrum_real_eq_range_eigenvalues,
      ← spectrum.smul_eq_smul _ _ ⟨_,h.eigenvalues_mem_spectrum_real i⟩,
      spectrum.singleton_sub_eq,map_one]
    rfl
  rw [z] at q
  obtain ⟨x,hx,y,hy,v⟩ := Set.mem_sub.mp q
  obtain ⟨w,⟨j,rfl⟩,rfl⟩ := Set.mem_smul_set.mp hy
  have u : x = 1 := hx
  rw [← v,u,smul_eq_mul,inv_mul_eq_div]
  have p : h.eigenvalues j/b ≤ 1 := (div_le_one hb).mpr (e j).2
  rw [abs_of_nonneg (sub_nonneg.mpr p)]
  exact sub_le_sub_left (div_le_div_of_nonneg_right (e j).1 hb.le) _

theorem Rows.normalize_bound (h : Rows α M R) (ha : 0 ≤ α) (b : ℝ) :
    Rows α (1 + |b⁻¹| * M) (normalize b ∘ R) := by
  obtain ⟨w,u,v⟩ := h
  obtain ⟨y,r,l⟩ := Rows.one I α
  refine ⟨fun i j => y i j + |b⁻¹| * w i j,?_,?_⟩
  · intro i j
    have e := (r i j).add ((Weighted.const α (-(b⁻¹:ℝ):ℂ)).mul ha (u i j))
    simpa [normalize,Matrix.sub_apply,Matrix.smul_apply,sub_eq_add_neg,
      Complex.real_smul,Real.norm_eq_abs] using e
  intro i
  rw [sum_add_distrib,← mul_sum]
  exact add_le_add (l i) (mul_le_mul_of_nonneg_left (v i) (abs_nonneg _))

end KSVacuum.CircleLog
