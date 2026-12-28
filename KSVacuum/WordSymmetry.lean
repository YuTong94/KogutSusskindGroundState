import KSVacuum.ProjectedDerivatives

/-!
# Symmetries of the word filtration

A Hilbert isometry taking each word to a word of the same link degrees
must intertwine the Casimir. The proof below uses triangularity and
symmetry, so it also treats orientation reversal.
-/

noncomputable section
open Module Finset
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.Poly
open Haar Test

variable {N n : ℕ} {hn : 0 < N}

def short (N n : ℕ) := Submodule.span ℂ
  {v : Hilbert N | ∃ w : Word N, w.length < n ∧ v = wave N (word w)}

theorem fits_length (w : Word N) : Fits w w.length := by
  intro e
  rw [length_eq]
  exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ e)

theorem short_le (N n : ℕ) : short N n ≤ space N n := by
  apply Submodule.span_le.mpr
  rintro _ ⟨w,h,rfl⟩
  exact mono h.le (of_cut (word_mem (fits_length w)))

instance short_finite (N n : ℕ) : FiniteDimensional ℂ (short N n) :=
  Submodule.finiteDimensional_of_le (short_le N n)

theorem lower_short (hn : 0 < N) (w : Word N) :
    wave N (laplace hn (word w)) - (value w:ℂ) • wave N (word w) ∈ short N w.length := by
  rw [← map_smul,← map_sub]
  suffices k : lower w ≤ (short N w.length).comap (wave N).toLinearMap from k (laplace_lower hn w)
  apply Submodule.span_le.mpr
  rintro _ ⟨u,rfl,_,h⟩
  exact Submodule.subset_span (s := {v : Hilbert N | ∃ t : Word N,
    t.length < w.length ∧ v = wave N (word t)}) ⟨u,h,rfl⟩

structure PreservesWords (U : Hilbert N →ₗᵢ[ℂ] Hilbert N) : Prop where
  image : ∀ w : Word N, ∃ u : Word N, degree u = degree w ∧ U (wave N (word w)) = wave N (word u)

namespace PreservesWords
variable {U : Hilbert N →ₗᵢ[ℂ] Hilbert N} (a : PreservesWords U)
include a

theorem stable {v : Hilbert N} (h : v ∈ space N n) : U v ∈ space N n := by
  obtain ⟨f,hf,rfl⟩ := h
  change U (wave N f) ∈ _
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w,hw,rfl⟩ := hx
    obtain ⟨u,d,e⟩ := a.image w
    rw [e]
    exact of_cut (word_mem (by unfold Fits; rw [d]; exact hw))
  | zero => rw [map_zero,map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add,map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul,map_smul]; exact Submodule.smul_mem _ _ hx

theorem short_map {v : Hilbert N} (h : v ∈ short N n) : U v ∈ short N n := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w,hw,rfl⟩ := hx
    obtain ⟨u,d,e⟩ := a.image w
    exact Submodule.subset_span ⟨u,by rw [length_eq,d,← length_eq]; exact hw,e⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

theorem onto {v : Hilbert N} (h : v ∈ short N n) : ∃ z ∈ short N n, U z = v := by
  let L : short N n →ₗ[ℂ] short N n := U.toLinearMap.restrict (fun _ => a.short_map)
  have s : Function.Surjective L := LinearMap.surjective_of_injective fun _ _ e =>
    Subtype.ext (U.injective (congrArg Subtype.val e))
  obtain ⟨w,e⟩ := s ⟨v,h⟩
  exact ⟨w.val,w.property,congrArg Subtype.val e⟩

end PreservesWords

theorem word_symmetry (hn : 0 < N) (v w : Word N) :
    ⟪wave N (word v),wave N (laplace hn (word w))⟫_ℂ =
    ⟪wave N (laplace hn (word v)),wave N (word w)⟫_ℂ := by
  have e := electric_flip (basisWord hn w) (basisWord hn v)
  rw [word_pair,word_pair,inner_conj_symm] at e
  exact e.symm

end KSVacuum.Physical.Poly
