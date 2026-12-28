import KSVacuum.CoherentMajority
import KSVacuum.FiniteLevels
import KSVacuum.SpectralLine

/-!
# Energy coordinates for a finite Hermitian operator

An eigenbasis is used only in the proof. The detector depends on the
evolution, the upper spectral bound and the target resolution. Its
readout need not contain a list of eigenvalues.
-/

noncomputable section
open Module Finset
open scoped Classical InnerProductSpace
namespace KSVacuum.Measurement
open Quadrature Adiabatic

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {ι : Type} [Fintype ι] {T : E →ₗ[ℂ] E} {a g B : ℝ}

structure Spectrum (ι : Type) [Fintype ι] (T : E →ₗ[ℂ] E) (a g B : ℝ) where
  basis : OrthonormalBasis ι ℂ E
  energy : ι → ℝ
  o : ι
  eigen : ∀ i, T (basis i) = (energy i:ℂ) • basis i
  bottom : energy o = a
  gap : ∀ i, i ≠ o → energy o + g ≤ energy i
  bounds : ∀ i, 0 ≤ energy i ∧ energy i ≤ B

theorem spectrum_exists [FiniteDimensional ℂ E] (h : T.IsSymmetric)
    (hn : 2 ≤ finrank ℂ E) {Q : E → ℝ}
    (hq : ∀ v, Q v = (⟪v,T v⟫_ℂ).re)
    (hb : ∀ v, ‖v‖ = 1 → 0 ≤ Q v ∧ Q v ≤ B)
    (hg : g ≤ Variational.gap Q) :
    Nonempty (Spectrum (Fin (finrank ℂ E)) T (Variational.first Q) g B) := by
  let n := finrank ℂ E
  let i : Fin n := ⟨n-1,by unfold n; omega⟩
  let j : Fin n := ⟨n-2,by unfold n; omega⟩
  have hji : j < i := by change n-2 < n-1; unfold n; omega
  have hne (k : Fin n) (hk : k ≠ i) : k ≤ j := by
    have h₀ : k.val ≠ n-1 := fun e => hk (Fin.ext e)
    change k.val ≤ n-2
    omega
  let d := Variational.finiteSpectrum h (show finrank ℂ E = n from rfl) hq
  let p := d.levels hji.ne' (h.eigenvalues_antitone rfl hji.le)
    (fun k hk => h.eigenvalues_antitone rfl (hne k hk))
  have lo : Variational.first Q = h.eigenvalues rfl i := (Variational.levels p).1
  have hi : Variational.second Q = h.eigenvalues rfl j := (Variational.levels p).2
  refine ⟨⟨h.eigenvectorBasis rfl,h.eigenvalues rfl,i,h.apply_eigenvectorBasis rfl,
    lo.symm,?_,?_⟩⟩
  · intro k hk
    apply le_trans _ (h.eigenvalues_antitone rfl (hne k hk))
    rw [Variational.gap,lo,hi] at hg
    linarith
  intro k
  have u := (h.eigenvectorBasis rfl).orthonormal.norm_eq_one k
  have e := hb _ u
  rw [hq,h.apply_eigenvectorBasis,inner_smul_right,inner_self_eq_norm_sq_to_K,u,
    RCLike.ofReal_one,one_pow,mul_one] at e
  exact e

namespace Spectrum
variable (s : Spectrum ι T a g B)

theorem unit (i : ι) : ‖s.basis i‖ = 1 := s.basis.orthonormal.norm_eq_one _

theorem ground_energy {Q : E → ℝ} (h : ∀ v, Q v = (⟪v,T v⟫_ℂ).re) :
    Q (s.basis s.o) = a := by
  rw [h,s.eigen,inner_smul_right,inner_self_eq_norm_sq_to_K,s.unit,
    RCLike.ofReal_one,one_pow,mul_one,Complex.ofReal_re,s.bottom]

theorem pick_apply (v : E) :
    pick s.o (s.basis.repr v) = s.basis.repr (Adiabatic.line (s.basis s.o) v) := by
  rw [line_apply,map_smul,s.basis.repr_self]
  ext i
  rw [pick,diagonal_at,PiLp.smul_apply,PiLp.single_apply,s.basis.repr_apply_apply]
  by_cases h : i = s.o <;> simp [h]

variable [CompleteSpace E]

theorem pick_eq : sandwich s.basis.repr.toLinearIsometry (pick s.o) = Adiabatic.line (s.basis s.o) := by
  ext1 w
  apply ext_inner_left ℂ
  intro v
  rw [sandwich_right]
  exact (congrArg (fun u => ⟪s.basis.repr v,u⟫_ℂ) (s.pick_apply w)).trans
    (s.basis.repr.inner_map_map _ _)

end Spectrum
end KSVacuum.Measurement
