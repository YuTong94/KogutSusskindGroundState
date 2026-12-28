import KSVacuum.EllipticModes

/-!
# Fourier inversion at two prescribed sites and translation invariance
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open scoped InnerProductSpace ComplexConjugate
variable {k N : ℕ} [NeZero N] {a H δ : ℝ}
variable {e f : Site N} {u r : Site N → ℂ} {w : Site N → ℝ}
variable {R α : ℝ} {z : Site N} {v : Nodes N}
variable {c p B : ℝ}
variable {A D : Nodes N →ₗ[ℂ] Nodes N} {C L : ℝ}
variable {s : ℕ → ℝ} {t : ℝ}
open ZMod

def waveChar (z : Site N) (i j : ZMod N) :=
  stdAddChar (-(z.2*j + z.1*i))

theorem char_norm (z : Site N) (i j : ZMod N) : ‖waveChar z i j‖ = 1 :=
  Circle.norm_coe _

theorem freq_basis (z : Site N) (i j : ZMod N) :
    freq N (basis z) i j = waveChar z i j := by
  change spectrum N (node N (basis z)) i j = _
  have d (x y : ZMod N) : node N (basis z) x y =
      if x = z.1 then if y = z.2 then (1:ℂ) else 0 else 0 := by
    change basis z (x,y) = _
    rcases z with ⟨a,b⟩
    rw [basis,EuclideanSpace.single,PiLp.single_apply]
    simp only [Prod.mk.injEq,ite_and]
  rw [spectrum_apply,dft_apply]
  simp only [dft_apply,d,smul_eq_mul,mul_ite,mul_zero,mul_one,sum_ite_irrel,
    sum_const_zero,sum_ite_eq',mem_univ,ite_true]
  rw [waveChar,neg_add,AddChar.map_add_eq_mul]
  ring

theorem char_pair (z x : Site N) (i j : ZMod N) :
    conj (waveChar z i j)*waveChar x i j = waveChar (x-z) i j := by
  simp only [waveChar,← AddChar.map_neg_eq_conj,← AddChar.map_add_eq_mul,
    Prod.snd_sub,Prod.fst_sub]
  congr 1
  ring

theorem inversion (k : ℕ) (F : ℝ → ℝ) (z x : Site N) :
    (N:ℂ)^2 * entry (radial k N F) z x =
    ∑ i, ∑ j, (F (fineWave k i j):ℂ)*waveChar (x-z) i j := by
  rw [entry,← basis_inner,freq_pair]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [radial_freq,freq_basis,freq_basis,mul_left_comm,char_pair]

theorem radial_shift (k : ℕ) (F : ℝ → ℝ) (z x y : Site N) :
    entry (radial k N F) (z+y) (x+y) = entry (radial k N F) z x := by
  apply mul_left_cancel₀ (show (N:ℂ)^2 ≠ 0 by exact pow_ne_zero _ (by exact_mod_cast NeZero.ne N))
  rw [inversion,inversion,add_sub_add_right_eq_sub]

theorem kernel_majorant (k : ℕ) (F : ℝ → ℝ) (z x : Site N) :
    (N:ℝ)^2 * ‖entry (radial k N F) z x‖ ≤ ∑ i : ZMod N, ∑ j : ZMod N, |F (fineWave k i j)| := by
  rw [← Complex.norm_natCast,← norm_pow,← norm_mul,inversion]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun i _ => (norm_sum_le _ _).trans ?_
  refine sum_le_sum fun j _ => ?_
  rw [norm_mul,char_norm,mul_one,Complex.norm_real,Real.norm_eq_abs]

end KSVacuum.Uneven.Slab.Elliptic
