import KSVacuum.MicroHeatResample
import KSVacuum.MicroHeatLocalized

/-!
# Partial product heat averages retain uniform concentration
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

open Quadrature.Hopf

variable {I : Type} [Fintype I] {F G : LinkField I → ℝ} {s : Finset I} {t : ℝ}
  {X : LinkField I} (ht : 0 < t)

theorem freePartial_uniform {A : Type} [PseudoMetricSpace A] [CompactSpace A]
    {f : A → LinkField I → ℝ} (c : Continuous (Function.uncurry f))
    (s : Finset I) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ u X, |freePartial s t X (f u) - f u X| ≤ ε := by
  have b : Continuous (Function.uncurry
      (fun z : A × LinkField I => fun Y => f z.1 (splice s z.2 Y))) :=
    c.comp (continuous_fst.fst.prodMk
      ((splice_continuous s).comp (continuous_fst.snd.prodMk continuous_snd)))
  filter_upwards [free_concentrates.uniform b hε] with t ht
  intro u X
  simpa only [freePartial,splice_diag] using ht (u,X) X

include ht

theorem freePartial_int (c : Continuous F) (s : Finset I) (X : LinkField I) :
    Integrable (fun Y => freeDensity t X Y * F (splice s X Y)) (lawField I) :=
  int_compact ((field_left (free_continuous ht) X).mul (c.comp (splice_left s X)))

theorem freePartial_mono (u : t ≤ 1) (c : Continuous F) (d : Continuous G)
    (h : ∀ Y, F (splice s X Y) ≤ G (splice s X Y)) :
    freePartial s t X F ≤ freePartial s t X G :=
  integral_mono (freePartial_int ht c s X) (freePartial_int ht d s X)
    (fun Y => mul_le_mul_of_nonneg_left (h Y) (free_pos ht u X Y).le)

theorem freePartial_affine (c : Continuous F) (d : Continuous G)
    (s : Finset I) (X : LinkField I) (a b : ℝ) :
    freePartial s t X (fun Y => F Y + a * (G Y - b)) =
      freePartial s t X F + a * (freePartial s t X G - b) := by
  have k : Integrable (fun Y => freeDensity t X Y * b) (lawField I) :=
    int_compact ((field_left (free_continuous ht) X).mul continuous_const)
  have v : Integrable (fun Y => a * (freeDensity t X Y * G (splice s X Y) -
      freeDensity t X Y * b)) (lawField I) :=
    ((freePartial_int ht d s X).sub k).const_mul a
  have e (x y z : ℝ) : x * (y + a * (z - b)) = x*y + a*(x*z - x*b) := by ring
  unfold freePartial
  simp_rw [e]
  rw [integral_add (freePartial_int ht c s X) v,integral_const_mul,
    integral_sub (freePartial_int ht d s X) k,integral_mul_const,free_mass ht,one_mul]

theorem freePartial_empty (F : LinkField I → ℝ) (X : LinkField I) :
    freePartial ∅ t X F = F X := by
  have h (Y : LinkField I) : splice ∅ X Y = X := by funext i; simp [splice]
  unfold freePartial
  simp_rw [h,integral_mul_const,free_mass ht,one_mul]

end KSVacuum.Physical.PW.Micro
