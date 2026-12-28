import KSVacuum.Hamiltonian
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-!
# Continuous states on the product group and the constant trial
-/

noncomputable section
open MeasureTheory Filter
namespace KSVacuum.Physical
open Haar

variable {N : ℕ} (hn : 0 < N)

def wave (N : ℕ) : C(Config N,ℂ) →L[ℂ] Hilbert N := ContinuousMap.toLp _ _ _

theorem wave_injective (N : ℕ) : Function.Injective (wave N) :=
  ContinuousMap.toLp_injective (law N)

theorem wave_value (f : C(Config N,ℂ)) : ⇑(wave N f) =ᵐ[law N] f :=
  ContinuousMap.coeFn_toLp _ _

theorem wave_fixed {f : C(Config N,ℂ)} (h : ∀ g U, f (transform hn g U) = f U) :
    wave N f ∈ invariant hn := by
  intro g
  apply Lp.ext
  have e := transform_preserves hn g
  exact ((Lp.coeFn_compMeasurePreserving _ e).trans
    (e.quasiMeasurePreserving.ae_eq_comp (wave_value f))).trans
    (by rw [show f ∘ transform hn g = ⇑f from funext (h g)]; exact (wave_value f).symm)

theorem orbit_value (i : Generator N) (t : ℝ) (f : C(Config N,ℂ)) :
    ⇑(orbit hn i (wave N f) t) =ᵐ[law N] f ∘ shift hn i t := by
  have e := shift_preserves hn i t
  exact (Lp.coeFn_compMeasurePreserving _ e).trans
    (e.quasiMeasurePreserving.ae_eq_comp (wave_value f))

theorem orbit_stationary (i : Generator N) {f : C(Config N,ℂ)}
    (h : ∀ t U, f (shift hn i t U) = f U) : orbit hn i (wave N f) = fun _ => wave N f := by
  funext t
  apply Lp.ext
  exact (orbit_value hn i t f).trans
    (by rw [show f ∘ shift hn i t = ⇑f from funext (h t)]; exact (wave_value f).symm)

def one (N : ℕ) : Hilbert N := wave N 1

theorem one_unit (N : ℕ) : ‖one N‖ = 1 := by
  have h : one N = Lp.const 2 (law N) (1:ℂ) :=
    Lp.ext ((wave_value _).trans (Lp.coeFn_const 2 (law N) (1:ℂ)).symm)
  rw [h,Lp.norm_const _ _ _ (by norm_num)]
  simp

theorem one_orbit (i : Generator N) : orbit hn i (one N) = fun _ => one N :=
  orbit_stationary hn i (f := 1) fun _ _ => rfl

def constant : States hn .physical :=
  ⟨one N,fun i => by rw [one_orbit]; exact differentiableAt_const _,
    wave_fixed hn (f := 1) (fun _ _ => rfl)⟩

@[simp] theorem constant_norm : ‖constant hn‖ = 1 := one_unit N

theorem constant_d (i : Generator N) : partialD hn .physical i (constant hn) = 0 := by
  change deriv (orbit hn i (one N)) 0 = 0
  rw [one_orbit]
  simp

@[simp] theorem constant_energy : casimir (constant hn) = 0 := by
  simp [casimir,constant_d]

theorem constant_trial {m : ℕ} (hm : 1 < m) {x : ℝ} (hx : 0 < x) :
    form hn hm .physical x 0 (constant hn) ≤ 8*(N:ℝ)^4/x := by
  rw [form,constant_energy,mul_zero,zero_add,zero_mul,add_zero]
  apply div_le_div_of_nonneg_right _ hx.le
  have h := (magnetic_energy hn (one N)).2
  simpa [one_unit,constant] using h

end KSVacuum.Physical
