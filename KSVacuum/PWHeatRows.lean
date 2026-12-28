import KSVacuum.PWHeatSandwich

/-!
# Almost-everywhere bounds on the interacting heat kernel at time twenty
-/

noncomputable section
open Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.PW
open Haar

set_option maxRecDepth 8000

open Transfer Transfer.Expansion
variable {N m : ℕ}

theorem mark_mass {B : Set (Config N)} (h : MeasurableSet B) :
    PW.haarMass (mark (law N) h) = (law N).real B := by
  have k : ⇑(mark (law N) h) =ᵐ[law N] B.indicator (fun _ => (1:ℝ)) := indicatorConstLp_coeFn
  rw [PW.haarMass,integral_congr_ae k,integral_indicator h,setIntegral_const,smul_eq_mul,mul_one]

theorem constant_rect (c : ℝ) {A B : Set (Config N)}
    (ha : MeasurableSet A) (hb : MeasurableSet B) :
    (∫ _ in A, ∫ _ in B, c ∂law N ∂law N) =
      c*PW.haarMass (mark (law N) hb)*PW.haarMass (mark (law N) ha) := by
  rw [mark_mass,mark_mass,setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul]
  ring

theorem interacting_kernel (p : Problem N m) (hp : p.j = .full) :
    ∀ᵐ U ∂law N, ∀ᵐ V ∂law N, (twenty p).row U V ∈ Set.Icc (lower p) (upper N) := by
  let K : Config N → Config N → ℝ := fun U V => (twenty p).row U V
  have hi (U : Config N) : Integrable (K U) (law N) :=
    (Lp.memLp ((twenty p).row U)).integrable (by norm_num)
  have hj (B : Set (Config N)) (hb : MeasurableSet B) :
      Integrable (fun U => ∫ V in B, K U V ∂law N) (law N) :=
    ((Lp.memLp _).integrable (by norm_num)).congr ((twenty p).mark_action hb)
  have a := rectangle_ae (μ := law N) (f := fun _ _ => lower p) (g := K)
    (fun _ => integrable_const _) hi (fun _ _ => integrable_const _) hj
    (fun _ _ ha hb => by
      rw [constant_rect _ ha hb,show (∫ U in _, ∫ V in _, K U V ∂law N ∂law N) =
        ⟪(twenty p).op (mark (law N) hb),mark (law N) ha⟫_ℝ from
          ((twenty p).rectangle ha hb).symm]
      exact (interacting_bounds p hp (mark_pos hb) (mark_pos ha)).1)
  have b := rectangle_ae (μ := law N) (f := K) (g := fun _ _ => upper N)
    hi (fun _ => integrable_const _) hj (fun _ _ => integrable_const _)
    (fun _ _ ha hb => by
      rw [constant_rect _ ha hb,show (∫ U in _, ∫ V in _, K U V ∂law N ∂law N) =
        ⟪(twenty p).op (mark (law N) hb),mark (law N) ha⟫_ℝ from
          ((twenty p).rectangle ha hb).symm]
      exact (interacting_bounds p hp (mark_pos hb) (mark_pos ha)).2)
  filter_upwards [a,b] with U h k
  exact h.and k

end KSVacuum.Physical.PW
