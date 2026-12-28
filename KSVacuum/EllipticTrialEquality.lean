import KSVacuum.EllipticTrialPower

/-!
# Equality of action forces the minimizing spatial path on the whole slab
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open scoped InnerProductSpace ComplexConjugate
open LinearMap
variable {k N : ℕ} [NeZero N] {q z : Triple} {c p t τ : ℝ} {D : ℂ}
variable {P Q U V : Slice N} {i : Fin 3}
variable {Q' U' : Slice N}
open MeasureTheory
variable {Z : Finset (Site N)}
open Filter
variable {F D' : ℝ → Fields N}
namespace Trial
variable (A : Trial k c Q U)

theorem action_zero (hc : 0 < c) {x y z : Nodes N} (h : actionPower c x y z = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  unfold actionPower at h
  obtain ⟨r,s⟩ := (add_eq_zero_iff_of_nonneg (by positivity) (by positivity)).mp h
  have a := (mul_eq_zero.mp r).resolve_left (inv_ne_zero hc.ne')
  obtain ⟨u,v⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp a
  exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp u),norm_eq_zero.mp (sq_eq_zero_iff.mp v),
    norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp s).resolve_left hc.ne'))⟩

theorem zero_speed_ae (hc : 0 < c) (z : A.excess = 0) :
    ∀ᵐ t : ℝ, t ∈ Set.uIcc (0:ℝ) 1 → Vanishes (A.errorSpeed t) := by
  let u := freePower k c A.remainder A.errorSpeed
  have h : ∫ t in (0:ℝ)..1, u t = 0 := (mul_eq_zero.mp z).resolve_left (by norm_num)
  rw [intervalIntegral.integral_of_le zero_le_one] at h
  have b : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioc (0:ℝ) 1)] u :=
    Eventually.of_forall fun t => by
      change 0 ≤ freePower k c A.remainder A.errorSpeed t
      unfold freePower actionPower
      positivity
  have f := (integral_eq_zero_iff_of_nonneg_ae b (A.integrable_free hc).1).mp h
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc] at f
  have g := (ae_restrict_iff' measurableSet_Icc).mp f
  filter_upwards [g] with t ht r
  rw [Set.uIcc_of_le zero_le_one] at r
  have hx := ht r
  unfold u freePower at hx
  have d := action_zero hc hx
  exact ⟨d.1,d.2.1⟩

theorem zero_component (hc : 0 < c) (z : A.excess = 0)
    (i : Fin 3) (p : i ≠ 2) (ht : t ∈ Set.uIcc (0:ℝ) 1) :
    component i N (A.remainder t) = 0 := by
  have a : AlmostDeriv (fun s => component i N (A.remainder s)) 0 := by
    filter_upwards [A.zero_speed_ae hc z,A.error_deriv] with s hs ds v
    have h := apply_deriv (component i N) (ds v)
    rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
    · rw [(hs v).1] at h
      exact h
    rw [(hs v).2] at h
    exact h
  obtain ⟨C,l⟩ := (absolute_component i A.ac_remainder).const_of_ae_hasDerivAt_zero a
  rw [l t ht,← l 0 (by simp)]
  rcases show i = 0 ∨ i = 1 by omega with rfl | rfl
  · exact A.zero_left.1
  exact A.zero_left.2

theorem equal_path (hc : 0 < c) (z : A.value = cellEnergy k c univ Q U)
    (i : Fin 3) (p : i ≠ 2) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    component i N (A.X t) = component i N (path k c t Q U) := by
  have a : A.excess = 0 := by rw [A.decomposition hc] at z; linarith
  have b := A.zero_component hc a i p (t := t) (by rwa [Set.uIcc_of_le zero_le_one])
  rwa [remainder,map_sub,sub_eq_zero] at b

end Trial

end KSVacuum.Uneven.Slab.Elliptic
