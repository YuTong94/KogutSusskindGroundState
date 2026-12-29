import KSVacuum.EllipticCoverEnergyFlowExcess

/-!
# Rigidity of equality in the cover energy inequality
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace Exhaustion

open scoped ENNReal
namespace Energy

namespace Flow

variable (k : ℕ) {c t : ℝ} (X Y : Fields₂)
variable {F V : ℝ → Fields₂}
variable {k : ℕ} {X Y : Fields₂} (A : Path k c X)

theorem intensity_zero (hc : 0 < c) {U : Fields₂} (h : intensity c U = 0) : U = 0 := by
  unfold intensity at h
  obtain ⟨r,s⟩ := (add_eq_zero_iff_of_nonneg (by positivity) (by positivity)).mp h
  have a := (mul_eq_zero.mp r).resolve_left (inv_ne_zero hc.ne')
  obtain ⟨u,v⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp a
  funext i
  rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl|rfl|rfl
  · exact norm_eq_zero.mp (sq_eq_zero_iff.mp u)
  · exact norm_eq_zero.mp (sq_eq_zero_iff.mp v)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp s).resolve_left hc.ne'))

theorem Path.error_ae (hc : 0 < c) (z : A.value = Energy.action axes k c X) :
    ∀ᵐ t : ℝ, t ∈ Set.uIcc (0:ℝ) 1 →
      strength k (A.field t) (A.rate t) = inside axes k c t X := by
  have a := A.decomposition hc
  rw [Path.excess] at a
  let u := fun t => intensity c (A.error t)
  have h : ∫ t in (0:ℝ)..1, u t = 0 := by unfold u; linarith
  rw [intervalIntegral.integral_of_le zero_le_one] at h
  have b : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioc (0:ℝ) 1)] u :=
    Eventually.of_forall fun _ => intensity_nonneg hc _
  have f := (integral_eq_zero_iff_of_nonneg_ae b (A.error_finite hc).1).mp h
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc] at f
  have g := (ae_restrict_iff' measurableSet_Icc).mp f
  filter_upwards [g] with t ht r
  rw [Set.uIcc_of_le zero_le_one] at r
  exact sub_eq_zero.mp (intensity_zero hc (ht r))

theorem Path.equal_field (hc : 0 < c) (z : A.value = Energy.action axes k c X)
    (i : Fin 3) (hi : i ≠ 2) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    A.field t i = reduced k c X t i := by
  let D := fun u => A.field u i - reduced k c X u i
  have r : AbsolutelyContinuousOnInterval (reduced k c X) 0 1 := (optimal k X hc).ac
  have b (F : ℝ → Fields₂) (q : AbsolutelyContinuousOnInterval F 0 1) :
      AbsolutelyContinuousOnInterval (fun s => F s i) 0 1 :=
    (axis i (p := 2) (G := Energy.Lattice)).lipschitzWith.comp_absolutelyContinuousOnInterval q
  have h : AbsolutelyContinuousOnInterval D 0 1 := (b _ A.ac).sub (b _ r)
  have d : AlmostDeriv D 0 := by
    filter_upwards [A.deriv,A.error_ae hc z] with s ds hs r
    have b := (hasDerivAt_pi.mp (ds r) i).sub (hasDerivAt_pi.mp (reduced_deriv k X c s) i)
    have e : A.rate s i = inside axes k c s X i := by
      rw [← hs r]
      rcases show i = 0 ∨ i = 1 by omega with rfl|rfl <;> rfl
    rw [e,sub_self] at b
    exact b
  obtain ⟨_,l⟩ := h.const_of_ae_hasDerivAt_zero d
  apply sub_eq_zero.mp
  change D t = 0
  rw [l t (by rwa [Set.uIcc_of_le zero_le_one]),← l 0 (by simp)]
  unfold D
  rw [reduced_start,sub_eq_zero]
  rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
  · exact A.left.1
  exact A.left.2

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
