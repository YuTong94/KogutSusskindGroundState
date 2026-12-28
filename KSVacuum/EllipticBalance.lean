import KSVacuum.EllipticModeLaws

/-!
# Stationarity in physical time for each spatial component
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open scoped InnerProductSpace ComplexConjugate
open LinearMap
variable {k m N : ℕ} [NeZero m] [NeZero N] {g f : AxisMap k}
variable {D : ℂ} {B c t α H : ℝ} (h : g.Regular m N) (p' : f.Regular m N)
  (a : Parameters D c t B)
variable {T : ℕ} {i j : Link m}
variable {β : ℝ} {z : Site N}
variable (hc : 0 < c) (e : scale c ≤ B)
variable (i : Link m)
variable [NeZero T] {a : Fin 3}

def Temporal (k : ℕ) (c : ℝ) (a : Fin 3) (Q U : Slice N) :=
  radial k N (fun p => p^2) (velocity k a Q U) =
    -(c:ℂ) • difference k a N (component 2 N Q.force) +
      rotate k a N (magneticCurl k N U.field - magneticCurl k N Q.field)

def Spatial (k : ℕ) (c : ℝ) (a : Fin 3) (P Q U : Slice N) :=
  (c:ℂ) • component a N Q.force =
    (velocity k a P Q - velocity k a Q U) + rotate k a N
      ((2:ℂ) • radial k N (slopeCosh c) (magneticCurl k N Q.field) +
        radial k N (slopeDamp c) (magneticCurl k N P.field + magneticCurl k N U.field))

theorem sampled_temporal (d : Fin T) (w : a ≠ 2) :
    let S := sampled h p' hc e i 0 (T := T)
    Temporal k c a (S d) (S (d-1)) := by
  let P := harmonicSlice h p' hc e i
  let J := fun τ => electricCurl k (timePhase τ) a N (P τ).field
  have m (τ : ℝ) : radial k N (fun p => p^2) (J τ) =
      -(c:ℂ) • difference k a N (component 2 N (P τ).force) +
      rotate k a N (wave τ • magneticCurl k N (P τ).field - magneticCurl k N (P τ).field) := by
    have j := temporal_balance hc τ w (harmonic_force h p' hc e i τ)
    rw [show timePhase τ = wave τ - 1 from rfl,sub_smul,one_smul] at j
    exact j
  dsimp only [Temporal]
  rw [sampled_velocity,coeff_map]
  change coefficient 0 d (fun τ => radial k N (fun p => p^2) (J τ)) = _
  rw [funext m,coeff_add,coeff_smul,← coeff_map,← coeff_map,← coeff_map,coeff_sub,coeff_next]
  simp only [sampled_field,sampled_force,coeff_map,P]

theorem sampled_spatial (d : Fin T) (w : a ≠ 2) :
    let S := sampled h p' hc e i 0 (T := T)
    Spatial k c a (S (d+1)) (S d) (S (d-1)) := by
  have m (τ : ℝ) := spatial_balance hc τ w (harmonic_force h p' hc e i τ)
  dsimp only at m
  dsimp only [Spatial]
  have j := sampled_velocity h p' hc e i (d+1) a
  dsimp only at j
  rw [add_sub_cancel_right] at j
  rw [j,sampled_velocity,sampled_force,coeff_map,← coeff_smul,funext m]
  rw [coeff_add,coeff_sub,coeff_previous,← coeff_map,coeff_add,coeff_smul,
    ← coeff_map,← coeff_map,← coeff_map,coeff_add,coeff_previous,coeff_next]
  simp only [sampled_field,coeff_map]

end KSVacuum.Uneven.Slab.Elliptic
