import KSVacuum.EllipticTimeShift

/-!
# The jump identity for actual columns at all cyclic times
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

def harmonicSlice (h : g.Regular m N) (p' : f.Regular m N) (hc : 0 < c) (e : scale c ≤ B)
    (i : Link m) (τ : ℝ) :=
  responseSlice g f (solution h p' hc e (impulse N i) τ)

theorem harmonic_force (τ : ℝ) :
    let Aτ := A k (timePhase τ) c (cos τ) N
    let P := harmonicSlice h p' hc e i τ
    adjoint Aτ (Aτ P.field) = P.force :=
  force_eq h p' (parameters hc e τ) (pulse i)

theorem sampled_field (d : Fin T) :
    (sampled h p' hc e i 0 d).field =
    coefficient 0 d (fun τ => (harmonicSlice h p' hc e i τ).field) :=
  coeff_map (LinearMap.fst ℂ (Fields N) (Fields m × Nodes m)) d (solution h p' hc e (impulse N i))

theorem sampled_force (d : Fin T) :
    (sampled h p' hc e i 0 d).force =
    coefficient 0 d (fun τ => (harmonicSlice h p' hc e i τ).force) :=
  coeff_map ((physicalForce g f N m).comp ((LinearMap.fst ℂ (Fields m) (Nodes m)).comp
    (LinearMap.snd ℂ (Fields N) (Fields m × Nodes m)))) d (solution h p' hc e (impulse N i))

variable [NeZero T]

theorem sampled_jump (d : Fin T) :
    let S := sampled h p' hc e i 0 (T := T)
    magneticCurl k N (S d).field = magneticTrace k c (S (d+1)) (S d) (S (d-1)) := by
  let Y := fun τ => (harmonicSlice h p' hc e i τ).field
  let F := fun τ => (harmonicSlice h p' hc e i τ).force
  have a (τ : ℝ) := harmonic_jump hc τ (Y τ) (F τ) (harmonic_force h p' hc e i τ)
  dsimp only [magneticTrace]
  simp only [sampled_field,sampled_force,coeff_map]
  change coefficient 0 d (fun τ => magneticCurl k N (Y τ)) = _
  rw [funext a]
  rw [coeff_add,coeff_cos]

theorem sampled_velocity (d : Fin T) (a : Fin 3) :
    let S := sampled h p' hc e i 0 (T := T)
    velocity k a (S d) (S (d-1)) =
      coefficient 0 d (fun τ => electricCurl k (timePhase τ) a N
        (harmonicSlice h p' hc e i τ).field) := by
  dsimp only [velocity,electricCurl]
  simp only [sampled_field,coeff_map,LinearMap.sub_apply,LinearMap.comp_apply,
    LinearMap.smul_apply,show timePhase = fun τ => wave τ - 1 from rfl,
    sub_smul,one_smul,coeff_sub,coeff_next]

end KSVacuum.Uneven.Slab.Elliptic
