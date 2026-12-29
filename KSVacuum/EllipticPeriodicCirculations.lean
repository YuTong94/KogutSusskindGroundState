import KSVacuum.EllipticPeriodicFaces
import KSVacuum.EllipticPeriodicLocalized

/-!
# Point-source estimates for actual rectangular face circulations at every intermediate level
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace PeriodicGrid

open Exhaustion
open Fin.CommRing
variable {T M l : ℕ} [NeZero N] [NeZero T]
  {B c α R t H : ℝ} {a : Fin 3} {S : Fin T → Slice N} {P Q U V : Slice N}
open Exhaustion.Energy
variable [NeZero M] [NeZero L] (h : N ∣ L) (q : M ∣ L)
variable {X Y : VectorField (Rect T N M) 2} {g f : AxisMap k}
variable {h : N ∣ L} {q : M ∣ L} {A : RectPath h q k c Y}
variable {r o : ℕ} [NeZero o] {i₀ : Fin 3} (J : Readback r L o)

def attenuation (h : N ∣ L) (q : M ∣ L) (k : ℕ) (β : ℝ) (d : Fin T) (z : Site L) :=
  exp (-β * cyclic k (clock d,projection h q z))

def Readings (A : RectPath h q k c Y) (β C D : ℝ) :=
  ∀ {r o : ℕ} [NeZero o] {R : ℝ}, Level k r R → ∀ (J : Readback r L o) (z : Site o) (d : Fin T),
    (∀ t ∈ Set.Icc (0:ℝ) 1, ‖(A.path d).spatialFace J t z‖ ≤
      C * R^2 * loss R * attenuation h q k β d (J.root z)) ∧
    (∀ i, i ≠ 2 → ∀ t : ℝ, 0 ≤ t → t+R ≤ 1 → ‖(A.path d).temporalFace J R t i z‖ ≤
      D * R^2 * attenuation h q k β d (J.root z))

theorem Least.readings (v : Least g f m l a A)
    {U₀ : Coeff} (p : Energy.Source k c B α U₀)
    (w : Energy.Minimizes g f m l c a (periodicField T N M p.abs))
    (hN : k ≤ N) (hM : k ≤ M) (hc : 0 < c) (e : scale c ≤ B) (r₀ : Rate B α) :
    Readings A (α/2/2) (spacePrice B α) (timePrice B α) := by
  intro r o _ R s J z d
  constructor
  · intro t ht
    rw [v.space J hc w s d ht,J.spatial_read s,PiLp.smul_apply,smul_eq_mul]
    exact space_filter h q p hN hM hc e r₀ s (J.support true true z) d ht
  intro i hi t ht hr
  rw [v.time J hc w s d hi ht hr,J.temporal_read_at s c t hi]
  let S := track h q k c (periodicField T N M p.abs)
  let E := fun τ => J.edge i (slabVelocity k c τ i (S d) (S (d-1))) z
  have point (τ : ℝ) (hτ : τ ∈ Set.uIoc t (t+R)) :
      ‖E τ‖ ≤ timePrice B α * R * attenuation h q k (α/2/2) d (J.root z) := by
    rw [Set.uIoc_of_le (le_add_of_nonneg_right s.radius.le)] at hτ
    have b : τ ∈ Set.Icc (0:ℝ) 1 := ⟨ht.trans hτ.1.le,hτ.2.trans hr⟩
    exact time_filter h q p hN hM hc e r₀ s (J.support (decide (i=0)) (decide (i=1)) z) d b hi
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (f := E) point).trans_eq
  rw [add_sub_cancel_left,abs_of_pos s.radius]
  ring

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
