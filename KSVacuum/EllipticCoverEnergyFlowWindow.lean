import KSVacuum.EllipticCoverEnergyFlowCopies

/-!
# Bounds for translated electric and magnetic stencils on growing windows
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

open PeriodicGrid Fin.CommRing
variable {r : ℕ} {g f : AxisMap r} {U : Coeff} {B c α R t : ℝ}
  {i₀ : Fin 3} {x y τ u v : ℤ} {a b₀ : Bool}
variable (p : Source k c B α U) (hc : 0 < c) (e : scale c ≤ B)
    (ρ : Rate B α) (s : Level k r R) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (x y u v τ : ℤ)
variable [NeZero N]

def separationAt (g f : AxisMap r) (x y u v τ : ℤ) (k N : ℕ) :=
  cyclic k ((τ:ZMod N),(g.t x:ZMod N)+(u:ZMod N),(f.t y:ZMod N)+(v:ZMod N))

theorem separation_eq (g f : AxisMap r) (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, separationAt g f x y u v τ k N = distance k (τ,g.t x+u,f.t y+v) := by
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop (2*τ.natAbs),
    eventually_ge_atTop (2*(g.t x+u).natAbs),eventually_ge_atTop (2*(f.t y+v).natAbs)] with N h a b d
  let : NeZero N := ⟨by omega⟩
  simp only [separationAt,← Int.cast_add,cyclic,representative,distance,radius,
    mod_distance a,mod_distance b,mod_distance d]

omit [NeZero N] in
theorem projection_refl (a : Site N) : projection (dvd_refl N) (dvd_refl N) a = a := by
  ext <;> simp [projection]

include hc e ρ s ht
variable (w : Local g f x y N) (z : k ≤ N)
include w z

theorem scan_space :
    ‖(R:ℂ)*scan g f true true x y u v τ (square N (inside axes k c t (pack p.abs) 2))‖ ≤
      spacePrice B α * R^2 * loss R * exp (-(α/2/2) * separationAt g f x y u v τ k N) := by
  obtain ⟨m,hm,D,b,a⟩ := w.realize true true u v
  have d := space_filter (dvd_refl N) (dvd_refl N) p z z hc e ρ s b (-(τ:Fin N)) ht
  rw [a _ _ _ (cover_arc (T := N) (dvd_refl N) (dvd_refl N) τ k hc t (pack p.abs) 2)]
  rw [clock_int] at d
  rw [projection_refl] at d
  exact d

theorem scan_time (a b : Bool) (hi : i₀ ≠ 2) :
    ‖scan g f a b x y u v τ (square N (inside axes k c t (pack p.abs) i₀))‖ ≤
      timePrice B α * R * exp (-(α/2/2) * separationAt g f x y u v τ k N) := by
  obtain ⟨m,hm,D,su,A⟩ := w.realize a b u v
  have d := time_filter (dvd_refl N) (dvd_refl N) p z z hc e ρ s su (-(τ:Fin N)) ht hi
  rw [A _ _ _ (cover_arc (T := N) (dvd_refl N) (dvd_refl N) τ k hc t (pack p.abs) i₀)]
  rw [clock_int] at d
  rw [projection_refl] at d
  rcases show i₀ = 0 ∨ i₀ = 1 by omega with rfl|rfl <;> exact d

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
