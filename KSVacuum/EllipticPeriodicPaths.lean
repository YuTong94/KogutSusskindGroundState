import KSVacuum.EllipticPeriodicEquivariance

/-!
# Rectangular continuous-time paths and arbitrary periodic temporal profiles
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

def PeriodicProfiles (u : Profiles (track h q k c X)) :=
  ∀ d t, t ∈ Set.Icc (0:ℝ) 1 → Invariant h q ((u d).correction t)

omit [NeZero N] [NeZero M] in
theorem flat_periodic (k : ℕ) (c : ℝ) (X : VectorField (Rect T N M) 2) :
    PeriodicProfiles h q (k := k) (c := c) (X := X) (fun _ => TimeProfile.flat _) := by
  intro d t _ z _
  rw [TimeProfile.flat_zero,map_zero]

structure RectPath (k : ℕ) (c : ℝ) (X : VectorField (Rect T N M) 2) where
  path : TimedPaths k c (track h q k c X)
  profiles : PeriodicProfiles h q (fun d => (path d).profile)
  spatial : ∀ d t, t ∈ Set.Icc (0:ℝ) 1 → ∀ i, i ≠ 2 → Invariant h q (component i L ((path d).X t))

def rectangularArc {u : Profiles (track h q k c X)} (p : PeriodicProfiles h q u) :
    RectPath h q k c X where
  path := liftPaths u (arcs k c (track h q k c X))
  profiles := p
  spatial := by
    intro d t ht i hi z hz
    change component i L (path k c t _ _ - G k 0 L ((u d).correction t)) = _
    rw [map_sub]
    change component i L (path k c t _ _) - difference k i L ((u d).correction t) =
      gather {z} (component i L (path k c t _ _) - difference k i L ((u d).correction t))
    rw [map_sub,← path_invariant h q X k c t d hi z hz,← gather_diff _ _ hi,← p d t ht z hz]

def RectPath.value {h : N ∣ L} {q : M ∣ L} (A : RectPath h q k c X) := timedAction A.path / (copies h q).card

theorem arc_value (hc : 0 < c) {u : Profiles (track h q k c X)} (p : PeriodicProfiles h q u) :
    (rectangularArc h q p).value = rectAction k c X := by
  change timedAction (liftPaths u (arcs k c (track h q k c X))) / _ = _
  rw [liftAction,arcs_action,track_energy h q k hc,mul_div_cancel_left₀]
  exact_mod_cast (count_pos h q).ne'

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
