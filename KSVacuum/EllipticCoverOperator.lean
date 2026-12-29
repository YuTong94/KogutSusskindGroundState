import KSVacuum.EllipticCoverDifferences
import KSVacuum.EllipticBalance

/-!
# Cover formula for the three components of the elastic operator
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace Exhaustion

variable [NeZero N] {a : Fin 3} {U : PlaneC} {c H : ℝ} {V : Coeff}
open Fin.CommRing
variable {T : ℕ} [NeZero T] {t x y : ℤ}

def curl (k : ℕ) (V : Coeff) (t : ℤ) : PlaneC :=
  diff k 0 1 (planeAt V t 1) - diff k 1 1 (planeAt V t 0)

def flux (k : ℕ) (V : Coeff) (t : ℤ) (a : Fin 3) : PlaneC :=
  planeAt V (t+1) a - planeAt V t a - diff k a 1 (planeAt V t 2)

def stress (k : ℕ) (c : ℝ) (V : Coeff) (t : ℤ) : PlaneC :=
  (2:ℂ) • Spectrum.onSite k c (curl k V t) +
    Spectrum.adjacent k c (curl k V (t-1) + curl k V (t+1))

def normal (k : ℕ) (V : Coeff) (t : ℤ) : PlaneC :=
  diff k 0 (-1) (flux k V t 0) + diff k 1 (-1) (flux k V t 1)

def tangential (k : ℕ) (c : ℝ) (V : Coeff) (t : ℤ) (a : Fin 3) : PlaneC :=
  flux k V (t-1) a - flux k V t a + spin k a (stress k c V t)

/-- The spatial balance and the negative temporal divergence, both divided by c. -/
def elastic (k : ℕ) (c : ℝ) (V : Coeff) : Coeff :=
  fun ⟨t,a,x,y⟩ => (if a = 2 then -normal k V t x y else tangential k c V t a x y) / c

variable (S : Fin T → Slice N)

def extend (S : Fin T → Slice N) := repeatField (fun d => (S d).field)

omit [NeZero N] in
theorem periodic_plane (t : ℤ) (a : Fin 3) :
    planeAt (extend S) t a = Walk.periodic (component a N (S (-(t:Fin T))).field) := rfl

omit [NeZero N] in
theorem periodic_curl (k : ℕ) (t : ℤ) :
    curl k (extend S) t = Walk.periodic (magneticCurl k N (S (-(t:Fin T))).field) := by
  rw [curl,periodic_plane,periodic_plane,periodic_diff (by decide : (0:Fin 3) ≠ 2),
    periodic_diff (by decide : (1:Fin 3) ≠ 2)]
  rfl

omit [NeZero N] in
theorem periodic_flux (w : a ≠ 2) (k : ℕ) (t : ℤ) :
    flux k (extend S) t a =
      Walk.periodic (velocity k a (S (-(t:Fin T))) (S (-(t:Fin T)-1))) := by
  rw [flux,periodic_plane,periodic_plane,periodic_plane,periodic_diff w,
    Int.cast_add,Int.cast_one,neg_add']
  rfl

theorem periodic_stress (hc : 0 < c) (k : ℕ) (t : ℤ) :
    stress k c (extend S) t =
      Walk.periodic ((2:ℂ) • radial k N (slopeCosh c) (magneticCurl k N (S (-(t:Fin T))).field) +
        radial k N (slopeDamp c) (magneticCurl k N (S (-(t:Fin T)+1)).field +
          magneticCurl k N (S (-(t:Fin T)-1)).field)) := by
  simp only [stress,periodic_curl,Int.cast_add,Int.cast_sub,Int.cast_one,neg_add',
    show ∀ x : Fin T, -(x-1) = -x+1 from fun x => by abel,periodic_add,
    Spectrum.onSite,Spectrum.adjacent,Spectrum.periodic (Spectrum.cosh_series hc) hc,
    Spectrum.periodic (Spectrum.damp_series hc) hc,periodic_smul]

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
