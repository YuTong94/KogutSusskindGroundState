import KSVacuum.EllipticPeriodicGather

/-!
# Interior circulations commute with finite sums over the spatial period group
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

theorem back_x (k : ℕ) (v : Nodes N) :
    adjoint (difference k 0 N) v = (k:ℂ) • (shiftBy (-east N) v - v) := by
  apply PiLp.ext
  rintro ⟨x,y⟩
  rw [minus_x,PiLp.smul_apply,PiLp.sub_apply,shiftBy_at]
  rw [show (x,y) + -east N = (x-1,y) by ext <;> simp [east,sub_eq_add_neg]]
  rfl

theorem back_y (k : ℕ) (v : Nodes N) :
    adjoint (difference k 1 N) v = (k:ℂ) • (shiftBy (-north N) v - v) := by
  apply PiLp.ext
  rintro ⟨x,y⟩
  rw [minus_y,PiLp.smul_apply,PiLp.sub_apply,shiftBy_at]
  rw [show (x,y) + -north N = (x,y-1) by ext <;> simp [north,sub_eq_add_neg]]
  rfl

theorem gather_rotate (J : Finset (Site N)) (k : ℕ) (w : a ≠ 2) (v : Nodes N) :
    rotate k a N (gather J v) = gather J (rotate k a N v) := by
  fin_cases a
  · simp [rotate_x,back_y,gather_shift]
  · simp [rotate_y,back_x,gather_shift]
  exact (w rfl).elim

def Related (J : Finset (Site N)) (Q U : Slice N) :=
  ∀ i, component i N Q.field = gather J (component i N U.field)

variable {J : Finset (Site N)}

theorem Related.curl (w : Related J Q U) (k : ℕ) :
    magneticCurl k N Q.field = gather J (magneticCurl k N U.field) := by
  simp only [magneticCurl,LinearMap.sub_apply,comp_apply,w 0,w 1,
    gather_diff J k (by decide : (0:Fin 3) ≠ 2),gather_diff J k (by decide : (1:Fin 3) ≠ 2),map_sub]

theorem Related.mag (w : Related J P Q) (z : Related J U V) (k : ℕ) (c t : ℝ) :
    magnetic k c t P U = gather J (magnetic k c t Q V) := by
  rw [magnetic,magnetic,w.curl,z.curl,joinTrace,joinTrace,gather_radial,gather_radial,map_add]

theorem Related.speed (w : Related J P Q) (z : Related J U V) (k : ℕ) (c t : ℝ)
    (p : a ≠ 2) :
    slabVelocity k c t a P U = gather J (slabVelocity k c t a Q V) := by
  rw [slabVelocity,slabVelocity,w.curl,z.curl,gather_radial,gather_radial,
    ← map_sub,gather_rotate J k p,velocity,velocity,z a,w a,w 2,gather_diff J k p]
  simp only [map_add,map_sub]

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
