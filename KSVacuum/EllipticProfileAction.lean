import KSVacuum.EllipticTimeProfile

/-!
# Exact unaltered electric and magnetic densities on each temporal slab
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate
variable {k N r l : ℕ} [NeZero N] {Q U : Slice N} {c t R : ℝ} {i : Fin 3}

namespace TimeProfile
variable {b : Nodes N} (p : TimeProfile b)

theorem magnetic (k : ℕ) (X : ℝ → Fields N) (t : ℝ) :
    magneticCurl k N (p.adjust k X t) = magneticCurl k N (X t) := by
  rw [adjust,map_add]
  have e : magneticCurl k N (G k 0 N (p.correction t)) = 0 :=
    curl_gradient k (p.correction t)
  rw [e,add_zero]

theorem electric (k : ℕ) (V : ℝ → Fields N) (t : ℝ) (i : Fin 3) :
    component i N (p.adjustSpeed k V t) - difference k i N b =
    component i N (V t) - difference k i N (p.density t) := by
  rw [adjustSpeed,map_add]
  change component i N (V t) + difference k i N (b - p.density t) - _ = _
  rw [map_sub]
  abel

def power (k : ℕ) (c : ℝ) (X V : ℝ → Fields N) (t : ℝ) :=
  actionPower c
    (component 0 N (V t) - difference k 0 N (p.density t))
    (component 1 N (V t) - difference k 1 N (p.density t))
    (magneticCurl k N (X t))

variable (u : TimeProfile (component 2 N Q.field))

theorem power_eq (k : ℕ) (c : ℝ) (X V : ℝ → Fields N) (t : ℝ) :
    trialPower k c Q (u.adjust k X) (u.adjustSpeed k V) t = u.power k c X V t := by
  rw [trialPower,u.electric,u.electric,u.magnetic,power]

end TimeProfile

structure Timed (k : ℕ) (c : ℝ) (Q U : Slice N) where
  profile : TimeProfile (component 2 N Q.field)
  X : ℝ → Fields N
  V : ℝ → Fields N
  ac : AbsolutelyContinuousOnInterval X 0 1
  deriv : AlmostDeriv X V
  left : Vanishes (X 0 - Q.field)
  right : Vanishes (X 1 - U.field)
  finite : IntervalIntegrable (profile.power k c X V) MeasureTheory.volume 0 1

namespace Timed
variable (A : Timed k c Q U)

def reduce : Trial k c Q U where
  X := A.profile.adjust k A.X
  V := A.profile.adjustSpeed k A.V
  ac := A.profile.adjusted_ac k A.ac
  deriv := A.profile.adjusted_deriv k A.deriv
  left := by rw [TimeProfile.adjust,A.profile.initial,map_zero,add_zero]; exact A.left
  right := by rw [TimeProfile.adjust,A.profile.terminal,map_zero,add_zero]; exact A.right
  finite := by rw [funext (A.profile.power_eq k c A.X A.V)]; exact A.finite

def value := (1/2:ℝ) * ∫ t in (0:ℝ)..1, A.profile.power k c A.X A.V t

theorem reduce_value : A.reduce.value = A.value := by
  simp only [Trial.value,reduce,TimeProfile.power_eq,value]

def localValue (Z : Finset (Site N)) := (1/2:ℝ) * ∫ t in (0:ℝ)..1,
    actionPower c
      (cut Z (component 0 N (A.V t) - difference k 0 N (A.profile.density t)))
      (cut Z (component 1 N (A.V t) - difference k 1 N (A.profile.density t)))
      (cut Z (magneticCurl k N (A.X t)))

theorem reduce_local (Z : Finset (Site N)) : A.reduce.localValue Z = A.localValue Z := by
  simp only [Trial.localValue,Trial.powerOn,reduce,TimeProfile.electric,TimeProfile.magnetic,
    localValue]

end Timed

end KSVacuum.Uneven.Slab.Elliptic
