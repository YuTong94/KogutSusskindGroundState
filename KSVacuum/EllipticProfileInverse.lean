import KSVacuum.EllipticProfileAction

/-!
# Reinstating any prescribed integrable distribution of the temporal angle
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate
variable {k N r l : ℕ} [NeZero N] {Q U : Slice N} {c t R : ℝ} {i : Fin 3}

namespace TimeProfile
variable {b : Nodes N} (p : TimeProfile b)

def restore (k : ℕ) (X : ℝ → Fields N) (t : ℝ) := X t - G k 0 N (p.correction t)

def restoreSpeed (k : ℕ) (V : ℝ → Fields N) (t : ℝ) := V t - G k 0 N (b - p.density t)

theorem undo (k : ℕ) (X : ℝ → Fields N) :
    p.adjust k (p.restore k X) = X := funext fun _ => sub_add_cancel _ _

theorem undoSpeed (k : ℕ) (V : ℝ → Fields N) :
    p.adjustSpeed k (p.restoreSpeed k V) = V := funext fun _ => sub_add_cancel _ _

variable (u : TimeProfile (component 2 N Q.field))

def lift (A : Trial k c Q U) : Timed k c Q U where
  profile := u
  X := u.restore k A.X
  V := u.restoreSpeed k A.V
  ac := A.ac.sub ((G k 0 N).toContinuousLinearMap.lipschitzWith.comp_absolutelyContinuousOnInterval
    u.ac)
  deriv := by
    filter_upwards [u.derivative,A.deriv] with t a v ht
    exact (v ht).fun_sub (apply_deriv _ (a ht))
  left := by rw [restore,u.initial,map_zero,sub_zero]; exact A.left
  right := by rw [restore,u.terminal,map_zero,sub_zero]; exact A.right
  finite := by
    rw [← funext (u.power_eq k c _ _),undo,undoSpeed]
    exact A.finite

theorem recover (A : Trial k c Q U) : (u.lift A).reduce = A := by
  cases A
  simp only [lift,Timed.reduce,undo,undoSpeed]

theorem inverse (A : Timed k c Q U) : A.profile.lift A.reduce = A := by
  have e (X : ℝ → Fields N) : A.profile.restore k (A.profile.adjust k X) = X :=
    funext fun _ => add_sub_cancel_right _ _
  have d (V : ℝ → Fields N) : A.profile.restoreSpeed k (A.profile.adjustSpeed k V) = V :=
    funext fun _ => add_sub_cancel_right _ _
  cases A
  simp only [lift,Timed.reduce,e,d]

theorem value (A : Trial k c Q U) : (u.lift A).value = A.value := by
  rw [← Timed.reduce_value,recover]

theorem local_value (A : Trial k c Q U) (Z : Finset (Site N)) :
    (u.lift A).localValue Z = A.localValue Z := by rw [← Timed.reduce_local,recover]

end TimeProfile

end KSVacuum.Uneven.Slab.Elliptic
