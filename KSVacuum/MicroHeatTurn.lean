import KSVacuum.PWInvariant
import KSVacuum.LinkSpin
import KSVacuum.SmoothQuaternion
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Normalized left angular derivatives for the one-link Hamiltonian
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

set_option maxRecDepth 8000

def turn (i : Fin 3) (t : ℝ) (q : GroupQ) := rotor i (t/2) * q

@[simp] theorem turn_zero (i : Fin 3) (q : GroupQ) : turn i 0 q = q := by
  simp [turn,rotor_zero]

theorem turn_repr (i : Fin 3) (t : ℝ) (q : GroupQ) :
    reprQ (turn i t q) = NormedSpace.exp (t • Atlas.gen i) * reprQ q := by
  have e : ‖Atlas.axisQ i‖ = 1 := by
    have h := congrArg norm (Atlas.axisQ_sq i)
    rw [norm_mul,norm_neg,norm_one] at h
    nlinarith [norm_nonneg (Atlas.axisQ i)]
  rw [turn,map_mul,Atlas.gen,exp_half (by fin_cases i <;> rfl) e]
  congr 1
  change rotorQ i (t/2) = _
  fin_cases i <;> ext <;> simp [rotorQ,Atlas.axisQ]

theorem turn_add (i : Fin 3) (s t : ℝ) (q : GroupQ) :
    turn i s (turn i t q) = turn i (s+t) q := by
  apply Subtype.ext
  change reprQ (turn i s (turn i t q)) = reprQ (turn i (s+t) q)
  let := NormedAlgebra.restrictScalars ℚ ℝ ℍ
  rw [turn_repr,turn_repr,turn_repr,← mul_assoc,add_smul,
    NormedSpace.exp_add_of_commute (((Commute.refl (Atlas.gen i)).smul_left s).smul_right t)]

theorem turn_continuous (i : Fin 3) : Continuous (Function.uncurry (turn i)) :=
  ((rotor_cont i).comp (continuous_fst.div_const 2)).mul continuous_snd

def turnAt {I : Type} (e : I) (i : Fin 3) (t : ℝ) (X : I → GroupQ) :=
  Function.update X e (turn i t (X e))

@[simp] theorem turnAt_self {I : Type} (e : I) (i : Fin 3) (t : ℝ) (X : I → GroupQ) :
    turnAt e i t X e = turn i t (X e) := by rw [turnAt,Function.update_self]

theorem turnAt_other {I : Type} {e j : I} (h : j ≠ e) (i : Fin 3) (t : ℝ) (X : I → GroupQ) :
    turnAt e i t X j = X j := by rw [turnAt,Function.update_of_ne h]

theorem shift_turnAt {N : ℕ} (hn : 0 < N) (i : Generator N) (t : ℝ) (X : Config N) :
    shift hn i t X = turnAt (edgeOf i) i.2.2 t X := by
  funext e
  apply Subtype.ext
  change reprQ (shift hn i t X e) = reprQ (turnAt (edgeOf i) i.2.2 t X e)
  by_cases he : edgeOf i = e
  · subst e
    rw [turnAt_self,turn_repr,shift,Pi.mul_apply,map_mul]
    have h : axisOf hn i = Atlas.axisQ i.2.2 := by
      obtain ⟨j,v,k⟩ := i
      fin_cases k <;> ext <;> simp [axisOf,edgeOf,angularField,liftSite,residue_nat,Atlas.axisQ]
    rw [Atlas.gen,← h]
    rfl
  rw [link_inactive hn i e he,turnAt_other (Ne.symm he)]

def angularD (i : Fin 3) (f : GroupQ → ℝ) (q : GroupQ) :=
  deriv (fun t => f (turn i t q)) 0

def lapOne (f : GroupQ → ℝ) (q : GroupQ) := ∑ i, angularD i (angularD i f) q

theorem angularD_turn (i : Fin 3) (f : GroupQ → ℝ) (q : GroupQ) (t : ℝ) :
    angularD i f (turn i t q) = deriv (fun s => f (turn i s q)) t := by
  unfold angularD
  simp_rw [turn_add]
  simpa only [zero_add] using deriv_comp_add_const (fun u => f (turn i u q)) t 0

structure HasAngular (i : Fin 3) (f g : GroupQ → ℝ) : Prop where
  continuous : Continuous f
  regular : Continuous g
  along : ∀ q t, HasDerivAt (fun s => f (turn i s q)) (g (turn i t q)) t

structure LinkSmooth (f : GroupQ → ℝ) : Prop where
  first : ∀ i, HasAngular i f (angularD i f)
  second : ∀ i, HasAngular i (angularD i f) (angularD i (angularD i f))

end KSVacuum.Physical.PW.Micro
