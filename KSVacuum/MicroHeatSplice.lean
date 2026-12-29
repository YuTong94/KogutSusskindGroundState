import KSVacuum.MicroHeatTurn
import KSVacuum.MicroHeatConvolution

/-!
# Updating a single group link and retaining the remaining field
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

variable {I : Type}

def plug (e : I) (X : LinkField I) (q : GroupQ) : LinkField I :=
  Function.update X e q

@[simp] theorem plug_self (e : I) (X : LinkField I) (q : GroupQ) :
    plug e X q e = q := by rw [plug,Function.update_self]

theorem plug_other {e j : I} (h : j ≠ e) (X : LinkField I) (q : GroupQ) :
    plug e X q j = X j := by rw [plug,Function.update_of_ne h]

@[simp] theorem plug_id (e : I) (X : LinkField I) : plug e X (X e) = X := by
  funext j
  by_cases h : j = e
  · subst j
    exact plug_self ..
  exact plug_other h _ _

@[simp] theorem plug_twice (e : I) (X : LinkField I) (q : GroupQ) :
    plug e (plug e X q) = plug e X := by
  funext p j
  by_cases h : j = e
  · subst j
    rw [plug_self,plug_self]
  rw [plug_other h,plug_other h,plug_other h]

theorem plug_continuous (e : I) : Continuous (Function.uncurry (plug e)) := by
  apply continuous_pi
  intro j
  by_cases h : j = e
  · subst j
    simp only [Function.uncurry,plug_self]
    exact continuous_snd
  simp only [Function.uncurry,plug_other h]
  exact (continuous_apply j).comp continuous_fst

def lapAt (e : I) (f : LinkField I → ℝ) (X : LinkField I) :=
  lapOne (f ∘ plug e X) (X e)

def fieldLap [Fintype I] (f : LinkField I → ℝ) (X : LinkField I) := ∑ e, lapAt e f X

theorem lapAt_eq (e : I) (f : LinkField I → ℝ) (X : LinkField I) :
    lapAt e f X = ∑ i, deriv (deriv (fun t => f (turnAt e i t X))) 0 := by
  unfold lapAt lapOne
  refine sum_congr rfl fun i _ => ?_
  change deriv (fun t => angularD i (f ∘ plug e X) (turn i t (X e))) 0 = _
  simp_rw [angularD_turn]
  rfl

def splice (s : Finset I) (X Y : LinkField I) : LinkField I :=
  fun i => if i ∈ s then Y i else X i

theorem splice_continuous (s : Finset I) : Continuous (Function.uncurry (splice s)) := by
  apply continuous_pi
  intro j
  by_cases h : j ∈ s
  · simp only [Function.uncurry,splice,ite_eq_left h]
    exact (continuous_apply j).comp continuous_snd
  simp only [Function.uncurry,splice,ite_eq_right h]
  exact (continuous_apply j).comp continuous_fst

@[simp] theorem splice_diag (s : Finset I) (X : LinkField I) : splice s X X = X := by
  funext j
  simp [splice]

end KSVacuum.Physical.PW.Micro
