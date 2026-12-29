import KSVacuum.MicroHeatSplice
import KSVacuum.MicroHeatScale

/-!
# Transport equations and normalized WKB profiles
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

namespace Barrier

abbrev Profile (I : Type) := ℝ → LinkField I → ℝ

variable {I : Type}

def diff (e : I) (i : Fin 3) (F : LinkField I → ℝ) (X : LinkField I) :=
  deriv (fun t => F (turnAt e i t X)) 0

def pairAt (e : I) (F G : LinkField I → ℝ) (X : LinkField I) :=
  ∑ i, diff e i F X * diff e i G X

def pairing [Fintype I] (F G : LinkField I → ℝ) (X : LinkField I) :=
  ∑ e, pairAt e F G X

def speed (U : Profile I) (s : ℝ) (Y : LinkField I) := deriv (fun t => U t Y) s

@[simp] theorem turnAt_zero (e : I) (i : Fin 3) (X : LinkField I) :
    turnAt e i 0 X = X := by
  change plug e X (turn i 0 (X e)) = X
  rw [turn_zero,plug_id]

theorem turnAt_add (e : I) (i : Fin 3) (s t : ℝ) (X : LinkField I) :
    turnAt e i s (turnAt e i t X) = turnAt e i (s+t) X := by
  funext j
  by_cases h : j = e
  · subst j
    rw [turnAt_self,turnAt_self,turnAt_self,turn_add]
  rw [turnAt_other h,turnAt_other h,turnAt_other h]

theorem diff_turnAt (e : I) (i : Fin 3) (F : LinkField I → ℝ) (X : LinkField I) (t : ℝ) :
    diff e i F (turnAt e i t X) = deriv (fun s => F (turnAt e i s X)) t := by
  unfold diff
  simp_rw [turnAt_add]
  simpa only [zero_add] using deriv_comp_add_const (fun u => F (turnAt e i u X)) t 0

theorem lapAt_diff (e : I) (F : LinkField I → ℝ) (X : LinkField I) :
    lapAt e F X = ∑ i, diff e i (diff e i F) X := by
  rw [lapAt_eq]
  refine sum_congr rfl fun i _ => ?_
  change _ = deriv (fun t => diff e i F (turnAt e i t X)) 0
  simp_rw [diff_turnAt]

variable [Fintype I]

structure TransportAt (E : Profile I) (b : ℕ → Profile I) (s : ℝ) (Y : LinkField I) : Prop where
  initial : deriv (fun t => b 0 t Y) s + pairing (E s) (b 0 s) Y =
    -(fieldLap (E s) Y - 3*(Fintype.card I:ℝ)/s)/2
  next : ∀ j, j < 3 → deriv (fun t => b (j+1) t Y) s + pairing (E s) (b (j+1) s) Y =
    (fieldLap (b j s) Y + ∑ i ∈ range (j+1), pairing (b i s) (b (j-i) s) Y)/2

def normalization (I : Type) [Fintype I] (a s : ℝ) :=
  (Fintype.card I:ℝ) * log (2 * heatScale (a*s))

def wkbLog (a : ℝ) (E : Profile I) (b : ℕ → Profile I) : Profile I :=
  fun s Y => normalization I a s - E s Y/a + ∑ j ∈ range 4, a^j * b j s Y

def wkb (a : ℝ) (E : Profile I) (b : ℕ → Profile I) : Profile I :=
  fun s Y => exp (wkbLog a E b s Y)

def residual (a : ℝ) (V : LinkField I → ℝ) (L : Profile I) (s : ℝ) (Y : LinkField I) :=
  speed L s Y - a/2 * (fieldLap (L s) Y + pairing (L s) (L s) Y) + V Y/a

theorem wkb_formula {a s : ℝ} (ha : 0 < a) (hs : 0 < s) (E : Profile I)
    (b : ℕ → Profile I) (Y : LinkField I) :
    wkb a E b s Y = (2 * heatScale (a*s))^Fintype.card I *
      exp (-E s Y/a + ∑ j ∈ range 4, a^j * b j s Y) := by
  rw [wkb,wkbLog,normalization,sub_eq_add_neg,add_assoc,exp_add,exp_natCast_mul,
    exp_log (mul_pos zero_lt_two (heatScale_pos (mul_pos ha hs))),neg_div]

end Barrier

end KSVacuum.Physical.PW.Micro
