import KSVacuum.MicroBarrierDatum
import KSVacuum.MicroBarrierBracket

/-!
# Explicit chart data and volume-independent choice of comparison time
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

namespace Barrier

variable {I : Type} [Fintype I]

/-- Data used from the classical solution and the transport fields. The price
`C` is separated from the classical drift constant `H` so that the time and
the chart radius can be chosen before the volume is fixed. -/
structure InteriorData (A : LinkField I) (c S C H : ℝ) (V : LinkField I → ℝ)
    (E : Profile I) (b : ℕ → Profile I) : Prop where
  price : 0 ≤ C
  force : 0 ≤ H
  action : ∀ s ∈ Set.Ioc 0 c, ∀ Y ∈ balls A S, SmoothAt E s Y
  smooth : ∀ s ∈ Set.Ioc 0 c, ∀ Y ∈ balls A S, ∀ j ≤ 3, SmoothAt (b j) s Y
  hamilton : ∀ s ∈ Set.Ioc 0 c, ∀ Y ∈ balls A S,
    speed E s Y + 1/2 * pairing (E s) (E s) Y = V Y
  transport : ∀ s ∈ Set.Ioc 0 c, ∀ Y ∈ balls A S, TransportAt E b s Y
  remainder : ∀ s ∈ Set.Ioc 0 c, ∀ Y ∈ balls A S, Remainder A E H s Y
  coefficients : ∀ s ∈ Set.Ioc 0 c, ∀ Y ∈ balls A S, Coefficients b C s Y
  initial : Datum A S E b

def driftLimit (H : ℝ) := 3*(H+1)

/-- The chart and time conditions involve no lattice counts. -/
structure TimeWindow (c R S H : ℝ) : Prop where
  time : 0 < c
  cap : c ≤ 1
  radius : 0 < R
  inner : R < S
  chart : S ≤ π
  short : 64*c ≤ R
  scale : (1+driftLimit H)*c^2 ≤ radial R/4

structure SmallStep (a c R C : ℝ) : Prop where
  pos : 0 < a
  time : a ≤ c
  bound : 36*(a*c) ≤ 1
  drift : a*(4*C) ≤ c
  boundary : leakage a c (radial R) ≤ 1/2
  cost : exitCost a c R ≤ 1/2

def residualTotal (I : Type) [Fintype I] (a C : ℝ) := residualPrice C * (Fintype.card I:ℝ) * a^4

def loss (a c R H : ℝ) := penalty a c (radial R) (driftLimit H)

variable {a c R S C H s : ℝ} {A Y : LinkField I} {V : LinkField I → ℝ}
  {E : Profile I} {b : ℕ → Profile I}

theorem driftLimit_nonneg (h : 0 ≤ H) : 0 ≤ driftLimit H := by unfold driftLimit; positivity

theorem residualTotal_nonneg (I : Type) [Fintype I] (a : ℝ) (h : 0 ≤ C) : 0 ≤ residualTotal I a C :=
  mul_nonneg (mul_nonneg (residualPrice_nonneg h) (by positivity)) (by positivity)

theorem loss_nonneg (ha : 0 < a) (h : 0 ≤ H) : 0 ≤ loss a c R H :=
  penalty_nonneg ha (driftLimit_nonneg h)

variable (d : InteriorData A c S C H V E b) (t : TimeWindow c R S H)
  (z : SmallStep a c R C)
include d t z

theorem InteriorData.residual (hs : s ∈ Set.Ioc 0 c) (hy : Y ∈ balls A S) :
    |residual a V (wkbLog a E b) s Y| ≤ residualTotal I a C * s^3 :=
  residual_bound z.pos hs.1 (z.time.trans t.cap) (hs.2.trans t.cap) d.price
    (d.action s hs Y hy).toRegularAt (fun j hj => (d.smooth s hs Y hy j hj).toRegularAt)
    (d.hamilton s hs Y hy) (d.transport s hs Y hy) (d.coefficients s hs Y hy)

theorem InteriorData.grad_uniform (hs : s ∈ Set.Ioc 0 c) (hy : Y ∈ balls A S)
    (e : I) (i : Fin 3) :
    |a*grad e i (wkbLog a E b) s Y + diff e i (sigma A) Y/s| ≤ (H+1)*c := by
  refine (drift_coordinate z.pos hs.1 (z.time.trans t.cap) (hs.2.trans t.cap) d.price
    (d.action s hs Y hy).toRegularAt (fun j hj => (d.smooth s hs Y hy j hj).toRegularAt)
    (d.coefficients s hs Y hy) (d.remainder s hs Y hy) e i).trans ?_
  rw [add_mul,one_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hs.2 d.force) z.drift

end Barrier

end KSVacuum.Physical.PW.Micro
