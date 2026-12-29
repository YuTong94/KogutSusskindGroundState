import KSVacuum.MicroHeatObservedBridge

/-!
# A single marked interior time of the free path density
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

open Quadrature.Hopf TimeRing
open Function (uncurry)

def markedIntegral (s : ℝ) (n : ℕ) (j : Fin (n+1)) (g : GroupQ → ℝ)
    (p q : GroupQ) :=
  ∫ z, chainDensity s p q z * g (z j) ∂base probability (n+1)

def markedKernel (t : ℝ) (g : GroupQ → ℝ) (p q : GroupQ) := g p * oneLink t p q

variable {s : ℝ} (hs : 0 < s) (u : s ≤ 1) {g : GroupQ → ℝ} (hg : Continuous g)
include hs hg

theorem marked_continuous : Continuous (uncurry (markedKernel s g)) :=
  (hg.comp continuous_fst).mul (oneLink_continuous hs)

theorem marked_cons (n : ℕ) (j : Fin (n+1)) (p q : GroupQ) :
    markedIntegral s n j g p q =
      ∫ x, ∫ z, chainDensity s p q (Fin.cons (α := fun _ => GroupQ) x z) *
        g (Fin.cons (α := fun _ => GroupQ) x z j) ∂base probability n ∂probability :=
  integral_cons (F := fun z => chainDensity s p q z * g (z j))
    (int_compact ((density_continuous hs p q (n+1)).mul (hg.comp (continuous_apply j))))

include u

theorem marked_first (n : ℕ) :
    markedIntegral s n 0 g =
      chain probability (oneLink s) (markedKernel (clock s n) g) := by
  funext p q
  rw [marked_cons hs hg,chain]
  apply integral_congr_ae
  filter_upwards with x
  have a (z : Paths GroupQ n) : chainDensity s p q (Fin.cons (α := fun _ => GroupQ) x z) =
      oneLink s p x * chainDensity s x q z :=
    (heatTransition hs u).chain_cons p q x z
  simp_rw [a,Fin.cons_zero]
  rw [integral_mul_const,integral_const_mul,density_integral hs u]
  unfold markedKernel
  ring

theorem marked_succ (n : ℕ) (j : Fin (n+1)) :
    markedIntegral s (n+1) j.succ g =
      chain probability (oneLink s) (markedIntegral s n j g) := by
  funext p q
  rw [marked_cons hs hg,chain]
  apply integral_congr_ae
  filter_upwards with x
  have a (z : Paths GroupQ (n+1)) :
      chainDensity s p q (Fin.cons (α := fun _ => GroupQ) x z) =
        oneLink s p x * chainDensity s x q z :=
    (heatTransition hs u).chain_cons p q x z
  simp_rw [a,Fin.cons_succ,mul_assoc]
  rw [integral_const_mul]
  rfl

end KSVacuum.Physical.PW.Micro
