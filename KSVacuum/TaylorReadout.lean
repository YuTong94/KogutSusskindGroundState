import KSVacuum.Unconditional
import KSVacuum.ImplementTaylor

/-!
# The actual local Taylor simulation in the common energy test
-/

noncomputable section
namespace KSVacuum.Physical.Poly
open Measurement Measurement.Selection Simulation
attribute [local instance] Physical.complete
set_option maxRecDepth 8000

variable {N m n S p : ℕ} {hn : 0 < N} {hm : 1 < m} {x g ε : ℝ}

open Implementation

theorem shared_symmetric (hn : 0 < N) (x : ℝ) (n : ℕ) :
    (shared hn x n).toLinearMap.IsSymmetric := by
  rw [shared_eq hn (by decide : 1 < (2:ℕ))]
  exact Tensor.endpoint_symmetric _ _ _ _

def decomposition (hn : 0 < N) (x : ℝ) (n : ℕ) :
    LCU.Decomposition (Tensor.Labels hn n) (shared hn x n) :=
  LCU.decomposition (Tensor.order hn n) (Tensor.small hn x n)

theorem decomposition_mass (hn : 0 < N) (hx : 0 < x) (n : ℕ) :
    (decomposition hn x n).mass ≤ Tensor.massBound N n x :=
  Tensor.mass_bound hn (by decide : 1 < (2:ℕ)) hx n

def precision (S p : ℕ) := target (total (Choice S) p) p

def Times (hn : 0 < N) (n S p : ℕ) (e : Enclosure x) :=
  ∀ i : Fin (bins (e.bound N n) S),
    Segments (decomposition hn x n) (-duration (e.bound N n) i.val) (precision S p)

def times (hn : 0 < N) (n S p : ℕ) (e : Enclosure x) : Times hn n S p e :=
  fun _ => exactSegments _ _ _

variable [Nonempty (Choice S)] {α : Type} [Fintype α]

def runTaylor (w : Choice S → Mixed α (band hn .full n))
    (p : ℕ) (e : Enclosure x) (W : Times hn n S p e) :=
  execute w (blank_unit hn n)
    (taylorClock (decomposition hn x n) (precision S p) (shared_symmetric hn x n)
      (e.bound N n) S W)

theorem Endpoint.taylor (f : Endpoint hn hm x g ε n)
    {u : Choice S → band hn .full n} {hu : ∀ i, ‖u i‖ ≤ 1}
    (a : f.Selected p u hu) (w : Choice S → Mixed α (band hn .full n))
    (h : ∀ i, (w i).Within (replaced u hu i) (1/4))
    (e : Enclosure x) (W : Times hn n S p e) :
    (runTaylor w p e W).Target (band hn .full n).subtypeₗᵢ f.vacuum.val ε := by
  obtain ⟨q,_,k⟩ := a.2 e
  apply k w _ h
  exact test_implementation w (blank_unit hn n) _ (shared_symmetric hn x n) q

end KSVacuum.Physical.Poly
