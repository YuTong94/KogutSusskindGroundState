import KSVacuum.EllipticCoverEnergyFlowMatch

/-!
# Absolute image sums converge pointwise as the three independent periods grow
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace Exhaustion

open scoped ENNReal
namespace Energy

namespace Flow

open PeriodicGrid Fin.CommRing

abbrev size (d N : ℕ) := (d+1)*N

theorem wide_enough (N : ℕ) [NeZero N] (r : ℕ) : ∀ᶠ d in atTop, r ≤ size d N := by
  filter_upwards [eventually_ge_atTop r] with d u
  exact le_trans (Nat.le_succ_of_le u) (Nat.le_mul_of_pos_right _ (NeZero.pos N))

theorem agrees (N : ℕ) [NeZero N] (z w : ℤ) :
    ∀ᶠ d in atTop, (z:ZMod (size d N)) = w ↔ z = w := by
  filter_upwards [wide_enough N (2*(z-w).natAbs)] with d e
  rw [← sub_eq_zero,← Int.cast_sub,mod_zero e,sub_eq_zero]

variable (T N M : ℕ) [NeZero T] [NeZero N] [NeZero M]

abbrev expanding (d : ℕ) := Energy.quotient (size d T) (size d N) (size d M)

theorem projected (z w : Energy.Lattice) :
    ∀ᶠ d in atTop, expanding T N M d z = expanding T N M d w ↔ z = w := by
  rcases z with ⟨t,x,y⟩
  rcases w with ⟨s,u,v⟩
  filter_upwards [agrees T t s,agrees N x u,agrees M y v] with d h e p
  change ((t:ZMod (size d T)),(x:ZMod (size d N)),(y:ZMod (size d M))) = (↑s,↑u,↑v) ↔ _
  simp only [Prod.mk.injEq,h,e,p]

theorem folded_limit (U : Signal Energy.Lattice 1) (z : Energy.Lattice) :
    Tendsto (fun d => fold (expanding T N M d) U (expanding T N M d z)) atTop (𝓝 (U z)) := by
  let f (d : ℕ) (w : Energy.Lattice) :=
    if expanding T N M d w = expanding T N M d z then U w else 0
  let g (w : Energy.Lattice) := if w = z then U w else 0
  have t (w : Energy.Lattice) : Tendsto (fun d => f d w) atTop (𝓝 (g w)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [projected T N M w z] with d h
    simp only [f,g,h]
  have h : ∀ᶠ d in atTop, ∀ w, ‖f d w‖ ≤ ‖U w‖ := by
    exact Eventually.of_forall fun d w => by unfold f; split <;> simp
  have a := tendsto_tsum_of_dominated_convergence (absolute U) t h
  have b : (∑' w, g w) = U z := by simp [g]
  rw [b] at a
  exact a.congr fun d => (fold_at (expanding T N M d) U (expanding T N M d z)).tsum_eq

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
