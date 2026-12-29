import KSVacuum.EllipticCoverEnergyFlowInvariance

/-!
# Passing field limits through the infinite local cell action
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

variable {F G H : Coeff} {γ C : ℝ} {M : Matrix Index Index ℂ}
  {v : Energy.Lattice} {W V : Energy.Lattice → ℂ}

theorem Localized.pair_tendsto {ι : Type} {l : Filter ι} {b : ι → Coeff} {A : ℝ}
    (u : Localized v γ C M) (p : 0 < γ) (q : 0 ≤ A)
    (t : ∀ i, Tendsto (fun x => b x i) l (𝓝 (F i)))
    (r : ∀ᶠ x in l, ∀ j, ‖b x j‖ ≤ A * exp (γ/2*rootDist v j)) :
    Tendsto (fun x => pairing M (b x) (b x)) l (𝓝 (pairing M F F)) := by
  refine tendsto_tsum_of_dominated_convergence (f := fun x => term M (b x) (b x))
    (g := term M F F) ((u.1.mul_left A).mul_left A) (fun z => ?_) ?_
  · exact ((t z.1).star).mul ((t z.2).mul tendsto_const_nhds)
  filter_upwards [r] with x hx
  exact term_bound M p q q hx hx

theorem scale_pair (M : Matrix Index Index ℂ) (F : Coeff) (x : ℝ) :
    pairing M (x • F) (x • F) = (x:ℂ)^2 * pairing M F F := by
  rw [pairing,pairing,← tsum_mul_left]
  refine tsum_congr fun z => ?_
  simp [term,Complex.real_smul]
  ring

theorem scale_value {g f : AxisMap k} {c : ℝ} (D : Responses g f c) (v : Energy.Lattice)
    (F : Coeff) (x : ℝ) : D.value v (x • F) = x^2 * D.value v F := by
  rw [Responses.value,scale_pair,← Complex.ofReal_pow,Complex.re_ofReal_mul,Responses.value]

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
