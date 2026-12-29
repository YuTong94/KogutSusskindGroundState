import KSVacuum.EllipticCoverEnergy

/-!
# The symmetric nearest-neighbor average on any spatial quotient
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

variable {G H : Type} [AddCommGroup G] [AddCommGroup H]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (p < ∞)]
  {a c : ℝ} {u v : Signal G p} {e : Frame G}

abbrev Op (G : Type) (p : ℝ≥0∞) [Fact (1 ≤ p)] := Signal G p →L[ℂ] Signal G p

def hop (e : Frame G) : Op G p :=
  (4:ℂ)⁻¹ • ((move e.x + move (-e.x)) + (move e.y + move (-e.y)))

theorem hop_apply (e : Frame G) (u : Signal G p) :
    hop e u = (4:ℂ)⁻¹ • ((move e.x u + move (-e.x) u) + (move e.y u + move (-e.y) u)) := rfl

theorem hop_norm (e : Frame G) (u : Signal G p) : ‖hop e u‖ ≤ ‖u‖ := by
  rw [hop_apply,norm_smul,norm_inv,Complex.norm_ofNat]
  refine le_trans (mul_le_mul_of_nonneg_left
    ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _)))
    (by norm_num : 0 ≤ (4:ℝ)⁻¹)) ?_
  simp only [move_norm]
  linarith

theorem hop_bound (e : Frame G) : ‖(hop e : Op G p)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun u => by rw [one_mul]; exact hop_norm _ _)

def hops (e : Frame G) : ℕ → Op G p
  | 0 => ContinuousLinearMap.id ℂ _
  | n+1 => (hop e).comp (hops e n)

theorem hops_zero (e : Frame G) (u : Signal G p) : hops e 0 u = u := by
  rw [hops]
  rfl

theorem hops_succ (e : Frame G) (u : Signal G p) (n : ℕ) :
    hops e (n+1) u = hop e (hops e n u) := by
  rw [hops]
  rfl

theorem hop_power (e : Frame G) (n : ℕ) : ‖(hops e n : Op G p)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun u => ?_)
  rw [one_mul]
  induction n with
  | zero => rw [hops_zero]
  | succ n ih =>
    rw [hops_succ]
    exact (hop_norm e (hops e n u)).trans ih

theorem hop_left (e : Frame G) (u v : Signal G 2) : ⟪hop e u,v⟫_ℂ = ⟪u,hop e v⟫_ℂ := by
  simp only [hop_apply,inner_smul_left,inner_smul_right,inner_add_left,inner_add_right,
    move_left,neg_neg,map_inv₀,map_ofNat]
  ring

theorem hop_comm (e : Frame G) (z : G) (u : Signal G p) :
    hop e (move z u) = move z (hop e u) := by
  simp only [hop_apply,map_smul,map_add,move_comm z]

theorem power_comm (e : Frame G) (z : G) (u : Signal G p) (n : ℕ) :
    hops e n (move z u) = move z (hops e n u) := by
  induction n with
  | zero => rw [hops_zero,hops_zero]
  | succ n ih => rw [hops_succ,hops_succ,ih,hop_comm]

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
