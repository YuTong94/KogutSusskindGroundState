import KSVacuum.EllipticPeriodicBalance

/-!
# Exact temporal component identity for every stationary slab
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace PeriodicGrid

open Exhaustion
open Fin.CommRing
variable {T M l : ℕ} [NeZero N] [NeZero T]
  {B c α R t H : ℝ} {a : Fin 3} {S : Fin T → Slice N} {P Q U V : Slice N}

def curl2 (k : ℕ) (x y : Nodes N) := difference k 0 N y - difference k 1 N x

omit [NeZero N] in
theorem curl2_diff (k : ℕ) (x y u v : Nodes N) :
    curl2 k (x-u) (y-v) = curl2 k x y - curl2 k u v := by
  simp only [curl2,map_sub]
  abel

theorem velocity_curl (k : ℕ) (Q U : Slice N) :
    curl2 k (velocity k 0 Q U) (velocity k 1 Q U) =
      magneticCurl k N U.field - magneticCurl k N Q.field := by
  rw [velocity,velocity,curl2_diff,curl2_diff]
  change _ - magneticCurl k N (G k 0 N (component 2 N Q.field)) = _
  rw [curl_gradient,sub_zero]
  rfl

omit [NeZero N] in
theorem hodge_mode (q : Triple) (x y : ℂ) (w : a ≠ 2) :
    (momentum q:ℂ)^2 * (if a = 0 then x else y) =
      q a * (conj (q 0)*x + conj (q 1)*y) + rotated q a * (q 0*y - q 1*x) := by
  have e : (momentum q:ℂ)^2 = conj (q 0)*q 0 + conj (q 1)*q 1 := by
    rw [Complex.conj_mul',Complex.conj_mul']
    exact_mod_cast momentum_sq q
  rw [e]
  fin_cases a <;> simp [rotated] at w ⊢ <;> ring

theorem hodge_pair (k : ℕ) (x y : Nodes N) (w : a ≠ 2) :
    radial k N (fun p => p^2) (if a = 0 then x else y) =
      difference k a N (divPair k N x y) + rotate k a N (curl2 k x y) := by
  apply (freq N).injective
  funext i j
  rw [radial_freq,Complex.ofReal_pow,map_add,Pi.add_apply,Pi.add_apply,diff_freq,
    divPair,map_add,Pi.add_apply,Pi.add_apply,adjoint_diff,adjoint_diff,rotate_at,curl2,
    map_sub,Pi.sub_apply,Pi.sub_apply,diff_freq,diff_freq]
  have t := hodge_mode (symbol k 0 i j) (freq N x i j) (freq N y i j) w
  rw [apply_ite (freq N),apply_ite (fun f : ZMod N → ZMod N → ℂ => f i),
    apply_ite (fun f : ZMod N → ℂ => f j)]
  rw [mul_comm (symbol k 0 i j a),mul_comm (symbol k 0 i j 0),
    mul_comm (symbol k 0 i j 1)] at t
  exact t

theorem temporal (q : Divergence k c Q U) (w : a ≠ 2) : Temporal k c a Q U := by
  have t := hodge_pair k (velocity k 0 Q U) (velocity k 1 Q U) w
  rw [velocity_curl,show _ = _ from q,map_smul] at t
  have b : (if a = 0 then velocity k 0 Q U else velocity k 1 Q U) = velocity k a Q U := by
    fin_cases a <;> simp at w ⊢
  rw [b] at t
  exact t

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
