import KSVacuum.SpectralPackets

/-!
# Growth of the variational levels

If more than (k+1)^(8N²) levels lay below the electric threshold,
a nonzero combination of their minimizing states would vanish under
projection. Its electric energy rules that out.
-/

noncomputable section
open Module Filter Topology
open scoped InnerProductSpace
namespace KSVacuum.Physical.Problem
open Poly Test
attribute [local instance] complete

variable {N m k n : ℕ} (p : Problem N m)

def projectedPacket (k n : ℕ) : (Fin n → ℂ) →ₗ[ℂ] space N k :=
  (space N k).orthogonalProjectionOnto.toLinearMap.comp
    ((domain p.pos p.j).subtype.comp (p.packet n))

theorem count_bound (h : (k+1)^(8*N^2) ≤ n) : p.x/2 * weight (k+1) ≤ p.level n := by
  have e : LinearMap.ker (p.projectedPacket k (n+1)) ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simpa using lt_of_le_of_lt ((dimension N k).trans h) (Nat.lt_succ_self n)
  obtain ⟨z,hz,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot e
  let v := p.packet (n+1) z
  have hv : v ≠ 0 := (map_ne_zero_iff _ (p.packet_injective _)).mpr ne
  have ho : v.val ∈ (space N k)ᗮ := by
    have q : (space N k).starProjection v.val = 0 :=
      congrArg Subtype.val (LinearMap.mem_ker.mp hz)
    have l := Submodule.sub_starProjection_mem_orthogonal (K := space N k) v.val
    rwa [q,sub_zero] at l
  apply le_of_mul_le_mul_right _ (pow_pos (norm_pos_iff.mpr hv) 2)
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (sector_floor ho) (half_pos p.hx).le).trans
    ((electric_control p.hm p.hx p.hu v).trans (p.packet_bound z))

theorem growth (h : k^(8*N^2) ≤ n) : p.x/4 * k ≤ p.level n := by
  cases k with
  | zero => rw [Nat.cast_zero,mul_zero]; exact p.nonneg _
  | succ k =>
    apply le_trans _ (p.count_bound h)
    have e : ((k+1:ℕ):ℝ)/2 ≤ weight (k+1) := by
      unfold weight
      push_cast
      nlinarith [sq_nonneg ((k:ℝ)+1)]
    linarith only [mul_le_mul_of_nonneg_left e p.hx.le]

theorem diverges : Tendsto p.level atTop atTop := by
  apply tendsto_atTop.2
  intro r
  obtain ⟨k,hk⟩ := exists_nat_gt (r/(p.x/4))
  have hp := p.hx
  rw [div_lt_iff₀ (by positivity),mul_comm] at hk
  filter_upwards [eventually_ge_atTop (k^(8*N^2))] with n h
  exact hk.le.trans (p.growth h)

end KSVacuum.Physical.Problem
