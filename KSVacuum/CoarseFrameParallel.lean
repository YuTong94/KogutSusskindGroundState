import KSVacuum.CoarseFramePatch
import KSVacuum.CoarseFrameNet

/-!
# Parallel perturbations on disjoint boxes cost only one local increment
-/

noncomputable section
open Finset
open scoped Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.CoarseFrame

variable {N M T D : ℕ} [NeZero N] [NeZero M] [NeZero T]
  {δ ε : ℝ} {U : Edge N M T → GroupQ} {x y : Vert N M T}
  {S : Finset (Vert N M T)} (q : Vert N M T → ℍ)

def layer (U : Edge N M T → GroupQ) (D : ℕ) (S : Finset (Vert N M T))
    (q : Vert N M T → ℍ) (y : Vert N M T) :=
  ∑ x ∈ S, patch U D x (q x) y

theorem layer_support (h : 0 < D) (t : layer U D S q y ≠ 0) :
    ∃ x ∈ S, Near (2*D-1) x y := by
  obtain ⟨x,hx,d⟩ := exists_ne_zero_of_sum_ne_zero t
  exact ⟨x,hx,patch_support h d⟩

variable (v : Sparse (4*D) S)
include v

theorem Sparse.single (U : Edge N M T → GroupQ) (h : 0 < D)
    (t : x ∈ S) (j : Near (2*D) x y) :
    layer U D S q y = patch U D x (q x) y := by
  refine sum_eq_single_of_mem x t ?_
  intro z hz k
  by_contra b
  exact k (v _ hz _ t ((patch_support h b).join j.symm (by omega)))

theorem Sparse.size (U : Edge N M T → GroupQ) (h : 0 < D) (b : 0 ≤ ε)
    (d : ∀ x, ‖q x‖ ≤ ε) (y : Vert N M T) :
    ‖layer U D S q y‖ ≤ ε := by
  by_cases e : layer U D S q y = 0
  · rwa [e,norm_zero]
  obtain ⟨x,hx,j⟩ := layer_support q h e
  rw [v.single q U h hx (j.mono (by omega))]
  exact (patch_bound ..).trans (d x)

theorem Sparse.control (a : Regime D δ U) (d : ∀ x, ‖q x‖ ≤ 1) :
    Control U D 5 (layer U D S q) := by
  intro e
  by_cases b : layer U D S q e.1 = 0 ∧ layer U D S q (tip e) = 0
  · rw [b.1,b.2,zero_mul,sub_zero,norm_zero]
    positivity
  have j := a.pos
  have t : ∃ x ∈ S, Near (2*D) x e.1 ∧ Near (2*D) x (tip e) := by
    rcases not_and_or.mp b with r|r
    · obtain ⟨x,hx,k⟩ := layer_support q j r
      exact ⟨x,hx,k.mono (by omega),k.join (near_tip _) (by omega)⟩
    obtain ⟨x,hx,k⟩ := layer_support q j r
    exact ⟨x,hx,k.join (near_tip _).symm (by omega),k.mono (by omega)⟩
  obtain ⟨x,hx,u,w⟩ := t
  rw [v.single q U j hx u,v.single q U j hx w]
  exact a.patch_control x (d x) e

end KSVacuum.Haar.Forest.Rect.CoarseFrame
