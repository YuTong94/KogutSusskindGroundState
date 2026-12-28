import KSVacuum.DyadicCandidates
import KSVacuum.FiberReduction

/-!
# One fixed padding integer suffices for every lattice size and precision
-/

noncomputable section
open Filter
namespace KSVacuum.Physical
open Ramp Poly Tensor Simulation Initialization Measurement.Selection
set_option maxRecDepth 8000

variable {N m S p : ℕ} {hm : 1 < m} {X g ε : ℝ}

open AllRatios Microscopic

def padded (L N p : ℕ) := 100*(N+p+1+L)

theorem padded_linear (L N p : ℕ) :
    padded L N p ≤ 100*(L+1)*(N+p+1) := by
  unfold padded
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (by nlinarith)

def AllInputs (hm : 1 < m) (hX : 0 < X) (g : ℝ) :=
  ∃ L : ℕ, ∀ N p : ℕ, let S := padded L N p
    ∃ (hS : 2 ≤ S) (hN : N ≤ S) (F : OneConversion S) (hc : 34816 * D X ≤ (S:ℝ)^4),
      ∀ s : Size N, ∀ ε : ℝ, accuracy p ≤ ε → ε ≤ 1 → Prepared s hX hS hN F hc hm g ε p

theorem padded_path (hX : 0 < X) (h : PathBound hm X g) (hm' : 36 ≤ m)
    (hd : ∃ j : ℕ, m = 2^j) : AllInputs hm hX g := by
  obtain ⟨L,k⟩ := eventually_atTop.mp ((cell_schedule_of_path hX h hm' hd).and
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (34816*D X))))
  refine ⟨L,fun N p => ?_⟩
  let S := padded L N p
  have hN : N ≤ S := by unfold S padded; omega
  have hp : p ≤ S := by unfold S padded; omega
  obtain ⟨⟨hS,F,f⟩,hc⟩ := k S (by unfold S padded; omega)
  have h1 : 1 ≤ (S:ℝ) := by exact_mod_cast (show 1 ≤ S by omega)
  exact ⟨hS,hN,F,hc.trans (le_self_pow₀ h1 (by decide : 4 ≠ 0)),
    fun s ε he he' => apply_all _ _ _ _ _ _ (f N hN s p hp ε he he')⟩

theorem padded_fiber (hX : 0 < X) (hm' : 36 ≤ m) (hd : ∃ j : ℕ, m = 2^j)
    (a : FiberInput hm)
    (cpt : ∀ x₀, 0 < x₀ → x₀ ≤ X → Nonempty (CompactInput hm x₀ X)) :
    0 < sInf (pinned hm X) ∧ 0 < sInf (unpinning hm X) ∧
    ∃ g : ℝ, 0 < g ∧ AllInputs hm hX g := by
  obtain ⟨g,b⟩ := bare_path hX a.weak.histories.lower_pos (a.weak.histories.pinned_weak hm')
    (fun x₀ h h' => (cpt x₀ h h').map CompactInput.bare)
  obtain ⟨l,r⟩ := b.infima hX
  exact ⟨b.positive.trans_le l,b.positive.trans_le r,g,b.positive,padded_path hX b hm' hd⟩

end KSVacuum.Physical
