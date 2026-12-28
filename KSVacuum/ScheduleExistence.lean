import KSVacuum.FixedSchedule

/-!
# Fixed padding, shared conversion and Taylor controls from the gap
-/

noncomputable section
open Filter
namespace KSVacuum.Physical
open Ramp Poly Tensor Simulation Initialization Measurement.Selection
set_option maxRecDepth 8000

variable {N m S p : ℕ} {hm : 1 < m} {X g ε : ℝ}

open AllRatios Microscopic

theorem path_schedule (hX : 0 < X) (h : PathBound hm X g) (hm' : 36 ≤ m)
    (hd : ∃ j : ℕ, m = 2^j) (e : Enclosure X) :
    ∃ a : FixedSchedule X, a.enclosure = e ∧ a.Correct hm hX := by
  obtain ⟨L,k⟩ := eventually_atTop.mp ((cell_schedule_of_path hX h hm' hd).and
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (34816*D X))))
  have b (S : ℕ) (hs : L ≤ S) : 34816 * D X ≤ (S:ℝ)^4 := by
    obtain ⟨⟨hS,_⟩,hb⟩ := k S hs
    have t : 1 ≤ (S:ℝ) := by exact_mod_cast (show 1 ≤ S by omega)
    exact hb.trans (le_self_pow₀ t (by decide : 4 ≠ 0))
  have r (S : ℕ) (hs : L ≤ S) := (k S hs).1
  choose hS F good using r
  let a : FixedSchedule X := ⟨L,e,b,F⟩
  refine ⟨a,rfl,FixedSchedule.of_prepared (g := g) a hX ?_⟩
  intro N s p
  have hp : p ≤ a.size N p := by unfold FixedSchedule.size padded; omega
  have hq := good (a.size N p) (a.large p) N (a.fits p) s p hp (accuracy p) le_rfl
    (pow_le_one₀ (by norm_num) (by norm_num))
  exact apply_all _ _ _ _ _ _ hq

theorem fiber_schedule (hX : 0 < X) (hm' : 36 ≤ m) (hd : ∃ j : ℕ, m = 2^j)
    (w : FiberInput hm)
    (cpt : ∀ x₀, 0 < x₀ → x₀ ≤ X → Nonempty (CompactInput hm x₀ X)) :
    0 < sInf (pinned hm X) ∧ 0 < sInf (unpinning hm X) ∧
    ∃ a : FixedSchedule X, a.Correct hm hX := by
  obtain ⟨g,b⟩ := bare_path hX w.weak.histories.lower_pos (w.weak.histories.pinned_weak hm')
    (fun x₀ h h' => (cpt x₀ h h').map CompactInput.bare)
  obtain ⟨l,r⟩ := b.infima hX
  obtain ⟨e⟩ := enclosure hX
  obtain ⟨a,_,v⟩ := path_schedule hX b hm' hd e
  exact ⟨b.positive.trans_le l,b.positive.trans_le r,a,v⟩

end KSVacuum.Physical
