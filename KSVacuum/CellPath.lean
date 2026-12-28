import KSVacuum.ScheduledGaussian

/-!
# Digit-based preparation follows from the path gap alone
-/

noncomputable section
open Filter
namespace KSVacuum.Physical
open Ramp Poly Tensor Simulation Initialization Atlas
set_option maxRecDepth 8000
set_option maxHeartbeats 200000

variable {N m S : ℕ} {hm : 1 < m} {X x C K d t g : ℝ} {A : HeatSpectrum}
  {hn : 0 < N}

theorem cell_schedule_of_path (hX : 0 < X) (h : PathBound hm X g) (hm' : 36 ≤ m)
    (hd : ∃ j : ℕ, m = 2^j) :
    ∀ᶠ S : ℕ in atTop, ∃ (hS : 2 ≤ S) (F : OneConversion S),
      ∀ N, ∀ hN : N ≤ S, ∀ s : Size N, ∀ p ≤ S, ∀ ε : ℝ,
        (1/2:ℝ)^p ≤ ε → ε ≤ 1 → FromCells s hm hX g ε S p hS hN F := by
  filter_upwards [search_eventually hX h hd (by norm_num : (0:ℝ) ≤ 11),
    register_ground hm hm' hX] with S a b
  obtain ⟨hS,F,w⟩ := b
  refine ⟨hS,F,?_⟩
  intro N hN s p hp ε he he'
  obtain ⟨i,hi,z,B,D,ne,acc⟩ := a N hN s p hp ε he he'
  have h1 : 1 ≤ (S:ℝ) := by exact_mod_cast (show 1 ≤ S by omega)
  exact ⟨i,hi,z,ne,fun c => acc c _ (initial_norm s.pos hm hX hS hN F)
    ((w N hN s D).mono (by gcongr; decide))⟩

theorem from_path (hX : 0 < X) (h : PathBound hm X g) (hm' : 36 ≤ m)
    (hd : ∃ j : ℕ, m = 2^j) :
    ∃ L : ℕ, ∀ {N p : ℕ}, L ≤ N+p →
      ∃ (hS : 2 ≤ scale N p) (hN : N ≤ scale N p) (F : OneConversion (scale N p)),
        ∀ s : Size N, ∀ ε : ℝ, (1/2:ℝ)^p ≤ ε → ε ≤ 1 →
          FromCells s hm hX g ε (scale N p) p hS hN F := by
  obtain ⟨L,k⟩ := eventually_atTop.mp (cell_schedule_of_path hX h hm' hd)
  refine ⟨L,?_⟩
  intro N p hl
  have hN : N ≤ scale N p := by unfold scale; omega
  obtain ⟨hS,F,hF⟩ := k (scale N p) (by unfold scale; omega)
  exact ⟨hS,hN,F,fun s => hF N hN s p (by unfold scale; omega)⟩

end KSVacuum.Physical
