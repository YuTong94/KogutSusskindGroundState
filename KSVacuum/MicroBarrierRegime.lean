import KSVacuum.MicroBarrierWKB

/-!
# Common radius and time for the classical chart and stopped comparison
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

namespace Barrier

theorem windows_exist {R S H : ℝ} (h : 0 < R) (w : R < S) (u : S ≤ π) :
    ∀ᶠ c in 𝓝[>] (0:ℝ), TimeWindow c R S H := by
  have b : 0 < radial R/4 := div_pos (radial_pos h (w.le.trans u)) (by norm_num)
  have y : ∀ᶠ c in 𝓝 (0:ℝ), (1+driftLimit H)*c^2 < radial R/4 :=
    (show Continuous (fun c : ℝ => (1+driftLimit H)*c^2) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using b))
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 from zero_lt_one),
    Ioo_mem_nhdsGT (by positivity : 0 < R/64),y.filter_mono nhdsWithin_le_nhds] with c v d m
  exact ⟨v.1,v.2.le,h,w,u,by linarith only [d.2],m.le⟩

theorem physical_windows :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ᶠ S in 𝓝[>] (0:ℝ), ∀ᶠ c in 𝓝[>] (0:ℝ),
      MicroEuler.Slab r S c ∧ TimeWindow c (S/2) S physicalDrift := by
  filter_upwards [MicroEuler.short_eventually] with r hr
  filter_upwards [MicroEuler.slabs_exist hr,Ioo_mem_nhdsGT pi_pos] with S b k
  exact b.and (windows_exist (half_pos k.1) (half_lt_self k.1) k.2.le)

/-- The price is fixed before choosing the link counts. -/
def UniformCoefficients (r c S C : ℝ) : Prop :=
  ∀ (N M : ℕ) [NeZero N] [NeZero M] (A : Slice N M), ∀ s ∈ Set.Ioc 0 c,
    ∀ Y ∈ balls A S, Coefficients (MicroEuler.profiles r A) C s Y

theorem window_exists :
    ∃ r S R c, MicroEuler.Slab r S c ∧ TimeWindow c R S physicalDrift := by
  obtain ⟨r,p⟩ := physical_windows.exists
  obtain ⟨S,q⟩ := p.exists
  obtain ⟨c,v⟩ := q.exists
  exact ⟨r,S,S/2,c,v⟩

end Barrier

end KSVacuum.Physical.PW.Micro
