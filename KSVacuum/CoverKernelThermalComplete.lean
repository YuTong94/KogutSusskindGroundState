import KSVacuum.CoverKernelThermalMesh

/-!
# Closing the weak reduction on the same two selected terminal histories
-/

noncomputable section
open Finset Real MeasureTheory
open scoped Classical ENNReal
namespace KSVacuum.Haar.Forest.Rect.Slices

open Physical Mesh TreeChart TreeChart.Series TreeChart.RegularAction
open Uneven.Slab.Elliptic Uneven.Slab

open TimeRing Mesh.RunPlan ScheduledRun Mesh.MicroSlice

variable {m : ℕ} (hm : 1 < m) {θ : Oscillator.Threshold} {c : ℝ}
  (v : Mesh.MicroSlice.Parameters m c) (p : Weak.Constants m θ c) {J : ℝ}

variable {hm v p} {a B b D A : ℝ}

structure ThermalPair.Fibers {N : ℕ} [NeZero N] {x : ℝ} {d : Size N}
    {g : Weak.Split m hm N x} {hx : 0 < x} {hδ : 0 < c*g.b/x}
    (w : ThermalPair v d p g hx hδ J) (a B b D A : ℝ) where
  conversion : Weak.Conversion a B b D A x
  first : Microscopic.Fixed conversion w.regular.short 1 1
  second : Microscopic.Fixed conversion w.regular.long 2 1
  half : Microscopic.Fixed conversion w.regular.long 2 (1/2)

def ThermalInput.complete (s : ThermalInput hm v p J) (volume : 0 ≤ A)
    (charts : Weak.small fun x => ∀ (hx : 0 < x) {N : ℕ} [NeZero N] (d : Size N),
      (m:ℝ)^2*Weak.R x^2 ≤ N → ∀ {g : Weak.Split m hm N x} {hδ : 0 < c*g.b/x}
        (w : ThermalPair v d p g hx hδ J), Nonempty (w.Fibers a B b D A)) :
    Microscopic.WeakInput hm where
  q := θ
  c := c
  positive := v.time
  p := p
  count := s.count
  large := s.large
  J := J
  nonnegative := s.nonnegative
  estimates := by
    have k := Weak.log_large (6/CircleLog.exponent a B b D)
    have t := Weak.defect_small a B b D A p.chart
    apply ((s.estimates.and charts).and (k.and (t.and (fine_grid m v.time)))).mono
    rintro x _ _ ⟨⟨r,h⟩,e,u,f⟩ hx N d size
    let : NeZero N := ⟨d.pos.ne'⟩
    obtain ⟨g,hδ,⟨w⟩⟩ := r hx d size
    obtain ⟨q⟩ := h hx d size w
    have y := w.regular.fibers q.conversion q.first q.second q.half
    exact ⟨g,hδ,y.assemble volume ((le_max_right _ _).trans e) (f.fine v.time hx g) u⟩

end KSVacuum.Haar.Forest.Rect.Slices
