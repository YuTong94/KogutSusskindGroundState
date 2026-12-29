import KSVacuum.CompactSliceSecond
import KSVacuum.RegularUpperCompactPair
import KSVacuum.BareRange

/-!
# The compact gap from the two-band reference on the second scale alone
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice.Parameters

open Physical Uneven.Slab Uneven.Slab.Elliptic FixedStop Real
variable {m N J : ℕ} {c x₀ X x y z ρ ε C : ℝ} (p : Parameters m c)
variable {p} {s : p.Cutoffs x₀ X J ρ}
open MeasureTheory Microscopic Projection

namespace Cutoffs
variable [NeZero N] (a : s.Sample N x) (hN : 2 ≤ N) (hm : 1 < m)
  {D d : ℝ} (u : 0 ≤ D) (v : 0 < d)

theorem box (r : s.Second a hN hm (s.costs u v)) :
    (physicalProblem hN hm a.positive (le_refl 0)).BareBox (s.costs u v) x₀ := by
  obtain ⟨A,g,f⟩ := a.ticks.paired s.first.zone a.lower a.upper le_rfl p.rate p.small
    s.first.ready p.active s.first.gap s.first.positive s.first.half hN hm
  obtain ⟨H,h,l,⟨t⟩⟩ := r
  exact general_bare (w := s.costs u v) (A := A) (hm := hm) hN a.positive
    (Slices.micro_pos (N := N) p.time) a.time (a.lift.duration a.positive) h a.ticks.high
    g f (l.trans (mul_le_mul_of_nonneg_left (s.discarded u v) measureReal_nonneg)) t

def Uniform (s : p.Cutoffs x₀ X J ρ) (hm : 1 < m) (w : Bands.Costs) : Prop :=
  ∀ {N : ℕ} [NeZero N] {x : ℝ} (a : s.Sample N x) (hN : 2 ≤ N), s.Second a hN hm w

theorem compact (s : p.Cutoffs x₀ X J ρ) (r : s.Uniform hm (s.costs u v)) :
    Nonempty (BareCompact hm x₀ X) := by
  obtain ⟨L,k⟩ := s.samples
  refine ⟨⟨L,s.costs u v,?_⟩⟩
  intro n d b x hx e
  have hn : 2 ≤ n := by have := d.four; omega
  let : NeZero n := ⟨by omega⟩
  obtain ⟨a⟩ := k b e
  exact box a hn hm u v (r a hn)

theorem gap_normalized (s : p.Cutoffs x₀ X J ρ) (r : s.Uniform hm (s.costs u v)) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ {N : ℕ} (n : Size N) {x u : ℝ}, x ∈ Set.Icc x₀ X →
      u ∈ Set.Icc (0:ℝ) 1 → γ ≤ gap n.pos hm x u / x := by
  obtain ⟨b⟩ := compact hm u v s r
  have h := s.first.zone.start
  have q := intervalBound_pos b.K b.w h
  refine ⟨intervalBound b.K b.w x₀ / max X 1,by positivity,?_⟩
  intro n f x u e k
  have g := b.explicit h f (x,u) ⟨e,k⟩
  exact div_le_div₀ (q.le.trans g) g (h.trans_le e.1) (e.2.trans (le_max_left ..))

end Cutoffs

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice.Parameters
