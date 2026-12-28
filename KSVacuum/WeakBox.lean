import KSVacuum.BoxRange
import KSVacuum.WellEvidence
import KSVacuum.ExperimentGap

/-!
# Joining the weak-coupling regimes for equation (1)

Both the heat-trace and localization branches use the form on the
same gauge-invariant subspace of product Haar L².
-/

noncomputable section
namespace KSVacuum.Physical
open Oscillator
variable {m N : ℕ} {hm : 1 < m} {hn : 0 < N} {x C : ℝ} {S : HeatSpectrum}

structure LocalData (hn : 0 < N) (hm : 1 < m) (x C : ℝ) (S : HeatSpectrum) where
  physical : Diagonal hn hm .physical x 1 S
  R : HeatSpectrum
  E : Type
  [group : NormedAddCommGroup E]
  [innerE : InnerProductSpace ℂ E]
  modes : Reference E hn (Plan.manuscript m hm N).2 1 R
  F : Type
  [groupF : NormedAddCommGroup F]
  [innerF : InnerProductSpace ℂ F]
  Q : F → ℝ
  oscillator : SpectralForm F Q R.level
  forward : Well.Cut hm hn (Well.radius x) (Well.delta C N (Well.radius x))
    .physical physical.discrete oscillator.discrete
  reverse : Well.Cut hm hn (Well.radius x) (Well.delta C N (Well.radius x))
    .gaussian oscillator.discrete physical.discrete

def LocalData.evidence (h : LocalData hn hm x C S) :
    Well.Evidence hm hn (Well.radius x) C S where
  R := h.R
  E := h.E
  group := h.group
  innerE := h.innerE
  modes := h.modes
  H := States hn .physical
  P₀ := form hn hm .physical x 1
  physical := h.physical
  F := h.F
  groupF := h.groupF
  innerF := h.innerF
  G₀ := h.Q
  oscillator := h.oscillator
  forward := h.forward
  reverse := h.reverse

structure WeakData (hm : 1 < m) where
  C : ℝ
  bound : 30000 ≤ C
  q : Threshold
  c : ℝ
  positive : 0 < c
  p : Weak.Constants m q c
  localize : Weak.small (fun x => ∀ {N : ℕ} (n : Size N), (N:ℝ) < (m:ℝ)^2*Weak.R x^2 →
    ∃ S, Nonempty (LocalData n.pos hm x C S))
  histories : Weak.small (fun x => ∀ {N : ℕ} (n : Size N), (m:ℝ)^2*Weak.R x^2 ≤ N →
    ∀ g : Weak.Split m hm N x,
      ∃ S, Nonempty (Diagonal n.pos hm .physical x 1 S) ∧ Nonempty (Weak.Evidence p n.pos g S))

namespace WeakData
variable (h : WeakData hm)

def lower := min (7/10) (Weak.gapBound h.q)

theorem lower_pos : 0 < h.lower := lt_min (by norm_num) (Weak.positive h.q)

theorem uniform (hm' : 36 ≤ m) : Weak.small (fun x => ∀ {N : ℕ} (n : Size N),
    h.lower ≤ gap n.pos hm x 1) := by
  have lw := (Well.small_count hm hm' h.bound).and h.localize
  have hi := (Weak.split_exists hm hm' h.p.params).and
    ((Weak.from_experiments hm hm' h.p h.positive).and h.histories)
  apply (lw.and hi).mono
  rintro x _ _ ⟨⟨a,b⟩,s,k,d⟩ N n
  rcases lt_or_ge (N:ℝ) ((m:ℝ)^2*Weak.R x^2) with hN|hN
  · obtain ⟨S,⟨e⟩⟩ := b n hN
    rw [gap_eq n.pos hm e.physical]
    exact (min_le_left _ _).trans (a n.pos S hN e.evidence)
  · obtain ⟨g⟩ := s hN
    obtain ⟨S,⟨p⟩,⟨e⟩⟩ := d n hN g
    rw [gap_eq n.pos hm p]
    exact (min_le_right _ _).trans (k n.pos g S e)

end WeakData
end KSVacuum.Physical
