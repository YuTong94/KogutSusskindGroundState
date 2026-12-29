import KSVacuum.FixedCount
import KSVacuum.PWFiniteUniform
import KSVacuum.BandEvidence

/-!
# Compact parameter ranges, with finitely many exceptional counts

The finite part uses the explicit time-twenty heat bound. The other
counts use uniform constants from the two stopping scales.
-/

noncomputable section
namespace KSVacuum

structure Size (N : ℕ) : Prop where
  even : Even N
  four : 4 ≤ N

theorem Size.pos {N : ℕ} (h : Size N) : 0 < N := by have := h.four; omega

namespace Physical
variable {m N : ℕ} {hm : 1 < m} {x₀ X : ℝ}

def finiteBound (K : ℕ) (x₀ : ℝ) := x₀ * (PW.rhoCap K x₀ / 20)

theorem finiteBound_pos (K : ℕ) (hx : 0 < x₀) : 0 < finiteBound K x₀ :=
  mul_pos hx (div_pos (PW.rhoCap_pos K x₀) (by norm_num))

theorem finite_bound (hm : 1 < m) (hx : 0 < x₀) (K : ℕ)
    (n : Size N) (hK : N < K) (p : ℝ × ℝ) (hp : p ∈ rectangle x₀ X) :
    finiteBound K x₀ ≤ gap n.pos hm p.1 p.2 :=
  PW.finite_uniform n.pos (by have := n.four; omega) hm hK.le hx hp.1.1 hp.2.1 hp.2.2

theorem finite_counts (hm : 1 < m) (hx : 0 < x₀) (_hX : x₀ ≤ X) (K : ℕ) :
    ∃ g : ℝ, 0 < g ∧ ∀ {N : ℕ} (n : Size N), N < K → ∀ p ∈ rectangle x₀ X,
      g ≤ gap n.pos hm p.1 p.2 :=
  ⟨finiteBound K x₀,finiteBound_pos _ hx,fun n => finite_bound hm hx K n⟩

structure CompactData (hm : 1 < m) (x₀ X : ℝ) where
  K : ℕ
  w : Bands.Costs
  bands : ∀ {N : ℕ} (n : Size N), K ≤ N → ∀ p ∈ rectangle x₀ X,
    ∃ S, Nonempty (Diagonal n.pos hm .physical p.1 p.2 S) ∧
      Nonempty (Bands.Evidence w p.1 S)

theorem CompactData.uniform (h : CompactData hm x₀ X) (hx : 0 < x₀) (hX : x₀ ≤ X) :
    ∃ g : ℝ, 0 < g ∧ ∀ {N : ℕ} (n : Size N) (p : ℝ × ℝ),
      p ∈ rectangle x₀ X → g ≤ gap n.pos hm p.1 p.2 := by
  obtain ⟨g,hg,hu⟩ := finite_counts hm hx hX h.K
  refine ⟨min g (h.w.gapBound x₀),lt_min hg (h.w.positive hx),?_⟩
  intro N n p hp
  rcases lt_or_ge N h.K with e|e
  · exact (min_le_left _ _).trans (hu n e p hp)
  obtain ⟨S,⟨d⟩,⟨b⟩⟩ := h.bands n e p hp
  rw [gap_eq n.pos hm d]
  exact (min_le_right _ _).trans (b.gap hx hp.1.1)

end Physical
end KSVacuum
