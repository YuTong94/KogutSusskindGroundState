import KSVacuum.FixedCount
import KSVacuum.BandEvidence

/-!
# Compact parameter ranges, with finitely many exceptional counts

The finite and asymptotic parts use different information. In the
second part only the constants in Bands.Costs must be uniform.
-/

noncomputable section
namespace KSVacuum

structure Size (N : ℕ) : Prop where
  even : Even N
  four : 4 ≤ N

theorem Size.pos {N : ℕ} (h : Size N) : 0 < N := by have := h.four; omega

namespace Physical
variable {m N : ℕ} {hm : 1 < m} {x₀ X : ℝ}

theorem finite_counts (hx : 0 < x₀) (hX : x₀ ≤ X) (K : ℕ)
    (h : ∀ {N : ℕ} (n : Size N), N < K → ∀ p ∈ rectangle x₀ X,
      HasPositiveHeat n.pos hm p.1 p.2) :
    ∃ g : ℝ, 0 < g ∧ ∀ {N : ℕ} (n : Size N), N < K → ∀ p ∈ rectangle x₀ X,
      g ≤ gap n.pos hm p.1 p.2 := by
  induction K with
  | zero => exact ⟨1,zero_lt_one,fun _ hn => False.elim (Nat.not_lt_zero _ hn)⟩
  | succ K ih =>
    obtain ⟨g,hg,hu⟩ := ih fun n hn => h n (by omega)
    by_cases hK : Size K
    · obtain ⟨b,hb,hl⟩ := fixed_count hx hX (h hK (by omega))
      refine ⟨min g b,lt_min hg hb,?_⟩
      intro N n hn p hp
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hn) with e|e
      · exact (min_le_left _ _).trans (hu n e p hp)
      · subst N
        exact (min_le_right _ _).trans (hl p hp)
    · refine ⟨g,hg,?_⟩
      intro N n hn
      have : N ≠ K := by rintro rfl; contradiction
      exact hu n (by omega)

structure CompactData (hm : 1 < m) (x₀ X : ℝ) where
  K : ℕ
  w : Bands.Costs
  finite : ∀ {N : ℕ} (n : Size N), N < K → ∀ p ∈ rectangle x₀ X,
    HasPositiveHeat n.pos hm p.1 p.2
  bands : ∀ {N : ℕ} (n : Size N), K ≤ N → ∀ p ∈ rectangle x₀ X,
    ∃ S, Nonempty (Diagonal n.pos hm .physical p.1 p.2 S) ∧
      Nonempty (Bands.Evidence w p.1 S)

theorem CompactData.uniform (h : CompactData hm x₀ X) (hx : 0 < x₀) (hX : x₀ ≤ X) :
    ∃ g : ℝ, 0 < g ∧ ∀ {N : ℕ} (n : Size N) (p : ℝ × ℝ),
      p ∈ rectangle x₀ X → g ≤ gap n.pos hm p.1 p.2 := by
  obtain ⟨g,hg,hu⟩ := finite_counts hx hX h.K h.finite
  refine ⟨min g (h.w.gapBound x₀),lt_min hg (h.w.positive hx),?_⟩
  intro N n p hp
  rcases lt_or_ge N h.K with e|e
  · exact (min_le_left _ _).trans (hu n e p hp)
  obtain ⟨S,⟨d⟩,⟨b⟩⟩ := h.bands n e p hp
  rw [gap_eq n.pos hm d]
  exact (min_le_right _ _).trans (b.gap hx hp.1.1)

end Physical
end KSVacuum
