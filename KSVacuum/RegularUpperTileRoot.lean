import KSVacuum.RegularUpperTailAssembly

/-!
# Estimating a fixed reflected event using only already proved earlier bounds
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

namespace MicroSlice.Tile.Local

variable {A B C a b c k N M T n m l : ℕ}

variable {X Y d i j : ℕ} [NeZero X] [NeZero Y] {ζ R β : ℝ}
  {t : GridRun X Y ζ R β d}

variable {δ ρ K V₀ : ℝ} {J r : ℕ} {z : ℕ → ℝ}
  {ν : Measure (t.level 0).Links} [IsFiniteMeasure ν] {D : Set (t.level 0).Links}

/-- The trial sequence uses the true root at the current depth and the
inductive upper bounds at all earlier depths. No supremum over periods
or consistency between maximizing tori is needed. -/
theorem event_bound (s : t.Spacings z) (p : 0 < z 0) (hρ : 0 < ρ)
    (w : t.ShortFailure ν z ρ δ r)
    (g : 200 ≤ r) (k₀ : 0 < δ) (v₀ : 0 ≤ V₀) (κ : 0 ≤ K)
    (vol : (t.level d).sites * z d ^ 3 ≤ V₀) (cut : UnequalCut δ V₀ (14*K) (z d))
    (count : (J:ℝ) = (t.level d).tiles) (large : 8 ≤ J)
    (many : ∀ x ∈ D, (t.level d).many ρ (z d) (t.historyField d le_rfl x))
    (blocks : ∀ q : ℝ, ν.real D = q^J → ∀ j, ∀ b : j < d, ∀ f,
      RepeatedArray.Block (ν.real (D ∩ t.failed z ρ j b.le f))
        q (Scales.tail (δ/2) (z j)) K J) :
    ν.real D ≤ Scales.tail (δ/2) (z d) ^ J := by
  let q := (ν.real D) ^ (1/(J:ℝ))
  have u : 0 ≤ q := rpow_nonneg measureReal_nonneg _
  have e : ν.real D = q^J := by
    have j : 0 < J := by omega
    unfold q
    rw [← rpow_mul_natCast measureReal_nonneg,
      div_mul_cancel₀ _ (by positivity : (J:ℝ) ≠ 0),rpow_one]
  let P := fun i => if i = d then q else Scales.tail (δ/2) (z i)
  have f : P d = q := ite_eq_left rfl
  have a (i) (_ : i ≤ d) : 0 ≤ P i := by
    unfold P
    split
    · exact u
    exact (exp_pos _).le
  have h : t.Peak ν z ρ (14*K) r J P D := by
    refine t.peak_with_arrays κ a count large (by rw [f,e]) many ?_
    intro l i b y x
    have h : i < d := by omega
    rw [f,show P i = _ from ite_eq_right h.ne]
    exact blocks q e i h x
  have l := t.peak_bound s p hρ w h g k₀ v₀ vol cut
    (fun j u => (show P j = _ from ite_eq_right u.ne).le)
  rw [f] at l
  exact e.trans_le (pow_le_pow_left₀ u l J)

end MicroSlice.Tile.Local

end KSVacuum.Haar.Forest.Rect.Mesh
