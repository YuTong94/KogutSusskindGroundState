import KSVacuum.WeakBox

/-!
# The two gap assertions of Theorem 1 under the analytic inputs

The gap is the variational gap of equation (1). The inputs are separate
from its definition. In particular no positive lower bound on any
physical spectral gap is a field of AnalyticData.
-/

noncomputable section
open Set
namespace KSVacuum.Physical

variable {m : ℕ} {hm : 1 < m} {X g : ℝ}

structure AnalyticData (hm : 1 < m) (X : ℝ) where
  large : 36 ≤ m
  weak : WeakData hm
  compact : ∀ x₀, 0 < x₀ → x₀ ≤ X → Nonempty (CompactData hm x₀ X)

def pinned (hm : 1 < m) (X : ℝ) : Set ℝ :=
  {z | ∃ (N : ℕ) (n : Size N) (x : ℝ), 0 < x ∧ x ≤ X ∧ gap n.pos hm x 1 = z}

def unpinning (hm : 1 < m) (X : ℝ) : Set ℝ :=
  {z | ∃ (N : ℕ) (n : Size N) (u : ℝ), 0 ≤ u ∧ u ≤ 1 ∧ gap n.pos hm X u = z}

structure PathBound (hm : 1 < m) (X g : ℝ) : Prop where
  positive : 0 < g
  unit : g ≤ 1
  first : ∀ {N : ℕ} (n : Size N) {x : ℝ}, 0 < x → x ≤ X → g ≤ gap n.pos hm x 1
  second : ∀ {N : ℕ} (n : Size N) {u : ℝ}, 0 ≤ u → u ≤ 1 → g ≤ gap n.pos hm X u

theorem path_bound (hX : 0 < X) (d : AnalyticData hm X) :
    ∃ g : ℝ, PathBound hm X g := by
  obtain ⟨y,hy,_,h⟩ := d.weak.uniform d.large
  have hp : 0 < min X y := lt_min hX hy
  obtain ⟨c⟩ := d.compact (min X y) hp (min_le_left _ _)
  obtain ⟨b,hb,hk⟩ := c.uniform hp (min_le_left _ _)
  refine ⟨min 1 (min d.weak.lower b),lt_min zero_lt_one (lt_min d.weak.lower_pos hb),
    min_le_left _ _,?_,?_⟩
  · intro N n x hx hu
    apply (min_le_right _ _).trans
    rcases le_total x y with e|e
    · exact (min_le_left _ _).trans (h x hx e n)
    · exact (min_le_right _ _).trans (hk n (x,1)
        ⟨⟨(min_le_right _ _).trans e,hu⟩,zero_le_one,le_rfl⟩)
  · intro N n u hu hu'
    exact (min_le_right _ _).trans ((min_le_right _ _).trans
      (hk n (X,u) ⟨⟨min_le_left _ _,le_rfl⟩,hu,hu'⟩))

theorem PathBound.infima (h : PathBound hm X g) (hX : 0 < X) :
    g ≤ sInf (pinned hm X) ∧ g ≤ sInf (unpinning hm X) := by
  have n : Size 4 := ⟨⟨2,rfl⟩,le_rfl⟩
  constructor
  · apply le_csInf (show (pinned hm X).Nonempty from ⟨_,4,n,X,hX,le_rfl,rfl⟩)
    rintro _ ⟨N,n,x,hx,hu,rfl⟩
    exact h.first n hx hu
  · apply le_csInf (show (unpinning hm X).Nonempty from ⟨_,4,n,0,le_rfl,zero_le_one,rfl⟩)
    rintro _ ⟨N,n,u,hu,hu',rfl⟩
    exact h.second n hu hu'

/-- Both infima include all even N at least four. The first interval
is open at zero and the second interval includes both endpoints. -/
theorem uniform_gap (hX : 0 < X) (d : AnalyticData hm X) :
    0 < sInf (pinned hm X) ∧ 0 < sInf (unpinning hm X) := by
  obtain ⟨g,h⟩ := path_bound hX d
  obtain ⟨h₁,h₂⟩ := h.infima hX
  exact ⟨h.positive.trans_le h₁,h.positive.trans_le h₂⟩

end KSVacuum.Physical
