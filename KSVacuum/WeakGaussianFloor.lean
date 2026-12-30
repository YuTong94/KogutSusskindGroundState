import KSVacuum.WeakGaussianForty

/-!
# Weak-box estimate for the physical energy levels at full pin
-/

noncomputable section
open Real Filter Topology
namespace KSVacuum.Physical

open Haar.Forest.Rect.Slices Haar.Forest.Rect.Mesh.MicroSlice
open TheoremOne

/-- The threshold is independent of the even lattice size. The same
numerical floor bounds the infimum over every shorter first leg. -/
def WeakBox {m : ℕ} (hm : 1 < m) : Prop :=
  ∃ x₀ : ℝ, 0 < x₀ ∧ x₀ < 1 ∧ 1/60 < log 2 / 41 ∧
    ∀ x ∈ Set.Ioc (0:ℝ) x₀, log 2 / 41 ≤ sInf (pinned hm x) ∧
      ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
        log 2 / 41 ≤ FixedBox.E₁ hm N x 1 - FixedBox.E₀ hm N x 1

theorem weak_box {m : ℕ} {hm : 1 < m}
    (h : Weak.small (fun x => ∀ {N : ℕ} (d : Size N), log 2 / 41 ≤ gap d.pos hm x 1)) :
    WeakBox hm := by
  obtain ⟨x₀,h₀,h₁,b⟩ := h
  refine ⟨x₀,h₀,h₁,rational_floor,fun x hx => ⟨?_,?_⟩⟩
  · have f : Size 4 := ⟨⟨2,rfl⟩,le_rfl⟩
    apply le_csInf (show (pinned hm x).Nonempty from ⟨_,4,f,x,hx.1,le_rfl,rfl⟩)
    rintro _ ⟨N,n,y,p,u,rfl⟩
    exact b y p (u.trans hx.2) n
  intro N _ n e
  rw [FixedBox.difference]
  exact b x hx.1 hx.2 ⟨e,n⟩

theorem weak_box_of_layers
    (build : ∀ (θ : Oscillator.Threshold) {m : ℕ} {c r : ℝ} {hm : 1 < m},
      2*c ≤ 1 → MicroEuler.Short r → c < r → ∀ v : Parameters m c, GaussianLayers hm v θ) :
    ∀ᶠ m : ℕ in atTop, 36 ≤ m ∧ ∀ hm : 1 < m, WeakBox hm := by
  filter_upwards [small_box_of_layers build] with m h
  exact ⟨h.1,fun hm => weak_box (h.2 hm)⟩

theorem dyadic_weak_box_of_layers
    (build : ∀ (θ : Oscillator.Threshold) {m : ℕ} {c r : ℝ} {hm : 1 < m},
      2*c ≤ 1 → MicroEuler.Short r → c < r → ∀ v : Parameters m c, GaussianLayers hm v θ) :
    ∀ᶠ j : ℕ in atTop, 36 ≤ 2^j ∧ ∀ hm : 1 < 2^j, WeakBox hm := by
  filter_upwards [dyadic_small_box_of_layers build] with j h
  exact ⟨h.1,fun hm => weak_box (h.2 hm)⟩

end KSVacuum.Physical
