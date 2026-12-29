import KSVacuum.CoarseFrameImprove
import KSVacuum.CoarseFrameColors

/-!
# Uniform construction of a quaternionic section with no zeros on the three-torus
-/

noncomputable section
open Finset
open scoped Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.CoarseFrame

def Achieves (n : ℕ) (L σ : ℝ) : Prop :=
  ∀ {N M T D : ℕ} [NeZero N] [NeZero M] [NeZero T] {δ : ℝ} {U : Edge N M T → GroupQ},
    Regime D δ U → ∀ A : ℕ → Finset (Vert N M T), (∀ j, Sparse (4*D) (A j)) →
    ∃ f : Vert N M T → ℍ, Control U D L f ∧
      ∀ j < n, ∀ x ∈ A j, ∀ y, Near D x y → σ ≤ ‖f y‖

theorem stages (n : ℕ) : ∃ L σ, 0 ≤ L ∧ 0 < σ ∧ Achieves n L σ := by
  induction n with
  | zero =>
    refine ⟨0,1,le_rfl,zero_lt_one,?_⟩
    intro N M T D _ _ _ δ U _ _ _
    exact ⟨0,control_zero U D,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    obtain ⟨L,σ,g,p,k⟩ := ih
    let ε := min 1 (σ/2)
    have e : 0 < ε := lt_min zero_lt_one (half_pos p)
    obtain ⟨P⟩ := packing_exists e (show 0 ≤ L+5 by positivity)
    refine ⟨L+5,min (σ/2) P.d,by positivity,lt_min (half_pos p) P.distance,?_⟩
    intro N M T D _ _ _ δ U a A v
    obtain ⟨f,s,m⟩ := k a A v
    obtain ⟨F,t,u,w⟩ := a.parallel s g P (min_le_left ..) e.le (v n)
    refine ⟨F,t,?_⟩
    intro j hj x hx y hy
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with b|rfl
    · refine (min_le_left ..).trans (le_trans ?_ (w y))
      linarith only [m j b x hx y hy,show ε ≤ σ/2 from min_le_right ..]
    exact (min_le_right ..).trans (u x hx y hy)

theorem nonvanishing :
    ∃ L σ, 0 ≤ L ∧ 0 < σ ∧
      ∀ {N M T D : ℕ} [NeZero N] [NeZero M] [NeZero T] {δ : ℝ} {U : Edge N M T → GroupQ},
      Regime D δ U → ∃ f : Vert N M T → ℍ, Control U D L f ∧ ∀ y, σ ≤ ‖f y‖ := by
  obtain ⟨L,σ,g,b,k⟩ := stages palette
  refine ⟨L,σ,g,b,?_⟩
  intro N M T D _ _ _ δ U a
  obtain ⟨A,v,d⟩ := classes N M T a.pos
  obtain ⟨f,s,t⟩ := k a A v
  refine ⟨f,s,fun y => ?_⟩
  obtain ⟨j,hj,x,hx,w⟩ := d y
  exact t j hj x hx y w

end KSVacuum.Haar.Forest.Rect.CoarseFrame
