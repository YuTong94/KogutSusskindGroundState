import KSVacuum.RegularUpperCompactFrame
import KSVacuum.CoarseFrameFilling

/-!
# Coarsest domination on both retained bands with a uniform price
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open RunPlan
variable {m N l q n j : ℕ} {c x x₀ X y z b u v t : ℝ}

namespace FixedStop
open CoarseFrame
variable {κ : Type} [Fintype κ] [Nonempty κ] {D : ℕ}
variable [NeZero q] [NeZero l] {δ ε L : ℝ} {i j' : κ → Edge q q l}

def FrameBudget.fill (w : FrameBudget q l D CoarseFrame.constant δ t ε L)
    (e : 2 ∣ l) (Y : Bands.Stage (CoarseFrame.State q q l) (κ → GroupQ))
    (left : ∀ U, Y.left U = U ∘ i) (right : ∀ U, Y.right U = U ∘ j')
    (src : Y.source = bandLaw q q l δ) (dst : Y.target = bandLaw q q l t)
    (p : Function.Injective i) (r : Function.Injective j')
    (x : ∀ n, Around (l/8) 0 (clock (i n)))
    (z : ∀ n, Around (l/8) ((l/2:ℕ):ZMod l) (clock (j' n))) :
    Bands.Filling Y L := by
  have sep : Separated D i j' := fun _ _ => apart e w.time (x _) (z _)
  have nq : 6*D < q := by have := w.space;omega
  have nl : 6*D < l := by have := w.time;omega
  refine filling Y left right src dst p r sep w.pos nq nq nl w.curvature w.strict.le
    w.order w.angle w.radius w.small (w.cost _ ?_) w.slope
  refine (unused_count (p := i) (q := j')).trans ?_
  simp only [Edge,Vert,Fintype.card_prod,Fintype.card_fin,ZMod.card]
  exact (show q*(q*l)*3 = 3*(q*q*l) by ring).le

end FixedStop

namespace FixedStop
variable {a : FixedStop m N x y} {k : ℕ}

open CoarseFrame
variable {κ : Type} [Fintype κ] [Nonempty κ] {ρ : ℝ}
  [NeZero a.q] [NeZero (2*k)] {i j' : κ → Edge a.q a.q (2*k)}

def Clock.fill (s : a.Clock k c t) (h : Zone x₀ c y)
    (l₀ : x₀ ≤ x) (l₁ : x ≤ X)
    (pρ : 0 < ρ) (g : ρ ≤ strict CoarseFrame.constant)
    (u : 400*y ≤ ρ * floorLength x₀ c ^ 2)
    (Y : Bands.Stage (CoarseFrame.State a.q a.q (2*k)) (κ → GroupQ))
    (left : ∀ U, Y.left U = U ∘ i) (right : ∀ U, Y.right U = U ∘ j')
    (src : Y.source = bandLaw a.q a.q (2*k) (threshold ρ a.b))
    (dst : Y.target = bandLaw a.q a.q (2*k) (threshold 1 a.b))
    (p : Function.Injective i) (d : Function.Injective j')
    (f : ∀ n, Around (2*k/8) 0 (clock (i n)))
    (v : ∀ n, Around (2*k/8) (k:ZMod (2*k)) (clock (j' n))) :
    Bands.Filling Y (bill m y (ceilLength X c)) :=
  (s.frame h l₀ l₁ le_rfl (by decide : 2 ≤ 4) one_le_constant pρ g u).fill
    (dvd_mul_right _ _) Y left right src dst p d f
      (by rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)]; exact v)

end FixedStop

end KSVacuum.Haar.Forest.Rect.Mesh
