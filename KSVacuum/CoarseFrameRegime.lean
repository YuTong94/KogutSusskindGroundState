import KSVacuum.CoarseFrameOffsets
import KSVacuum.RectFillExtend

/-!
# The short coordinate gauge on each local patch
-/

noncomputable section
open Finset
open scoped Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.CoarseFrame

open TreeChart

structure Regime {N M T : ℕ} (D : ℕ) (δ : ℝ) (U : Edge N M T → GroupQ) : Prop where
  pos : 0 < D
  east : 6*D < N
  north : 6*D < M
  time : 6*D < T
  scale : (D:ℝ)^2 * δ ≤ 1
  faces : Curvature U δ

variable {N M T D : ℕ} [NeZero N] [NeZero M] [NeZero T]
  {δ : ℝ} {U : Edge N M T → GroupQ} {x y : Vert N M T} {z w : Offset}
  (a : Regime D δ U)

def transport (U : Edge N M T → GroupQ) (x y : Vert N M T) :=
  ordered x (offset x y) U

include a

omit [NeZero N] [NeZero M] [NeZero T] in
theorem Regime.unique (b : InBox z (3*D)) (c : InBox w (3*D))
    (v : arrive x z = arrive x w) : z = w :=
  unique_lift (by linarith only [a.east]) (by linarith only [a.north])
    (by linarith only [a.time]) b c v

theorem Regime.at_offset (x : Vert N M T) (u : InBox z D) :
    transport U x (arrive x z) = ordered x z U := by
  have j : offset x (arrive x z) = z :=
    a.unique (offset_in ((arrive_near x z u).mono (by omega)))
      (fun i => (u i).trans (by omega)) (arrive_offset ..)
  rw [transport,j]

theorem Regime.step_lift {e : Edge N M T} (u : Near (2*D) x e.1)
    (v : Near (2*D) x (tip e)) :
    offset x (tip e) = advanceAt e.2 (offset x e.1) 1 := by
  have w := a.pos
  refine a.unique (x := x) (offset_in (v.mono (by omega))) ?_ ?_
  · intro i
    rw [advanceAt]
    rcases eq_or_ne i e.2 with rfl|b
    · rw [Function.update_self]
      have := offset_in u e.2
      omega
    rw [Function.update_of_ne b]
    exact (offset_in u i).trans (by omega)
  rw [arrive_offset,arrive_advance,arrive_offset,shift_one]
  rfl

theorem Regime.transport_step {e : Edge N M T} (u : Near (2*D) x e.1)
    (v : Near (2*D) x (tip e)) :
    ‖reprQ (transport U x e.1) * reprQ (U e) - reprQ (transport U x (tip e))‖ ≤ 4/(D:ℝ) := by
  have t := a.faces.final_step x e.2 (offset x e.1)
  rw [arrive_offset] at t
  rw [← map_mul,← dist_repr,transport,transport,a.step_lift u v]
  refine t.trans ?_
  have h := a.pos
  have l (i : Fin 3) : ((offset x e.1 i).natAbs:ℝ) ≤ 2*D := by
    exact_mod_cast offset_in u i
  refine (mul_le_mul_of_nonneg_right
    (show _ ≤ 4*(D:ℝ) by linarith only [l 1,l 2]) a.faces.nonneg).trans ?_
  rw [le_div_iff₀ (by positivity)]
  linarith only [a.scale]

end KSVacuum.Haar.Forest.Rect.CoarseFrame
