import KSVacuum.EllipticBlockDirect

/-!
# Changing the connector prescription by exact fields on a periodic history
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate
variable {k r p m l N T : ℕ} [NeZero T] [NeZero p] [NeZero N] [NeZero m] [NeZero l]
  {c B : ℝ} {t : Fin T} {j : ℕ} {i : Fin 3}
  {g f : AxisMap k} {u v : AxisMap r} {a b : AxisMap p}
  {Q U : Slice N}
namespace Blocking
open SplitTime

variable {s : ℕ} [NeZero s] {F H J : (Fin s → Slice N) → Fin T → Fields m}
  {Y : Fin T → Fields m} {V : Fin s → Slice N}

structure Compatible (r : ℕ) (F H : (Fin s → Slice N) → Fin T → Fields m) : Prop where
  difference : ∀ V, ∃ z, F V = H V + exactField 1 z
  onto : ∀ V z, ∃ q, F (V + exactSlices r q) = F V + exactField 1 z

def LeastFor (r : ℕ) (c : ℝ) (F : (Fin s → Slice N) → Fin T → Fields m)
    (Y : Fin T → Fields m) (V : Fin s → Slice N) :=
  F V = Y ∧ ∀ W : Fin s → Slice N, F W = Y → energy r c V ≤ energy r c W

namespace Compatible

omit [NeZero m] [NeZero N] in
theorem translate (h : Compatible r F J) (b : Compatible r H J) (V : Fin s → Slice N) :
    ∃ q, H (V + exactSlices r q) = F V := by
  obtain ⟨u,e⟩ := h.difference V
  obtain ⟨v,d⟩ := b.difference V
  obtain ⟨q,t⟩ := b.onto V (u-v)
  refine ⟨q,?_⟩
  rw [t,e,d,exact_sub]
  abel

omit [NeZero m] in
theorem transfer (h : Compatible r F J) (b : Compatible r H J) (hc : 0 < c)
    (a : LeastFor r c F Y V) :
    ∃ W, LeastFor r c H Y W ∧ SameCurvature r c V W := by
  obtain ⟨q,t⟩ := h.translate b V
  refine ⟨_,⟨t.trans a.1,fun U e => ?_⟩,(exact_same q hc V).symm⟩
  obtain ⟨u,d⟩ := b.translate h U
  have w := a.2 _ (d.trans e)
  rw [exact_total _ hc] at w
  rw [exact_total _ hc]
  exact w

theorem plain (h : g.Regular m N) (d : f.Regular m N) (T : ℕ) [NeZero T] :
    Compatible k (reads g f m (T := T) (N := N)) (reads g f m) where
  difference V := ⟨0,by
    have e : exactField 1 (0 : Fin T → Nodes m) = 0 := by
      funext t; simp [exactField,gradientPair]
    rw [e,add_zero]⟩
  onto V z := ⟨fun t => R₀ g f m N (z t),by rw [reads_add,exact_reads h d z]⟩

theorem connected (h : g.Regular m N) (d : f.Regular m N) (P : Fin T → Routes g f m N) :
    Compatible k (connectedRead P) (reads g f m) where
  difference V := by
    refine ⟨-excursionMean P V,?_⟩
    have a : exactField 1 (-excursionMean P V) = -exactField 1 (excursionMean P V) := by
      funext t
      simp only [exactField,gradientPair,Pi.neg_apply,map_sub,map_neg]
      abel
    rw [a,connectedRead,sub_eq_add_neg]
  onto V z := by
    refine ⟨fun t => extendValues g f N (z t),?_⟩
    rw [connected_shift h d]
    simp only [anchor_onto h d]

end Compatible

end Blocking

end KSVacuum.Uneven.Slab.Elliptic
