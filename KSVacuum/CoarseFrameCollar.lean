import KSVacuum.CoarseFrameHeight

/-!
# Disjoint time collars supply the separated tapers of the comparison
-/

noncomputable section
open Finset
open scoped Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.CoarseFrame

open Bands Bands.Geometry
variable {κ : Type} {N M T D : ℕ} {p q : κ → Edge N M T} {C : ℝ}

def Separated (D : ℕ) (p q : κ → Edge N M T) : Prop :=
  ∀ i j, ¬ Around (4*D) (clock (p i)) (clock (q j))

theorem covered {v : Vert N M T} (a : v ∈ (board N M T).vertices (Set.range p)) :
    ∃ i, Around 1 (clock (p i)) v.2.2 := by
  rcases a with ⟨_,⟨i,rfl⟩,rfl⟩|⟨_,⟨i,rfl⟩,rfl⟩
  · exact ⟨i,.refl _⟩
  exact ⟨i,(near_tip (p i)).time⟩

variable (u : Separated D p q)
include u

theorem Separated.disjoint (h : 0 < D) :
    Disjoint ((board N M T).vertices (Set.range p)) ((board N M T).vertices (Set.range q)) := by
  apply Set.disjoint_left.mpr
  intro v a b
  obtain ⟨i,k⟩ := covered a
  obtain ⟨j,w⟩ := covered b
  exact u i j ((k.trans w.symm).mono (by omega))

variable [NeZero T] [Fintype κ] [Nonempty κ]

theorem Separated.gap (e : Edge N M T) : 4*D+1 ≤ level p e + level q e := by
  obtain ⟨i,a⟩ := level_witness p e
  obtain ⟨j,b⟩ := level_witness q e
  have k := (Mesh.cycle_iff ..).mp a.le
  have v := (Mesh.cycle_iff ..).mp b.le
  exact Nat.succ_le_iff.mpr (lt_of_not_ge fun l => u i j ((k.symm.trans v).mono l))

def Separated.tapers (u : Separated D p q) (h : 0 < D) (b : 1 ≤ C) :
    (board N M T).Separated (Set.range p) (Set.range q) (C/D) := by
  have c := zero_lt_one.trans_le b
  refine (layers p).separate (layers q) (by positivity) (u.disjoint h) fun e => ?_
  change 2 + C/D ≤ C/D * ((level p e:ℝ) + level q e)
  have g : 4*(D:ℝ)+1 ≤ (level p e:ℝ) + level q e := by exact_mod_cast u.gap e
  refine le_trans ?_ (mul_le_mul_of_nonneg_left g (show 0 ≤ C/D by positivity))
  rw [mul_add,mul_one,show C/(D:ℝ) * (4*D) = 4*C by field_simp]
  linarith

end KSVacuum.Haar.Forest.Rect.CoarseFrame
