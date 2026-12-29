import KSVacuum.VarianceSymmetryMorph

/-!
# Commutation with signed detours and noncommutative transport
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas StarBlock Atlas.ArrayChart
variable {k N M T n m l N' M' T' n' m' l' : ℕ}
variable {P : Mesh k N M T n m l} {Q : Mesh k N' M' T' n' m' l'}

namespace MeshMorph
variable (F : MeshMorph P Q)

theorem top_outgoing (v : Vert n' m' l') (p : Port) :
    F.top (outgoing v p) = outgoing (F.above v) p := by
  rcases p with ⟨i,b⟩
  cases b
  · rfl
  exact Prod.ext (F.above_back v i) rfl

variable (x : Vert N' M' T') (i : Fin 3) (d a b : ℤ)
theorem below_shift_nat (r : ℕ) : F.below (shiftAt x i r) = shiftAt (F.below x) i r := by
  induction r with
  | zero => simp
  | succ r h =>
    rw [Nat.cast_succ,← shift_sum,← shift_sum,shift_one,shift_one,F.below_step,h]

theorem below_shift : F.below (shiftAt x i d) = shiftAt (F.below x) i d := by
  by_cases t : 0 ≤ d
  · rw [← Int.toNat_of_nonneg t]
    exact F.below_shift_nat _ _ _
  have u : 0 ≤ -d := by omega
  have e := F.below_shift_nat (shiftAt x i d) i (-d).toNat
  rw [Int.toNat_of_nonneg u,shift_sum,add_neg_cancel,shift_zero] at e
  have z := congrArg (fun y => shiftAt y i d) e
  simpa only [shift_sum,neg_add_cancel,shift_zero] using z.symm

variable (U : Edge N M T → GroupQ)

theorem segment (r : ℕ) :
    Rect.segment (U ∘ F.bottom) x i r = Rect.segment U (F.below x) i r := by
  induction r generalizing x with
  | zero => rfl
  | succ r h =>
    rw [Rect.segment,Rect.segment,h,F.below_step]
    rfl

theorem walk : Rect.walk (U ∘ F.bottom) x i d = Rect.walk U (F.below x) i d := by
  cases d with
  | ofNat r => exact F.segment x i U r
  | negSucc r => rw [Rect.walk,Rect.walk,F.segment,F.below_shift]

theorem connector : Rect.connector (U ∘ F.bottom) x a b = Rect.connector U (F.below x) a b := by
  simp only [Rect.connector,F.walk,F.below_shift]

theorem detour :
    Rect.detour (U ∘ F.bottom) x i a b d = Rect.detour U (F.below x) i a b d := by
  simp only [Rect.detour,F.connector,F.walk,offsetAt,F.below_shift]

theorem word (v : Vert n' m' l') (p : Port) :
    Q.word (U ∘ F.bottom) a b v p = P.word U a b (F.above v) p := by
  simp only [Mesh.word,F.detour,F.anchor,F.travel]

end MeshMorph

end KSVacuum.Haar.Forest.Rect.Mesh
