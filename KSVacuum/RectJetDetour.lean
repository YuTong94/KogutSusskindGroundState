import KSVacuum.RectJetLocalLink
import KSVacuum.RectFillOffset

/-!
# Rates for the actual shifted positive and negative words of the blocking map
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Jets

open Atlas
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : E}
    {k n m l r N M T : ℕ} {C D K : ℝ}
    {U : E → Edge N M T → GroupQ} (h : ∀ e, AtLink r u (fun t => U t e) D)
    (x : Vert N M T) (i : Fin 3) (a b d : ℤ)
    (P : Mesh k N M T n m l) (v : Vert n m l) (p : Port)

include h

theorem segment_local (q : ℕ) :
    AtLink r u (fun t => segment (U t) x i q) (q*D) := by
  induction q generalizing x with
  | zero => rw [Nat.cast_zero,zero_mul]; exact AtLink.const 1 le_rfl
  | succ q ih =>
    rw [Nat.cast_succ,add_mul,one_mul,add_comm (_ * D) D]
    exact (h (x,i)).mul (ih (x+step i))

theorem walk_local :
    AtLink r u (fun t => walk (U t) x i d) (d.natAbs*D) := by
  cases d with
  | ofNat q => exact segment_local h x i q
  | negSucc q => exact (segment_local h (shiftAt x i (.negSucc q)) i (q+1)).inv

theorem connector_local :
    AtLink r u (fun t => connector (U t) x a b) ((a.natAbs+b.natAbs:ℝ)*D) := by
  rw [add_mul]
  exact (walk_local h x 0 _).mul (walk_local h _ 1 _)

theorem detour_local :
    AtLink r u (fun t => detour (U t) x i a b d)
      ((2*((a.natAbs:ℝ)+b.natAbs)+d.natAbs)*D) := by
  have t := ((connector_local h x a b).mul
    (walk_local h (offsetAt x a b) i d)).mul (connector_local h (shiftAt x i d) a b).inv
  exact t.mono (by linarith)

theorem word_local (e : a.natAbs < k) (l : b.natAbs < k) :
    AtLink r u (fun t => P.word (U t) a b v p) ((5*k+1)*D) := by
  refine (detour_local h _ _ _ _ _).mono (mul_le_mul_of_nonneg_right ?_ (h (P.anchor v,0)).scale)
  have w := P.travel_max v p
  exact_mod_cast (show 2*(a.natAbs+b.natAbs)+(P.travel v p).natAbs ≤ 5*k+1 by omega)

theorem outgoing_local : AtLink r u (fun t => outgoingValue (U t) x p) D := by
  cases z : p.2
  · simp only [outgoingValue,z,Bool.false_eq_true,ite_false]
    exact h _
  simp only [outgoingValue,z,ite_true]
  exact (h _).inv

end KSVacuum.Haar.Forest.Rect.Jets
