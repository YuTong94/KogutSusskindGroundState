import KSVacuum.VarianceSymmetryParityAction

/-!
# Equivariance of the physical blocks and product Haar law under a time step
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas StarBlock Atlas.ArrayChart
open MeasureTheory.Measure
open scoped ENNReal
variable {k N M T n m l : ℕ} {δ : ℝ} (P : Mesh k N M T n m l)

variable (U : Edge N M T → GroupQ)

theorem next_curvature (r : ℕ) : Curvature (nextLayer r U) δ ↔ Curvature U δ := by
  have e (x : Vert N M T) (i : Fin 3) : x + step i + layerStep r = x + layerStep r + step i :=
    add_right_comm ..
  constructor
  · intro h
    refine ⟨h.nonneg,fun x i j => ?_⟩
    have a := h.face (x-layerStep r) i j
    simp only [nextLayer,Function.comp_apply,e,sub_add_cancel] at a
    exact a
  intro h
  refine ⟨h.nonneg,fun x i j => ?_⟩
  simp only [nextLayer,Function.comp_apply,e]
  exact h.face (x+layerStep r) i j

theorem next_round (r : ℕ) (h : Round U δ) : Round (nextLayer r U) δ := by
  refine ⟨h.1,fun x i j => ?_⟩
  simpa only [nextLayer,Function.comp_apply,add_right_comm x (step i) (layerStep r),
    add_right_comm x (step j) (layerStep r)] using h.2 (x+layerStep r) i j

variable (s : ∀ τ, P.time.axis.t τ = τ*k)
include s

theorem time_length (i : ZMod l) : P.time.length i = k := by
  unfold Partition.length
  rw [s,s,add_mul,one_mul,add_sub_cancel_left,Int.toNat_natCast]

theorem span_next (v : Vert n m l) (i : Fin 3) :
    P.span (v+layerStep 1) i = P.span v i := by
  fin_cases i <;> simp [span,layerStep,P.time_length s]

variable [NeZero l]

theorem anchor_next (v : Vert n m l) :
    P.anchor v + layerStep k = P.anchor (v + layerStep 1) := by
  have h := P.time.cross v.2.2
  rw [P.time_length s] at h
  simp [anchor,layerStep,h]

theorem word_next (v : Vert n m l) (i : Fin 3) (a b : ℤ) :
    P.word (nextLayer k U) a b v (i,false) =
      P.word U a b (v + layerStep 1) (i,false) := by
  let φ : Vert N M T → Vert N M T := fun x => x + layerStep k
  have h : MovesEdges φ := moves_add _
  change P.word (U ∘ mapLinks φ) _ _ _ _ = _
  have t : φ (P.anchor v) = P.anchor (v + layerStep 1) := P.anchor_next s v
  simp only [word,travel,Bool.false_eq_true,ite_false,detour,connector,offsetAt,
    h.word,h.shifted,t,P.span_next s]

theorem block_next : P.block (nextLayer k U) = nextLayer 1 (P.block U) := by
  funext e
  change P.blockOut (nextLayer k U) e.1 (e.2,false) =
    P.blockOut U (e.1 + layerStep 1) (e.2,false)
  simp only [blockOut,raw,P.word_next U s]

omit s [NeZero l]

variable [NeZero N] [NeZero M] [NeZero T]

def layerEquiv (r : ℕ) : (Edge N M T → GroupQ) ≃ᵐ (Edge N M T → GroupQ) :=
  (MeasurableEquiv.piCongrLeft (fun _ => GroupQ)
    ((Equiv.addRight (layerStep r)).prodCongr (Equiv.refl _))).symm

theorem layer_law (r : ℕ) :
    MeasurePreserving (layerEquiv r) (product probability (Edge N M T))
      (product probability (Edge N M T)) :=
  (measurePreserving_piCongrLeft (fun _ => probability)
    ((Equiv.addRight (layerStep r)).prodCongr (Equiv.refl _))).symm _

omit [NeZero N] [NeZero M] [NeZero T] in
theorem layer_cont (r : ℕ) : Continuous (@nextLayer N M T r) :=
  continuous_pi fun _ => continuous_apply _

end KSVacuum.Haar.Forest.Rect.Mesh
