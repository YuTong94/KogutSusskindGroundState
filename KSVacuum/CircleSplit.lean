import KSVacuum.CircleJacobian

/-!
# Product Lebesgue measure for the gauge parameters and the remaining slots
-/

noncomputable section
open MeasureTheory Finset
namespace KSVacuum.QuotientVolume

variable {N n m T d : ℕ}
open Haar Axis
variable (hn : 0 < N)

namespace Circle
variable (σ : Fin T → Fin T) (O : Twist T)

abbrev GaugeSlot (hn : 0 < N) (T : ℕ) := {s : Slot N T // reserved hn s}
abbrev QuotientSlot (hn : 0 < N) (T : ℕ) := {s : Slot N T // ¬reserved hn s}
abbrev GaugeIndex (N T : ℕ) := Fin T × Sites N × Fin 3

def index (hn : 0 < N) (T : ℕ) : GaugeSlot hn T ≃ GaugeIndex N T where
  toFun s := (s.val.1,(match s.val.2.1 with
    | .inl e => target hn e
    | .inr v => v),s.val.2.2)
  invFun p :=
    if h : p.2.1 = root hn then ⟨(p.1,.inr p.2.1,p.2.2),h⟩
    else ⟨(p.1,.inl (parentEdge p.2.1),p.2.2),(parent_tree hn p.2.1 h).1⟩
  left_inv := by
    rintro ⟨⟨t,e|v,a⟩,q⟩
    · change onTree e at q
      obtain ⟨u,d⟩ := branch_parent hn e q
      have h : target hn e ≠ root hn := by rw [ne_eq,← depth_root hn]; omega
      apply Subtype.ext
      simp [h,u]
    · change v = root hn at q
      apply Subtype.ext
      simp [q]
  right_inv := by
    rintro ⟨t,v,a⟩
    by_cases h : v = root hn
    · simp [h]
    simp [h,target_parent hn v h]

def undo : Data N T ≃ᵐ Data N T :=
  ((chart hn σ O).equivOfDetNeZero (by rw [jacobian]; norm_num)).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.symm

theorem undo_chart (x : Data N T) : undo hn σ O (chart hn σ O x) = x :=
  (undo hn σ O).apply_symm_apply x

theorem chart_undo (x : Data N T) : chart hn σ O (undo hn σ O x) = x :=
  (undo hn σ O).symm_apply_apply x

def split : Data N T ≃ᵐ ((GaugeIndex N T → ℝ) × (QuotientSlot hn T → ℝ)) :=
  (undo hn σ O).trans ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ => ℝ) (reserved hn)).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (index hn T))
      (MeasurableEquiv.refl _)))

theorem split_law : MeasurePreserving (split hn σ O) volume (volume.prod volume) := by
  have a : MeasurePreserving (undo hn σ O) volume volume :=
    MeasurePreserving.symm (undo hn σ O).symm (volume_law hn σ O)
  have b := measurePreserving_piEquivPiSubtypeProd (fun _ : Slot N T => (volume : Measure ℝ))
    (reserved hn)
  have q := measurePreserving_piCongrLeft (fun _ : GaugeIndex N T => (volume : Measure ℝ)) (index hn T)
  exact (q.prod (MeasurePreserving.id volume)).comp (b.comp a)

theorem split_input (x : Data N T) :
    split hn σ O (chart hn σ O x) =
      (fun i => x ((index hn T).symm i).val,fun j => x j.val) := by
  unfold split
  simp only [MeasurableEquiv.trans_apply,undo_chart]
  apply Prod.ext
  · funext i
    obtain ⟨s,rfl⟩ := (index hn T).surjective i
    change _ = x ((index hn T).symm (index hn T s)).val
    rw [Equiv.symm_apply_apply]
    exact MeasurableEquiv.piCongrLeft_apply_apply (index hn T) (β := fun _ => ℝ) (fun j => x j.val) s
  rfl

theorem split_gauge (x : Data N T) (t : Fin T) (v : Sites N) (a : Fin 3) :
    (split hn σ O (chart hn σ O x)).1 (t,v,a) =
      if v = root hn then constant hn x t a else based hn x t v a := by
  rw [split_input]
  by_cases q : v = root hn <;> simp [index,based,constant,q]

theorem split_integral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ((GaugeIndex N T → ℝ) × (QuotientSlot hn T → ℝ)) → E) :
    (∫ x, f (split hn σ O x)) = ∫ y, f y ∂volume.prod volume :=
  (split_law hn σ O).integral_comp' f

theorem dimension :
    Fintype.card (QuotientSlot hn T) = 6*T*N^2 := by
  have b : Fintype.card (GaugeSlot hn T) = 3*T*N^2 := by
    rw [Fintype.card_congr (index hn T)]
    simp only [GaugeIndex,Sites,Fintype.card_prod,Fintype.card_fin]
    ring
  have w : Fintype.card (Slot N T) = 9*T*N^2 := by
    have e : Fintype.card Axis = 2 := by decide
    simp only [Slot,Edge,Sites,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,e]
    ring
  unfold QuotientSlot
  rw [Fintype.card_subtype_compl,w]
  unfold GaugeSlot at b
  rw [b]
  have : 9*T*N^2 = 3*T*N^2 + 6*T*N^2 := by ring
  omega

end Circle
end KSVacuum.QuotientVolume
