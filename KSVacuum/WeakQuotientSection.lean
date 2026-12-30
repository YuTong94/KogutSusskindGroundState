import KSVacuum.WeakQuotientSlots

/-!
# The explicit tree section with the time-root gauge parameter
-/

noncomputable section
open Finset Real MeasureTheory Filter Topology
open scoped Classical
namespace KSVacuum.QuotientVolume.Circle

open Haar
open Weak
variable {N T : ℕ} (hn : 0 < N) (σ : Fin T → Fin T) (O : Twist T)

def representative (z : Angles hn T) (s : Slot N T) : ℝ :=
  if h : reserved hn s then 0 else z (angularIndex hn T ⟨s,h⟩)

def potential (g : Parameters N T) (t : Fin T) (v : Sites N) : Color :=
  if v = root hn then 0 else fun a => g (t,v,a)

def shift (g : Parameters N T) : Data N T
  | (t,.inl e,a) => potential hn g t (target hn e) a - potential hn g t e.1 a
  | (t,.inr v,a) => O t (potential hn g (σ t) v) a - potential hn g t v a +
      g (t,root hn,a)

private theorem chart_section (x : Data N T) (g : Parameters N T) (z : Angles hn T)
    (h : sections hn σ O (chart hn σ O x) = (g,z)) :
    chart hn σ O x = representative hn z + shift hn σ O g := by
  have h₁ (t : Fin T) (v : Sites N) (a : Fin 3) :
      g (t,v,a) = if v = root hn then constant hn x t a else based hn x t v a := by
    rw [← split_gauge hn σ O]
    exact congrArg (fun p : Parameters N T × Angles hn T => p.1 (t,v,a)) h.symm
  have h₂ : (fun j : QuotientSlot hn T => x j.val) = (toAngles hn T).symm z := by
    apply (toAngles hn T).eq_symm_apply.mpr
    unfold sections at h
    rw [MeasurableEquiv.trans_apply,split_input] at h
    exact congrArg Prod.snd h
  have p : potential hn g = based hn x := by
    funext t v a
    by_cases e : v = root hn
    · simp [potential,based,e]
    simp only [potential,ite_eq_right e,h₁]
  have u : pure hn x = representative hn z := by
    funext s
    unfold pure representative
    by_cases e : reserved hn s
    · rw [ite_eq_left e,dite_eq_left e]
    rw [ite_eq_right e,dite_eq_right e,← angles_symm]
    exact congrFun h₂ ⟨s,e⟩
  change pure hn x + translate hn σ O x = _
  rw [u]
  congr 1
  funext s
  obtain ⟨t,e|v,a⟩ := s <;> simp only [shift,p,h₁] <;> rfl

theorem sections_inverse (g : Parameters N T) (z : Angles hn T) :
    (sections hn σ O).symm (g,z) = representative hn z + shift hn σ O g := by
  let x := undo hn σ O ((sections hn σ O).symm (g,z))
  have e : chart hn σ O x = (sections hn σ O).symm (g,z) := chart_undo hn σ O _
  exact e.symm.trans (chart_section hn σ O x g z (by rw [e,MeasurableEquiv.apply_symm_apply]))

theorem sections_shift (g : Parameters N T) (z : Angles hn T) :
    sections hn σ O (representative hn z + shift hn σ O g) = (g,z) := by
  rw [← sections_inverse,MeasurableEquiv.apply_symm_apply]

@[simp] theorem shift_zero : shift hn σ O 0 = 0 := by
  have e : potential hn (0 : Parameters N T) = 0 := by
    funext t v a
    unfold potential
    split <;> rfl
  funext s
  obtain ⟨t,i|i,a⟩ := s <;> simp [shift,e]

theorem shift_add (g h : Parameters N T) :
    shift hn σ O (g+h) = shift hn σ O g + shift hn σ O h := by
  have e (t : Fin T) (v : Sites N) :
      potential hn (g+h) t v = potential hn g t v + potential hn h t v := by
    unfold potential
    split
    · simp
    rfl
  funext s
  obtain ⟨t,i|i,a⟩ := s <;> simp only [shift,e,map_add,Pi.add_apply] <;> ring

theorem sections_add (x : Data N T) (g : Parameters N T) :
    sections hn σ O (x + shift hn σ O g) =
      (g + (sections hn σ O x).1,(sections hn σ O x).2) := by
  obtain ⟨⟨p,z⟩,rfl⟩ := (sections hn σ O).symm.surjective x
  rw [MeasurableEquiv.apply_symm_apply,sections_inverse,add_assoc,← shift_add,
    sections_shift,add_comm g]

end KSVacuum.QuotientVolume.Circle
