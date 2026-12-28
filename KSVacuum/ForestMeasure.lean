import KSVacuum.ForestLevel

/-!
# Exact product Haar law of the discarded vertex gauges
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure
namespace KSVacuum.Haar.Forest
variable {V G I : Type} [Group G]
namespace Tree
variable (t : Tree V)
variable [Fintype V] [MeasurableSpace G] [MeasurableMul₂ G]
  (ν : Measure G) [IsProbabilityMeasure ν] [IsMulRightInvariant ν]

def other (n : ℕ) (i : t.Inside) := t.d i.val ≠ n+1

instance (n : ℕ) (i : t.Inside) : Decidable (t.other n i) := by unfold other; infer_instance

abbrev Complement (n : ℕ) := {i : t.Inside // t.other n i}
abbrev Level (n : ℕ) := {i : t.Inside // ¬t.other n i}

def lower (n : ℕ) (u : t.Complement n → G) (i : t.Level n) :=
  if h : t.d (t.p i.val.val) ≠ 0 then u ⟨⟨t.p i.val.val,h⟩,by
    have e : t.d i.val.val = n+1 := not_ne_iff.mp i.property
    exact (t.drop _ i.val.property).ne.trans_eq e⟩ else 1

theorem step_law (n : ℕ) :
    MeasurePreserving (t.update (G := G) n) (product ν t.Inside) (product ν t.Inside) := by
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : t.Inside => G) (t.other n)
  have q : MeasurePreserving e (product ν t.Inside)
      ((product ν (t.Complement n)).prod (product ν (t.Level n))) :=
    measurePreserving_piEquivPiSubtypeProd _ _
  have l : Measurable (t.lower (G := G) n) := by
    apply Measurable.of_eval
    intro i
    unfold lower
    split
    · exact measurable_pi_apply _
    exact measurable_const
  let f := fun z : (t.Complement n → G) × (t.Level n → G) => (z.1,z.2 * t.lower n z.1)
  have b : MeasurePreserving f ((product ν (t.Complement n)).prod (product ν (t.Level n)))
      ((product ν (t.Complement n)).prod (product ν (t.Level n))) :=
    fiber (F := fun u v => v * t.lower n u)
      (measurable_snd.mul (l.comp measurable_fst))
      (fun u => measurePreserving_pi _ _ (fun i => measurePreserving_mul_right ν (t.lower n u i)))
  have a : (t.update (G := G) n) = e.symm ∘ f ∘ e := by
    funext u
    apply e.injective
    rw [Function.comp_apply,MeasurableEquiv.apply_symm_apply,Function.comp_apply]
    apply Prod.ext
    · funext i
      change t.update n u i.val = u i.val
      rw [update,ite_eq_right i.property]
    funext i
    change t.update n u i.val = u i.val * t.lower n (fun j => u j.val) i
    rw [update,ite_eq_left (not_ne_iff.mp i.property)]
    unfold extend lower
    split <;> rfl
  rw [a]
  exact (q.symm e).comp (b.comp q)

theorem flow_law (n : ℕ) :
    MeasurePreserving (t.flow (G := G) n) (product ν t.Inside) (product ν t.Inside) := by
  induction n with
  | zero => exact MeasurePreserving.id _
  | succ n ih => exact (t.step_law ν n).comp ih

end Tree
end KSVacuum.Haar.Forest
