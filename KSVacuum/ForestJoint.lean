import KSVacuum.ForestMeasure

/-!
# Joint law of the extracted gauges and the remaining links
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure
namespace KSVacuum.Haar.Forest
variable {V G I : Type} [Group G]
namespace Tree
variable (t : Tree V)
variable [Fintype V] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  (ν : Measure G) [IsProbabilityMeasure ν] [IsMulLeftInvariant ν] [IsMulRightInvariant ν]

abbrev extract (u : t.Inside → G) := fun i : t.Inside => t.gauge u i.val

omit [Fintype V] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] in
theorem inverse_formula (u : t.Inside → G) (v : t.Inside) :
    t.gauge u v.val * (t.gauge u (t.p v.val))⁻¹ = u v := by
  rw [at_step,mul_inv_cancel_right]

omit [MeasurableInv G] [ν.IsMulLeftInvariant] in
theorem extract_law (r : ℕ) (hr : ∀ v, t.d v ≤ r) :
    MeasurePreserving (t.extract (G := G)) (product ν t.Inside) (product ν t.Inside) := by
  have e : t.extract (G := G) = t.flow r := by
    funext u v
    rw [t.stable u v (hr v.val),extract,gauge,extend,dite_eq_left v.property]
  rw [e]
  exact t.flow_law ν r

variable [Fintype I]

def fix (s f : I → V) (u : t.Inside → G) (w : I → G) :=
  fun i => (t.gauge u (s i))⁻¹ * w i * t.gauge u (f i)

theorem joint (r : ℕ) (hr : ∀ v, t.d v ≤ r) (s f : I → V) :
    MeasurePreserving (fun z : (t.Inside → G) × (I → G) =>
      (t.extract z.1,t.fix s f z.1 z.2))
      ((product ν t.Inside).prod (product ν I)) ((product ν t.Inside).prod (product ν I)) := by
  have a := t.extract_law ν r hr
  have m (j : I → V) : Measurable (fun u : t.Inside → G => fun i => (t.gauge u (j i))⁻¹) := by
    apply Measurable.of_eval
    intro i
    apply Measurable.inv
    by_cases h : t.d (j i) = 0
    · simp only [at_root _ _ _ h]
      exact measurable_const
    exact (measurable_pi_apply (⟨j i,h⟩ : t.Inside)).comp a.measurable
  have l := dependent_frames (μ := product ν t.Inside) ν (m s) (m f)
  have b := (a.prod (MeasurePreserving.id (product ν I))).comp l
  have e (u : t.Inside → G) (w : I → G) :
      reframe (fun i => (t.gauge u (s i))⁻¹) (fun i => (t.gauge u (f i))⁻¹) w =
        t.fix s f u w := by
    funext i
    simp [reframe,fix]
  simpa only [Function.comp_def,Prod.map,e,id_eq] using b

end Tree
end KSVacuum.Haar.Forest
