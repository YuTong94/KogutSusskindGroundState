import KSVacuum.PairEval
import KSVacuum.HopfInvariant

/-!
# Double averages of real kernels from finite sample positivity
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Classical ENNReal Quaternion InnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
open Function (uncurry)

open TimeRing Quadrature.Hopf
variable {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ] {F : X → X → ℝ}
  (c : Continuous (uncurry F))

include c

theorem pair_mean {n : ℕ} (i j : Fin n) :
    let a := ∫ z, uncurry F z ∂μ.prod μ
    let b := ∫ x, F x x ∂μ
    (∫ z, F (z i) (z j) ∂base μ n) = (if j = i then b-a else 0) + a := by
  intro a b
  by_cases h : j = i
  · subst j
    rw [ite_eq_left rfl,sub_add_cancel]
    have d : Continuous (fun x => F x x) := c.comp (continuous_id.prodMk continuous_id)
    have p : MeasurePreserving (fun z : Paths X n => z i) (base μ n) μ :=
      measurePreserving_eval (fun _ => μ) i
    unfold b
    have e := integral_map (μ := base μ n) p.measurable.aemeasurable d.aestronglyMeasurable
    rw [p.map_eq] at e
    exact e.symm
  rw [ite_eq_right h,zero_add]
  have p := eval_pair μ (Ne.symm h)
  unfold a
  rw [← p.map_eq,integral_map p.measurable.aemeasurable c.aestronglyMeasurable]
  rfl

theorem sample_positive
    (p : ∀ n (x : Fin n → X), 0 ≤ ∑ i, ∑ j, F (x i) (x j)) (n : ℕ) :
    let a := ∫ z, uncurry F z ∂μ.prod μ
    let b := ∫ x, F x x ∂μ
    0 ≤ (n:ℝ) * (b-a+n*a) := by
  intro a b
  have d (i j : Fin n) : Integrable (fun z => F (z i) (z j)) (base μ n) :=
    int_compact (c.comp (show Continuous (fun z : Paths X n => (z i,z j)) by fun_prop))
  have q : 0 ≤ ∫ z, ∑ i, ∑ j, F (z i) (z j) ∂base μ n :=
    integral_nonneg (p n)
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => d i j)] at q
  simp_rw [integral_finsetSum _ (fun j _ => d _ j),pair_mean μ c] at q
  rw [mul_add]
  simpa only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul] using q

theorem average_positive
    (p : ∀ n (x : Fin n → X), 0 ≤ ∑ i, ∑ j, F (x i) (x j)) :
    0 ≤ ∫ z, uncurry F z ∂μ.prod μ := by
  let a := ∫ z, uncurry F z ∂μ.prod μ
  let b := ∫ x, F x x ∂μ
  by_contra! h
  have ha : 0 < -a := neg_pos.mpr h
  obtain ⟨n,k⟩ := exists_nat_gt (max 0 ((b-a) / (-a)))
  have t := (div_lt_iff₀ ha).mp (lt_of_le_of_lt (le_max_right _ _) k)
  have u := sample_positive μ c p n
  exact (mul_neg_of_pos_of_neg (lt_of_le_of_lt (le_max_left _ _) k)
    (show b-a+n*a < 0 by linarith only [t])).not_ge u

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
