import KSVacuum.MicroEulerSolution

/-!
# Pairing paths and weighting a vector by a scalar function of time
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

variable {T E F : Type} [TopologicalSpace T] [CompactSpace T]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]

def zipL : (C(T,E) × C(T,F)) →L[ℂ] C(T,E × F) :=
  LinearMap.mkContinuous
    { toFun := fun p => p.1.prodMk p.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (by
      intro p
      rw [one_mul]
      refine (ContinuousMap.norm_le _ (norm_nonneg p)).mpr fun t => ?_
      change ‖(p.1 t,p.2 t)‖ ≤ ‖p‖
      rw [Prod.norm_def,Prod.norm_def]
      exact max_le_max (p.1.norm_coe_le_norm t) (p.2.norm_coe_le_norm t))

theorem zipL_apply (p : C(T,E)) (q : C(T,F)) (t : T) : zipL (p,q) t = (p t,q t) := rfl

def timesL (c : C(T,ℂ)) : C(T,E) →L[ℂ] C(T,E) :=
  LinearMap.mkContinuous
    { toFun := fun p => ⟨fun t => c t • p t,c.continuous.smul p.continuous⟩
      map_add' := fun p q => ContinuousMap.ext fun t => smul_add (c t) (p t) (q t)
      map_smul' := fun a p => ContinuousMap.ext fun t => smul_comm (c t) a (p t) }
    ‖c‖ (by
      intro p
      refine (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg c) (norm_nonneg p))).mpr
        fun t => ?_
      exact (norm_smul (c t) (p t)).trans_le (mul_le_mul (c.norm_coe_le_norm t)
        (p.norm_coe_le_norm t) (norm_nonneg (p t)) (norm_nonneg c)))

theorem timesL_apply (c : C(T,ℂ)) (p : C(T,E)) (t : T) : timesL c p t = c t • p t := rfl

def clockPow (j : ℕ) : C(I,ℂ) := ⟨fun t => ((t:ℝ):ℂ)^j,by fun_prop⟩

def clockTwo : C(I,ℂ) := ⟨fun t => 2*((t:ℝ):ℂ),by fun_prop⟩

end KSVacuum.Physical.MicroEuler
