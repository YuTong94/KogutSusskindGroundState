import KSVacuum.MicroHeatLocalized

/-!
# Uniform concentration with a moving compact family of tests
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

open scoped unitInterval

theorem positive_scale {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ => a*t) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa only [mul_zero,id_eq] using
      (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Set.Ioi 0))).const_mul a
  filter_upwards [self_mem_nhdsWithin] with t ht using mul_pos ha ht

variable {A : Type} [PseudoMetricSpace A] [CompactSpace A] {ε a : ℝ}

theorem compact_shift {F : A → I → ℝ} (c : Continuous (Function.uncurry F)) (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ (ht : t ∈ Set.Icc (0:ℝ) 1) u, |F u ⟨t,ht⟩ - F u 0| ≤ ε := by
  obtain ⟨δ,d,m⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous c) ε hε
  filter_upwards [Ioo_mem_nhdsGT d] with t ht
  intro h u
  have k : dist (u,(⟨t,h⟩ : I)) (u,(0:I)) < δ := by
    rw [Prod.dist_eq,dist_self,max_lt_iff,Subtype.dist_eq,Real.dist_eq]
    refine ⟨d,?_⟩
    change |t-0| < δ
    rw [sub_zero,abs_of_pos ht.1]
    exact ht.2
  have y := m k
  rw [Real.dist_eq] at y
  exact y.le

variable {J : Type} [Fintype J]

theorem free_variable {F : ℝ → A → LinkField J → LinkField J → ℝ}
    (c : Continuous (fun z : (A × LinkField J) × I × LinkField J =>
      F z.2.1 z.1.1 z.1.2 z.2.2)) (ha : 0 < a) (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ u X,
      |(∫ Y, freeDensity (a*t) X Y * F t u X Y ∂lawField J) - F 0 u X X| ≤ ε := by
  have d : Continuous (Function.uncurry
      (fun z : (A × LinkField J) × I => F z.2 z.1.1 z.1.2)) :=
    c.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))
  have r : Continuous (Function.uncurry (fun z : A × LinkField J => fun t : I =>
      F t z.1 z.2 z.2)) :=
    c.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_fst.snd))
  filter_upwards [(positive_scale ha).eventually (free_concentrates.uniform d (half_pos hε)),
    compact_shift r (half_pos hε),Ioo_mem_nhdsGT (show (0:ℝ)<1 from zero_lt_one)] with t ht b p
  intro u X
  have q : t ∈ Set.Icc (0:ℝ) 1 := ⟨p.1.le,p.2.le⟩
  exact (abs_sub_le _ (F t u X X) _).trans ((add_le_add (ht ((u,X),⟨t,q⟩) X)
    (b q (u,X))).trans_eq (add_halves ε))

end KSVacuum.Physical.PW.Micro
