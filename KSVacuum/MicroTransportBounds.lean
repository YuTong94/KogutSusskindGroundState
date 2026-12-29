import KSVacuum.MicroTransportCompact
import KSVacuum.MicroBarrierCoefficients

/-!
# Fixed-volume initial values and derivative bounds for the physical transport coefficients
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

open scoped Quaternion RealInnerProductSpace
open PW.Micro
variable {N M : ℕ} [NeZero N] [NeZero M]
open MeasureTheory Finset
open Haar

variable {X Y : State N M} {s r : ℝ}
variable {x : Input N M} {f g : Source N M}
variable {R c : ℝ} (b : Slab r R c)

include b

theorem Slab.datum (X : State N M) :
    Barrier.Datum X R (fun s => energy r s X) (profiles r X) := by
  refine Barrier.energy_datum b.short b.time
    (fun _ hs _ hy => (b.on_ball ⟨hs.1.le,hs.2⟩ hy).toNear) ?_
    (fun j _ => profiles_limit b.short X j)
  obtain ⟨K,_,k⟩ := b.family (fun j : Fin 4 => coeff (N := N) (M := M) r j)
    (fun j => coeff_real r j)
  refine ⟨K,?_⟩
  filter_upwards [Ioo_mem_nhdsGT b.time] with t ht
  intro Y hy j hj
  have d := k X t ⟨ht.1.le,ht.2.le⟩ Y hy ⟨j,Nat.lt_succ_of_le hj⟩
  rw [profiles,profile,abs_mul,abs_of_nonneg (pow_nonneg ht.1.le j)]
  exact (mul_le_of_le_one_left (abs_nonneg _)
    (pow_le_one₀ ht.1.le (ht.2.le.trans (b.small.le.trans b.short.unit)))).trans d

omit b in
theorem scaled_abs {t a K : ℝ} {j : ℕ} (ht : 0 ≤ t) (k : |a| ≤ K) :
    |t^j*a| ≤ K*t^j := by
  rw [abs_mul,abs_of_nonneg (pow_nonneg ht j),mul_comm]
  exact mul_le_mul_of_nonneg_right k (pow_nonneg ht _)

theorem Slab.coefficients (N M : ℕ) [NeZero N] [NeZero M] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (X : State N M) s, s ∈ Set.Ioc 0 c → ∀ Y ∈ Barrier.balls X R,
      Barrier.Coefficients (profiles r X) C s Y := by
  let J := Fin 4 × SpatialEdge N M × Fin 3
  let F (v : J) := angularC v.2.1 v.2.2 (coeff r v.1)
  let G (v : J) := angularC v.2.1 v.2.2 (F v)
  have d (v : J) : RealSource r (F v) := (coeff_real r v.1).angular _ _
  obtain ⟨K,hk,k⟩ := b.family F d
  obtain ⟨L,_,l⟩ := b.family G (fun v => (d v).angular _ _)
  refine ⟨max K L,hk.trans (le_max_left ..),?_⟩
  intro X t ht Y hy
  have u : t ∈ Set.Icc 0 c := ⟨ht.1.le,ht.2⟩
  have p := b.on_ball u hy
  constructor
  · intro j hj e i
    change |angular e i (profile j (coeff r j) X t) Y| ≤ _
    rw [profile_angular (coeff_real r j) p]
    exact scaled_abs ht.1.le ((k X t u Y hy (⟨j,Nat.lt_succ_of_le hj⟩,e,i)).trans
      (le_max_left ..))
  intro j hj e i
  change |angular e i (angular e i (profile j (coeff r j) X t)) Y| ≤ _
  rw [profile_twice (coeff_real r j) p]
  exact scaled_abs ht.1.le ((l X t u Y hy (⟨j,Nat.lt_succ_of_le hj⟩,e,i)).trans
    (le_max_right ..))

end KSVacuum.Physical.MicroEuler
