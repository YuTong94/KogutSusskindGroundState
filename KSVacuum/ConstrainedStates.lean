import KSVacuum.CompactEnergy
import KSVacuum.InfiniteTrials
import KSVacuum.HamiltonianPair
import KSVacuum.Fidelity

/-!
# A minimizing vector after any finite list of constraints

The compact sets indexed by feasible states are directed by energy.
Their intersection gives an actual minimum, with no completeness
assumption on the form domain in its ambient norm.
-/

noncomputable section
open Module Finset Set Metric
open scoped InnerProductSpace
namespace KSVacuum.Physical

variable {N n m : ℕ} {hn : 0 < N} {hm : 1 < m} {j : Sector} {x u : ℝ}

def Feasible (f : Fin n → States hn j) (v : States hn j) : Prop :=
  ‖v‖ = 1 ∧ ∀ i, ⟪f i,v⟫_ℂ = 0

theorem feasible (hN : 2 ≤ N) (f : Fin n → States hn j) : ∃ v, Feasible f v := by
  let T : (Fin (n+1) → ℂ) →ₗ[ℂ] States hn j :=
    { toFun z := ∑ i, z i • Poly.trial hn hN j i
      map_add' z w := by simp [add_smul,sum_add_distrib]
      map_smul' c z := by simp [smul_sum,mul_smul] }
  let L : States hn j →ₗ[ℂ] (Fin n → ℂ) := LinearMap.pi fun i => innerₛₗ ℂ (f i)
  have h : LinearMap.ker (L.comp T) ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨z,hz,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have e : T z ≠ 0 := fun e => ne (Poly.trial_injective hn hN j z e)
  refine ⟨unitVector (T z),unitVector_unit e,fun i => ?_⟩
  have k : ⟪f i,T z⟫_ℂ = 0 := congrFun (LinearMap.mem_ker.mp hz) i
  rw [unitVector,inner_smul_right (𝕜 := ℂ) (f i) (T z),k,mul_zero]

def feasibleSet (f : Fin n → States hn j) : Set (Hilbert N) :=
  {v | ‖v‖ = 1} ∩ ⋂ i, {v | ⟪(f i).val,v⟫_ℂ = 0}

theorem feasible_iff {f : Fin n → States hn j} {v : States hn j} :
    v.val ∈ feasibleSet f ↔ Feasible f v := by
  simp only [feasibleSet,Set.mem_inter_iff,Set.mem_iInter,Set.mem_ofPred_eq,Feasible]
  rfl

theorem feasible_closed (f : Fin n → States hn j) : IsClosed (feasibleSet f) :=
  (isClosed_eq continuous_norm continuous_const).inter
    (isClosed_iInter fun _ => isClosed_eq (continuous_const.inner continuous_id) continuous_const)

theorem constrained_compact (hm : 1 < m) (hx : 0 < x) (hu : 0 ≤ u)
    (f : Fin n → States hn j) (r : ℝ) :
    IsCompact (Poly.sublevel hn hm j x u r ∩ feasibleSet f) := by
  apply (Poly.compact_energy hn hm j hx hu r 1).of_isClosed_subset
    ((Poly.sublevel_closed hn hm j hx u r).inter (feasible_closed f))
  exact fun v hv => ⟨hv.1,mem_closedBall.mpr (by rw [dist_zero_right]; exact le_of_eq hv.2.1)⟩

theorem exists_minimum (hN : 2 ≤ N) (hm : 1 < m) (hx : 0 < x) (hu : 0 ≤ u)
    (f : Fin n → States hn j) :
    ∃ v, Feasible f v ∧ ∀ w, Feasible f w → form hn hm j x u v ≤ form hn hm j x u w := by
  let S := {v // Feasible f v}
  let Q := form hn hm j x u
  let t (w : S) := Poly.sublevel hn hm j x u (Q w.val) ∩ feasibleSet f
  let : Nonempty S := by obtain ⟨v,hv⟩ := feasible hN f; exact ⟨v,hv⟩
  have sub (v w : S) (e : Q v.val ≤ Q w.val) : t v ⊆ t w := by
    rintro _ ⟨⟨u,rfl,hu⟩,he⟩
    exact ⟨⟨u,rfl,hu.trans e⟩,he⟩
  have d : Directed (· ⊇ ·) t := by
    intro v w
    rcases le_total (Q v.val) (Q w.val) with h|h
    · exact ⟨v,Set.Subset.rfl,sub v w h⟩
    · exact ⟨w,sub w v h,Set.Subset.rfl⟩
  have c (v : S) : IsCompact (t v) := constrained_compact hm hx hu f _
  have b (v : S) : (t v).Nonempty := ⟨v.val.val,⟨v.val,rfl,le_rfl⟩,feasible_iff.mpr v.property⟩
  obtain ⟨p,hp⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    t d b c (fun v => (c v).isClosed)
  have k := Set.mem_iInter.mp hp
  obtain ⟨⟨v,rfl,_⟩,hv⟩ := k (Classical.arbitrary S)
  refine ⟨v,feasible_iff.mp hv,fun w hw => ?_⟩
  obtain ⟨z,e,hz⟩ := (k ⟨w,hw⟩).1
  exact (show z = v from Subtype.ext e) ▸ hz

end KSVacuum.Physical
