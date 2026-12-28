import KSVacuum.Hamiltonian
import KSVacuum.GroundGap
import KSVacuum.PositiveHeat

/-!
# Fixed count on a compact range of box lengths and pin strengths

Continuity follows from a bounded difference after rescaling out the
kinetic coefficient. The same argument applies arbitrarily close to
zero on any closed interval with a positive left endpoint.
-/

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology
namespace KSVacuum.Physical
open Transfer
open scoped KSVacuum.Haar

variable {m N : ℕ} {hn : 0 < N} {hm : 1 < m} {x₀ X x u : ℝ}

def rectangle (x₀ X : ℝ) := Icc x₀ X ×ˢ Icc (0:ℝ) 1

def HasExpansion (hn : 0 < N) (hm : 1 < m) (x u : ℝ) : Prop :=
  ∃ S, Nonempty (Diagonal hn hm .physical x u S)

def HasPositiveHeat (hn : 0 < N) (hm : 1 < m) (x u : ℝ) : Prop :=
  ∃ S, Nonempty (Diagonal hn hm .physical x u S) ∧
    ∃ (t : ℝ) (r : Rows (law N)), 0 < t ∧ Slab r S x t ∧ r.Strict

theorem HasPositiveHeat.pos (h : HasPositiveHeat hn hm x u) :
    0 < gap hn hm x u := by
  obtain ⟨S,⟨d⟩,t,r,_,hk,hp⟩ := h
  rw [gap_eq hn hm d]
  exact hk.simple hp

theorem HasExpansion.compare {y v : ℝ} (h : HasExpansion hn hm x u)
    (k : HasExpansion hn hm y v) (hx : 0 < x) (hy : 0 < y) :
    |gap hn hm y v - y/x*gap hn hm x u| ≤ 2*variation N x u y v := by
  obtain ⟨S,⟨p⟩⟩ := h
  obtain ⟨T,⟨q⟩⟩ := k
  rw [gap_eq hn hm p,gap_eq hn hm q]
  exact Physical.compare hn hm hx hy p q

theorem continuous (hx : 0 < x₀)
    (h : ∀ p ∈ rectangle x₀ X, HasExpansion hn hm p.1 p.2) :
    ContinuousOn (fun p => gap hn hm p.1 p.2) (rectangle x₀ X) := by
  intro p hp
  have hp' : 0 < p.1 := hx.trans_le hp.1.1
  let B := fun q : ℝ × ℝ => 2*variation N p.1 p.2 q.1 q.2
  let A := fun q : ℝ × ℝ => q.1/p.1*gap hn hm p.1 p.2
  have hb : ContinuousAt B p := by
    unfold B variation
    fun_prop (disch := positivity)
  have ha : ContinuousAt A p := by unfold A; fun_prop
  have ep : B p = 0 := by simp [B,variation,div_self hp'.ne']
  have eq : A p = gap hn hm p.1 p.2 := by simp [A,div_self hp'.ne']
  have e : ∀ᶠ q in 𝓝[rectangle x₀ X] p,
      A q - B q ≤ gap hn hm q.1 q.2 ∧ gap hn hm q.1 q.2 ≤ A q + B q := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    have k := abs_le.mp ((h p hp).compare (h q hq) hp' (hx.trans_le hq.1.1))
    unfold A B
    constructor <;> linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ?_ ?_
    (e.mono (fun _ he => he.1)) (e.mono (fun _ he => he.2))
  · simpa only [eq,ep,sub_zero] using
      (ha.tendsto.sub hb.tendsto).mono_left (nhdsWithin_le_nhds (s := rectangle x₀ X))
  · simpa only [eq,ep,add_zero] using
      (ha.tendsto.add hb.tendsto).mono_left (nhdsWithin_le_nhds (s := rectangle x₀ X))

theorem continuous_gap (hn : 0 < N) (hN : 2 ≤ N) (hm : 1 < m) (hx : 0 < x₀) :
    ContinuousOn (fun p => gap hn hm p.1 p.2) (rectangle x₀ X) :=
  continuous hx fun _ hp => diagonal_exists hn hN hm .physical (hx.trans_le hp.1.1) hp.2.1

theorem fixed_count (hn : 0 < N) (hN : 2 ≤ N) (hm : 1 < m) (hx : 0 < x₀) (hX : x₀ ≤ X) :
    ∃ g : ℝ, 0 < g ∧ ∀ p ∈ rectangle x₀ X, g ≤ gap hn hm p.1 p.2 := by
  have hc : IsCompact (rectangle x₀ X) := isCompact_Icc.prod isCompact_Icc
  have he : (rectangle x₀ X).Nonempty := ⟨(x₀,0),⟨le_rfl,hX⟩,le_rfl,zero_le_one⟩
  obtain ⟨p,hp,hb⟩ := hc.exists_isMinOn he (continuous_gap hn hN hm hx)
  exact ⟨_,positive_gap hn hN hm .physical (hx.trans_le hp.1.1) hp.2.1,fun _ hq => hb hq⟩

end KSVacuum.Physical
