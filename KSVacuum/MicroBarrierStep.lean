import KSVacuum.MicroBarrierDiscrete
import KSVacuum.MicroBarrierTransport
import KSVacuum.MicroHeatFirstStep

/-!
# A stopped comparison principle without regularity of the product boundary
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

namespace Barrier

variable {I : Type} [Fintype I]

/-- For each coordinate the subsolution has a smooth minorant touching it throughout
the corresponding open cylinder. The other coordinates may be clipped at their exits. -/
structure Subsolution (D : Set (LinkField I)) (a l r : ℝ)
    (V : LinkField I → ℝ) (U : Profile I) : Prop where
  regular : Joint l r U
  outside : ∀ s ∈ Set.Icc l r, ∀ X, X ∉ D → U s X ≤ 0
  supports : ∃ (W : Profile I) (G : I → Profile I),
    Joint l r W ∧
    (∀ X ∈ D, ∀ s ∈ Set.Icc l r, HasDerivAt (fun z => U z X) (W s X) s) ∧
    (∀ e, Supports D e (restrictTime l r U) (restrictTime l r (G e))) ∧
    ∀ s ∈ Set.Icc l r, ∀ X ∈ D,
      W s X ≤ a/2 * (∑ e, lapAt e (G e s) X) - V X/a * U s X

variable {D : Set (LinkField I)} {a l r ε : ℝ} {V : LinkField I → ℝ} {U : Profile I}
  (h : Subsolution D a l r V U) (d : MeasurableSet D) (ha : 0 < a)
  (v : Continuous V) (p : ∀ X, 0 ≤ V X)
include h d ha v p

theorem Subsolution.step (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Step D (magneticStep a t V) l r t ε U := by
  obtain ⟨W,G,w,dt,q,b⟩ := h.supports
  have j := magnetic_lower ha v (F := restrictTime l r U)
    (G := fun e => restrictTime l r (G e)) h.regular q (half_pos hε)
  filter_upwards [time_increment w dt (half_pos hε),j,
    (positive_scale ha).eventually (Ioo_mem_nhdsGT (show (0:ℝ)<1 from zero_lt_one)),
    self_mem_nhdsWithin] with t ti mi ht ht'
  intro s hs hr X hx
  have z : 0 < t := ht'
  have m : s ∈ Set.Icc l r := ⟨hs,by linarith⟩
  have k := magnetic_submarkov ha z v p ht.2.le
  have c := act_restrict k.cont d (h.regular.at_time m) X (k.positive X) (h.outside s m)
  have y := (mi ⟨s,m⟩ X hx).trans c
  simp only [restrictTime] at y
  linarith only [ti s hs hr X hx,mul_le_mul_of_nonneg_left (b s m X hx) z.le,y]

theorem Subsolution.compare_mesh (b : l < r) (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ n : ℕ, ((n:ℝ)+1)*t = r-l → ∀ X ∈ D,
      U r X ≤ act D (stepped D (magneticStep a t V) n) (U l) X + (r-l)*ε := by
  filter_upwards [h.step d ha v p hε,
    (positive_scale ha).eventually (Ioo_mem_nhdsGT (show (0:ℝ)<1 from zero_lt_one))]
    with t ht ht'
  intro n e X hx
  have z : 0 < t := pos_of_mul_pos_right (e.symm ▸ sub_pos.mpr b) (by positivity :
    0 ≤ (n:ℝ)+1)
  exact ht.endpoint (magnetic_submarkov ha z v p ht'.2.le) d h.regular z hε.le n e X hx

end Barrier

end KSVacuum.Physical.PW.Micro
