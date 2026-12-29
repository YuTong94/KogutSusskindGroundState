import KSVacuum.EllipticBlockOptimal

/-!
# Direct constrained minimum on the refined circle and its exact local action
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate
variable {k r p m l N T : ℕ} [NeZero T] [NeZero p] [NeZero N] [NeZero m] [NeZero l]
  {c B : ℝ} {t : Fin T} {j : ℕ} {i : Fin 3}
  {g f : AxisMap k} {u v : AxisMap r} {a b : AxisMap p}
  {Q U : Slice N}
namespace Blocking
open SplitTime

variable {W : Fin T → Slice N} {V D : Fin (T*p) → Slice N}
  {Y : Fin T → Fields m} (w : Level k r (p:ℝ)⁻¹) (hc : 0 < c)

def Direct (g f : AxisMap k) (r : ℕ) (c : ℝ) (Y : Fin T → Fields m)
    (V : Fin (T*p) → Slice N) :=
  reads g f m (compress p V) = Y ∧
    ∀ D : Fin (T*p) → Slice N, reads g f m (compress p D) = Y → energy r c V ≤ energy r c D

include w hc in
omit [NeZero m] in
theorem direct_iff : Direct g f r c Y V ↔ Minimizes g f c Y (compress p V) ∧
    (p:ℝ)⁻¹ * energy k c (compress p V) = energy r c V := by
  constructor
  · intro q
    have d (W : Fin T → Slice N) (a : reads g f m W = Y) :
        energy r c V ≤ (p:ℝ)⁻¹ * energy k c W :=
      (q.2 (expand w c W) ((expand_reads w c W g f m).trans a)).trans_eq (expand_energy w c W hc)
    exact ⟨⟨q.1,fun W a => le_of_mul_le_mul_left ((lower V w hc).trans (d W a)) w.radius⟩,
      le_antisymm (lower V w hc) (d _ q.1)⟩
  rintro ⟨q,e⟩
  exact ⟨q.1,fun D a => e.symm.trans_le
    ((mul_le_mul_of_nonneg_left (q.2 _ a) w.radius.le).trans (lower D w hc))⟩

omit [NeZero m] in
theorem direct_expand (hc : 0 < c) (q : Minimizes g f c Y W) :
    Direct g f r c Y (expand w c W) := by
  refine ⟨(expand_reads w c W g f m).trans q.1,fun D a => ?_⟩
  rw [expand_energy w c W hc]
  exact (mul_le_mul_of_nonneg_left (q.2 _ a) w.radius.le).trans (lower D w hc)

def localAction (r : ℕ) (c : ℝ) (V : Fin (T*p) → Slice N) (t : Fin T) (Z : Finset (Site N)) :=
  ∑ j ∈ range p, cellEnergy r c Z (V (-address p t j)) (V (-address p t j-1))

include hc in
theorem pieces_local (t : Fin T) (Z : Finset (Site N)) :
    (pieces r c V t).localValue p Z = localAction r c V t Z := by
  apply sum_congr rfl
  intro j _
  have b := Trial.local_equal ((pieces r c V t).path j) hc (Trial.interp_value ..) Z
  simpa only [pieces,plane,address_next,neg_add,sub_eq_add_neg] using b

include w hc in
omit [NeZero m] in
theorem Direct.local_action (q : Direct g f r c Y V) (t : Fin T) (Z : Finset (Site N)) :
    cellEnergy k c Z (compress p V (-t)) (compress p V (-t-1)) =
      p * localAction r c V t Z := by
  have a := slab_eq V w hc ((direct_iff w hc).mp q).2 t
  rw [← pieces_local hc,(pieces r c V t).local_minimum w hc (joins r c V t) a,
    ← mul_assoc,mul_inv_cancel₀ (by exact_mod_cast NeZero.ne p),one_mul]

variable (h : g.Regular m N) (h' : f.Regular m N) (e : scale c ≤ B)

include w in
theorem Direct.assigned (q : Direct g f r c Y V) (x : Site m) (t : Fin T) :
    assignedValue h h' hc e Y x t = p * localAction r c V t (cellSites g f N x) := by
  rw [← q.local_action w hc]
  simpa only [neg_neg] using
    assigned_minimizer h h' hc e Y ((direct_iff w hc).mp q).1 x (-t)

end Blocking

end KSVacuum.Uneven.Slab.Elliptic
