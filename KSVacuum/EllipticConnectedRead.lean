import KSVacuum.EllipticConnectors

/-!
# Moving exactly between the middle-segment and connector constraints
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open scoped InnerProductSpace ComplexConjugate
open LinearMap
variable {k m N : ℕ} [NeZero m] [NeZero N] {g f : AxisMap k}
variable {D : ℂ} {B c t α H : ℝ} (h : g.Regular m N) (p' : f.Regular m N)
  (a : Parameters D c t B)
variable {T : ℕ} {i j : Link m}
variable {β : ℝ} {z : Site N}
variable (hc : 0 < c) (e : scale c ≤ B)
variable [NeZero T]
variable {S W : Fin T → Slice N} (Y : Fin T → Fields m)
variable {v w : Nodes N}
variable (P : Fin T → Routes g f m N) (u : Fin T → Nodes N)

omit [NeZero N] [NeZero m] [NeZero T] in
theorem reads_add (g f : AxisMap k) (m : ℕ) (S W : Fin T → Slice N) :
    reads g f m (S+W) = reads g f m S + reads g f m W := by
  funext t
  simp only [reads,Pi.add_apply,Slice.field_add,map_add]

omit [NeZero N] in
theorem exact_add (k : ℕ) (u v : Fin T → Nodes N) :
    exactField k (u+v) = exactField k u + exactField k v := by
  funext t
  simp only [exactField,gradientPair,Pi.add_apply,map_add,map_sub]
  abel

omit [NeZero N] in
theorem exact_sub (k : ℕ) (u v : Fin T → Nodes N) :
    exactField k (u-v) = exactField k u - exactField k v := by
  funext t
  simp only [exactField,gradientPair,Pi.sub_apply,map_sub]
  abel

def excursionMean (P : Fin T → Routes g f m N) (S : Fin T → Slice N) (t : Fin T) :=
  connector (P t) (S (-t)).field

/-- The connector at the initial vertex enters positively and the terminal one negatively. -/
def connectedRead (P : Fin T → Routes g f m N) (S : Fin T → Slice N) :=
  reads g f m S - exactField 1 (excursionMean P S)

include h p' in
theorem gradient_reads :
    reads g f m (exactSlices k u) = exactField 1 (fun t => M g f N m (u t)) := by
  funext t
  simp only [reads,exactSlices,exactField,neg_neg,gradient_read h p']

omit [NeZero m] in
theorem excursion_exact (S : Fin T → Slice N) :
    excursionMean P (S+exactSlices k u) =
      excursionMean P S +
        ((fun t => M g f N m (u t)) - fun t => anchorValues g f m (u t)) := by
  funext t
  simp only [excursionMean,Pi.add_apply,Slice.field_add,exactSlices,exactField,
    neg_neg,map_add,connector_exact,Pi.sub_apply]

include h p' in
theorem connected_shift (S : Fin T → Slice N) :
    connectedRead P (S+exactSlices k u) =
      connectedRead P S + exactField 1 (fun t => anchorValues g f m (u t)) := by
  rw [connectedRead,reads_add,gradient_reads h p',excursion_exact,exact_add,exact_sub,
    connectedRead]
  abel

def toConnected (P : Fin T → Routes g f m N) (S : Fin T → Slice N) (t : Fin T) :=
  extendValues g f N (excursionMean P S t)

def toMiddle (P : Fin T → Routes g f m N) (S : Fin T → Slice N) (t : Fin T) :=
  R₀ g f m N (-(excursionMean P S t))

include h p' in
theorem connected_feasible (S : Fin T → Slice N) :
    connectedRead P (S+exactSlices k (toConnected P S)) = reads g f m S := by
  rw [connected_shift h p',connectedRead]
  simp only [toConnected,anchor_onto h p',sub_add_cancel]

include h p' in
theorem middle_feasible (S : Fin T → Slice N) :
    reads g f m (S+exactSlices k (toMiddle P S)) = connectedRead P S := by
  rw [reads_add,gradient_reads h p',connectedRead]
  simp only [toMiddle,MR h p']
  have e : exactField 1 (fun t => -excursionMean P S t) = -exactField 1 (excursionMean P S) := by
    funext t
    simp only [exactField,gradientPair,Pi.neg_apply,map_sub,map_neg]
    abel
  rw [e,sub_eq_add_neg]

end KSVacuum.Uneven.Slab.Elliptic
