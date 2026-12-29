import KSVacuum.EllipticBlockTime

/-!
# The time sum in Euclidean coordinates and commutation with spatial readout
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

omit [NeZero N] in
theorem field_ext {X Y : Fields N} (h : ∀ i, component i N X = component i N Y) : X = Y := by
  apply (field N).injective
  funext i
  exact congrArg (node N) (h i)

omit [NeZero N] [NeZero m] in
theorem channel (g f : AxisMap k) (m : ℕ) (i : Fin 3) (X : Fields N) :
    component i m (L g f N m X) =
      stencil g f N m (decide (i = 0)) (decide (i = 1)) (component i N X) := by
  apply (node m).injective
  change field m (L g f N m X) i = _
  rw [L_apply,stencil_apply]
  rfl

def forward (V : Fin T → Slice N) (t : Fin T) := (V (-t)).field

def meanTime (p : ℕ) [NeZero p] (X : Fin (T*p) → Fields N) (t : Fin T) :=
  (p:ℂ)⁻¹ • ∑ j ∈ range p, component 2 N (X (address p t j))

def pack (p : ℕ) [NeZero p] (X : Fin (T*p) → Fields N) (d : Fin T) :=
  fill (X (address p (-d) 0)) (meanTime p X (-d))

def compress (p : ℕ) [NeZero p] (V : Fin (T*p) → Slice N) : Fin T → Slice N :=
  pack p (forward V)

variable (X : Fin (T*p) → Fields N)

omit [NeZero N] in
theorem pack_space (t : Fin T) (hi : i ≠ 2) :
    component i N (forward (pack p X) t) = component i N (X (address p t 0)) := by
  rw [forward,pack,neg_neg,fill_space _ _ hi]

omit [NeZero N] in
theorem pack_time (t : Fin T) :
    component 2 N (forward (pack p X) t) = meanTime p X t := by
  rw [forward,pack,neg_neg,fill_time]

omit [NeZero N] in
theorem pack_sum (t : Fin T) :
    p • component 2 N (forward (pack p X) t) =
      ∑ j ∈ range p, component 2 N (X (address p t j)) := by
  have hp : (p:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  rw [pack_time,meanTime,← Nat.cast_smul_eq_nsmul ℂ p,smul_inv_smul₀ hp]

omit [NeZero N] [NeZero l] in
theorem pack_map (u v : AxisMap r) (l : ℕ) (t : Fin T) :
    forward (pack p (fun z => L u v N l (X z))) t =
      L u v N l (forward (pack p X) t) := by
  apply field_ext
  intro i
  by_cases hi : i = 2
  · subst i
    rw [pack_time,channel,pack_time]
    simp only [meanTime,channel,map_smul,map_sum]
  rw [pack_space _ _ hi,channel,channel,pack_space _ _ hi]

omit [NeZero m] in
theorem pack_read (h : Cascade g u a) (d : Cascade f v b)
    (x : u.Repeats l N) (y : v.Repeats l N) (V : Fin (T*p) → Slice N) :
    reads a b m (pack p (reads u v l V)) = reads g f m (compress p V) := by
  funext t
  change L a b l m (forward (pack p (fun z => L u v N l (forward V z))) t) =
    L g f N m (forward (pack p (forward V)) t)
  rw [pack_map,h.field_map d x y]

end Blocking

end KSVacuum.Uneven.Slab.Elliptic
