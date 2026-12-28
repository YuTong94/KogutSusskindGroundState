import KSVacuum.EllipticLeast

/-!
# The assigned value equals the restricted integral for every minimizing path
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open scoped InnerProductSpace ComplexConjugate
open LinearMap
variable {k N : ℕ} [NeZero N] {q z : Triple} {c p t τ : ℝ} {D : ℂ}
variable {P Q U V : Slice N} {i : Fin 3}
variable {Q' U' : Slice N}
open MeasureTheory
variable {Z : Finset (Site N)}
open Filter
variable {F D' : ℝ → Fields N}

namespace Trial
variable (A : Trial k c Q U)

def powerOn (Z : Finset (Site N)) (t : ℝ) :=
  actionPower c
    (cut Z (component 0 N (A.V t) - difference k 0 N (component 2 N Q.field)))
    (cut Z (component 1 N (A.V t) - difference k 1 N (component 2 N Q.field)))
    (cut Z (magneticCurl k N (A.X t)))

def localValue (Z : Finset (Site N)) :=
  (1/2:ℝ) * ∫ t in (0:ℝ)..1, A.powerOn Z t

theorem equal_magnetic (hc : 0 < c) (z : A.value = cellEnergy k c univ Q U)
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    magneticCurl k N (A.X t) = magnetic k c t Q U := by
  rw [← path_curl,magneticCurl,LinearMap.sub_apply,LinearMap.sub_apply]
  simp only [comp_apply,A.equal_path hc z 0 (by decide) ht,A.equal_path hc z 1 (by decide) ht]

theorem local_equal (hc : 0 < c) (z : A.value = cellEnergy k c univ Q U)
    (Z : Finset (Site N)) : A.localValue Z = cellEnergy k c Z Q U := by
  have u : A.excess = 0 := by rw [A.decomposition hc] at z; linarith
  rw [localValue,cellEnergy]
  refine congrArg ((1/2:ℝ) * ·) ?_
  apply intervalIntegral.integral_congr_ae
  filter_upwards [A.zero_speed_ae hc u] with t ht r
  have b := Set.uIoc_subset_uIcc r
  have m := A.equal_magnetic hc z (by rwa [Set.uIcc_of_le zero_le_one] at b)
  obtain ⟨v,w⟩ := ht b
  simp only [powerOn,A.error_electric,v,w,zero_add,m,cellPower,actionPower]

end Trial

variable {m : ℕ} [NeZero m] {g f : AxisMap k}
variable {B : ℝ} (h : g.Regular m N) (p' : f.Regular m N)
variable {T : ℕ}
variable (hc : 0 < c) (e : scale c ≤ B)
variable [NeZero T]
variable {W : Fin T → Slice N} (Y : Fin T → Fields m)
variable {A : Paths k c W}

theorem assigned_local (q : LeastAction g f Y A) (x : Site m) (d : Fin T) :
    assignedValue h p' hc e Y x (-d) = (A d).localValue (cellSites g f N x) := by
  rw [assigned_minimizer h p' hc e Y (q.minimizes hc),
    (A d).local_equal hc (action_equal hc A (q.equality hc) d)]

end KSVacuum.Uneven.Slab.Elliptic
