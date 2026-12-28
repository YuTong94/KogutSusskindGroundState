import KSVacuum.EllipticMinimum

/-!
# Coincidence of all local curvatures and polarizations at equal energy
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
variable {T : ℕ} [NeZero T] {S S' : Fin T → Slice N}
variable {m : ℕ} [NeZero m] {g f : AxisMap k} {Y : Fin T → Fields m} {W : Fin T → Slice N}

theorem zero_cell (hc : 0 < c) (h : energy k c S = 0) (d : Fin T) :
    cellEnergy k c univ (S d) (S (d-1)) = 0 :=
  (sum_eq_zero_iff_of_nonneg (fun i _ => cellEnergy_nonneg hc k univ (S i) (S (i-1)))).mp
    h d (mem_univ _)

theorem zero_curvature (hc : 0 < c) (h : energy k c S = 0) (d : Fin T)
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    slabVelocity k c t 0 (S d) (S (d-1)) = 0 ∧
    slabVelocity k c t 1 (S d) (S (d-1)) = 0 ∧ magnetic k c t (S d) (S (d-1)) = 0 := by
  simpa only [cut_univ,norm_eq_zero] using cell_zero hc (zero_cell hc h d) ht

theorem mag_sub (k : ℕ) (c t : ℝ) (Q U P V : Slice N) :
    magnetic k c t (Q-P) (U-V) = magnetic k c t Q U - magnetic k c t P V :=
  map_sub (magLinear k c t N) (Q,U) (P,V)

theorem speed_sub (k : ℕ) (c t : ℝ) (i : Fin 3) (Q U P V : Slice N) :
    slabVelocity k c t i (Q-P) (U-V) =
      slabVelocity k c t i Q U - slabVelocity k c t i P V :=
  map_sub (speedLinear k c t i N) (Q,U) (P,V)

def SameCurvature (k : ℕ) (c : ℝ) (S W : Fin T → Slice N) :=
  ∀ d t, t ∈ Set.Icc (0:ℝ) 1 →
    slabVelocity k c t 0 (S d) (S (d-1)) = slabVelocity k c t 0 (W d) (W (d-1)) ∧
    slabVelocity k c t 1 (S d) (S (d-1)) = slabVelocity k c t 1 (W d) (W (d-1)) ∧
    magnetic k c t (S d) (S (d-1)) = magnetic k c t (W d) (W (d-1))

theorem same_of_zero (hc : 0 < c) (h : energy k c (S-W) = 0) :
    SameCurvature k c S W := by
  intro d t ht
  simpa only [Pi.sub_apply,speed_sub,mag_sub,sub_eq_zero] using zero_curvature hc h d ht

theorem SameCurvature.pair (b : SameCurvature k c S W) (Z : Finset (Site N)) (d : Fin T)
    (R : Fin T → Slice N) :
    cellLinear k c Z d R S = cellLinear k c Z d R W := by
  change cellPair k c Z (R d) (R (d-1)) (S d) (S (d-1)) =
    cellPair k c Z (R d) (R (d-1)) (W d) (W (d-1))
  rw [cellPair,cellPair]
  refine congrArg ((1/2:ℂ) * ·) ?_
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le zero_le_one] at ht
  obtain ⟨a,v,j⟩ := b d t ht
  simp only [cellDensity,a,v,j]

theorem SameCurvature.local_energy (b : SameCurvature k c S W) (Z : Finset (Site N))
    (d : Fin T) :
    cellEnergy k c Z (S d) (S (d-1)) = cellEnergy k c Z (W d) (W (d-1)) := by
  apply Complex.ofReal_injective
  rw [← cellPair_self,← cellPair_self]
  change cellLinear k c Z d S S = cellLinear k c Z d W W
  rw [b.pair Z d S,← cellLinear_conj k c Z d W S,b.pair Z d W,cellLinear_conj]

end KSVacuum.Uneven.Slab.Elliptic
