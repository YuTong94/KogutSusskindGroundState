import KSVacuum.EllipticPeriodicFamily

/-!
# Pointwise estimates at the original observation site and time
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace PeriodicGrid

open Exhaustion
open Fin.CommRing
variable {T M l : ℕ} [NeZero N] [NeZero T]
  {B c α R t H : ℝ} {a : Fin 3} {S : Fin T → Slice N} {P Q U V : Slice N}
open Exhaustion.Energy
variable [NeZero M] [NeZero L] (h : N ∣ L) (q : M ∣ L)
variable {X Y : VectorField (Rect T N M) 2} {g f : AxisMap k}
variable {g' f' : AxisMap k} {x y τ : ℤ}
variable {h : N ∣ L} {q : M ∣ L} {A : RectPath h q k c Y}
variable {r o : ℕ} [NeZero o] {i₀ : Fin 3} (J : Readback r L o)
variable [NeZero m] [NeZero l] (fam : Family g f m l N M c B α)
  (hc : 0 < c) (e : scale c ≤ B) (u : Rate B α)

abbrev Plane (m l : ℕ) := ZMod m × ZMod l
abbrev Edge (m l : ℕ) := Fin 3 × Plane m l

def target (d : Fin T) (i : Edge m l) :=
  atLink T m l i.1 d.val i.2.1.val i.2.2.val

def originSite (g f : AxisMap k) (L : ℕ) (i : Edge m l) :=
  knotPair g f L i.2.1.val i.2.2.val

def dropoff (h : N ∣ L) (q : M ∣ L) (g f : AxisMap k) (β : ℝ)
    (d : Fin T) (i : Edge m l) (z : Site L) :=
  attenuation h q k β d (z + -originSite g f L i)

include fam hc e u in
theorem Family.entry_at (a₀ : Fin T) (s : Level k r R) (j : Site o) (d : Fin T) (i : Edge m l)
    (v : Solves g f (target d i) A) :
    (∀ t ∈ Set.Icc (0:ℝ) 1, ‖(A.path a₀).spatialFace J t j‖ ≤
      spacePrice B α * R^2 * loss R * dropoff h q g f (α/2/2) (a₀+d) i (J.root j)) ∧
    (∀ a, a ≠ 2 → ∀ t : ℝ, 0 ≤ t → t+R ≤ 1 → ‖(A.path a₀).temporalFace J R t a j‖ ≤
      timePrice B α * R^2 * dropoff h q g f (α/2/2) (a₀+d) i (J.root j)) := by
  obtain ⟨g',f',w,z,b,p,⟨r'⟩⟩ := fam.sources i.1 i.2.1.val i.2.2.val
  have y := v.recenter w z hc
  let I := observe J (-originSite g f L i)
  have a := pulse_readings r' b p hc e u y s I j (a₀+d)
  have D : a₀ + (↑(d.val:ℤ) : Fin T) = a₀+d := by
    rw [Int.cast_natCast,Fin.cast_val_eq_self]
  constructor
  · intro t ht
    have h₁ := a.1 t ht
    rw [y.space_eq I hc s (a₀+d) ht] at h₁
    rw [v.space_eq J hc s a₀ ht,
      translated_space J Y a₀ d.val i.2.1.val i.2.2.val g f c t s,D]
    exact h₁
  intro a₁ ha t ht hr
  have h₂ := a.2 _ ha t ht hr
  rw [y.time_eq I hc s (a₀+d) ha ht hr] at h₂
  rw [v.time_eq J hc s a₀ ha ht hr,
    translated_time J Y a₀ d.val i.2.1.val i.2.2.val g f c t s ha,D]
  exact h₂

include fam hc e u in
theorem Family.entry (s : Level k r R) (j : Site o) (d : Fin T) (i : Edge m l)
    (v : Solves g f (target d i) A) :
    (∀ t ∈ Set.Icc (0:ℝ) 1, ‖(A.path 0).spatialFace J t j‖ ≤
      spacePrice B α * R^2 * loss R * dropoff h q g f (α/2/2) d i (J.root j)) ∧
    (∀ a, a ≠ 2 → ∀ t : ℝ, 0 ≤ t → t+R ≤ 1 → ‖(A.path 0).temporalFace J R t a j‖ ≤
      timePrice B α * R^2 * dropoff h q g f (α/2/2) d i (J.root j)) := by
  simpa only [zero_add] using fam.entry_at J hc e u 0 s j d i v

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
