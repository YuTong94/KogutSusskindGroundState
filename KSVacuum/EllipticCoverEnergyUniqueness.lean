import KSVacuum.EllipticCoverEnergyOrthogonal

/-!
# Least action and uniqueness of the three circulation fields on the integer cover
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace Exhaustion

open scoped ENNReal
namespace Energy

variable {G H : Type} [AddCommGroup G] [AddCommGroup H]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (p < ∞)]
  {a c : ℝ} {u v : Signal G p} {e : Frame G}

def extractAt (a : Fin 3) (z : Lattice) : Index := (z.1,a,z.2)

theorem extract_injective (a : Fin 3) : Function.Injective (extractAt a) :=
  fun _ _ h => congrArg (fun z : Index => (z.1,z.2.2)) h

omit [AddCommGroup G] in
theorem absolute_signal {U : G → ℂ} (s : Summable U) : Memℓp U 1 := by
  apply Memℓp.of_summable (expo 1)
  simpa using s.norm

def pack {U : Coeff} (s : Summable U) : VectorField Lattice 1 :=
  fun i => ⟨U ∘ extractAt i,absolute_signal (s.comp_injective (extract_injective i))⟩

def embed {U : Coeff} (s : Summable U) : VectorField Lattice 2 :=
  fun i => lp.inclusion (by norm_num : (1:ℝ≥0∞) ≤ 2) (pack s i)

theorem pack_flat {U : Coeff} (s : Summable U) : flat (pack s) = U := rfl

theorem embed_flat {U : Coeff} (s : Summable U) : flat (embed s) = U := rfl

variable {g f : AxisMap k} {X Y V W : VectorField Lattice 2}

theorem cover_minimum (hc : 0 < c) (w : Columns g f)
    (v : elastic k c (flat X) = -pull g f (flat V))
    (u : read g f (flat Y) = read g f (flat X)) :
    action axes k c X ≤ action axes k c Y ∧
      (action axes k c Y ≤ action axes k c X → EqualFaces axes k Y X) :=
  minimum axes k hc X Y (orthogonal w u v hc)

theorem cover_unique (hc : 0 < c) (w : Columns g f)
    (v : elastic k c (flat X) = -pull g f (flat V))
    (z : elastic k c (flat Y) = -pull g f (flat W))
    (u : read g f (flat Y) = read g f (flat X)) :
    EqualFaces axes k Y X :=
  unique axes k hc X Y (orthogonal w u v hc) (orthogonal w u.symm z hc)

theorem same_circulations (q : EqualFaces axes k Y X) (t : ℤ) :
    curl k (flat Y) t = curl k (flat X) t ∧
    flux k (flat Y) t 0 = flux k (flat X) t 0 ∧ flux k (flat Y) t 1 = flux k (flat X) t 1 := by
  let P := AddMonoidHom.id Lattice
  have x := congrArg (fun u => slice P u t) q.1
  have y := congrArg (fun u => slice P u t) q.2.1
  have z := congrArg (fun u => slice P u t) q.2.2
  exact ⟨(mag_slice P t Y k).symm.trans (z.trans (mag_slice P t X k)),
    (x_slice P t Y k).symm.trans (x.trans (x_slice P t X k)),
    (y_slice P t Y k).symm.trans (y.trans (y_slice P t X k))⟩

theorem pulse_minimum {B : ℝ} (s r : Pattern n) [NeZero b] (hb : 0 < b) (hc : 0 < c)
    (e : scale c ≤ B) (a : Fin 3) (x y : ℤ) :
    let g := (center s x).axis hb
    let f := (center r y).axis hb
    ∃ X V : VectorField Lattice 2, read g f (flat X) = unitAt a ∧
      elastic (b*n) c (flat X) = -pull g f (flat V) ∧
      ∀ Y, read g f (flat Y) = unitAt a →
        action axes (b*n) c X ≤ action axes (b*n) c Y ∧
        (action axes (b*n) c Y ≤ action axes (b*n) c X → EqualFaces axes (b*n) Y X) := by
  obtain ⟨D,w⟩ := centered_limit s r hb hc e a x y
  exact ⟨embed w.fieldSum,embed w.multiplierSum,w.constraint,w.stationary,
    fun _ z => cover_minimum hc (columns _ _ hb) (V := embed w.multiplierSum)
      w.stationary (z.trans w.constraint.symm)⟩

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
