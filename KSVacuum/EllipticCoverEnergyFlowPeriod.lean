import KSVacuum.EllipticCoverEnergyFlowDominated
import KSVacuum.EllipticCoverEnergyTranslate

/-!
# Translating boundary data and minimizers by a repeating word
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

namespace Flow

open PeriodicGrid Fin.CommRing
variable {g f : AxisMap k} {M l T : ℕ} {j : Index} {c B α : ℝ}
    {X Y : Fields₂} {v : Energy.Lattice}
variable (h : g.Repeats m N) (q : f.Repeats l M) (T : ℕ) (d : Energy.Lattice)
    (z : CompleteGrid g f c B α) (hc : 0 < c) (D : Responses g f c)

def indexShift (a : Energy.Lattice) : Index ≃ Index where
  toFun := Energy.offset a
  invFun := Energy.offset (-a)
  left_inv i := by simp [Energy.offset]
  right_inv i := by simp [Energy.offset]

theorem offset_iff (a : Energy.Lattice) (i j : Index) :
    Energy.offset a i = Energy.offset a j ↔ i = j :=
  (indexShift a).injective.eq_iff

include h q in
theorem shifted_data (X : Fields₂) (j : Index) :
    read g f (flat (reposition (stride T N M d) X)) = impulse j ↔
      read g f (flat X) = impulse (Energy.offset (stride T m l d) j) := by
  have r (i : Index) :
      read g f (flat (reposition (stride T N M d) X)) i =
        read g f (flat X) (Energy.offset (stride T m l d) i) :=
    read_stride h q T d (flat X) i
  have p (i : Index) : impulse (Energy.offset (stride T m l d) j)
      (Energy.offset (stride T m l d) i) = impulse j i := by
    simp only [impulse,offset_iff]
  constructor
  · intro u
    funext i
    obtain ⟨w,rfl⟩ := (indexShift (stride T m l d)).surjective i
    change read g f (flat X) (Energy.offset (stride T m l d) w) =
      impulse (Energy.offset (stride T m l d) j) (Energy.offset (stride T m l d) w)
    rw [← r,u,p]
  intro u
  funext i
  rw [r,u,p]

include h q hc in
theorem Pulse.shift (w : Pulse g f c (Energy.offset (stride T m l d) j) X) :
    Pulse g f c j (reposition (stride T N M d) X) := by
  refine ⟨(shifted_data h q T d X j).mpr w.1,fun Y r => ?_⟩
  have u := w.2 _ ((shifted_data h q T d (reposition (-stride T N M d) Y) j).mp
    (by rw [undo]; exact r))
  rw [moved_action _ _ hc] at u ⊢
  exact u

include z hc in
theorem Pulse.same (u : Pulse g f c j X) (p : Pulse g f c j Y) (t : ℝ) :
    inside axes k c t X = inside axes k c t Y := by
  rcases j with ⟨τ,a,x,y⟩
  obtain ⟨g',f',r,s,b,⟨C⟩⟩ := z x y a
  have l := (u.fields r s b hc C t).trans (p.fields r s b hc C t).symm
  simpa only [redo] using congrArg (reposition (-(τ,g.t x,f.t y))) l

include h q z hc in
theorem Responses.shift_inside (i : Index) (t : ℝ) (a : Fin 3) (v : Energy.Lattice) :
    inside axes k c t (D.field (Energy.offset (stride T m l d) i)) a (v + stride T N M d) =
      inside axes k c t (D.field i) a v := by
  have r := Pulse.same z hc (Pulse.shift h q T d hc (D.minimum _)) (D.minimum i) t
  rw [← move_inside _ _ _ _ hc] at r
  exact congrArg (fun X : Fields₂ => X a v) r

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
