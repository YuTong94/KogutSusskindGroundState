import KSVacuum.EllipticCoverEnergyQuotient

/-!
# Fibers of rectangular reduction are exactly the integer period translates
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

variable {T M l : ℕ} {c B : ℝ} {g f : AxisMap k}

abbrev Rect (T N M : ℕ) := ZMod T × ZMod N × ZMod M

def quotient (T N M : ℕ) : Lattice →+ Rect T N M :=
  (Int.castAddHom _).prodMap ((Int.castAddHom _).prodMap (Int.castAddHom _))

def stride (T N M : ℕ) (d : Lattice) : Lattice := (d.1*T,d.2.1*N,d.2.2*M)

theorem stride_zero (T N M : ℕ) (d : Lattice) :
    quotient T N M (stride T N M d) = 0 := by
  change ((↑(d.1*T):ZMod T),(↑(d.2.1*N):ZMod N),(↑(d.2.2*M):ZMod M)) = 0
  simp

theorem differ {z w : ℤ} (h : (z:ZMod N) = w) : ∃ d : ℤ, z + d*N = w := by
  obtain ⟨d,q⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h
  exact ⟨d,by rw [mul_comm,← q]; abel⟩

theorem translate_iff (T N M : ℕ) (u v : Lattice) :
    quotient T N M v = quotient T N M u ↔ ∃ d, u + stride T N M d = v := by
  constructor
  · intro h
    have e : ((↑u.1:ZMod T),(↑u.2.1:ZMod N),(↑u.2.2:ZMod M)) =
        ((↑v.1:ZMod T),(↑v.2.1:ZMod N),(↑v.2.2:ZMod M)) := h.symm
    simp only [Prod.mk.injEq] at e
    obtain ⟨i,x⟩ := differ e.1
    obtain ⟨j,y⟩ := differ e.2.1
    obtain ⟨l,z⟩ := differ e.2.2
    exact ⟨(i,j,l),Prod.ext x (Prod.ext y z)⟩
  rintro ⟨d,rfl⟩
  rw [map_add,stride_zero,add_zero]

variable [NeZero T] [NeZero N] [NeZero M]

theorem stride_inj (u : Lattice) :
    Function.Injective (fun d => u + stride T N M d) := by
  intro v w h
  have q := add_left_cancel h
  simp only [stride,Prod.mk.injEq] at q
  exact Prod.ext (mul_right_cancel₀ (by exact_mod_cast NeZero.ne T) q.1)
    (Prod.ext (mul_right_cancel₀ (by exact_mod_cast NeZero.ne N) q.2.1)
      (mul_right_cancel₀ (by exact_mod_cast NeZero.ne M) q.2.2))

theorem fiber (U : Signal Lattice 1) (u : Lattice) :
    HasSum (fun d => U (u + stride T N M d)) (fold (quotient T N M) U (quotient T N M u)) := by
  let Q := quotient T N M
  let F := fun v => if Q v = Q u then U v else 0
  have t : ∀ v ∉ Set.range (fun d => u + stride T N M d), F v = 0 := by
    intro v hv
    exact ite_eq_right (fun h => hv ((translate_iff T N M u v).mp h))
  refine ((stride_inj u).hasSum_iff t |>.mpr (fold_at Q U (Q u))).congr_fun fun d => ?_
  simp [F,Q,map_add,stride_zero]

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
