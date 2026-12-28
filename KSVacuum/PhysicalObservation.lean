import KSVacuum.PhysicalRings

/-!
# One measured insertion and the mesh-independent plaquette tail
-/

noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical
open Haar Insertion Transfer Real Scalar

variable {N m : ℕ} (p : Problem N m)

namespace Problem

variable {t δ τ : ℝ} (ht : 0 < t) (hd : 0 < δ) {v w : RealSpace N}

open TimeRing
variable {α : ℝ} {l : ℕ}


theorem observe_force (ha : 0 ≤ α) (i : Fin l) :
    Integrable (fun z => p.weightsAt δ α z *
      Weak.kineticGradient m p.hm p.pos p.x (field p.pos (z i))) (p.pathLaw hd l) ∧
    (∫ z, p.weightsAt δ α z * Weak.kineticGradient m p.hm p.pos p.x
      (field p.pos (z i)) ∂p.pathLaw hd l) =
        exp (log (p.inserted δ α l)) * p.meanAt δ α l (force p.pos p.hm p.x) := by
  have e (U : Config N) : Weak.kineticGradient m p.hm p.pos p.x (field p.pos U) =
      force p.pos p.hm p.x U := (force_value _ _ _ U).symm
  simp only [e]
  exact ⟨p.moment_integrable hd ha _ i,p.moment_formula hd ha _ i⟩

def observation (ha : 0 ≤ α) (i : Fin l) (hd : 0 < δ) :
    Weak.Observation m p.hm p.pos p.x (log (p.inserted δ α l))
      (p.meanAt δ α l (pinFunction p.pos p.hm p.x))
      (p.meanAt δ α l (force p.pos p.hm p.x)) where
  Ω := Paths (Config N) l
  μ := p.pathLaw hd l
  A z := field p.pos (z i)
  unitary _ := unitary _ _
  periodic _ := periodic _ _
  w := p.weightsAt δ α
  weight := p.weights_range hd ha
  measurable v j := (random p.pos v j).comp (measurable_pi_apply i)
  intG := (p.observe_force hd ha i).1
  intP := p.moment_integrable hd ha (pinFunction p.pos p.hm p.x) i
  momentG := (p.observe_force hd ha i).2
  momentP := p.moment_formula hd ha (pinFunction p.pos p.hm p.x) i

open KSVacuum.Dyadic

def measured (hl : 0 < l) (hd : 0 < δ) (j : ℕ) :
    Weak.Observation m p.hm p.pos p.x ((p.rings hl hd).L j)
      ((p.rings hl hd).P j) ((p.rings hl hd).M j) :=
  p.bare.observation p.hu (⟨0,count_pos hl j⟩ : Fin (2^j*l)) (mesh_pos hd j)

theorem measured_bound (hl : 0 < l) (e : t = l*δ) (j : ℕ)
    {M : ℕ} (r : Plan N M) (a : ℕ → ℝ) (k : ℕ) (v : Sites k) :
    (p.measured hl hd j).μ.real (Weak.test r a (p.measured hl hd j).A k v) ≤
      (p.bare.sliceLaw ht).real (Weak.test r a (field p.pos) k v) := by
  have u := e.trans (count_time δ l j).symm
  exact p.bare.slice_upper ht (mesh_pos hd j) u ⟨0,count_pos hl j⟩
    (Weak.test r a (field p.pos) k v)

end Problem
end KSVacuum.Physical
