import KSVacuum.RectTreeSize
import KSVacuum.EllipticCoverEnergyFlowInvariance

/-!
# Rooted additive and nonlinear readings on the full cover of a finite torus
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.TreeChart

open Atlas Linearized Multiplicative
variable {k n m l r N M T : ℕ}
  (x : Vert N M T) (z : Fin 3 → ℤ) (i : Fin 3)
  {U : ℝ → Edge N M T → GroupQ} {A : Edge N M T → ℍ}
  (h : Tangent U A)
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable (v u : Energy.Lattice) (e : Index) (a : Fin 3)

def displace (v u : Energy.Lattice) : Fin 3 → ℤ :=
  ![u.2.1-v.2.1,u.2.2-v.2.2,u.1-v.1]

def project (N M T : ℕ) (v : Energy.Lattice) : Vert N M T := (v.2.1,v.2.2,v.1)

theorem project_eq : arrive (project N M T v) (displace v u) = project N M T u := by
  rw [arrive,offsetAt,move_t,move_y,move_x]
  simp [project,displace]

theorem at_tip : advanceAt e.2.1 (displace v (origin e)) 1 = displace v (Energy.Flow.tip e) := by
  rcases e with ⟨τ,i,r,s⟩
  funext j
  fin_cases i <;> fin_cases j <;> simp [displace,advanceAt,origin,Energy.Flow.tip] <;> omega

def lifted (A : Edge N M T → ℍ) (a : Fin 3) : Index → ℂ :=
  fun e => colour (A (project N M T (origin e),e.2.1)) a

def psi (A : Edge N M T → ℍ) (a : Fin 3) (u : Energy.Lattice) : ℂ :=
  colour (potential (project N M T v) (displace v u) A) a

def reading (A : Edge N M T → ℍ) (a : Fin 3) : Index → ℂ :=
  fun e => colour (circulation (project N M T v) (displace v (origin e)) e.2.1 A) a

def datum (U : Edge N M T → GroupQ) (a : Fin 3) : Index → ℂ :=
  fun e => chi (project N M T v) (displace v (origin e)) e.2.1 U a

theorem linear_relation : reading v A a = lifted A a - gradient (psi v A a) := by
  funext j
  simp only [reading,lifted,psi,Energy.Flow.gradient,Pi.sub_apply,circulation,project_eq,at_tip,
    colour_sub,colour_add,Complex.ofReal_sub,Complex.ofReal_add]
  ring

include h in
theorem datum_rate :
    HasDerivAt (fun t => datum v (U t) a e) (reading v A a e) 0 :=
  (chi_deriv _ _ _ h a).ofReal_comp

end KSVacuum.Haar.Forest.Rect.TreeChart
