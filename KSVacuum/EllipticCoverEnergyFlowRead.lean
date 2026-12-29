import KSVacuum.EllipticCoverEnergyFlowStencils

/-!
# Limit of a translated electric or magnetic stencil at an arbitrary time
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
variable {r : ℕ} {g f : AxisMap r} {U : Coeff} {B c α R t : ℝ}
  {i₀ : Fin 3} {x y τ u v : ℤ} {a b₀ : Bool}

theorem read_limit {ι : Type} {l : Filter ι} (g f : AxisMap r) (a b : Bool) (x y : ℤ)
    {F : ι → PlaneC} {V : PlaneC}
    (w : ∀ i j, Tendsto (fun d => F d i j) l (𝓝 (V i j))) :
    Tendsto (fun d => readC g f a b (F d) x y) l (𝓝 (readC g f a b V x y)) := by
  have h : Continuous (fun z : ℝ × ℝ => Complex.mk z.1 z.2) := by
    have eq : (fun z : ℝ × ℝ => Complex.mk z.1 z.2) =
        (fun z => (z.1:ℂ) + z.2 * Complex.I) := by
      funext z
      exact (Complex.re_add_im ⟨z.1,z.2⟩).symm
    rw [eq]
    fun_prop
  have d := sample_limit g a x (fun i => sample_limit f b y (fun j => (w i j).re))
  have p := sample_limit g a x (fun i => sample_limit f b y (fun j => (w i j).im))
  exact (h.tendsto _).comp (d.prodMk_nhds p)

def square (N : ℕ) (s : Signal Energy.Lattice 1) (z : Energy.Lattice) :=
  fold (Energy.quotient N N N) s (Energy.quotient N N N z)

theorem square_limit (s : Signal Energy.Lattice 1) (z : Energy.Lattice) :
    Tendsto (fun N => square N s z) atTop (𝓝 (s z)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have a : ∀ d, size d 1 = d+1 := fun d => Nat.mul_one _
  have h : Tendsto (fun d => square (size d 1) s z) atTop (𝓝 (s z)) :=
    folded_limit 1 1 1 s z
  simpa only [a] using h

def scan (g f : AxisMap r) (a b : Bool) (x y u v τ : ℤ) (Z : Energy.Lattice → ℂ) :=
  (r:ℂ) * readC g f a b (fun i j => Z (τ,i+u,j+v)) x y

theorem scan_limit (g f : AxisMap r) (a b : Bool) (x y u v τ : ℤ) (s : Signal Energy.Lattice 1) :
    Tendsto (fun N => scan g f a b x y u v τ (square N s)) atTop (𝓝 (scan g f a b x y u v τ s)) :=
  tendsto_const_nhds.mul (read_limit g f a b x y (fun i j => square_limit s (τ,i+u,j+v)))

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
