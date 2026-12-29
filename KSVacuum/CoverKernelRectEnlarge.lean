import KSVacuum.CoverKernelRectSelected

/-!
# Transport of a common rectangle budget to a stronger side-length requirement
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms

namespace RectPlan
variable {τ D α A ρ H L b y z : ℝ} {R : ℕ} {G : Entries}
  {W : Finset (Σ k : ℕ, Window k)}
variable {B β c y' V : ℝ}

theorem Budget.enlarge (d : Budget W R B β τ D α A ρ c H L b y) (e : y ≤ y') :
    Budget W R B β τ D α A ρ c H L b y' := by
  refine ⟨?_,d.moments,d.many⟩
  intro X Y n _ _ c t u z s p h l
  exact d.runs t u z s p h ⟨e.trans l.1,e.trans l.2.1,e.trans l.2.2⟩

theorem Seed.enlarge (s : Seed B β τ D ρ c z H L y) (e : y ≤ y') :
    Seed B β τ D ρ c z H L y' := by
  obtain ⟨G,S,g,f⟩ := s.start
  refine ⟨s.pos,s.bound,s.nonneg,G,S,g,?_⟩
  intro X Y T _ _ _ hc sf r₀ small x y t
  have h := mul_le_mul_of_nonneg_left e zero_le_two
  exact f X Y T hc sf r₀ small (h.trans x) (h.trans y) (h.trans t)

theorem Budget.uniform (d : Budget W R B β τ D α A ρ c H L b y)
    (k : 0 < manyRate W R ρ c B) (v : 0 ≤ V)
    (a : TailReady (manyRate W R ρ c B) V b) (e : z ≤ b) :
    UniformCut W R α A B β ρ c H L V z :=
  ⟨fun _ p h => d.many _ p (h.trans e),
   (mul_le_mul_of_nonneg_left e (Scales.constant_pos (half_pos k) 1).le).trans a.1,
   (mul_le_mul_of_nonneg_left e
     (mul_nonneg (faceLossPrice_pos (half_pos (half_pos k))).le v)).trans a.2⟩

end RectPlan

end KSVacuum.Haar.Forest.Rect.Mesh
