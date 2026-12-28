import KSVacuum.LayerNorm
import KSVacuum.TreeGauge
import KSVacuum.OscillatorSpace

/-!
# Independent real coordinates for the residual logarithms

Use the same tree and imaginary components as in the time-slice
calculation. There are precisely 3(N²+1) coordinates.
-/

noncomputable section
open Finset Module
open scoped Quaternion
namespace KSVacuum.Initialization
open Haar Hodge Weak.Coordinates Axis

abbrev Label (N : ℕ) := Free N × Fin 3
abbrev Residual (N : ℕ) := EuclideanSpace ℝ (Label N)

variable {N : ℕ} (hn : 0 < N)

include hn in
theorem dimension : finrank ℝ (Residual N) = 3*(N^2+1) := by
  rw [finrank_euclideanSpace,Fintype.card_prod,free_count hn,Fintype.card_fin,mul_comm]

def part (q : ℍ) : Fin 3 → ℝ := ![q.imI,q.imJ,q.imK]

def pack (N : ℕ) : Links →ₗ[ℝ] Residual N where
  toFun A := WithLp.toLp 2 fun i => part (A (liftSite i.1.val.1) i.1.val.2) i.2
  map_add' f g := by
    ext ⟨i,k⟩
    fin_cases k <;> rfl
  map_smul' c f := by
    ext ⟨i,k⟩
    fin_cases k <;> rfl

def fill (z : Residual N) : Space hn Unit :=
  WithLp.toLp 2 fun i => Sum.elim (fun e => z (e,i.2.2)) (fun _ => 0) i.2.1

def unpack (z : Residual N) := spatial hn (fill hn z) ()

theorem unpack_mem (z : Residual N) :
    Periodic N (unpack hn z) ∧ Angular (unpack hn z) ∧ ZeroTree N (unpack hn z) :=
  ⟨spatial_periodic hn _ _, spatial_angular hn _ _, spatial_tree hn _ _⟩

theorem pack_unpack (z : Residual N) : pack N (unpack hn z) = z := by
  ext ⟨e,k⟩
  change part (spatial hn (fill hn z) () (liftSite e.val.1) e.val.2) k = _
  rw [spatial,index_lift,branchFill,dite_eq_right e.property]
  fin_cases k <;> rfl

theorem unpack_norm (z : Residual N) : totalMass N (unpack hn z) = ‖z‖^2 := by
  rw [unpack,spatial_mass,EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type]
  exact sum_congr rfl fun e _ => angle_sq hn _ _ (.inl e)

theorem unpack_pack {A : Links} (hp : Periodic N A) (ha : Angular A) (hz : ZeroTree N A) :
    unpack hn (pack N A) = A := by
  have h (e : Edge N) (he : onTree e) : A (liftSite e.1) e.2 = 0 := by
    obtain ⟨⟨a,b⟩,i⟩ := e
    cases i with
    | x =>
      change b.val = 0 ∧ a.val+1 < N at he
      simpa [liftSite,he.1] using hz.2 a.val he.2
    | y => exact hz.1 a.val b.val a.isLt he
  funext v i
  rw [← congrFun (hp.restrict hn v) i]
  let e := (index hn v,i)
  change branchFill hn (fill hn (pack N A)) () e = A (liftSite e.1) e.2
  rw [branchFill]
  split
  · next he => exact (h e he).symm
  · apply Quaternion.ext
    · exact (ha _ _).symm
    · rfl
    · rfl
    · rfl

end KSVacuum.Initialization
