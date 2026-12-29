import KSVacuum.EllipticPositiveCells
import KSVacuum.UnitAxis

/-!
# The exact constraint and the half-open cell at unit pitch
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

variable {N T : ℕ} [NeZero N] [NeZero T]

theorem identity_anchor (j : Site N) : anchor identityAxis identityAxis N j = j := by
  simp [anchor,knot,identityAxis]

theorem identity_cell_index (x : ZMod N) : cellIndex identityAxis N x = x := by
  have e : identityAxis.cell (x.val : ℤ) = x.val := identityAxis.cell_knot _
  rw [cellIndex,e]
  simp

theorem identity_root (j : Site N) : cellRoot identityAxis identityAxis N j = j := by
  simp [cellRoot,identity_cell_index]

theorem identity_sites (j : Site N) : cellSites identityAxis identityAxis N j = {j} := by
  ext x
  rw [cell_mem,identity_root,mem_singleton]

def unitRoute (x y : Site N) : Route 1 x y :=
  if h : x = y then h ▸ Route.stay 1 x else (Route.connected one_pos x y).some

def identityRoutes (N : ℕ) [NeZero N] : Routes identityAxis identityAxis N N :=
  fun x => unitRoute (anchor identityAxis identityAxis N x)

theorem no_excursion (v : Fields N) : connector (identityRoutes N) v = 0 := by
  ext j
  change ∑ x, (kernel2 identityAxis identityAxis false false j x:ℂ) *
    (unitRoute (anchor identityAxis identityAxis N j) x).integral v = 0
  rw [identity_anchor]
  simp [identity_kernel₂,apply_ite,ite_mul,unitRoute,Route.stay]

theorem identity_readback (S : Fin T → Slice N) (t : Fin T) :
    connectedRead (fun _ => identityRoutes N) S t = (S (-t)).field := by
  simp [connectedRead,reads,identity_field,exactField,excursionMean,no_excursion,gradientPair]

theorem finite_unit {c₀ c₁ : ℝ} (h₀ : 0 < c₀) (h₁ : c₀ ≤ c₁) :
    ∃ γ C F : ℝ, 0 < γ ∧ 0 ≤ C ∧ 0 ≤ F ∧
    ∀ (N : ℕ) [NeZero N] {c : ℝ} (q : c ∈ Set.Icc c₀ c₁),
      MinimumRows identityAxis identityAxis N N c γ C ∧
      PositiveCells (identity_regular N) (identity_regular N)
        (h₀.trans_le q.1) (compact_parameters h₀ q 0).aspect γ F := by
  obtain ⟨γ,C,F,a,b,w,v⟩ := finite_axes h₀ h₁
  refine ⟨γ,C,F,a,b,w,?_⟩
  intro N _ c q
  exact v _ _ (identity_mass N) (identity_mass N) q

end KSVacuum.Uneven.Slab.Elliptic
