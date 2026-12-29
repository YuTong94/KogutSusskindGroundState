import KSVacuum.VarianceRootDeckImpulse
import KSVacuum.CoverKernelDeckMorph
import KSVacuum.CoverKernelRaw
import KSVacuum.VarianceSymmetryCauchy

/-!
# Deck covariance of the finite Taylor rows and their countable limits
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas TreeChart TreeChart.Series Hessian.Coordinates
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {n m l d L : ℕ} {v u : Energy.Lattice} {e : Index}

def RepeatingOutputs (n m l : ℕ) (G : Entries) :=
  ∀ j ≤ 4, ∀ d, RepeatingEntry n m l (G j d)

theorem RepeatingOutputs.classical {G : Entries} (h : RepeatingOutputs n m l G) :
    RepeatingClassical n m l G :=
  fun d _ => h 0 (by norm_num) d

theorem RepeatingOutputs.lower {G : Entries} (h : RepeatingOutputs n m l G) :
    RepeatingLower n m l G :=
  fun j hj d _ => h j (mem_Icc.mp hj).2 d

theorem limit_repeating {I : Type} {t : Filter I} {G : I → Entries} {j : ℕ}
    (h : ∀ᶠ i in t, RepeatingEntry n m l (G i j d)) :
    RepeatingEntry n m l (limitEntries t G j d) := by
  intro v s q
  unfold limitEntries
  split
  · exact congrArg Filter.lim (Filter.map_congr (h.mono fun _ k => k v s q))
  rfl

theorem RepeatingOutputs.limit {I : Type} {t : Filter I} {G : I → Entries}
    (h : ∀ᶠ i in t, RepeatingOutputs n m l (G i)) :
    RepeatingOutputs n m l (limitEntries t G) :=
  fun j hj d => limit_repeating (h.mono fun _ a => a j hj d)

variable {k N M T N' M' T' n' m' l' : ℕ}
  {P : Mesh k N M T n m l} {Q : Mesh k N' M' T' n' m' l'}
  {w : Window k} {g f : Uneven.AxisMap d} {c α A γ J B : ℝ}
  {D : Responses g f c} {G : Entries}

namespace MeshTiling
variable (h : MeshTiling P Q)
variable [NeZero n'] [NeZero m'] [NeZero l']
variable [NeZero N'] [NeZero M'] [NeZero T']
variable [NeZero n] [NeZero m] [NeZero l]
variable [NeZero N] [NeZero M] [NeZero T]

def DeckOrderGerm (w : Window k) (α A γ J B : ℝ) (D : Responses g f c) (G : Entries) :=
  ∀ (v : Vert n' m' l') (j : ℕ), j ≤ 4 → ∀ (z : Vert n' m' l') (hz : h.parent.vertex z = 0),
    ∀ᶠ X in 𝓝 (0 : Edge n' m' l' → Color),
      Q.parentOrder w α A γ J B D G (shiftedParent 1 (X ∘ (h.deckMorph z hz).top)) j v =
        Q.parentOrder w α A γ J B D G (shiftedParent 1 X) j (v+z)

theorem repeated_jets (m₀ : h.DeckOrderGerm w α A γ J B D G) (L : ℕ) :
    RepeatingOutputs n m l (Q.rescaledJets w α A γ J B D G L) := by
  intro j hj r v s q
  let z := project n' m' l' (Energy.stride l n m s)
  have a : h.parent.vertex z = 0 := by
    unfold z
    rw [h.parent.vertex_project]
    simp [TreeChart.project,Energy.stride]
  have e : Q.orderChart w α A γ J B D G j v ∘ shiftAngles z =ᶠ[𝓝 0]
      Q.orderChart w α A γ J B D G j (v+Energy.stride l n m s) := by
    filter_upwards [m₀ (project n' m' l' v) j hj z a] with X hX
    rw [Function.comp_apply,orderChart,orderChart,project_plus]
    exact hX
  exact congrArg (fun y => ((k : ℝ) / (k : ℝ)^j)*y)
    (translate_jet (u := Energy.stride l n m s) (L := L) e q)

end MeshTiling

end KSVacuum.Haar.Forest.Rect.Mesh
