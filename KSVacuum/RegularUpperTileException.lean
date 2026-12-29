import KSVacuum.RegularUpperTileGroup
import KSVacuum.RegularUpperTileEmbedded

/-!
# Chessboard with one arbitrary earlier tile and eight current failures in every other block
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

namespace MicroSlice.Tile.Local

variable {A B C a b c k N M T n m l : ℕ}

variable {X : Cut N (2*(2*m)) (fun _ => a)} {Y : Cut M (2*(2*n)) (fun _ => b)}
  {S : Cut T (2*(2*l)) (fun _ => c)}
  {E : Cut N (2*m) (fun _ => doubled a)} {F : Cut M (2*n) (fun _ => doubled b)}
  {G : Cut T (2*l) (fun _ => doubled c)} {r s t : Bool}
  (p : Packed X E r) (q : Packed Y F s) (h : Packed S G t) (D : Set (Tile a b c))

variable [NeZero N] [NeZero M] [NeZero T] [NeZero m] [NeZero n] [NeZero l]
  {d σ : ℝ} (hd : 0 < d) (hσ : 0 < σ) (sm : 36*(d*σ) ≤ 1)
  (e : MeasurableSet D) (v : Board m n l)

include p q h hd hσ sm e

theorem exceptional_bound {K : Set (Tile (doubled a) (doubled b) (doubled c))}
    (mk : MeasurableSet K) {A₀ : Set (Edge N M T → GroupQ)}
    (test : ∀ U ∈ A₀, read (E.point v.1) (F.point v.2.1) (G.point v.2.2) U ∈ K) :
    let ν := sampleLaw N M T d σ
    ν.real (repeatedEvent X Y S D ∩ A₀) ≤
      (ν.real (repeatedEvent X Y S D)) ^ (1 - 1/(Fintype.card (Board m n l):ℝ)) *
        (ν.real (repeatedEvent E F G K)) ^ (1/(Fintype.card (Board m n l):ℝ)) := by
  let ν := sampleLaw N M T d σ
  have : IsProbabilityMeasure ν := sample_probability hd hσ sm
  let f := fun i : Board m n l => if i = v then K else eight D r s t
  have a : repeatedEvent X Y S D ∩ A₀ ⊆ occurs E.point F.point G.point f := by
    rintro U ⟨u,w⟩ i
    by_cases j : i = v
    · subst i
      simpa only [f,ite_eq_left rfl] using test U w
    simpa only [f,ite_eq_right j] using eight_hold p q h D u i
  have b (i) : MeasurableSet (f i) := by
    unfold f
    split
    · exact mk
    exact eight_measurable D r s t e
  have c (i) (u : i ≠ v) :
      ν.real (repeatedEvent E F G (f i)) ≤ ν.real (repeatedEvent X Y S D) := by
    rw [show f i = _ from ite_eq_right u,repeated_eight p q h]
  have M := exceptional E F G hd hσ sm b v measureReal_nonneg c
  rw [show f v = K from ite_eq_left rfl] at M
  exact (measureReal_mono (μ := ν) a).trans M

end MicroSlice.Tile.Local

end KSVacuum.Haar.Forest.Rect.Mesh
