import KSVacuum.MicroLocalCoherent

/-!
# Uniform comparison of every finite list of transport coefficients across all periods
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice

open scoped Quaternion RealInnerProductSpace
open Physical Physical.PW.Micro Physical.MicroEuler
open Atlas
variable {N M T : ℕ} [NeZero N] [NeZero M]
  {r S δ c : ℝ} {U V : Edge N M T → GroupQ}
variable {n m l : ℕ} [NeZero n] [NeZero m] {h : ParentTiling n m l N M T}
open Locality Finset
variable {x : Input n m} {a : SpatialSite N M} {j : ℕ} {k z p q C D : ℝ}
  {f g : Source n m} {F G : Source N M}

theorem all_orders (i : ℕ) (b : Level k) (v : Level p) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), AllOrders r k p i := by
  induction i generalizing k p with
  | zero =>
    obtain ⟨z,hz,kz⟩ := b.larger
    obtain ⟨u,hu,zu⟩ := hz.larger
    obtain ⟨w,hw,uw⟩ := hu.larger
    obtain ⟨g,hg,wg⟩ := hw.larger
    filter_upwards [zero_decomposition b v,room_later b v kz zu uw] with r t d
    obtain ⟨B,m⟩ := t
    let D := chargeInitial r z u w p (chargeFirst r w g)
    refine ⟨max B D,?_⟩
    intro i hi
    rw [Nat.eq_zero_of_le_zero hi]
    apply cohere m v D
    intro n m l N M T _ _ _ _ h j fit e
    rw [edgeCoeff,edgeCoeff]
    exact Parallel.initial d (parallel_first (h := h) d.small hw hg wg v.faster_level.pos d.fast fit e)
  | succ i ih =>
    obtain ⟨z,hz,kz⟩ := b.larger
    obtain ⟨u,hu,zu⟩ := hz.larger
    obtain ⟨w,hw,uw⟩ := hu.larger
    obtain ⟨g,hg,wg⟩ := hw.larger
    obtain ⟨y,hy,gy⟩ := hg.larger
    filter_upwards [ih b v,ih hy v.faster_level.faster_level,uniform_rows (i+1) b v,
      room_later b v kz zu uw] with r t a d s
    obtain ⟨A,f⟩ := a
    obtain ⟨B,m⟩ := d
    let D := chargeNext r u w p (chargeRow r w g (chargeSum r g y (faster p) A) i) i
    apply t.more v (D := max B D)
    apply cohere (m _ le_rfl) v D
    intro n m l N M T _ _ _ _ h j fit e
    rw [edgeCoeff,edgeCoeff]
    exact Parallel.next s (parallel_row s.small hw hg wg gy v.faster_level fit
      (fun a ha => (f a ha).one) (fun a ha => (f a ha).two h fit) e) i

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
