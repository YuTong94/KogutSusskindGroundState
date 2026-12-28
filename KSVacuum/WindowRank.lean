import KSVacuum.WindowShift
import KSVacuum.RowRank
import KSVacuum.Transverse
import KSVacuum.LinkDirections

/-!
# The rank cost of observing low frequencies in a square window

Quaternions have real dimension four. Counting all four coordinates
gives an upper bound also on the angular subspace.
-/

noncomputable section
open scoped Quaternion
open Finset
namespace KSVacuum.Oscillator
open Axis Hodge

variable {N d : ℕ}

def cover (hn : 0 < N) : LinkSpace N →ₗ[ℝ] Links where
  toFun A := onCover hn (fun v i => A (i,v))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem cover_periodic (hn : 0 < N) (A : LinkSpace N) : Periodic N (cover hn A) :=
  onCover_periodic hn (fun v i => A (i,v))

theorem sample_cover (hn : 0 < N) (A : LinkSpace N) :
    sampleSpace N (cover hn A) = A := by
  ext1 ⟨i,v⟩
  change A (i,residue hn v.1.val, residue hn v.2.val) = A (i,v)
  rw [residue_nat,residue_nat]

theorem cover_sample (hn : 0 < N) {A : Links} (hA : Periodic N A) :
    cover hn (sampleSpace N A) = A :=
  funext (fun v => hA.restrict hn v)

def windowMap (hn : 0 < N) (d : ℕ) (v : Site) (i : Axis) : LinkSpace N →ₗ[ℝ] ℍ where
  toFun A := window d (component (cover hn A) i) v
  map_add' A B := by simp only [map_add,window,component,Pi.add_apply,avg_add]
  map_smul' c A := by
    simp only [map_smul, window, component, Pi.smul_apply, RingHom.id_apply, avg,
      ← Finset.smul_sum]
    exact smul_comm _ _ _

theorem subgrid (hd : d ≤ N) {g : Site → ℝ} (hg : ∀ u, 0 ≤ g u) :
    siteSum d g ≤ siteSum N g := by
  let e : Sites d → Sites N := Prod.map (Fin.castLE hd) (Fin.castLE hd)
  have he : Function.Injective e := (Fin.castLE_injective hd).prodMap (Fin.castLE_injective hd)
  have h := sum_le_sum_of_subset_of_nonneg (f := fun p : Sites N => g (liftSite p))
    (subset_univ (univ.image e)) (fun _ _ _ => hg _)
  rw [sum_image he.injOn] at h
  exact h

theorem window_bound (hn : 0 < N) (hd : 0 < d) (h : d ≤ N) (v : Site) (i : Axis)
    (A : LinkSpace N) :
    (d:ℝ)^2 * ‖windowMap hn d v i A‖^2 ≤ 1 * ‖A‖^2 := by
  have : NeZero d := ⟨hd.ne'⟩
  let f := component (cover hn A) i
  have e : Periodic N (fun u => ‖f u‖^2) := by
    intro u j
    simp only [f,periodic_component (cover_periodic hn A) i u j]
  have k := avg_energy (fun p : Sites d => f (v+liftSite p))
  rw [show (Fintype.card (Sites d) : ℝ) = (d:ℝ)^2 by simp [Sites,sq]] at k
  apply k.trans
  have he : siteSum N (fun u => ‖f (v+u)‖^2) = mass N f := by
    simp_rw [add_comm v]
    exact e.sum_translate hn v
  apply (subgrid h (g := fun u => ‖f (v+u)‖^2) (fun _ => sq_nonneg _)).trans
  rw [he,one_mul,← sample_cover hn A,sample_norm]
  cases i
  · exact le_add_of_nonneg_right (mass_nonneg _ _)
  · exact le_add_of_nonneg_left (mass_nonneg _ _)

variable {ι : Type*} [Fintype ι] {A : ι → Links}

theorem window_rank (hn : 0 < N) (hd : 0 < d) (h : d ≤ N)
    (hp : ∀ j, Periodic N (A j)) (ho : Orthonormal ℝ (fun j => sampleSpace N (A j)))
    (v : Site) (i : Axis) :
    (d:ℝ)^2 * (∑ j, ‖window d (component (A j) i) v‖^2) ≤ 4 := by
  have e := rank_energy ho (windowMap hn d v i) (sq_nonneg _) zero_le_one
    (window_bound hn hd h v i)
  have he (j : ι) : windowMap hn d v i (sampleSpace N (A j)) =
      window d (component (A j) i) v := by
    change window d (component (cover hn _) _) _ = _
    rw [cover_sample hn (hp j)]
  simpa only [he, Quaternion.finrank_eq_four, Nat.cast_ofNat, mul_one] using e

theorem window_sum (hn : 0 < N) (hd : 0 < d) (h : d ≤ N)
    (hp : ∀ j, Periodic N (A j)) (ho : Orthonormal ℝ (fun j => sampleSpace N (A j))) (i : Axis) :
    (d:ℝ)^2 * (∑ j, mass N (window d (component (A j) i))) ≤ 4*(N:ℝ)^2 := by
  simp only [mass,siteSum]
  rw [sum_comm,mul_sum]
  have e := sum_le_sum (s := univ) (fun v : Sites N => fun _ =>
    window_rank hn hd h hp ho (liftSite v) i)
  simpa [Sites,sq,mul_comm,mul_assoc] using e

end KSVacuum.Oscillator
