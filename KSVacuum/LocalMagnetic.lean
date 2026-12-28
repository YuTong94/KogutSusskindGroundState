import KSVacuum.LocalElectric

/-!
# The magnetic terms on the full cutoff

Each plaquette, including those crossing a periodic boundary,
acts on at most four link registers.
-/

noncomputable section
open MeasureTheory Finset
open scoped InnerProductSpace ComplexConjugate Quaternion
namespace KSVacuum.Physical.Tensor
open Haar Poly Axis

variable {N n : ℕ} (hn : 0 < N) (v : Sites N)

def sides : Finset (Edge N) :=
  let z := liftSite v
  {(lattice hn z,x),(lattice hn (move z x 1),y),
    (lattice hn z,y),(lattice hn (move z y 1),x)}

theorem sides_size : (sides hn v).card ≤ 4 := by
  apply (card_insert_le _ _).trans (Nat.succ_le_succ _)
  apply (card_insert_le _ _).trans (Nat.succ_le_succ _)
  apply (card_insert_le _ _).trans (Nat.succ_le_succ _)
  exact (card_singleton _).le

def plaquetteFactor : Multiplier (Config N) (8*(N:ℝ)^2) where
  f U := 2*(N:ℝ)^2 * ‖plaquette (field hn U) (liftSite v)-1‖^2
  measurable := by
    have h : Measurable fun U => plaquette (field hn U) (liftSite v) :=
      (((random hn) _ _).mul ((random hn) _ _)).mul
        ((continuous_star : Continuous (star : ℍ → ℍ)).measurable.comp
          (((random hn) _ _).mul ((random hn) _ _)))
    exact ((h.sub_const 1).norm.pow_const 2).const_mul _
  bound U := by
    rw [abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left
      (sq_dist_one_le (plaquette_unitary (unitary hn U) (liftSite v)).le)
      (show 0 ≤ 2*(N:ℝ)^2 by positivity)).trans_eq (by ring)

theorem support : Depends (sides hn v) (fun U => ((plaquetteFactor hn v).f U : ℂ)) := by
  intro U V h
  have e (z : Site) (i : Axis) (k : (lattice hn z,i) ∈ sides hn v) :
      field hn U z i = field hn V z i := by rw [field,field,h _ k]
  simp only [plaquetteFactor,plaquette]
  rw [e _ x (by simp [sides]),e _ y (by simp [sides]),
      e _ y (by simp [sides]),e _ x (by simp [sides])]

theorem magnetic_sum (w : Hilbert N) :
    magneticOp hn w = ∑ v, (plaquetteFactor hn v).op (law N) w := by
  apply Lp.ext
  have h : ∀ᵐ U ∂law N, ∀ v, (plaquetteFactor hn v).op (law N) w U =
      ((plaquetteFactor hn v).f U : ℂ) * w U :=
    Filter.eventually_all.mpr fun v => (plaquetteFactor hn v).value w
  have g : ⇑(magneticOp hn w) =ᵐ[law N] fun U => (mag hn U:ℂ)*w U :=
    Multiplier.value (⟨mag hn,mag_measurable hn,fun U =>
      (abs_of_nonneg (mag_bounds hn U).1).le.trans (mag_bounds hn U).2⟩ :
        Multiplier (Config N) (8*(N:ℝ)^4)) w
  filter_upwards [g,h,Lp.coeFn_finsetSum univ
    (fun v => (plaquetteFactor hn v).op (law N) w)] with U a b c
  rw [a,c,Finset.sum_apply,mag,magnetic_eq N (unitary hn U),mul_sum,Complex.ofReal_sum,sum_mul]
  exact sum_congr rfl fun i _ => (b i).symm

def magneticEntry (i j : Multi N n) :=
  ⟪(state hn i).val,(plaquetteFactor hn v).op (law N) (state hn j).val⟫_ℂ

theorem magnetic_formula (i j : Multi N n) :
    magneticEntry hn v i j = integrated (fun U => ((plaquetteFactor hn v).f U : ℂ))
      (fun _ k l q => phi l q * conj (phi k q)) i j := by
  change ⟪wave N (psi i),(plaquetteFactor hn v).act (wave N (psi j))⟫_ℂ = _
  rw [L2.inner_def,integrated]
  apply integral_congr_ae
  filter_upwards [(plaquetteFactor hn v).value (wave N (psi j)),
    wave_value (psi i),wave_value (psi j)] with U e a b
  rw [e,a,b,RCLike.inner_apply,psi_apply,psi_apply,map_prod,mul_assoc,← prod_mul_distrib]

theorem magnetic_local (n : ℕ) : Local (sides hn v) (magneticEntry (n := n) hn v) := by
  change Local _ (fun i j : Multi N n => magneticEntry hn v i j)
  simp_rw [magnetic_formula]
  exact integrated_local _ _ _ (support hn v) (fun _ _ _ _ _ => rfl)

theorem magnetic_entry_bound (i j : Multi N n) : ‖magneticEntry hn v i j‖ ≤ 8*(N:ℝ)^2 := by
  have h (k : Multi N n) : ‖(state hn k).val‖ = 1 := state_norm hn k
  unfold magneticEntry
  apply (norm_inner_le_norm _ _).trans
  rw [h,one_mul]
  exact ((plaquetteFactor hn v).bounded (state hn j).val).trans_eq (by rw [h,mul_one])

end KSVacuum.Physical.Tensor
