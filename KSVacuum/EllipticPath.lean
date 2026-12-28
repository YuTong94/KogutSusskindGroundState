import KSVacuum.EllipticInterior

/-!
# The interpolating potential and its exact spatial curl
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open scoped InnerProductSpace ComplexConjugate
open LinearMap
variable {k N : ℕ} [NeZero N] {q z : Triple} {c p t τ : ℝ} {D : ℂ}
variable {P Q U V : Slice N} {i : Fin 3}

theorem apply_deriv {E G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ E]
    (A : E →ₗ[ℂ] G) {u : ℝ → E} {u' : E} (h : HasDerivAt u u' t) :
    HasDerivAt (fun s => A (u s)) (A u') t :=
  (A.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt _ h

theorem radial_deriv {F : ℝ → ℝ → ℝ} {G : ℝ → ℝ}
    (h : ∀ p, HasDerivAt (fun s => F s p) (G p) t) (k : ℕ) (v : Nodes N) :
    HasDerivAt (fun s => radial k N (F s) v) (radial k N G v) t := by
  let f := fun (a : ℝ → ℝ) (i j : ZMod N) => (a (fineWave k i j):ℂ) * freq N v i j
  have d : HasDerivAt (fun s => f (F s)) (f G) t := by
    refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => ?_
    exact (h (fineWave k i j)).ofReal_comp.mul_const (freq N v i j)
  exact apply_deriv (freq N).symm.toLinearMap d

def correction (k : ℕ) (c t : ℝ) (Q U : Slice N) :=
  radial k N (slopeBridge c (1-t)) (magneticCurl k N Q.field) +
  radial k N (slopeBridge c t) (magneticCurl k N U.field)

/-- The first two components interpolate the spatial potential. The temporal sum
used on this whole slab is the third component at its left endpoint. -/
def path (k : ℕ) (c t : ℝ) (Q U : Slice N) :=
  ((1-t:ℝ):ℂ) • Q.field + (t:ℂ) • U.field -
    adjoint (magneticCurl k N) (correction k c t Q U)

def drift (k : ℕ) (c t : ℝ) (Q U : Slice N) :=
  U.field - Q.field + adjoint (magneticCurl k N)
    (radial k N (slopeJet c t) (magneticCurl k N U.field) -
      radial k N (slopeJet c (1-t)) (magneticCurl k N Q.field))

theorem path_zero (k : ℕ) (c : ℝ) (Q U : Slice N) : path k c 0 Q U = Q.field := by
  simp [path,correction,funext (slopeBridge_start c),funext (slopeBridge_end c),radial_zero]

theorem path_one (k : ℕ) (c : ℝ) (Q U : Slice N) : path k c 1 Q U = U.field := by
  simp [path,correction,funext (slopeBridge_start c),funext (slopeBridge_end c),radial_zero]

theorem path_curl (k : ℕ) (c t : ℝ) (Q U : Slice N) :
    magneticCurl k N (path k c t Q U) = magnetic k c t Q U := by
  rw [path,map_sub,curl_rotate]
  apply (freq N).injective
  funext a b
  simp only [magnetic,joinTrace,correction,map_add,map_sub,map_smul,Pi.add_apply,Pi.sub_apply,
    Pi.smul_apply,smul_eq_mul,radial_freq,Complex.ofReal_pow]
  have u (s : ℝ) : (fineWave k a b:ℂ)^2 * (slopeBridge c s (fineWave k a b):ℂ) =
      (s:ℂ) - (bridge s (c*fineWave k a b):ℂ) := by exact_mod_cast bridge_all_identity c s _
  linear_combination -freq N (magneticCurl k N Q.field) a b * u (1-t) -
    freq N (magneticCurl k N U.field) a b * u t

end KSVacuum.Uneven.Slab.Elliptic
