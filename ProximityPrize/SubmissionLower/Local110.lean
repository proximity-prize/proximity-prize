import ProximityPrize.SubmissionLower.Extract110
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000
set_option maxSynthPendingDepth 24
namespace Oct86.Physical110
noncomputable section
open Finset Polynomial
open K1 (I)
open K1_14 (L FX Jet Seeds Shape)
open K1_14_1
open Research6966
open Research6966.PhysicalPrimitiveCoeffs (phys)
open scoped Polynomial
local notation (priority := high) "X" => Polynomial.X
def side (u : Fin 2 → L) : SeedPoly →+* SeedPoly := MvPolynomial.C.comp (MvPolynomial.eval u)
theorem sideShift (x : L) (u : Fin 2 → L) :
    (mapRingHom (side u)).comp (shift x) =
    (shift x).comp (phys.comp (mapRingHom (MvPolynomial.eval u))) := by
  apply Polynomial.ringHom_ext
  · intro a
    simp [phys,shift,side]
  · simp [phys,shift,side]

theorem top_const {P : Source}
    (bd : ∀ j i : ℕ, P.natDegree < i+j → (P.coeff j).coeff i = 0) :
    P.coeff P.natDegree = C ((P.coeff P.natDegree).coeff 0) := by
  ext i
  by_cases h : i = 0
  · simp [h]
  · rw [bd P.natDegree i (by omega), coeff_C, ite_eq_right h]

theorem chooseSeed {P : Source} (ne : P ≠ 0)
    (bd : ∀ j i : ℕ, P.natDegree < i+j → (P.coeff j).coeff i = 0) :
    ∃ u : Fin 2 → L, ((P.coeff P.natDegree).coeff 0).map (MvPolynomial.eval u) ≠ 0 := by
  by_contra! h
  have zero : (P.coeff P.natDegree).coeff 0 = 0 := by
    apply Polynomial.ext
    intro a
    apply MvPolynomial.funext
    intro u
    simpa only [coeff_map,coeff_zero,map_zero] using congrArg (fun q : L[X] => q.coeff a) (h u)
  have nz : P.coeff P.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr ne
  exact nz (by rw [top_const bd, zero, map_zero])

theorem order_top {P : Source}
    (bd : ∀ j i : ℕ, P.natDegree < i+j → (P.coeff j).coeff i = 0)
    (u : Fin 2 → L) (x r : L) (k : ℕ)
    (low : ∀ j b a : ℕ, a+2*b < k →
      (((atPhysical x r P).coeff j).coeff b).coeff a = 0) :
    (X : S)^((k+1)/2) ∣
      shift x (phys (((P.coeff P.natDegree).coeff 0).map (MvPolynomial.eval u))) := by
  have h := project_dvd k (atPhysical x r P) low
  change _ ∣ (project.comp (atPhysical x r).toRingHom) P at h
  rw [proj_id,←map_pow] at h
  have v := (C_dvd_iff_dvd_coeff _ _).mp h P.natDegree
  rw [atFixed,coe_mapRingHom,coeff_map,top_const bd,coe_eval₂RingHom,eval₂_C] at v
  have w := map_dvd (mapRingHom (side u)) v
  rw [map_pow,show mapRingHom (side u) (X : S) = X by simp,
    ← RingHom.comp_apply,sideShift] at w
  exact w

theorem pow_split {R : Type*} [CommRing R] [IsDomain R]
    {p a b : R} (hp : Prime p) {m : ℕ} (dv : p^m ∣ a*b) :
    ∃ k l : ℕ, k+l=m ∧ p^k ∣ a ∧ p^l ∣ b := by
  induction m generalizing a b with
  | zero => exact ⟨0,0,rfl,by simp,by simp⟩
  | succ m ih =>
    have dd := dvd_trans (dvd_pow_self p (Nat.succ_ne_zero m)) dv
    rw [pow_succ'] at dv
    rcases hp.dvd_or_dvd dd with h|h
    · obtain ⟨a,rfl⟩ := h
      rw [mul_assoc] at dv
      obtain ⟨k,l,eq,ha,hb⟩ := ih ((mul_dvd_mul_iff_left hp.ne_zero).mp dv)
      exact ⟨k+1,l,by omega,by rw [pow_succ'];exact mul_dvd_mul_left _ ha,hb⟩
    · obtain ⟨b,rfl⟩ := h
      rw [mul_left_comm] at dv
      obtain ⟨k,l,eq,ha,hb⟩ := ih ((mul_dvd_mul_iff_left hp.ne_zero).mp dv)
      exact ⟨k,l+1,by omega,ha,by rw [pow_succ'];exact mul_dvd_mul_left _ hb⟩

end
end Oct86.Physical110

