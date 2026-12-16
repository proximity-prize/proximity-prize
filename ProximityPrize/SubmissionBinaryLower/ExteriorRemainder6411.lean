import ProximityPrize.SubmissionBinaryLower.MixedGradedPricedCapture6407
import Mathlib.Algebra.Polynomial.RingDivision
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407MixedGradedShear
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem
open scoped Classical BigOperators
set_option autoImplicit false
variable {K : Type} [Field K] [CharP K 2]
variable {w W s q T : ℕ}

abbrev ExteriorTests (b J s cap deg : ℕ) :=
  Σ h : Fin b, Fin (J+3*s+4*h.val+1) × Fin (cap+1) × Fin deg

noncomputable def nativeResMap6411 (F : ContactPoly (Polynomial K)) :
    Global K w W s q T →ₗ[K] BiPoly (Polynomial K) where
  toFun u := resultant F (source q T u) 1 s
  map_add' u v := by
    simp only [source_add,resultant_deg1_char2,coeff_add,add_mul,Finset.sum_add_distrib]
  map_smul' c u := by
    rw [source_smul]
    simp only [resultant_deg1_char2,cC,coeff_C_mul,mul_assoc,←Finset.mul_sum]
    rw [Algebra.smul_def]; rfl

noncomputable def exteriorTests6411 (F : ContactPoly (Polynomial K)) (rho : K[X]) (b J cap : ℕ) :
    Global K w W s q T →ₗ[K] (ExteriorTests b J s cap rho.natDegree → K) :=
  LinearMap.pi fun ⟨h,j,l,i⟩ =>
    (lcoeff K i.val).comp ((modByMonicHom rho).comp ((hasseDeriv (2*h.val)).comp
      (((lcoeff (Polynomial K) l.val).restrictScalars K).comp (Polynomial.Bivariate.swap.toLinearMap.comp
        (((lcoeff (Polynomial (Polynomial K)) j.val).restrictScalars K).comp (nativeResMap6411 F))))))

theorem exteriorTests_dvd6411 (F : ContactPoly (Polynomial K)) (rho : K[X]) (hm : rho.Monic)
    (b J cap : ℕ) (u : Global K w W s q T) (hu : exteriorTests6411 F rho b J cap u=0)
    {h j l : ℕ} (hh : h<b) (hj : j≤J+3*s+4*h) (hl : l≤cap) :
    rho ∣ hasseDeriv (2*h) ((Polynomial.Bivariate.swap ((resultant F (source q T u) 1 s).coeff j)).coeff l) := by
  by_cases one : rho=1
  · rw [one]; exact one_dvd _
  apply (modByMonic_eq_zero_iff_dvd hm).mp
  ext i
  rw [coeff_zero]
  by_cases hi : i<rho.natDegree
  · exact congrFun hu ⟨⟨h,hh⟩,⟨j,Nat.lt_succ_of_le hj⟩,⟨l,by omega⟩,⟨i,hi⟩⟩
  · exact coeff_eq_zero_of_natDegree_lt ((natDegree_modByMonic_lt _ hm one).trans_le (by omega))

theorem exteriorTests_root6411 {L : Type*} [Field L] (e : K →+* L)
    (F : ContactPoly (Polynomial K)) (rho : K[X]) (hm : rho.Monic) (b J cap : ℕ)
    (u : Global K w W s q T) (hu : exteriorTests6411 F rho b J cap u=0)
    {h j l : ℕ} (hh : h<b) (hj : j≤J+3*s+4*h) (hl : l≤cap)
    {x : L} (hx : (rho.map e).eval x=0) :
    (taylor x ((((Polynomial.Bivariate.swap ((resultant F (source q T u) 1 s).coeff j)).coeff l)).map e)).coeff (2*h)=0 := by
  obtain ⟨v,hv⟩ := exteriorTests_dvd6411 F rho hm b J cap u hu hh hj hl
  rw [taylor_coeff,hasseDeriv_map,hv,Polynomial.map_mul,eval_mul,hx,zero_mul]

theorem exteriorTests_card6411 (b J s cap deg : ℕ) :
    Fintype.card (ExteriorTests b J s cap deg) =
    (∑ h : Fin b, (J+3*s+4*h.val+1))*(cap+1)*deg := by
  simp only [ExteriorTests,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin]
  simp only [Finset.sum_mul,Nat.mul_assoc]

#print axioms exteriorTests_root6411
end ProximityPrize.SubmissionBinaryLower.B6407MixedGradedShear
