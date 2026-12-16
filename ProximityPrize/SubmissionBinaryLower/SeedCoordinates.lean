import ProximityPrize.SubmissionBinaryLower.B6401ResLineOrd
import ProximityPrize.SubmissionBinaryLower.GroupOfPrimaryContact
import Mathlib.RingTheory.Polynomial.Basic
set_option Elab.async false

-- merged module Cofactor
section Merged_Cofactor
set_option Elab.async false

/-! Removing true polynomial multiples in the original seed.
The clearing-denominators construction follows PR 694's irreducibility proof. -/
namespace ProximityPrize.SubmissionBinaryLower.B6402Cofactor
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402MixedDegree
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1600000
variable {Fld : Type*} [Field Fld]

theorem clear_seed_denominators (R : ContactPoly (RatFunc Fld)) :
    ∃ d : Polynomial Fld, ∃ H : ContactPoly (Polynomial Fld), d ≠ 0 ∧
      cC (algebraMap (Polynomial Fld) (RatFunc Fld) d) * R = liftCRat H := by
  classical
  let alg : Polynomial Fld →+* RatFunc Fld := algebraMap (Polynomial Fld) (RatFunc Fld)
  have halg_inj : Function.Injective alg := IsFractionRing.injective (Polynomial Fld) (RatFunc Fld)
  have clearAll : ∀ R : ContactPoly (RatFunc Fld),
      ∃ (d : Polynomial Fld) (R' : ContactPoly (Polynomial Fld)), d ≠ 0 ∧ cC (alg d) * R = liftCRat R' := by
    intro R
    let coords : Finset (ℕ × ℕ × ℕ) :=
      R.support.biUnion fun k => (R.coeff k).support.biUnion fun j =>
        ((R.coeff k).coeff j).support.image fun i => (k, j, i)
    have hsurj : ∀ c : ℕ × ℕ × ℕ, ∃ (n d : Polynomial Fld), d ≠ 0 ∧
        alg d * (((R.coeff c.1).coeff c.2.1).coeff c.2.2) = alg n := fun c => by
      obtain ⟨⟨n, d⟩, hd⟩ := IsLocalization.surj (nonZeroDivisors (Polynomial Fld)) (((R.coeff c.1).coeff c.2.1).coeff c.2.2)
      exact ⟨n, d, nonZeroDivisors.ne_zero d.2, by simpa [mul_comm] using hd⟩
    choose nC dC hdC_ne hndC using hsurj
    let d : Polynomial Fld := ∏ c ∈ coords, dC c
    have hd_ne : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun c _ => hdC_ne c
    have hnum : ∀ k j i, ∃ p : Polynomial Fld, alg d * (((R.coeff k).coeff j).coeff i) = alg p := by
      intro k j i
      by_cases hnz : ((R.coeff k).coeff j).coeff i = 0
      · exact ⟨0, by simp [hnz]⟩
      · have hmem : (k, j, i) ∈ coords := by
          simp only [coords, Finset.mem_biUnion, Finset.mem_image, Polynomial.mem_support_iff, Prod.mk.injEq]
          exact ⟨k, fun h => hnz (by simp [h]), j, fun h => hnz (by simp [h]), i, hnz, rfl, rfl, rfl⟩
        refine ⟨(∏ c ∈ coords.erase (k, j, i), dC c) * nC (k, j, i), ?_⟩
        have hd_eq : d = (∏ c ∈ coords.erase (k, j, i), dC c) * dC (k, j, i) :=
          (Finset.mul_prod_erase coords dC hmem).symm.trans (mul_comm _ _)
        rw [hd_eq, map_mul, map_mul, mul_assoc, hndC (k, j, i)]
    choose pC hpC using hnum
    let R' : ContactPoly (Polynomial Fld) :=
      ∑ k ∈ R.support, Polynomial.monomial k (∑ j ∈ (R.coeff k).support,
        Polynomial.monomial j (∑ i ∈ ((R.coeff k).coeff j).support, Polynomial.monomial i (pC k j i)))
    refine ⟨d, R', hd_ne, ?_⟩
    apply Polynomial.ext; intro k; apply Polynomial.ext; intro j; apply Polynomial.ext; intro i
    have hL : (((cC (alg d) * R).coeff k).coeff j).coeff i = alg d * (((R.coeff k).coeff j).coeff i) := by
      unfold cC; simp [Polynomial.coeff_C_mul]
    rw [hL, hpC k j i]
    have hR : (((liftCRat R').coeff k).coeff j).coeff i = alg (((R'.coeff k).coeff j).coeff i) := by
      dsimp only [alg]; simp [liftCRat, liftBiRat]
    rw [hR]; congr 1
    dsimp only [R']; rw [finset_sum_coeff]
    by_cases hk : k ∈ R.support
    · rw [Finset.sum_eq_single k]
      · rw [Polynomial.coeff_monomial_same, finset_sum_coeff]
        by_cases hj : j ∈ (R.coeff k).support
        · rw [Finset.sum_eq_single j]
          · rw [Polynomial.coeff_monomial_same, finset_sum_coeff]
            by_cases hi : i ∈ ((R.coeff k).coeff j).support
            · rw [Finset.sum_eq_single i]
              · rw [Polynomial.coeff_monomial_same]
              · intro i' _ hne; simp [Polynomial.coeff_monomial, hne]
              · intro h; exact absurd hi h
            · rw [Finset.sum_eq_zero]
              · apply halg_inj; rw [← hpC, map_zero, not_not.mp (Polynomial.mem_support_iff.not.mp hi), mul_zero]
              · intro i' hi'; simp [Polynomial.coeff_monomial, show i' ≠ i from fun h => hi (h ▸ hi')]
          · intro j' _ hne; simp [Polynomial.coeff_monomial, hne]
          · intro h; exact absurd hj h
        · rw [Finset.sum_eq_zero]
          · rw [Polynomial.coeff_zero]; apply halg_inj
            rw [← hpC, map_zero, not_not.mp (Polynomial.mem_support_iff.not.mp hj), Polynomial.coeff_zero, mul_zero]
          · intro j' hj'; simp [Polynomial.coeff_monomial, show j' ≠ j from fun h => hj (h ▸ hj')]
      · intro k' _ hne; simp [Polynomial.coeff_monomial, hne]
      · intro h; exact absurd hk h
    · rw [Finset.sum_eq_zero]
      · rw [Polynomial.coeff_zero, Polynomial.coeff_zero]; apply halg_inj
        rw [← hpC, map_zero, not_not.mp (Polynomial.mem_support_iff.not.mp hk), Polynomial.coeff_zero, Polynomial.coeff_zero, mul_zero]
      · intro k' hk'; simp [Polynomial.coeff_monomial, show k' ≠ k from fun h => hk (h ▸ hk')]
  exact clearAll R

theorem true_polynomial_multiple {F G : ContactPoly (Polynomial Fld)} (hirr : Irreducible F)
    (hR : 0< F.natDegree) (hdiv : liftCRat F ∣ liftCRat G) : F ∣ G := by
  obtain ⟨C,hC⟩ := hdiv
  obtain ⟨d,H,hd,h⟩ := clear_seed_denominators C
  have hmap : liftCRat (cC d) = cC (algebraMap (Polynomial Fld) (RatFunc Fld) d) := by
    unfold liftCRat liftBiRat cC; simp [Polynomial.map_C]
  have he : cC d * G = F * H := by
    apply liftCRat_injective
    rw [map_mul,map_mul,hmap,hC,←h]; ring
  have hp : Prime F := UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr
  have no : ¬F ∣ cC d := by
    intro hh
    have hn : (cC d : ContactPoly (Polynomial Fld)) ≠ 0 := by
      unfold cC; exact C_ne_zero.mpr (C_ne_zero.mpr (C_ne_zero.mpr hd))
    have hl := natDegree_le_of_dvd hh hn
    simp [cC] at hl
    omega
  exact (hp.dvd_or_dvd (show F ∣ cC d*G from ⟨H,he⟩)).resolve_left no

/-- A multiple in the generic seed field consumes the seed degree of F
in the actual polynomial space used by the dimension argument. -/
theorem bounded_cofactor {F G : ContactPoly (Polynomial Fld)} (hirr : Irreducible F)
    (hR : 0< F.natDegree) (hn : G≠0) (dF : contactDeriv F=0) (dG : contactDeriv G=0)
    (q T w W s : ℕ) (hs : G.natDegree≤ s) (hw : wdeg w G≤ W) (hm : mixed q G≤ T)
    (hdiv : liftCRat F ∣ liftCRat G) :
    ∃ H, G=F*H ∧ contactDeriv H=0 ∧ H.natDegree≤ s-F.natDegree ∧
      wdeg w H≤ W-wdeg w F ∧ mixed q H≤ T-mixed q F := by
  obtain ⟨H,rfl⟩ := true_polynomial_multiple hirr hR hdiv
  have hH : H≠0 := right_ne_zero_of_mul hn
  rw [contactDeriv_mul,dF,zero_mul,zero_add] at dG
  rw [natDegree_mul hirr.ne_zero hH] at hs
  rw [wdeg_mul w hirr.ne_zero hH] at hw
  exact ⟨H,rfl,(mul_eq_zero.mp dG).resolve_left hirr.ne_zero,by omega,by omega,
    cofactor_cap q T hirr.ne_zero hH hm⟩

end ProximityPrize.SubmissionBinaryLower.B6402Cofactor

end Merged_Cofactor

-- merged module SeedCoordinates
section Merged_SeedCoordinates
set_option Elab.async false

/-! Finite seed coordinate spaces for the 6402 interpolation. The degreeLT
equivalence uses the coefficients of the actual polynomial in Z. -/
namespace ProximityPrize.SubmissionBinaryLower.B6402SeedCoordinates

open Polynomial B6401ContactKerD B6401QuotInterp B6402MixedDegree B6402Cofactor
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {K : Type*} [Field K]

abbrev Indices {ι : Type*} (width : ι → ℕ) := Σ i, Fin (width i)

noncomputable def decode {ι : Type*} (width : ι → ℕ) (u : Indices width → K) (i : ι) : K[X] :=
  ((degreeLTEquiv K (width i)).symm (fun j => u ⟨i,j⟩)).val

theorem decode_coeff {ι : Type*} (width : ι → ℕ) (u : Indices width → K) (i : ι) (j : Fin (width i)) :
    (decode width u i).coeff j = u ⟨i,j⟩ := by
  exact congrFun ((degreeLTEquiv K (width i)).apply_symm_apply (fun j => u ⟨i,j⟩)) j

theorem decode_add {ι : Type*} (width : ι → ℕ) (a b : Indices width → K) (i : ι) :
    decode width (a+b) i = decode width a i + decode width b i := by
  unfold decode
  let fa : Fin (width i) → K := fun j => a ⟨i,j⟩
  let fb : Fin (width i) → K := fun j => b ⟨i,j⟩
  change ((degreeLTEquiv K (width i)).symm (fa+fb)).val = _
  rw [map_add]; rfl

theorem decode_smul {ι : Type*} (width : ι → ℕ) (t : K) (a : Indices width → K) (i : ι) :
    decode width (t • a) i = C t * decode width a i := by
  unfold decode
  let fa : Fin (width i) → K := fun j => a ⟨i,j⟩
  change ((degreeLTEquiv K (width i)).symm (t • fa)).val = _
  rw [map_smul]; exact Polynomial.smul_eq_C_mul _

theorem decode_of_polynomials {ι : Type*} (width : ι → ℕ) (f : ι → K[X])
    (h : ∀ i, (f i).degree < (width i : WithBot ℕ)) (i : ι) :
    decode width (fun j => (f j.1).coeff j.2.val) i = f i := by
  let p : degreeLT K (width i) := ⟨f i,mem_degreeLT.mpr (h i)⟩
  exact congrArg Subtype.val ((degreeLTEquiv K (width i)).symm_apply_apply p)

def grade (e : ℕ × ℕ × ℕ × ℕ) := 2*e.2.2.1+e.2.1+e.1
def width {wY W s : ℕ} (q T : ℕ) (e : KerDIdx wY W s) := T+1-q*grade e.1

noncomputable def source {wY W s : ℕ} (q T : ℕ) (u : Indices (width (wY:=wY) (W:=W) (s:=s) q T) → K) :
    ContactPoly (Polynomial K) :=
  ∑ e : KerDIdx wY W s, cC (decode (width q T) u e)*kerDBasisPoly e.1

theorem decode_with_grade {ι : Type*} (weight : ι → ℕ) (T : ℕ)
    (u : Indices (fun i => T+1-weight i) → K) (i : ι)
    (hn : decode (fun i => T+1-weight i) u i ≠ 0) :
    (decode (fun i => T+1-weight i) u i).natDegree + weight i ≤ T := by
  let w (j:ι) := T+1-weight j
  have h : (decode w u i).degree < (w i : WithBot ℕ) :=
    mem_degreeLT.mp ((degreeLTEquiv K (w i)).symm (fun j => u ⟨i,j⟩)).property
  rw [degree_eq_natDegree hn] at h
  have hh := WithBot.coe_lt_coe.mp h
  dsimp [w] at hh; omega

noncomputable def coord {wY W s : ℕ} (p : ContactPoly (Polynomial K)) (e : KerDIdx wY W s) : K[X] :=
    (((p.coeff e.1.1).coeff (2*e.1.2.2.1+e.1.2.1)).coeff (2*e.1.2.2.2))

theorem coord_sum {wY W s : ℕ} (hw : 0< wY) (f : KerDIdx wY W s → K[X]) (e : KerDIdx wY W s) :
    coord (∑ a : KerDIdx wY W s, cC (f a)*kerDBasisPoly a.1) e=f e := by
  rcases e with ⟨⟨k,r,b,a⟩,he⟩
  have hr := ((mem_kerDIdxFinset_iff wY W s hw k r b a).mp he).1
  unfold coord
  rcases (show r=0 ∨ r=1 by omega) with rfl|rfl
  · simpa only [Nat.add_zero] using (show (((∑ e : KerDIdx wY W s, cC (f e)*kerDBasisPoly e.1).coeff k).coeff (2*b)).coeff (2*a) = f ⟨(k,0,b,a),he⟩ by
      rw [coeff_sum_kerDBasisPoly hw]; simp [he])
  · rw [coeff_sum_kerDBasisPoly hw]
    have h1 : (2*b+1)%2=1 := by omega
    have h2 : (2*a)%2=0 := by omega
    have h3 : (2*b+1)/2=b := by omega
    have h4 : 2*a/2=a := by omega
    simp [h1,h2,h3,h4,he]

theorem source_add {wY W s q T : ℕ} (a b : Indices (width (wY:=wY) (W:=W) (s:=s) q T) → K) :
    source q T (a+b)=source q T a + source q T b := by
  simp only [source,decode_add,cC,map_add,add_mul,Finset.sum_add_distrib]

theorem source_smul {wY W s q T : ℕ} (t : K)
    (a : Indices (width (wY:=wY) (W:=W) (s:=s) q T) → K) :
    source q T (t • a)=cC (C t)*source q T a := by
  simp only [source,decode_smul,cC,map_mul,mul_assoc,Finset.mul_sum]

theorem source_bounds [CharP K 2] {wY W s q T : ℕ} (hw : 0< wY)
    (a : Indices (width (wY:=wY) (W:=W) (s:=s) q T) → K) :
    contactDeriv (source q T a)=0 ∧ (source q T a).natDegree≤ s ∧ wdeg wY (source q T a)≤ W ∧
    mixed q (source q T a)≤ T := by
  have h1 : contactDeriv (source q T a)=0 ∧ (source q T a).natDegree≤ s ∧ wdeg wY (source q T a)≤ W := by
    apply (mem_kerD_iff_exists_unique_coords hw _).mpr
    refine ⟨decode (width q T) a,rfl,?_⟩
    intro f hf; funext i
    have he := congrArg (fun t => coord t i) hf
    simpa only [source,coord_sum hw] using he.symm
  refine ⟨h1.1,h1.2.1,h1.2.2,?_⟩
  apply sum_bound hw
  intro e hn
  exact decode_with_grade (fun v : KerDIdx wY W s => q*grade v.1) T a e hn

theorem source_spans [CharP K 2] {wY W s q T : ℕ} (hw : 0< wY) (p : ContactPoly (Polynomial K))
    (hf : contactDeriv p=0) (hs : p.natDegree≤ s) (hW : wdeg wY p≤ W) (hm : mixed q p≤ T) :
    ∃ u : Indices (width (wY:=wY) (W:=W) (s:=s) q T) → K, source q T u=p := by
  obtain ⟨f,he,_⟩ := (mem_kerD_iff_exists_unique_coords hw p).mp ⟨hf,hs,hW⟩
  have hfc := coordinate_bound hw f (he ▸ hm)
  have hdeg (i : KerDIdx wY W s) : (f i).degree < (width q T i : WithBot ℕ) := by
    by_cases hz : f i=0
    · simp [hz]
    · rw [degree_eq_natDegree hz]
      have hi:=hfc i hz
      have bound : (f i).natDegree < width q T i := by unfold width grade; omega
      exact_mod_cast bound
  refine ⟨fun i => (f i.1).coeff i.2.val,?_⟩
  unfold source
  simp_rw [decode_of_polynomials (width q T) f hdeg]
  exact he.symm

end ProximityPrize.SubmissionBinaryLower.B6402SeedCoordinates

end Merged_SeedCoordinates
