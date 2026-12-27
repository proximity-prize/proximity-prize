import ProximityPrize.SubmissionBinaryLower.GroupOfCubicCaseS36410
import ProximityPrize.SubmissionBinaryLower.GroupOfGradedTailInterpolation6407
set_option Elab.async false

set_option linter.all false
section UnitGroupOfBetaKernelGroupedTail
section
namespace ProximityPrize.SubmissionBinaryLower.B6410FactorCases
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6401Main
open B6401Params
open B6410CubicCase
open B6401FactorBound B6401ListAndMCA B6401ResultantOrd B6401SmallAlg B6401Table4Common
open P64Cofactor BCHKSSubstitutionVanish
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
set_option maxHeartbeats 2000000
local notation (priority := high) "X" => Polynomial.X
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
local notation "Poly" => ContactPoly (Polynomial Fld)
lemma card_le_of_contactDeriv_ne_zero
  (u₀ u₁:Idx→Fld) {q₀:ℕ} (hq₀:q₀=1∨q₀=2)
  {F:ContactPoly (Polynomial Fld)} (hirr:Irreducible F) (hFdeg:F.natDegree=1)
  (hWF:wdeg wY F≤10346146) (hDZ: ∀ k j i,(((F.coeff k).coeff j).coeff i).natDegree≤468)
  (hDne:contactDeriv F≠0)
  (S:Finset Fld) (P:Fld→Polynomial Fld) (Az:Fld→Finset Idx)
  (hP: ∀ z∈S,(P z).natDegree≤wY)
  (hFvan: ∀ z∈S,evalContact (evalZContact F z) (P z)=0)
  (hcard: ∀ z∈S,A≤(Az z).card)
  (hmatch: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q₀*u₁ i)
  (hbad: ∀ z∈S,BadOn6410 u₀ u₁ (Az z)):
  (S.card:ℚ)≤(10000000000000:ℚ):=by
 classical
 have hwY1:1≤wY:=by norm_num[wY]
 have hndvd: ¬ F∣contactDeriv F:=by rw[dvd_contactDeriv_iff wY hwY1 hirr.ne_zero];exact hDne
 let dD:=(contactDeriv F).natDegree
 have hdD_le:dD≤2:=by
  rw[Polynomial.natDegree_le_iff_coeff_eq_zero];intro k hk
  rw[coeff_contactDeriv]
  have hk1:F.coeff k=0:=Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hk2:F.coeff (k-1)=0:=Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  simp only[hk1,hk2,dXBi_zero,Polynomial.derivative_zero,ite_self,add_zero]
 let R_el:BiPoly (Polynomial Fld):=Polynomial.resultant F (contactDeriv F) 1 dD
 have hRel_ne:R_el≠0:=by
  have hprim:F.IsPrimitive:=hirr.isPrimitive (by omega)
  let ι:BiPoly (Polynomial Fld) →+* FractionRing (BiPoly (Polynomial Fld)):=
   algebraMap (BiPoly (Polynomial Fld)) (FractionRing (BiPoly (Polynomial Fld)))
  have hι:Function.Injective ι:=
   IsFractionRing.injective (BiPoly (Polynomial Fld)) (FractionRing (BiPoly (Polynomial Fld)))
  have hirrK:Irreducible (F.map ι):=hprim.irreducible_iff_irreducible_map_fraction_map.mp hirr
  have hndvdK: ¬ F.map ι∣(contactDeriv F).map ι:=fun h=>
   hndvd (hprim.dvd_of_fraction_map_dvd_fraction_map h)
  have hcop:IsCoprime (F.map ι) ((contactDeriv F).map ι):=by
   refine EuclideanDomain.isCoprime_of_dvd (x:=F.map ι) (y:=(contactDeriv F).map ι) (fun h=> hirrK.ne_zero h.1) ?_
   intro p hp _ hpF hpD
   rcases hpF with ⟨q,hq⟩
   rcases hirrK.isUnit_or_isUnit hq with hu | hqu
   ·exact hp hu
   ·rcases hqu with ⟨u,hu⟩
    have hdvd_p:F.map ι∣p:=⟨(u⁻¹:_),by rw[hq,← hu,mul_assoc,Units.mul_inv,mul_one]⟩
    exact hndvdK (hdvd_p.trans hpD)
  intro h0
  have hresK:Polynomial.resultant (F.map ι) ((contactDeriv F).map ι)
    (F.map ι).natDegree ((contactDeriv F).map ι).natDegree=0:=by
   rw[Polynomial.natDegree_map_eq_of_injective hι,Polynomial.natDegree_map_eq_of_injective hι,
    Polynomial.resultant_map_map,hFdeg,show Polynomial.resultant F (contactDeriv F) 1 dD=0 from h0,map_zero]
  exact Polynomial.resultant_ne_zero _ _ hcop hresK
 have hRel_B:R_el.natDegree≤36:=by
  have hW_D:wdeg wY (contactDeriv F)≤10346146:=by
   have h1:=wdeg_contactDeriv_add_one_le wY hwY1 F hDne;omega
  have hdeg_coeff: ∀ (Q:ContactPoly (Polynomial Fld)),wdeg wY Q≤10346146 → ∀ k,(Q.coeff k).natDegree≤12:=by
   intro Q hWQ k
   by_cases hk:Q.coeff k=0
   ·simp[hk]
   ·have h1:=wdegBiDom_le_of_wdeg_coeff hWQ k
    have h2:=wdegBiDom_ge_natDegree_mul wY (Q.coeff k) hk
    have hle:=h2.trans h1
    have hw:wY=1048575:=rfl
    rw[hw] at hle;omega
  unfold R_el Polynomial.resultant
  rw[Matrix.det_apply]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun σ _=> ?_)
  dsimp only[Function.comp_apply]
  have hsmul: ∀ (u:ℤˣ) (p:BiPoly (Polynomial Fld)),(u • p).natDegree≤p.natDegree:=fun u p=> by
   rw[Units.smul_def];rcases Int.units_eq_one_or u with rfl | rfl<;>simp
  refine (hsmul _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
  calc
   ∑ i:Fin (1+dD),(Polynomial.sylvester F (contactDeriv F) 1 dD (σ i) i).natDegree
    ≤ ∑ _i:Fin (1+dD),12:=by
     apply Finset.sum_le_sum;intro i _
     simp only[Polynomial.sylvester,Matrix.of_apply]
     refine Fin.addCases (fun r=> ?_) (fun r=> ?_) i
     ·simp only[Fin.addCases_left];split_ifs
      ·exact hdeg_coeff _ hW_D _
      ·simp
     ·simp only[Fin.addCases_right];split_ifs
      ·exact hdeg_coeff F hWF _
      ·simp
   _=(1+dD)*12:=by simp
   _≤36:=by omega
 have hRel_H: ∀ j a,((R_el.coeff j).coeff a).natDegree≤1404:=fun j a=>
  (degZ_resultant_contact_le F (contactDeriv F) 1 dD 468 hDZ (degZ_contactDeriv_le hDZ) j a).trans
   (by omega)
 have hcurve: ∀ z∈S,triEval R_el z (P z)=0:=by
  intro z hz
  have hFP:=hFvan z hz
  have hDP:evalContact (evalZContact (contactDeriv F) z) (P z)=0:=by
   rw[evalZContact_contactDeriv,evalContact_contactDeriv,hFP,Polynomial.derivative_zero]
  exact triEval_resultant_eq_zero F (contactDeriv F) 1 dD (le_of_eq hFdeg) le_rfl (by omega) z (P z) hFP hDP
 have hark:=card_le_of_biPoly_pow u₀ u₁ q₀ (by rcases hq₀ with rfl | rfl<;>omega)
  R_el 36 1404 hRel_ne hRel_B hRel_H S P Az hP hcurve hcard hmatch hbad
 refine hark.trans (max_le (by norm_num) ?_)
 rcases hq₀ with rfl | rfl<;>(unfold arklibBoundPowQ;norm_num[N,wY,A])
def LinearFactorBound (linearCap1 linearCap2:ℕ):Prop:=
 ∀ (u₀ u₁:Idx→Fld) (q:ℕ),(q=1∨q=2) → ∀ (F:ContactPoly (Polynomial Fld)),
  Irreducible F→contactDeriv F=0→F.natDegree=1 →
  wdeg wY F≤20692293→(q=2→wdeg wY F≤10346146)→wYZ q F≤468 →
  ∀ (S:Finset Fld) (P:Fld→Polynomial Fld) (Az:Fld→Finset Idx),
   (∀ z∈S,(P z).natDegree≤ wY)→(∀ z∈S,evalContact (evalZContact F z) (P z)=0) →
   (∀ z∈S,A≤(Az z).card) →
   (∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i) →
   (∀ z∈S,BadOn6410 u₀ u₁ (Az z))→(S.card:ℚ)≤(if q=1 then linearCap1 else linearCap2)
theorem descended_bound {linearCap1 linearCap2:ℕ}
  (linear:LinearFactorBound linearCap1 linearCap2) (hlinear2:10000000000000≤linearCap2)
  (u₀ u₁:Idx→Fld) {F:ContactPoly (Polynomial Fld)}
  (hD:contactDeriv F=0) (hFdeg:F.natDegree=2) (hf1:F.coeff 1=0)
  (hWF:wdeg wY F≤20692293) (hWYZ:wYZ 1 F≤468)
  (S:Finset Fld) (P:Fld→Polynomial Fld) (Az:Fld→Finset Idx)
  (hP: ∀ z∈S,(P z).natDegree≤wY)
  (hFvan: ∀ z∈S,evalContact (evalZContact F z) (P z)=0)
  (hcard: ∀ z∈S,A≤(Az z).card)
  (hmatch: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i)
  (hbad: ∀ z∈S,BadOn6410 u₀ u₁ (Az z)):
  (S.card:ℚ)≤((linearCap2+1000000000000:ℕ):ℚ):=by
 classical
 have hev_of_deriv: ∀ g:BiPoly (Polynomial Fld),g.derivative=0 → ∀ j,j % 2=1→g.coeff j=0:=by
  intro g hg j hj
  have h0:=congrArg (fun p:BiPoly (Polynomial Fld)=> p.coeff (j-1)) hg
  rw[Polynomial.coeff_derivative,Polynomial.coeff_zero] at h0
  have hj1:j-1+1=j:=by omega
  have h2X:(2:Polynomial (Polynomial Fld))=0:=CharTwo.two_eq_zero
  have hcast:((j-1:ℕ):Polynomial (Polynomial Fld))+1=1:=by
   have:((j-1:ℕ):Polynomial (Polynomial Fld))=0:=by
    rw[show j-1=2*((j-1)/2) by omega];push_cast;rw[h2X,zero_mul]
   rw[this,zero_add]
  rw[hj1,hcast,mul_one] at h0;exact h0
 have hf0_evY: ∀ j,j % 2=1→(F.coeff 0).coeff j=0:=by
  apply hev_of_deriv
  have h1:=congrArg (fun Q:ContactPoly (Polynomial Fld)=> Q.coeff 1) hD
  rw[coeff_contactDeriv,Polynomial.coeff_zero] at h1
  simp only[one_ne_zero, ↓reduceIte,show (1:ℕ)-1=0 by rfl,hf1,dXBi_zero,zero_add] at h1
  exact h1
 have hd2_ev: ∀ j,j % 2=1→(F.coeff 2).coeff j=0:=by
  apply hev_of_deriv
  have h3:=congrArg (fun Q:ContactPoly (Polynomial Fld)=> Q.coeff 3) hD
  rw[coeff_contactDeriv,Polynomial.coeff_zero] at h3
  have hf3:F.coeff 3=0:=Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  simp only[show (3:ℕ)≠0 by omega, ↓reduceIte,show (3:ℕ)-1=2 by rfl,hf3,dXBi_zero,zero_add] at h3
  exact h3
 have hX_ev: ∀ k j i,i % 2=1→(((F.coeff k).coeff j).coeff i)=0:=by
  intro k j i hi
  rcases (show k=0∨k=1∨k=2∨3≤k by omega) with rfl | rfl | rfl | hk3
  ·have h0:=congrArg (fun Q:ContactPoly (Polynomial Fld)=> ((Q.coeff 0).coeff j).coeff (i-1)) hD
   rw[coeff_contactDeriv,Polynomial.coeff_zero,Polynomial.coeff_zero,Polynomial.coeff_zero] at h0
   simp only[↓reduceIte,add_zero,coeff_dXBi,Polynomial.coeff_derivative] at h0
   have hi1:i-1+1=i:=by omega
   have h2P:(2:Polynomial Fld)=0:=CharTwo.two_eq_zero
   have hcast:((i-1:ℕ):Polynomial Fld)+1=1:=by
    have:((i-1:ℕ):Polynomial Fld)=0:=by
     rw[show i-1=2*((i-1)/2) by omega];push_cast;rw[h2P,zero_mul]
    rw[this,zero_add]
   rw[hi1,hcast,mul_one] at h0;exact h0
  ·rw[hf1];simp
  ·have h2d:=congrArg (fun Q:ContactPoly (Polynomial Fld)=> ((Q.coeff 2).coeff j).coeff (i-1)) hD
   rw[coeff_contactDeriv] at h2d
   simp only[show (2:ℕ)≠0 by omega, ↓reduceIte,show (2:ℕ)-1=1 by rfl,hf1,
    Polynomial.derivative_zero,add_zero,Polynomial.coeff_zero,coeff_dXBi,
    Polynomial.coeff_derivative] at h2d
   have hi1:i-1+1=i:=by omega
   have h2P:(2:Polynomial Fld)=0:=CharTwo.two_eq_zero
   have hcast:((i-1:ℕ):Polynomial Fld)+1=1:=by
    have:((i-1:ℕ):Polynomial Fld)=0:=by
     rw[show i-1=2*((i-1)/2) by omega];push_cast;rw[h2P,zero_mul]
    rw[this,zero_add]
   rw[hi1,hcast,mul_one] at h2d;exact h2d
  ·rw[Polynomial.coeff_eq_zero_of_natDegree_lt (p:=F) (by omega)];simp
 have hY_ev: ∀ k j,j % 2=1→(F.coeff k).coeff j=0:=by
  intro k j hj
  rcases (show k=0∨k=1∨k=2∨3≤k by omega) with rfl | rfl | rfl | hk3
  ·exact hf0_evY j hj
  ·rw[hf1];simp
  ·exact hd2_ev j hj
  ·rw[Polynomial.coeff_eq_zero_of_natDegree_lt (p:=F) (by omega)];simp
 have hfrob_surj:Function.Surjective (frobenius Fld 2):=
  Finite.surjective_of_injective (frobenius_inj Fld 2)
 let sqrtF (a:Fld):Fld:=Classical.choose (hfrob_surj a)
 have hsqrtF: ∀ a:Fld,(sqrtF a)^2=a:=fun a=> Classical.choose_spec (hfrob_surj a)
 have hsqrt_inj:Function.Injective sqrtF:=fun a b hab=> by
  rw[← hsqrtF a,← hsqrtF b,hab]
 let sqrtP (p:Polynomial Fld):Polynomial Fld:=
  ∑ t∈Finset.range (p.natDegree+1),Polynomial.monomial t (sqrtF (p.coeff t))
 have hsqrtP_sq: ∀ p:Polynomial Fld,(sqrtP p)^2=p.comp (X^2):=by
  intro p
  dsimp only[sqrtP];rw[sum_pow_char 2]
  apply Polynomial.ext;intro m;rw[finset_sum_coeff]
  by_cases hm:m % 2=0
  ·rw[show m=2*(m/2) by omega,comp_X_sq_coeff_even]
   by_cases hlt:m/2<p.natDegree+1
   ·rw[Finset.sum_eq_single (m/2)]
    ·rw[sq,Polynomial.monomial_mul_monomial,← sq,hsqrtF,show m/2+m/2=2*(m/2) by omega,
      Polynomial.coeff_monomial_same]
    ·intro t _ hne;rw[sq,Polynomial.monomial_mul_monomial]
     simp only[Polynomial.coeff_monomial,Finsupp.single_apply,if_neg (show t+t≠2*(m/2) by omega)]
    ·intro h;exact absurd (Finset.mem_range.mpr hlt) h
   ·rw[Finset.sum_eq_zero,Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    intro t ht;rw[sq,Polynomial.monomial_mul_monomial]
    simp only[Polynomial.coeff_monomial,Finsupp.single_apply,
     if_neg (show t+t≠2*(m/2) by have:=Finset.mem_range.mp ht;omega)]
  ·rw[show m=2*(m/2)+1 by omega,comp_X_sq_coeff_odd]
   apply Finset.sum_eq_zero;intro t _
   rw[sq,Polynomial.monomial_mul_monomial]
   simp only[Polynomial.coeff_monomial,Finsupp.single_apply,if_neg (show t+t≠2*(m/2)+1 by omega)]
 let mkBiZ (g:BiPoly (Polynomial Fld)):BiPoly (Polynomial Fld):=
  ∑ j∈Finset.range (g.natDegree/2+1),Polynomial.monomial j
   (∑ i∈Finset.range ((g.coeff (2*j)).natDegree/2+1),
    Polynomial.monomial i (sqrtP ((g.coeff (2*j)).coeff (2*i))))
 have hmkBiZ_sq: ∀ g:BiPoly (Polynomial Fld),
   (∀ j,j % 2=1→g.coeff j=0)→(∀ j i,i % 2=1→(g.coeff j).coeff i=0) →
   (mkBiZ g)^2=g.map (Polynomial.mapRingHom (Polynomial.compRingHom (X^2))):=by
  intro g hgY hgX
  dsimp only[mkBiZ];rw[sum_pow_char 2]
  apply Polynomial.ext;intro j;apply Polynomial.ext;intro i
  rw[finset_sum_coeff,finset_sum_coeff,Polynomial.coeff_map,Polynomial.coe_mapRingHom,
   Polynomial.coeff_map,Polynomial.coe_compRingHom]
  by_cases hj:j % 2=0
  ·by_cases hj_le:j/2<g.natDegree/2+1
   ·rw[Finset.sum_eq_single (j/2)]
    ·rw[sq,Polynomial.monomial_mul_monomial,← sq,sum_pow_char 2,show j/2+j/2=j by omega,
      Polynomial.coeff_monomial_same,finset_sum_coeff,show 2*(j/2)=j by omega]
     by_cases hi:i % 2=0
     ·by_cases hi_le:i/2<(g.coeff j).natDegree/2+1
      ·rw[Finset.sum_eq_single (i/2)]
       ·rw[sq,Polynomial.monomial_mul_monomial,← sq,hsqrtP_sq,show i/2+i/2=i by omega,
         show 2*(i/2)=i by omega,Polynomial.coeff_monomial_same]
       ·intro i' _ hne;rw[sq,Polynomial.monomial_mul_monomial]
        simp only[Polynomial.coeff_monomial,Finsupp.single_apply,if_neg (show i'+i'≠i by omega)]
       ·intro h;exact absurd (Finset.mem_range.mpr hi_le) h
      ·rw[Finset.sum_eq_zero,Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)];simp only[Polynomial.zero_comp]
       intro i' hi';rw[sq,Polynomial.monomial_mul_monomial]
       simp only[Polynomial.coeff_monomial,Finsupp.single_apply,
        if_neg (show i'+i'≠i by have:=Finset.mem_range.mp hi';omega)]
     ·rw[Finset.sum_eq_zero,hgX j i (by omega)];simp only[Polynomial.zero_comp]
      intro i' _;rw[sq,Polynomial.monomial_mul_monomial]
      simp only[Polynomial.coeff_monomial,Finsupp.single_apply,if_neg (show i'+i'≠i by omega)]
    ·intro j' _ hne
     rw[sq,Polynomial.monomial_mul_monomial]
     simp only[Polynomial.coeff_monomial,Finsupp.single_apply,if_neg (show j'+j'≠j by omega),Polynomial.coeff_zero]
    ·intro h;exact absurd (Finset.mem_range.mpr hj_le) h
   ·rw[Finset.sum_eq_zero,Polynomial.coeff_eq_zero_of_natDegree_lt (p:=g) (by omega),Polynomial.coeff_zero];simp only[Polynomial.zero_comp]
    intro j' hj';rw[sq,Polynomial.monomial_mul_monomial]
    simp only[Polynomial.coeff_monomial,Finsupp.single_apply,
     if_neg (show j'+j'≠j by have:=Finset.mem_range.mp hj';omega),Polynomial.coeff_zero]
  ·rw[Finset.sum_eq_zero,hgY j (by omega),Polynomial.coeff_zero];simp only[Polynomial.zero_comp]
   intro j' _;rw[sq,Polynomial.monomial_mul_monomial]
   simp only[Polynomial.coeff_monomial,Finsupp.single_apply,if_neg (show j'+j'≠j by omega),Polynomial.coeff_zero]
 let H:ContactPoly (Polynomial Fld):=Polynomial.C (mkBiZ (F.coeff 0))+Polynomial.C (mkBiZ (F.coeff 2))*Polynomial.X
 let F2:ContactPoly (Polynomial Fld):=
  F.map (Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.compRingHom (X^2))))
 have hH_sq:F2=H^2:=by
  have h2C:(2:ContactPoly (Polynomial Fld))=0:=CharTwo.two_eq_zero
  have hsq:H^2=Polynomial.C ((mkBiZ (F.coeff 0))^2)+Polynomial.C ((mkBiZ (F.coeff 2))^2)*Polynomial.X^2:=by
   dsimp only[H];rw[map_pow,map_pow]
   linear_combination (Polynomial.C (mkBiZ (F.coeff 0))*Polynomial.C (mkBiZ (F.coeff 2))*Polynomial.X)*h2C
  rw[hsq,hmkBiZ_sq (F.coeff 0) (hY_ev 0) (hX_ev 0),hmkBiZ_sq (F.coeff 2) (hY_ev 2) (hX_ev 2)]
  apply Polynomial.ext;intro k
  rw[Polynomial.coeff_map,Polynomial.coe_mapRingHom]
  rcases (show k=0∨k=1∨k=2∨3≤k by omega) with rfl | rfl | rfl | hk3
  ·simp[Polynomial.coeff_C_mul_X_pow]
  ·simp[hf1,Polynomial.coeff_C_mul_X_pow]
  ·simp[Polynomial.coeff_C_mul_X_pow]
  ·rw[Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),Polynomial.map_zero,
    Polynomial.coeff_add,Polynomial.coeff_C,if_neg (by omega),zero_add,
    Polynomial.coeff_C_mul_X_pow,if_neg (by omega)]
 have hFne:F≠0:=fun h0=> by rw[h0,Polynomial.natDegree_zero] at hFdeg;omega
 have hF2_ne:F2≠0:=by
  have hinj:Function.Injective (Polynomial.compRingHom (X^2:Polynomial Fld)):=
   fun p q h=> by
    have hsub:(p-q).comp (X^2)=0:=by rw[sub_comp,sub_eq_zero];exact h
    exact sub_eq_zero.mp ((comp_X_sq_eq_zero_iff (p-q)).mp hsub)
  exact (Polynomial.map_ne_zero_iff (Polynomial.map_injective _ (Polynomial.map_injective _ hinj))).mpr hFne
 have hH_ne:H≠0:=fun h0=> hF2_ne (by rw[hH_sq,h0,zero_pow (by norm_num)])
 have hH_deg:H.natDegree=1:=by
  have hF2_deg:F2.natDegree=2:=by
   have hinj:Function.Injective (Polynomial.compRingHom (X^2:Polynomial Fld)):=
    fun p q h=> sub_eq_zero.mp ((comp_X_sq_eq_zero_iff (p-q)).mp (by rw[sub_comp,sub_eq_zero];exact h))
   rw[← hFdeg]
   exact Polynomial.natDegree_map_eq_of_injective (Polynomial.map_injective _ (Polynomial.map_injective _ hinj)) F
  have h1:=Polynomial.natDegree_mul hH_ne hH_ne
  rw[← sq,← hH_sq,hF2_deg] at h1;omega
 have hH_wdeg:wdeg wY H≤10346146:=by
  have hF2_wdeg:wdeg wY F2≤20692293:=by
   rw[wdeg_le_iff];intro k j i hnz
   have hnz':((F.coeff k).coeff j).coeff i≠0:=fun h=> hnz (by simp[F2,h])
   exact (wdeg_le_iff wY _ F).mp hWF k j i hnz'
  have hmul:=wdeg_mul wY hH_ne hH_ne
  rw[← sq,← hH_sq] at hmul
  omega
 have hH_wYZ:wYZ 2 H≤468:=wYZ_frobenius_descent hH_sq hWYZ
 let SW:Finset Fld:=S.image sqrtF
 let PW:Fld→Polynomial Fld:=fun w=> P (w^2)
 let AzW:Fld→Finset Idx:=fun w=> Az (w^2)
 have hSW_card:SW.card=S.card:=Finset.card_image_of_injective S hsqrt_inj
 have hSW_mem: ∀ w∈SW,w^2∈S:=by
  intro w hw;rcases Finset.mem_image.mp hw with ⟨z,hz,rfl⟩;rwa [hsqrtF]
 have hH_van: ∀ w∈SW,evalContact (evalZContact H w) (PW w)=0:=by
  intro w hw
  have hw2S:w^2∈S:=hSW_mem w hw
  have hev2:evalZContact F2 w=evalZContact F (w^2):=by
   apply Polynomial.ext;intro k;apply Polynomial.ext;intro j;apply Polynomial.ext;intro i
   simp only[F2,evalZContact,Polynomial.coeff_map,Polynomial.coe_mapRingHom,
    Polynomial.coe_evalRingHom,Polynomial.coe_compRingHom,Polynomial.eval_comp,
    Polynomial.eval_pow,Polynomial.eval_X]
  have hsq0:(evalContact (evalZContact H w) (PW w))^2=0:=by
   have h1:(evalContact (evalZContact H w) (PW w))^2=evalContact (evalZContact (H^2) w) (PW w):=by
    rw[sq,← evalContact_mul,show evalZContact H w*evalZContact H w=evalZContact (H^2) w from by
     unfold evalZContact;rw[sq,Polynomial.map_mul]]
   rw[h1,← hH_sq,hev2]
   exact hFvan (w^2) hw2S
  exact sq_eq_zero_iff.mp hsq0
 let facs:=UniqueFactorizationMonoid.normalizedFactors H
 let facs0:=facs.filter fun G=> G.natDegree=0
 let facs1:=facs.filter fun G=> 1≤G.natDegree
 have hfacs_split:facs=facs0+facs1:=by
  ext G;simp only[facs0,facs1,Multiset.count_add,Multiset.count_filter]
  by_cases h0:G.natDegree=0
  ·simp[h0]
  ·simp[h0,show 1≤G.natDegree by omega]
 obtain ⟨uH,huH⟩:=UniqueFactorizationMonoid.prod_normalizedFactors (a:=H) hH_ne
 have hH_fac:facs0.prod*facs1.prod*(uH:ContactPoly (Polynomial Fld))=H:=by
  rw[← Multiset.prod_add,← hfacs_split];exact huH
 have hfacs0_deg0:facs0.prod.natDegree=0:=by
  have hgen: ∀ m:Multiset (ContactPoly (Polynomial Fld)),(∀ G∈m,G.natDegree=0)→m.prod.natDegree=0:=by
   intro m;induction m using Multiset.induction_on with
   | empty=> intro _;simp
   | cons a s ih=>
     intro h;rw[Multiset.prod_cons]
     exact Nat.eq_zero_of_le_zero (Polynomial.natDegree_mul_le.trans
      (by rw[h a (Multiset.mem_cons_self a s),ih (fun x hx=> h x (Multiset.mem_cons_of_mem hx))]))
  exact hgen facs0 fun G hG=> (Multiset.mem_filter.mp hG).2
 let G0:BiPoly (Polynomial Fld):=facs0.prod.coeff 0
 have hfacs0_eq:facs0.prod=Polynomial.C G0:=Polynomial.eq_C_of_natDegree_eq_zero hfacs0_deg0
 have hG0_ne:G0≠0:=fun h0=> hH_ne (by rw[← hH_fac,hfacs0_eq,h0,map_zero,zero_mul,zero_mul])
 have hf1p_ne:facs1.prod≠0:=fun h0=> hH_ne (by rw[← hH_fac,h0,mul_zero,zero_mul])
 have hfacs1_deg:facs1.prod.natDegree=1:=by
  have hu0:(uH:ContactPoly (Polynomial Fld)).natDegree=0:=Polynomial.natDegree_eq_zero_of_isUnit uH.isUnit
  have h1:(facs0.prod*facs1.prod*(uH:ContactPoly (Polynomial Fld))).natDegree=facs1.prod.natDegree:=by
   rw[Polynomial.natDegree_mul (mul_ne_zero (Polynomial.C_ne_zero.mpr hG0_ne |> fun h=> hfacs0_eq ▸ h) hf1p_ne) uH.ne_zero,
    Polynomial.natDegree_mul (hfacs0_eq ▸ Polynomial.C_ne_zero.mpr hG0_ne) hf1p_ne,hfacs0_deg0,hu0,zero_add,add_zero]
  rw[hH_fac,hH_deg] at h1;exact h1.symm
 have hfacs1_card1:facs1.card=1:=by
  have hge1:1≤facs1.card:=by
   by_contra h0;have he:facs1=0:=Multiset.card_eq_zero.mp (by omega)
   rw[he,Multiset.prod_zero,Polynomial.natDegree_one] at hfacs1_deg;omega
  have hle1:facs1.card≤facs1.prod.natDegree:=by
   have hsum: ∀ m:Multiset (ContactPoly (Polynomial Fld)),(∀ G∈m,Irreducible G∧1≤G.natDegree) →
     m.card≤m.prod.natDegree:=by
    intro m;induction m using Multiset.induction_on with
    | empty=> intro _;simp
    | cons a s ih=>
      intro h
      have ha:=h a (Multiset.mem_cons_self a s)
      have hs: ∀ x∈s,Irreducible x∧1≤x.natDegree:=fun x hx=> h x (Multiset.mem_cons_of_mem hx)
      have hs_ne:s.prod≠0:=Multiset.prod_ne_zero (s:=s) fun h0=> (hs 0 h0).1.ne_zero rfl
      rw[Multiset.card_cons,Multiset.prod_cons,Polynomial.natDegree_mul ha.1.ne_zero hs_ne]
      have:=ih hs;omega
   exact hsum facs1 fun G hG=> ⟨UniqueFactorizationMonoid.irreducible_of_normalized_factor G
    (Multiset.mem_filter.mp hG).1,(Multiset.mem_filter.mp hG).2⟩
  omega
 obtain ⟨H1,hfacs1_eq⟩:=Multiset.card_eq_one.mp hfacs1_card1
 have hH1_mem:H1∈facs1:=by rw[hfacs1_eq];exact Multiset.mem_singleton_self H1
 have hH1_irr:Irreducible H1:=UniqueFactorizationMonoid.irreducible_of_normalized_factor H1 (Multiset.mem_filter.mp hH1_mem).1
 have hH1_deg:H1.natDegree=1:=by simpa [hfacs1_eq] using hfacs1_deg
 have hH_eq_prod:Polynomial.C G0*H1*(uH:ContactPoly (Polynomial Fld))=H:=by
  simpa [hfacs0_eq,hfacs1_eq] using hH_fac
 let SW0:=SW.filter fun w=> triEval G0 w (PW w)=0
 let SW1:=SW.filter fun w=> evalContact (evalZContact H1 w) (PW w)=0
 have hSW_cover:SW ⊆ SW0 ∪ SW1:=by
  intro w hw
  have h0:=hH_van w hw
  rw[← hH_eq_prod] at h0
  have hmulZ: ∀ A B:ContactPoly (Polynomial Fld),evalZContact (A*B) w=evalZContact A w*evalZContact B w:=
   fun A B=> by unfold evalZContact;exact Polynomial.map_mul _
  rw[hmulZ,hmulZ,evalContact_mul,evalContact_mul] at h0
  have hu_ne:evalContact (evalZContact (uH:ContactPoly (Polynomial Fld)) w) (PW w)≠0:=by
   rcases uH.isUnit with ⟨v,hv⟩;intro h0'
   have h1:=congrArg (fun q=> evalContact (evalZContact q w) (PW w)) v.mul_inv
   rw[hmulZ,evalContact_mul,hv,h0',zero_mul] at h1
   have:evalContact (evalZContact (1:ContactPoly (Polynomial Fld)) w) (PW w)=1:=by
    unfold evalZContact evalContact;simp
   rw[this] at h1;exact one_ne_zero h1.symm
  rcases mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hu_ne) with hG | hH1v
  ·exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw,by simpa [evalZContact,evalContact,triEval] using hG⟩)
  ·exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw,hH1v⟩)
 have hG0_wdeg:wdeg wY (Polynomial.C G0)≤10346146:=by
  have h1:=wdeg_mul wY (Polynomial.C_ne_zero.mpr hG0_ne) (mul_ne_zero hH1_irr.ne_zero uH.ne_zero)
  rw[← mul_assoc,hH_eq_prod] at h1;omega
 have hG0_deg:G0.natDegree≤9:=by
  have h1:wdegBiDom wY G0≤10346146:=by simpa using wdegBiDom_le_of_wdeg_coeff hG0_wdeg 0
  have h2:=wdegBiDom_ge_natDegree_mul wY G0 hG0_ne
  have hle:=h2.trans h1
  have hw:wY=1048575:=rfl
  rw[hw] at hle;omega
 have hG0_wYZ:wYZ 2 (Polynomial.C G0)≤468:=by
  have h1:=wYZ_mul 2 (Polynomial.C_ne_zero.mpr hG0_ne) (mul_ne_zero hH1_irr.ne_zero uH.ne_zero)
  rw[← mul_assoc,hH_eq_prod] at h1;omega
 have hSW0_card:(SW0.card:ℚ)≤(1000000000000:ℚ):=by
  have hark:=card_le_of_biPoly_pow u₀ u₁ 2 (by omega) G0 9 468 hG0_ne hG0_deg
   (fun j a=> by simpa only [Polynomial.coeff_C_zero] using natDegree_Z_le_of_wYZ hG0_wYZ 0 j a) SW0 PW AzW
   (fun w hw=> hP (w^2) (hSW_mem w (Finset.mem_filter.mp hw).1))
   (fun w hw=> (Finset.mem_filter.mp hw).2)
   (fun w hw=> hcard (w^2) (hSW_mem w (Finset.mem_filter.mp hw).1))
   (fun w hw i hi=> (hmatch (w^2) (hSW_mem w (Finset.mem_filter.mp hw).1) i).mp hi)
   (fun w hw=> hbad (w^2) (hSW_mem w (Finset.mem_filter.mp hw).1))
  refine hark.trans (max_le (by norm_num) ?_)
  unfold arklibBoundPowQ;norm_num[N,wY,A]
 have hH1_wdeg:wdeg wY H1≤10346146:=by
  have h1:=wdeg_mul wY hH1_irr.ne_zero (mul_ne_zero (Polynomial.C_ne_zero.mpr hG0_ne) uH.ne_zero)
  have hEq:H1*(Polynomial.C G0*(uH:ContactPoly (Polynomial Fld)))=H:=by rw[← hH_eq_prod];ring
  rw[hEq] at h1;omega
 have hH1_wYZ:wYZ 2 H1≤468:=by
  have h1:=wYZ_mul 2 hH1_irr.ne_zero (mul_ne_zero (Polynomial.C_ne_zero.mpr hG0_ne) uH.ne_zero)
  have hEq:H1*(Polynomial.C G0*(uH:ContactPoly (Polynomial Fld)))=H:=by rw[← hH_eq_prod];ring
  rw[hEq] at h1;omega
 have hSW1_card:(SW1.card:ℚ)≤((linearCap2:ℕ):ℚ):=by
  by_cases hDH1:contactDeriv H1=0
  ·simpa using linear u₀ u₁ 2 (Or.inr rfl) H1 hH1_irr hDH1 hH1_deg (by omega) (fun _=> hH1_wdeg) hH1_wYZ
    SW1 PW AzW (fun w hw=> hP (w^2) (hSW_mem w (Finset.mem_filter.mp hw).1))
    (fun w hw=> (Finset.mem_filter.mp hw).2)
    (fun w hw=> hcard (w^2) (hSW_mem w (Finset.mem_filter.mp hw).1))
    (fun w hw i=> hmatch (w^2) (hSW_mem w (Finset.mem_filter.mp hw).1) i)
    (fun w hw=> hbad (w^2) (hSW_mem w (Finset.mem_filter.mp hw).1))
  ·have hcd:=card_le_of_contactDeriv_ne_zero u₀ u₁ (Or.inr rfl) hH1_irr hH1_deg hH1_wdeg
    (fun k j i=> natDegree_Z_le_of_wYZ hH1_wYZ k j i) hDH1 SW1 PW AzW
    (fun w hw=> hP (w^2) (hSW_mem w (Finset.mem_filter.mp hw).1))
    (fun w hw=> (Finset.mem_filter.mp hw).2)
    (fun w hw=> hcard (w^2) (hSW_mem w (Finset.mem_filter.mp hw).1))
    (fun w hw i hi=> (hmatch (w^2) (hSW_mem w (Finset.mem_filter.mp hw).1) i).mp hi)
    (fun w hw=> hbad (w^2) (hSW_mem w (Finset.mem_filter.mp hw).1))
   exact hcd.trans (by exact_mod_cast hlinear2)
 have hS_le:S.card≤SW0.card+SW1.card:=by
  rw[← hSW_card];exact (Finset.card_le_card hSW_cover).trans (Finset.card_union_le _ _)
 have hSQ:(S.card:ℚ)≤(SW0.card:ℚ)+(SW1.card:ℚ):=by exact_mod_cast hS_le
 push_cast at hSW1_card ⊢;linarith
theorem sq_dvd_of_contactDeriv_ne_zero {R:Type*} [CommRing R] [IsDomain R] [CharP R 2]
  [UniqueFactorizationMonoid (ContactPoly R)]
  {Q F:ContactPoly R} (hD:contactDeriv Q=0) (hF:Irreducible F)
  (hdiv:F∣Q) (hDF:contactDeriv F≠0):F^2∣Q:=by
 obtain ⟨G,rfl⟩:=hdiv
 have hp:Prime F:=UniqueFactorizationMonoid.irreducible_iff_prime.mp hF
 have hn: ¬ F∣contactDeriv F:=by
  rw[dvd_contactDeriv_iff 1 (by decide) hF.ne_zero]
  exact hDF
 rw[contactDeriv_mul] at hD
 have hd:F∣contactDeriv F*G:=by
  refine ⟨contactDeriv G, ?_⟩
  calc
   contactDeriv F*G =
     contactDeriv F*G+(F*contactDeriv G+F*contactDeriv G):=by
    rw[CharTwo.add_self_eq_zero,add_zero]
   _=(contactDeriv F*G+F*contactDeriv G)+F*contactDeriv G:=(add_assoc _ _ _).symm
   _=F*contactDeriv G:=by rw[hD,zero_add]
 obtain ⟨H,rfl⟩:=(hp.dvd_or_dvd hd).resolve_left hn
 exact ⟨H,by rw[sq,mul_assoc]⟩
theorem natDegree_eq_one_of_contactDeriv_ne_zero
  {R:Type*} [CommRing R] [IsDomain R] [CharP R 2]
  [UniqueFactorizationMonoid (ContactPoly R)]
  {Q F:ContactPoly R} (hQ:Q≠0) (hdeg:Q.natDegree≤3) (hD:contactDeriv Q=0)
  (hF:Irreducible F) (hdiv:F∣Q) (hpos:1≤F.natDegree)
  (hDF:contactDeriv F≠0):F.natDegree=1:=by
 obtain ⟨G,hG⟩:=sq_dvd_of_contactDeriv_ne_zero hD hF hdiv hDF
 have hg:G≠0:=fun h=> hQ (by rw[hG,h,mul_zero])
 have hmul:=natDegree_mul (pow_ne_zero 2 hF.ne_zero) hg
 rw[natDegree_pow,← hG] at hmul
 omega
def QuadraticCount (quadCap:ℕ):Prop:=
 ∀ (u₀ u₁:Idx→Fld) (F:Poly),Irreducible F→contactDeriv F=0 →
  F.natDegree=2→F.coeff 1≠0→wdeg wY F≤20692293→wYZ 1 F≤195 →
  ∀ (S:Finset Fld) (P:Fld→Polynomial Fld) (Az:Fld→Finset Idx),
   (∀ z∈S,(P z).natDegree≤wY∧A≤(Az z).card∧BadOn6410 u₀ u₁ (Az z)) →
   (∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i) →
   (∀ z∈S,evalContact (evalZContact F z) (P z)=0)→S.card≤quadCap
def CubicCount (cubicCap:ℕ):Prop:=
 ∀ (u₀ u₁:Idx→Fld) (F:Poly),Irreducible F→contactDeriv F=0 →
  F.natDegree=3→wdeg wY F≤20692293→wYZ 1 F≤195 →
  ∀ (S:Finset Fld) (P:Fld→Polynomial Fld) (Az:Fld→Finset Idx),
   (∀ z∈S,(P z).natDegree≤wY∧A≤(Az z).card∧BadOn6410 u₀ u₁ (Az z)) →
   (∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i) →
   (∀ z∈S,evalContact (evalZContact F z) (P z)=0)→S.card≤cubicCap
noncomputable def factorPrice (linearCap1 linearCap2 quadCap cubicCap:ℕ) (F:Poly):ℕ:=by
 classical
 exact if F.natDegree=1 then linearCap1
  else if F.natDegree=2 then
   if F.coeff 1=0 then linearCap2+1000000000000 else quadCap
  else cubicCap
def PositiveFactorCount (linearCap1 linearCap2 quadCap cubicCap:ℕ):Prop:=
 ∀ (u₀ u₁:Idx→Fld) (Q F:Poly),Q≠0→contactDeriv Q=0 →
  Q.natDegree≤3→wdeg wY Q≤20692293→wYZ 1 Q≤195 →
  F∣Q→Irreducible F→1≤F.natDegree →
  ∀ (S:Finset Fld) (P:Fld→Polynomial Fld) (Az:Fld→Finset Idx),
   (∀ z∈S,(P z).natDegree≤wY∧A≤(Az z).card∧BadOn6410 u₀ u₁ (Az z)) →
   (∀ z∈S,∀ i:Idx,i∈Az z ↔
    (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i) →
   (∀ z∈S,evalContact (evalZContact F z) (P z)=0) →
   S.card≤factorPrice linearCap1 linearCap2 quadCap cubicCap F
theorem positive_s3 {linearCap1 linearCap2 quadCap cubicCap:ℕ}
  (linearBound:LinearFactorBound linearCap1 linearCap2)
  (quadraticBound:QuadraticCount quadCap) (cubicBound:CubicCount cubicCap)
  (hlinear1:10000000000000≤linearCap1) (hlinear2:10000000000000≤linearCap2):
  PositiveFactorCount linearCap1 linearCap2 quadCap cubicCap:=by
 intro u₀ u₁ Q F hQ hDQ hQdeg hQW hQZ hdiv hirr hpos S P Az hP hmatch onF
 obtain ⟨G,eq⟩:=hdiv
 have hr:G≠0:=fun hz=> hQ (by rw[eq,hz,mul_zero])
 have hs:=natDegree_mul hirr.ne_zero hr
 have hw:=wdeg_mul wY hirr.ne_zero hr
 have hz:=wYZ_mul 1 hirr.ne_zero hr
 rw[← eq] at hs hw hz
 have fw:wdeg wY F≤20692293:=by omega
 have fz:wYZ 1 F≤468:=by omega
 have hmatch1: ∀ z∈S,∀ i,i∈Az z ↔
   (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^1*u₁ i:=by
  simpa only [pow_one] using hmatch
 have hdeg:=fun z h=> (hP z h).1
 have hagree:=fun z h=> (hP z h).2.1
 have hbad:=fun z h=> (hP z h).2.2
 by_cases hD:contactDeriv F=0
 ·rcases (show F.natDegree=1∨F.natDegree=2∨F.natDegree=3 by omega) with d | d | d
  ·have hl:=linearBound u₀ u₁ 1 (Or.inl rfl) F hirr hD d fw (by intro h;omega) fz
    S P Az hdeg onF hagree hmatch1 hbad
   simp only[factorPrice,d,if_pos rfl] at ⊢ hl
   exact_mod_cast hl
  ·by_cases h1:F.coeff 1=0
   ·have hl:=descended_bound linearBound hlinear2 u₀ u₁ hD d h1 fw fz
     S P Az hdeg onF hagree hmatch hbad
    simp[factorPrice,d,h1]
    exact_mod_cast hl
   ·simpa [factorPrice,d,h1] using
     quadraticBound u₀ u₁ F hirr hD d h1 fw (by omega) S P Az hP hmatch onF
  ·simpa [factorPrice,d] using cubicBound u₀ u₁ F hirr hD d fw (by omega) S P Az hP hmatch onF
 ·have d:=natDegree_eq_one_of_contactDeriv_ne_zero hQ hQdeg hDQ hirr ⟨G,eq⟩ hpos hD
  obtain ⟨H,hH⟩:=sq_dvd_of_contactDeriv_ne_zero hDQ hirr ⟨G,eq⟩ hD
  have hn:H≠0:=fun h=> hQ (by rw[hH,h,mul_zero])
  have hw':=wdeg_mul wY (pow_ne_zero 2 hirr.ne_zero) hn
  rw[← hH,sq,wdeg_mul wY hirr.ne_zero hirr.ne_zero] at hw'
  have hl:=card_le_of_contactDeriv_ne_zero u₀ u₁ (Or.inl rfl) hirr d (by omega)
   (natDegree_Z_le_of_wYZ fz) hD S P Az hdeg onF hagree
   (fun z h i hi=> (hmatch1 z h i).mp hi) hbad
  simp[factorPrice,d]
  exact (show S.card≤10000000000000 by exact_mod_cast hl).trans hlinear1
end ProximityPrize.SubmissionBinaryLower.B6410FactorCases
section
open Lean Elab Command
namespace ProximityPrize.SubmissionBinaryLower.B6407GroupedTail
open Polynomial B6401ContactKerD B6407GradedTailSource B6407GradedTailInterpolation
open B6407GradedTailBox B6407GradedTailRoot BCHKSSubstitutionVanish
open scoped BigOperators
set_option maxRecDepth 6200
set_option maxHeartbeats 2000000
local notation (priority := high) "X" => Polynomial.X
local notation "triEval" => BCHKSSubstitutionVanish.triEval
private theorem coeff_swap70 {R:Type*} [CommRing R] (P:Polynomial R[X]) (a b:ℕ):
  ((Polynomial.Bivariate.swap P).coeff a).coeff b=(P.coeff b).coeff a:=by
 induction P using Polynomial.induction_on' with
 | add p q hp hq=> simp only[map_add,coeff_add,hp,hq]
 | monomial j p=>
  induction p using Polynomial.induction_on' with
  | add u v hu hv=> simp only[map_add,coeff_add,hu,hv]
  | monomial i c=>
   rw[Polynomial.Bivariate.swap_monomial_monomial]
   simp only[coeff_monomial,Finsupp.single_apply]
   by_cases a=i<;>by_cases b=j<;>simp[*,eq_comm]

/-- Remove coefficients already forced to vanish by the ordinary order rows. -/
private noncomputable def drop70 {K:Type*} [Field K] (n:ℕ) (p:Polynomial K[X]):Polynomial K[X]:=
 (Polynomial.divX^[n]) p
private theorem dropCoeff70 {K:Type*} [Field K] (n:ℕ) (p:Polynomial K[X]) (a:ℕ):
 (drop70 n p).coeff a=p.coeff (a+n):=by
 unfold drop70
 induction n generalizing p with
 | zero=>simp
 | succ n ih=>
  rw[Function.iterate_succ_apply,ih,Polynomial.coeff_divX,Nat.add_assoc]
private noncomputable def lower70 {K:Type*} [Field K] (n:ℕ):Polynomial K[X] →ₗ[K] Polynomial K[X] where
 toFun:=drop70 n
 map_add':=by
  intro p q
  apply Polynomial.ext
  intro i
  simp only[dropCoeff70,coeff_add]
 map_smul':=by
  intro k p
  apply Polynomial.ext
  intro i
  simp only[RingHom.id_apply,dropCoeff70,Polynomial.coeff_smul]

private theorem lift70 {K:Type*} [Field K] {n:ℕ} {p q:Polynomial K[X]}
    (zero:∀ j < n,p.coeff j=0) (div:q∣lower70 n p):q∣p:=by
 have back:p=drop70 n p*Polynomial.X^n:=by
  apply Polynomial.ext
  intro i
  by_cases h:n ≤ i
  ·obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le h
   rw[add_comm n,Polynomial.coeff_mul_X_pow,dropCoeff70]
  ·rw[zero i (by omega),Polynomial.coeff_mul_X_pow',if_neg h]
 rw[back]
 exact dvd_mul_of_dvd_left div _

def tailCost (T d H e s:ℕ):ℕ:=
 (∑ l:Fin s,(s-l.val))*(e*(T+1))+
 (∑ l:Fin s,(s-l.val)*(d-(e+1)*(s-l.val)+1))*H
theorem interpolate {K I:Type*} [Field K] [CharP K 2] [Fintype I] {w q W T d H:ℕ}
  (x:I→ K) (y:I→ K[X]) (hy: ∀ i,(y i).natDegree≤ q) (r:I→ℕ)
  (E:Finset I) (tail:I→ Polynomial K[X]) (e s:I→ℕ)
  (nonzero: ∀ i∈E,tail i≠0) (bounded: ∀ i∈E,InBox (tail i) (e i) H)
  (span:w*d≤ W) (seed:q*d≤ T)
  (m:ℕ) (paid:∀ i∈E,m+s i≤r i)
  (width: ∀ i∈E,m+(e i+1)*s i≤ d) (height: ∀ i∈E,H*s i≤ T-q*m)
  (fee:Fintype.card (OrdRows r q T)+(∑ i∈E,tailCost (T-q*m) (d-m) H (e i) (s i)) <
   Fintype.card (Columns w q W T d)):
  ∃ G:BiPoly (Polynomial K),G≠0∧G.natDegree≤ d ∧
   (∀ j i,((G.coeff j).coeff i).natDegree≤ T) ∧
   (∀ z (P:K[X]),P.natDegree≤ w→(triEval G z P).natDegree≤ W) ∧
   P64Caps.Weighted.weightedSupportDegree G w≤ W ∧
   (∀ i,P64LineOrder.OrdGE G (x i) (y i) (r i)) ∧
   ∀ i∈E,∀ l< s i,(tail i)^(s i-l)∣
    (Polynomial.Bivariate.swap (P64LineOrder.lineShift G (x i) (y i))).coeff l:=by
 classical
 let C₀:=Columns w q W T d
 let R₀:=OrdRows r q T
 let L:=Σ i:E,Fin (s i.val)
 let b (j:L):=s j.1.val-j.2.val
 let dh (j:L):=e j.1.val*b j
 let sh (j:L):=H*b j
 let D (j:L):=d-m-(e j.1.val+1)*b j
 let ZH (j:L):=T-q*m-sh j
 have bd (j:L):m+b j+dh j≤d:=by
  have h:=Nat.mul_le_mul_left (e j.1.val+1) (show b j≤s j.1.val from Nat.sub_le ..)
  have h':=width _ j.1.property
  rw[add_mul,one_mul] at h
  unfold dh
  omega
 have bs (j:L):sh j≤ T-q*m:=(Nat.mul_le_mul_left _ (Nat.sub_le ..)).trans (height j.1 j.1.property)
 have completeD (j:L):D j+dh j+(m+b j)=d:=by
  have h:=bd j
  unfold D
  unfold dh at h ⊢
  rw[add_mul,one_mul]
  omega
 have completeH (j:L):ZH j+sh j=T-q*m:=Nat.sub_add_cancel (bs j)
 let shifted (i:I):(C₀→ K)→ₗ[K]BiPoly (Polynomial K):=
  (P64C6Flat.lineShiftLM (x i) (y i)).comp (polyLinear w q W T d)
 let O:(C₀→ K)→ₗ[K](R₀→ K):=
  {toFun:=fun v ⟨i,j,k,a⟩=> (((shifted i v).coeff j.val).coeff k.val).coeff a.val
   map_add':=fun u v=> by funext ⟨i,j,k,a⟩;simp[coeff_add]
   map_smul':=fun a v=> by funext ⟨i,j,k,l⟩;simp[Polynomial.coeff_smul] }
 let J₀ (j:L):(C₀→ K)→ₗ[K]Polynomial K[X]:=
  ((Polynomial.lcoeff (Polynomial K[X]) j.2.val).restrictScalars K).comp
   ((swappedShift (x j.1) (y j.1)).comp (polyLinear w q W T d))
 let J (j:L):=(lower70 (m+b j)).comp (J₀ j)
 let Q (j:L):=(tail j.1)^(b j)
 have qcap (j:L):InBox (Q j) (dh j) (sh j):=by
  simpa only [Q,dh,sh,Nat.mul_comm (e j.1.val),Nat.mul_comm H]
   using box_pow (bounded j.1 j.1.property) (b j)
 have jq (j:L) (v:C₀→ K):InBox (J j v) (D j+dh j) (ZH j+sh j):=by
  have box:InBox (J₀ j v) d T:=jet_box v (x j.1) (y j.1) (hy j.1) seed j.2.val
  change InBox (drop70 (m+b j) (J₀ j v)) _ _
  constructor
  ·apply natDegree_le_iff_coeff_eq_zero.mpr
   intro i hi
   rw[dropCoeff70]
   exact coeff_eq_zero_of_natDegree_lt (box.1.trans_lt (by have:=completeD j;omega))
  ·intro i
   rw[dropCoeff70,completeH]
   -- Dropping the first m+b coefficients also lowers the seed degree.
   change (((Polynomial.Bivariate.swap (P64LineOrder.lineShift (poly v) (x j.1) (y j.1))).coeff j.2.val).coeff
     (i+(m+b j))).natDegree≤T-q*m
   rw[coeff_swap70]
   exact (shifted_seed_cap v (x j.1) (y j.1) (hy j.1) seed _ _).trans
     (Nat.sub_le_sub_left (Nat.mul_le_mul_left q (by omega)) T)
 have growth (j:L):
   (D j+dh j+1)*(ZH j+sh j+1)≤(D j+1)*(ZH j+1)+
    (b j*(e j.1.val*(T-q*m+1))+b j*(D j+1)*H):=by
  rw[←completeH j]
  dsimp only[dh,sh]
  exact le_of_eq (by ring)
 have all:=Finset.sum_le_sum (fun j (_:j∈Finset.univ)=> growth j)
 rw[Finset.sum_add_distrib] at all
 have fees:(∑ j:L,(b j*(e j.1.val*(T-q*m+1))+b j*(D j+1)*H)) =
   ∑ i∈E,tailCost (T-q*m) (d-m) H (e i) (s i):=by
  rw[Fintype.sum_sigma,←Finset.sum_coe_sort E]
  apply Finset.sum_congr rfl
  intro i hi
  simp only[tailCost,D,b,Finset.sum_mul,Finset.sum_add_distrib]
 rw[fees] at all
 have sc:Fintype.card R₀+(∑ j:L,(D j+dh j+1)*(ZH j+sh j+1)) <
   Fintype.card C₀+(∑ j:L,(D j+1)*(ZH j+1)):=by
  have fee':Fintype.card R₀+(∑ i∈E,tailCost (T-q*m) (d-m) H (e i) (s i))< Fintype.card C₀:=fee
  omega
 obtain ⟨v,vne,vord,vjets⟩:=exists_interpolant_with_tail_boxes O J Q D ZH dh sh
  (fun j=> pow_ne_zero _ (nonzero _ j.1.property)) qcap jq sc
 have pzero:poly (0:C₀→ K)=0:=(polyLinear w q W T d).map_zero
 refine ⟨poly v,fun h=> vne (poly_injective w q W T d (h.trans pzero.symm)),poly_degree v,
  (poly_solve_degrees v span).1, ?_, ?_, ?_, ?_⟩
 ·intro z P hp
  exact triEval_natDegree_le_of_weighted_X_cap (poly v) z P w W hp (poly_solve_degrees v span).2
 ·unfold P64Caps.Weighted.weightedSupportDegree
  apply Finset.sup_le
  intro j hj
  have hne:(poly v).coeff j≠0:=Polynomial.mem_support_iff.mp hj
  have hd:=(poly_solve_degrees v span).2 j ((poly v).coeff j).natDegree
   (by rw[Polynomial.coeff_natDegree];exact Polynomial.leadingCoeff_ne_zero.mpr hne)
  omega
 ·intro i
  apply order_from_rows v _ _ (hy i) seed
  intro j k l
  exact congrFun vord ⟨i,j,k,l⟩
 ·intro i hi l ls
  have ho:P64LineOrder.OrdGE (poly v) (x i) (y i) (r i):=by
   apply order_from_rows v _ _ (hy i) seed
   intro j k a
   exact congrFun vord ⟨i,j,k,a⟩
  apply lift70 (n:=m+(s i-l))
  ·intro j hj
   rw[coeff_swap70]
   exact ho l j (by have:=paid i hi;omega)
  ·exact vjets (⟨⟨i,hi⟩,⟨l,ls⟩⟩:L)
theorem capture {K I:Type*} [Field K] [Fintype I] [DecidableEq I]
  (x:I↪K) (y:I→ K[X]) (G:BiPoly (Polynomial K)) (z:K) (P:K[X])
  (m boost W:ℕ) (fit tailSites forcedSites:Finset I) (forced:forcedSites⊆fit)
  (tails:I→ Polynomial K[X]) (depth:I→ℕ)
  (agreement: ∀ i∈fit,P.eval (x i)=(y i).eval z)
  (ord: ∀ i,P64LineOrder.OrdGE G (x i) (y i)
   (m+(if i∈tailSites then depth i else 0)+(if i∈forcedSites then boost else 0)))
  (jets: ∀ i∈tailSites,∀ l< depth i,(tails i)^(depth i-l)∣
   (Polynomial.Bivariate.swap (P64LineOrder.lineShift G (x i) (y i))).coeff l)
  (miss: ∀ i∈tailSites,i∉fit →
   ((tails i).map (evalRingHom z)).eval (P.eval (x i)-(y i).eval z)=0)
  (degree:(triEval G z P).natDegree≤ W)
  (load:W< m*fit.card+(∑ i∈tailSites,depth i)+boost*forcedSites.card):
  triEval G z P=0:=by
 classical
 by_contra ne
 let power (i:I):=(if i∈fit then m else 0)+(if i∈tailSites then depth i else 0)+
  (if i∈forcedSites then boost else 0)
 have div (i:I) (_:i∈(Finset.univ:Finset I)):(X-C (x i))^(power i)∣triEval G z P:=by
  by_cases h:i∈fit
  ·have r:=P64LineOrder.le_rootMultiplicity_triEval G (x i) z (y i) P _
    (ord i) (agreement i h) ne
   apply (le_rootMultiplicity_iff (p:=triEval G z P) ne).mp
   simpa only [power,ite_eq_left h] using r
  have hf:i∉forcedSites:=fun f=> h (forced f)
  by_cases t:i∈tailSites
  ·rw[show power i=depth i by simp[power,h,hf,t]]
   exact root_of_shifted_tail G (x i) z (y i) P (tails i) (depth i) (miss i t h) (jets i t)
  ·simp only[power,ite_eq_right h,ite_eq_right hf,ite_eq_right t,zero_add,pow_zero,one_dvd]
 have cap:=(B6407Table4Common.sum_ord_le_natDegree_of_dvd Finset.univ x x.injective
  (triEval G z P) ne power div).trans degree
 have tall:(∑ i:I,power i)=m*fit.card+(∑ i∈tailSites,depth i)+boost*forcedSites.card:=by
  simp only[power,Finset.sum_add_distrib,←Finset.sum_filter,Finset.filter_mem_eq_inter,
   Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm]
 exact (not_le_of_gt load) (tall ▸ cap)
end ProximityPrize.SubmissionBinaryLower.B6407GroupedTail
end
end
end UnitGroupOfBetaKernelGroupedTail

section UnitFactorAssemblyS36410
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace ProximityPrize.SubmissionBinaryLower.BinaryHeadroom
open Polynomial B6401ContactKerD B6401QuotInterp B6402DimensionBudget
open B6410CubicCase (A)
/-
The cubic limits the number of factors. A quintic of multiplicity nine
bounds the seed degree of each common factor by 160. For factors that
separate, the resultant has degree at most 159 and height at most 4050.
-/
theorem first_6410_surplus:
  (2097152:ℤ)*localSize 7 3 1 714<sourceSize 1048575 20678839 3 1 714:=by
 unfold sourceSize localSize
 rw[fmE_eq,fmG_eq,fmR_eq,fmL_eq]
 decide +kernel
theorem first_6410 {K I:Type*} [Field K] [CharP K 2] [Fintype I]
  (n:Fintype.card I=2097152) (x:I ↪ K) (y:I→K[X])
  (hy: ∀ i,(y i).natDegree≤1):
  ∃ Q:ContactPoly (Polynomial K),Q≠0∧contactDeriv Q=0∧Q.natDegree≤3 ∧
   wdeg 1048575 Q≤20678839∧wYZ 1 Q≤714 ∧
   ∀ (z:K) (P:K[X]) (S:Finset I),P.natDegree≤1048575→A≤S.card →
    (∀ i∈S,P.eval (x i)=(y i).eval z)→evalContact (evalZContact Q z) P=0:=by
 exact mixed_first x y hy 1048575 20678839 7 3 A 714
  (by decide) (by decide) (by decide) (by decide) (by rw[n];exact first_6410_surplus)
theorem second_6410_surplus:
  (2097152:ℤ)*localSize 9 5 1 160<sourceSize 1048575 26587079 5 1 160:=by
 unfold sourceSize localSize
 rw[fmE_eq,fmG_eq,fmR_eq,fmL_eq]
 decide +kernel
theorem second_6410 {K I:Type*} [Field K] [CharP K 2] [Fintype I]
  (n:Fintype.card I=2097152) (x:I ↪ K) (y:I→K[X])
  (hy: ∀ i,(y i).natDegree≤1):
  ∃ Q:ContactPoly (Polynomial K),Q≠0∧contactDeriv Q=0∧Q.natDegree≤5 ∧
   wdeg 1048575 Q≤26587079∧wYZ 1 Q≤160 ∧
   ∀ (z:K) (P:K[X]) (S:Finset I),P.natDegree≤1048575→A≤S.card →
    (∀ i∈S,P.eval (x i)=(y i).eval z)→evalContact (evalZContact Q z) P=0:=by
 exact mixed_first x y hy 1048575 26587079 9 5 A 160
  (by decide) (by decide) (by decide) (by decide) (by rw[n];exact second_6410_surplus)
end ProximityPrize.SubmissionBinaryLower.BinaryHeadroom
namespace ProximityPrize.SubmissionBinaryLower.B6410FactorAssembly
open Polynomial ReedSolomon ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params
open B6410CubicCase (A BadOn6410)
open B6407HybridP64 (linePow linePow_natDegree_le eval_linePow)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6401Main P64Cofactor
open B6401SmallAlg (wdegBiDom)
open B6401FactorBound (wdegBiDom_le_of_wdeg_coeff wdegBiDom_ge_natDegree_mul)
open B6410FactorCases
open scoped BigOperators
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
local notation "Poly" => ContactPoly (Polynomial Fld)
/- A common irreducible factor belongs to a small invariant divisor of both
interpolants. In characteristic two a non-invariant factor occurs squared. -/
private theorem common_divisor {Q G F:Poly}
  (hQ:Q≠0) (dQ:contactDeriv Q=0) (sQ:Q.natDegree≤3) (wQ:wdeg wY Q≤20678839)
  (hG:G≠0) (dG:contactDeriv G=0) (zG:wYZ 1 G≤160)
  (irr:Irreducible F) (q:F∣Q) (g:F∣G):
  ∃ H:Poly,H≠0∧contactDeriv H=0∧H.natDegree≤3∧wdeg wY H≤20678839∧wYZ 1 H≤160∧F∣H:=by
 have common:∃ H:Poly,H≠0∧contactDeriv H=0∧F∣H∧H∣Q∧H∣G:=by
  by_cases h:contactDeriv F=0
  ·exact ⟨F,irr.ne_zero,h,dvd_refl F,q,g⟩
  ·exact ⟨F^2,pow_ne_zero _ irr.ne_zero,contactDeriv_sq F,⟨F,sq F⟩,
    sq_dvd_of_contactDeriv_ne_zero dQ irr q h,sq_dvd_of_contactDeriv_ne_zero dG irr g h⟩
 obtain ⟨H,nH,dH,dvd,⟨J,j⟩,⟨L,l⟩⟩:=common
 have nJ:J≠0:=fun h=>hQ (by rw[j,h,mul_zero])
 have nL:L≠0:=fun h=>hG (by rw[l,h,mul_zero])
 rw[j,natDegree_mul nH nJ] at sQ
 rw[j,wdeg_mul wY nH nJ] at wQ
 rw[l,wYZ_mul 1 nH nL] at zG
 exact ⟨H,nH,dH,by omega,by omega,by omega,dvd⟩
/- Factors absent from the second interpolant give a nonzero resultant. -/
private theorem separate_bound (u₀ u₁:Idx→Fld) {Q G F:Poly}
  (hQ:Q≠0) (sQ:Q.natDegree≤3) (wQ:wdeg wY Q≤20678839) (zQ:wYZ 1 Q≤714)
  (hG:G≠0) (sG:G.natDegree≤5) (wG:wdeg wY G≤26587079) (zG:wYZ 1 G≤160)
  (irr:Irreducible F) (hp:1≤F.natDegree) (q:F∣Q) (g:¬F∣G)
  (S:Finset Fld) (P:Fld→Polynomial Fld) (Az:Fld→Finset Idx)
  (spec:∀ z∈S,(P z).natDegree≤wY∧A≤(Az z).card∧BadOn6410 u₀ u₁ (Az z))
  (fit:∀ z∈S,∀ i:Idx,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i)
  (onF:∀ z∈S,evalContact (evalZContact F z) (P z)=0)
  (onG:∀ z∈S,evalContact (evalZContact G z) (P z)=0):
  S.card≤6600000000000:=by
 obtain ⟨J,j⟩:=q
 have nJ:J≠0:=fun h=>hQ (by rw[j,h,mul_zero])
 rw[j,natDegree_mul irr.ne_zero nJ] at sQ
 rw[j,wdeg_mul wY irr.ne_zero nJ] at wQ
 rw[j,wYZ_mul 1 irr.ne_zero nJ] at zQ
 have wF:wdeg wY F≤20678839:=by omega
 have zF:wYZ 1 F≤714:=by omega
 let R:=Polynomial.resultant F G F.natDegree 5
 have nR:R≠0:=by
  apply resultant_ne_zero_of_not_dvd F G F.natDegree 5
   (irreducible_liftCRat_of_irred irr hp) rfl hp sG hG
  exact fun h=>g (B6402Cofactor.true_polynomial_multiple irr hp h)
 have bR:R.natDegree≤159:=by
  have hw:wY=1048575:=rfl
  have h:=weightedSupportDegree_resultant_le F G wY 20678839 26587079 F.natDegree 5
   wF wG (by rw[hw];omega)
  refine (natDegree_le_weightedSupportDegree_div R wY (by decide)).trans
   ((Nat.div_le_div_right h).trans ?_)
  rw[hw]
  omega
 have zR:∀ j a,((R.coeff j).coeff a).natDegree≤4050:=by
  intro k a
  exact (degZ_resultant_le F G F.natDegree 5 714 160
   (natDegree_Z_le_of_wYZ zF) (natDegree_Z_le_of_wYZ zG) k a).trans (by omega)
 have curve:∀ z∈S,triEval R z (P z)=0:=fun z hz=>
  triEval_resultant_eq_zero F G F.natDegree 5 le_rfl sG (by omega) z (P z) (onF z hz) (onG z hz)
 have hark:=B6410CubicCase.card_le_of_biPoly_pow u₀ u₁ 1 le_rfl R 159 4050 nR bR zR S P Az
  (fun z hz=>(spec z hz).1) curve (fun z hz=>(spec z hz).2.1)
  (fun z hz i hi=>by simpa only [pow_one] using (fit z hz i).mp hi)
  (fun z hz=>(spec z hz).2.2)
 have pay:(S.card:ℚ)≤(6600000000000:ℚ):=by
  refine hark.trans (max_le (by norm_num) ?_)
  unfold B6410CubicCase.arklibBoundPowQ
  norm_num[N,wY,A]
 exact_mod_cast pay
private def degreeBudget (linearCap1 linearCap2 quadCap cubicCap d:ℕ):ℕ:=
 if d=0 then 0
 else if d=1 then linearCap1
 else if d=2 then max (2*linearCap1) (max (linearCap2+1000000000000) quadCap)
 else max (3*linearCap1) (max (linearCap1+max (linearCap2+1000000000000) quadCap) cubicCap)
def lineCap (linearCap1 linearCap2 quadCap cubicCap:ℕ):ℕ:=
 113610410082+degreeBudget linearCap1 linearCap2 quadCap cubicCap 3

/- The outer degree of the positive factors is charged against the same
   weight as the Y-degree of the remaining curve. -/
private lemma joint_degree65 {R:BiPoly (Polynomial Fld)} {U:Poly}
  (hr:R≠0) (hu:U≠0) (e:Polyˣ)
  (bound:wdeg wY (Polynomial.C R*U*(e:Poly))≤20678839) :
  R.natDegree≤19 ∧ (U.natDegree=3 → R.natDegree≤16):=by
 rw[wdeg_mul wY (mul_ne_zero (Polynomial.C_ne_zero.mpr hr) hu) e.ne_zero,
    wdeg_mul wY (Polynomial.C_ne_zero.mpr hr) hu] at bound
 have r:R.natDegree*wY≤wdeg wY (Polynomial.C R):=by
  refine (wdegBiDom_ge_natDegree_mul wY R hr).trans ?_
  simpa only [Polynomial.coeff_C_zero,zero_mul,Nat.sub_zero] using
   wdegBiDom_le_of_wdeg_coeff (wY:=wY) (Fpoly:=Polynomial.C R) le_rfl 0
 have u:=B6401FactorBound.wdegBiDom_coeff_le_of_wdeg (wY:=wY) (Fpoly:=U)
   le_rfl U.natDegree (by rw[Polynomial.coeff_natDegree]; exact Polynomial.leadingCoeff_ne_zero.mpr hu)
 -- Keep the weight expressions opaque to arithmetic.
 have total:R.natDegree*1048575 + U.natDegree*1048574≤20678839:=by
  change R.natDegree*wY + U.natDegree*(wY-1)≤20678839
  omega
 omega

private lemma joint_budget65 (l₁ l₂ q c d:ℕ) (h:d≤3) (hl:12000000000000≤l₁) :
  (if d=3 then 113610410082 else 135599419897)+degreeBudget l₁ l₂ q c d≤lineCap l₁ l₂ q c:=by
 interval_cases d <;> simp [lineCap,degreeBudget] <;> omega

private lemma degreeBudget_add (l₁ l₂ q c:ℕ) {a b:ℕ} (h:a+b≤3):
  degreeBudget l₁ l₂ q c a+degreeBudget l₁ l₂ q c b≤degreeBudget l₁ l₂ q c (a+b):=by
 have ha:a≤3:=by omega
 have hb:b≤3:=by omega
 interval_cases a<;>interval_cases b<;>simp_all [degreeBudget]<;>omega
private lemma factorPrice_le (l₁ l₂ q c:ℕ) {F:Poly}
  (hp:1≤F.natDegree) (hd:F.natDegree≤3):
  max l₁ (factorPrice l₁ l₂ q c F)≤degreeBudget l₁ l₂ q c F.natDegree:=by
 classical
 rcases (show F.natDegree=1∨F.natDegree=2∨F.natDegree=3 by omega) with h|h|h <;>
  simp[factorPrice,h,degreeBudget]<;>(try split_ifs)<;>omega
private theorem union_degree (l₁ l₂ q c:ℕ) (m:Multiset Poly) (f:Poly→Finset Fld)
  (hn: ∀ x∈m,x≠0) (hp: ∀ x∈m,1≤x.natDegree) (hd:m.prod.natDegree≤3)
  (hc: ∀ x∈m,(f x).card≤max l₁ (factorPrice l₁ l₂ q c x)):
  (m.toFinset.biUnion f).card≤degreeBudget l₁ l₂ q c m.prod.natDegree:=by
 classical
 induction m using Multiset.induction_on with
 | empty=> simp[degreeBudget]
 | cons x l ih=>
  have hx:=hn x (Multiset.mem_cons_self _ _)
  have hl:=fun a ha=> hn a (Multiset.mem_cons_of_mem ha)
  have h0:l.prod≠0:=Multiset.prod_ne_zero (s:=l) fun h=> hl 0 h rfl
  rw[Multiset.prod_cons,natDegree_mul hx h0] at hd ⊢
  rw[Multiset.toFinset_cons,Finset.biUnion_insert]
  refine (Finset.card_union_le _ _).trans ((Nat.add_le_add ?_ ?_).trans (degreeBudget_add l₁ l₂ q c hd))
  ·exact (hc x (Multiset.mem_cons_self _ _)).trans
    (factorPrice_le l₁ l₂ q c (hp x (Multiset.mem_cons_self _ _)) (by omega))
  ·exact ih hl (fun a ha=> hp a (Multiset.mem_cons_of_mem ha)) (by omega)
    (fun a ha=> hc a (Multiset.mem_cons_of_mem ha))
theorem line_bound_of_factors {linearCap1 linearCap2 quadCap cubicCap:ℕ}
  (hlinear1:12000000000000≤linearCap1)
  (count:PositiveFactorCount linearCap1 linearCap2 quadCap cubicCap):
  LineExactAgreementBound BinaryIRSProfile.domain (wY+1) A
   (lineCap linearCap1 linearCap2 quadCap cubicCap:ℝ):=by
 intro u₀ u₁
 let agr (z:Fld) (Q:Polynomial Fld):Finset Idx:=
  polynomialAgreementSet BinaryIRSProfile.domain (fun i=> u₀ i+z*u₁ i) Q
 let pred (z:Fld):Prop:=
  ∃ P:Polynomial Fld,P.natDegree≤wY ∧
   A≤(agr z P).card∧BadOn6410 u₀ u₁ (agr z P)
 classical
 let S:Finset Fld:=Set.toFinset {z:Fld | pred z}
 have hS_mem: ∀ z:Fld,z∈S↔pred z:=fun z=> by
  simp only[S,Set.mem_toFinset,Set.mem_ofPred_eq]
 have hS_card:(S.card:ℚ)≤((lineCap linearCap1 linearCap2 quadCap cubicCap:ℕ):ℚ):=by
  let P (z:Fld):Polynomial Fld:=
   if hz:z∈S then Classical.choose ((hS_mem z).mp hz) else 0
  let Az (z:Fld):Finset Idx:=agr z (P z)
  have hPspec: ∀ z∈S,(P z).natDegree≤wY∧A≤(Az z).card∧BadOn6410 u₀ u₁ (Az z):=by
   intro z hz;simp only[P,Az,dite_eq_left hz]
   exact Classical.choose_spec ((hS_mem z).mp hz)
  have hmatch: ∀ z∈S,∀ i:Idx,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i:=
   fun z _ i=> by simp only[Az,agr,mem_polynomialAgreementSet]
  let W0:ℕ:=20678839
  obtain ⟨Q,hQ_ne,hQ_D,hQ_deg,hQ_wdeg,hQ_wYZ,van⟩:=
   BinaryHeadroom.first_6410 BinaryIRSProfile.card_index
    BinaryIRSProfile.domain (linePow u₀ u₁ 1) (fun i=> linePow_natDegree_le u₀ u₁ 1 i)
  change wdeg wY Q≤W0 at hQ_wdeg
  obtain ⟨G,hG_ne,hG_D,hG_deg,hG_wdeg,hG_wYZ,vanG⟩:=
   BinaryHeadroom.second_6410 BinaryIRSProfile.card_index
    BinaryIRSProfile.domain (linePow u₀ u₁ 1) (fun i=> linePow_natDegree_le u₀ u₁ 1 i)
  have hG_eval: ∀ z∈S,evalContact (evalZContact G z) (P z)=0:=by
   intro z hz
   refine vanG z (P z) (Az z) (hPspec z hz).1 (hPspec z hz).2.1 ?_
   intro i hi;rw[eval_linePow,pow_one];exact (hmatch z hz i).mp hi
  have hQ_eval: ∀ z∈S,evalContact (evalZContact Q z) (P z)=0:=by
   intro z hz
   refine van z (P z) (Az z) (hPspec z hz).1 (hPspec z hz).2.1 ?_
   intro i hi;rw[eval_linePow,pow_one];exact (hmatch z hz i).mp hi
  let facs:=UniqueFactorizationMonoid.normalizedFactors Q
  let facs0:=facs.filter fun F=> F.natDegree=0
  let facs1:=facs.filter fun F=> 1≤F.natDegree
  have hfacs_split:facs=facs0+facs1:=by
   ext F;simp only[facs0,facs1,Multiset.count_add,Multiset.count_filter]
   by_cases h0:F.natDegree=0
   ·simp[h0]
   ·simp[h0,show 1≤F.natDegree by omega]
  obtain ⟨uQ,huQ⟩:=UniqueFactorizationMonoid.prod_normalizedFactors (a:=Q) hQ_ne
  have hQ_fac:facs0.prod*facs1.prod*(uQ:ContactPoly (Polynomial Fld))=Q:=by
   rw[← Multiset.prod_add,← hfacs_split];exact huQ
  have hfacs0_deg0:facs0.prod.natDegree=0:=by
   have hgen: ∀ m:Multiset (ContactPoly (Polynomial Fld)),(∀ F∈m,F.natDegree=0)→m.prod.natDegree=0:=by
    intro m;induction m using Multiset.induction_on with
    | empty=> intro _;simp
    | cons a s ih=>
      intro h;rw[Multiset.prod_cons]
      exact Nat.eq_zero_of_le_zero (Polynomial.natDegree_mul_le.trans
       (by rw[h a (Multiset.mem_cons_self a s),ih (fun x hx=> h x (Multiset.mem_cons_of_mem hx))]))
   exact hgen facs0 fun F hF=> (Multiset.mem_filter.mp hF).2
  let G0:BiPoly (Polynomial Fld):=facs0.prod.coeff 0
  have hfacs0_eq:facs0.prod=Polynomial.C G0:=Polynomial.eq_C_of_natDegree_eq_zero hfacs0_deg0
  have hG0_ne:G0≠0:=fun h0=> hQ_ne (by rw[← hQ_fac,hfacs0_eq,h0,map_zero,zero_mul,zero_mul])
  have hf1p_ne:facs1.prod≠0:=fun h0=> hQ_ne (by rw[← hQ_fac,h0,mul_zero,zero_mul])
  obtain ⟨deg19,deg16⟩:=joint_degree65 hG0_ne hf1p_ne uQ (by
   rw[← hfacs0_eq,hQ_fac];exact hQ_wdeg)
  have hG0_wYZ:wYZ 1 (Polynomial.C G0)≤714:=by
   have h1:=wYZ_mul 1 (Polynomial.C_ne_zero.mpr hG0_ne) (mul_ne_zero hf1p_ne uQ.ne_zero)
   rw[← mul_assoc,show Polynomial.C G0*facs1.prod*(uQ:ContactPoly (Polynomial Fld))=Q by
    rw[← hfacs0_eq,hQ_fac]] at h1;omega
  let S0:=S.filter fun z=> triEval G0 z (P z)=0
  have residual (b:ℕ) (h:G0.natDegree≤b) :
    (S0.card:ℚ)≤max (714:ℚ) (B6410CubicCase.arklibBoundPowQ 1 b 714):=by
   exact B6410CubicCase.card_le_of_biPoly_pow u₀ u₁ 1 le_rfl G0 b 714 hG0_ne h
    (fun j a=> by simpa only [Polynomial.coeff_C_zero] using natDegree_Z_le_of_wYZ hG0_wYZ 0 j a) S0 P Az
    (fun z hz=> (hPspec z (Finset.mem_filter.mp hz).1).1)
    (fun z hz=> (Finset.mem_filter.mp hz).2)
    (fun z hz=> (hPspec z (Finset.mem_filter.mp hz).1).2.1)
    (fun z hz i hi=> by simpa only [pow_one] using (hmatch z (Finset.mem_filter.mp hz).1 i).mp hi)
    (fun z hz=> (hPspec z (Finset.mem_filter.mp hz).1).2.2)
  have hs0:S0.card≤(if facs1.prod.natDegree=3 then 113610410082 else 135599419897):=by
   split
   ·rename_i full
    have strict:(S0.card:ℚ)<113610410083:=by
     refine (residual 16 (deg16 full)).trans_lt (max_lt (by norm_num) ?_)
     unfold B6410CubicCase.arklibBoundPowQ;norm_num[N,wY,A]
    exact Nat.le_of_lt_succ (by exact_mod_cast strict)
   ·have strict:(S0.card:ℚ)<135599419898:=by
     refine (residual 19 deg19).trans_lt (max_lt (by norm_num) ?_)
     unfold B6410CubicCase.arklibBoundPowQ;norm_num[N,wY,A]
    exact Nat.le_of_lt_succ (by exact_mod_cast strict)
  let SF (F:ContactPoly (Polynomial Fld)):Finset Fld:=S.filter fun z=> evalContact (evalZContact F z) (P z)=0
  have hS_cover: ∀ z∈S,z∈S0∨∃ F∈facs1,z∈SF F:=by
   intro z hz
   have h0:=hQ_eval z hz
   rw[← hQ_fac] at h0
   have hmulZ: ∀ A B:ContactPoly (Polynomial Fld),evalZContact (A*B) z=evalZContact A z*evalZContact B z:=
    fun A B=> by unfold evalZContact;exact Polynomial.map_mul _
   rw[hmulZ,hmulZ,evalContact_mul,evalContact_mul,hfacs0_eq] at h0
   have hu_ne:evalContact (evalZContact (uQ:ContactPoly (Polynomial Fld)) z) (P z)≠0:=by
    rcases uQ.isUnit with ⟨v,hv⟩;intro h0'
    have h1:=congrArg (fun q=> evalContact (evalZContact q z) (P z)) v.mul_inv
    rw[hmulZ,evalContact_mul,hv,h0',zero_mul] at h1
    have:evalContact (evalZContact (1:ContactPoly (Polynomial Fld)) z) (P z)=1:=by
     unfold evalZContact evalContact;simp
    rw[this] at h1;exact one_ne_zero h1.symm
   rcases mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hu_ne) with hG | hFprod
   ·left;exact Finset.mem_filter.mpr ⟨hz,by simpa [evalZContact,evalContact,triEval] using hG⟩
   ·right
    have hgen: ∀ m:Multiset (ContactPoly (Polynomial Fld)),
      evalContact (evalZContact m.prod z) (P z)=0 → ∃ F∈m,evalContact (evalZContact F z) (P z)=0:=by
     intro m;induction m using Multiset.induction_on with
     | empty=> intro h;unfold evalZContact evalContact at h;simp at h
     | cons a s ih=>
       intro h;rw[Multiset.prod_cons,hmulZ,evalContact_mul] at h
       rcases mul_eq_zero.mp h with ha | hs
       ·exact ⟨a,Multiset.mem_cons_self a s,ha⟩
       ·obtain ⟨F,hF,hv⟩:=ih hs;exact ⟨F,Multiset.mem_cons_of_mem hF,hv⟩
    obtain ⟨F,hF,hv⟩:=hgen facs1 hFprod
    exact ⟨F,hF,Finset.mem_filter.mpr ⟨hz,hv⟩⟩
  have hc: ∀ F∈facs1,(SF F).card≤max linearCap1 (factorPrice linearCap1 linearCap2 quadCap cubicCap F):=by
   intro F hF
   have mem:=(Multiset.mem_filter.mp hF).1
   have irr:=UniqueFactorizationMonoid.irreducible_of_normalized_factor F mem
   have dvd:F∣Q:=UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors mem
   have pos:1≤F.natDegree:=(Multiset.mem_filter.mp hF).2
   have back:∀ z∈SF F,z∈S:=fun z hz=>(Finset.mem_filter.mp hz).1
   have onF:∀ z∈SF F,evalContact (evalZContact F z) (P z)=0:=fun z hz=>(Finset.mem_filter.mp hz).2
   by_cases common:F∣G
   ·obtain ⟨H,nH,dH,sH,wH,zH,fH⟩:=common_divisor hQ_ne hQ_D hQ_deg hQ_wdeg
     hG_ne hG_D hG_wYZ irr dvd common
    exact (count u₀ u₁ H F nH dH sH (wH.trans (by decide)) (zH.trans (by decide)) fH irr pos (SF F) P Az
     (fun z hz=> hPspec z (back z hz)) (fun z hz=> hmatch z (back z hz)) onF).trans (le_max_right _ _)
   ·exact (separate_bound u₀ u₁ hQ_ne hQ_deg hQ_wdeg hQ_wYZ hG_ne hG_deg hG_wdeg hG_wYZ
     irr pos dvd common (SF F) P Az (fun z hz=>hPspec z (back z hz))
     (fun z hz=>hmatch z (back z hz)) onF (fun z hz=>hG_eval z (back z hz))).trans
      ((by decide : 6600000000000≤12000000000000).trans (hlinear1.trans (le_max_left _ _)))
  have hn: ∀ F∈facs1,F≠0:=fun F hf=>
   (UniqueFactorizationMonoid.irreducible_of_normalized_factor F (Multiset.mem_filter.mp hf).1).ne_zero
  have hdeg:facs1.prod.natDegree≤3:=by
   have hmul:=congrArg Polynomial.natDegree hQ_fac
   rw[Polynomial.natDegree_mul (mul_ne_zero (hfacs0_eq ▸ Polynomial.C_ne_zero.mpr hG0_ne) hf1p_ne) uQ.ne_zero,
     Polynomial.natDegree_mul (hfacs0_eq ▸ Polynomial.C_ne_zero.mpr hG0_ne) hf1p_ne] at hmul
   omega
  have hsub:S ⊆ S0 ∪ facs1.toFinset.biUnion SF:=by
   intro z hz
   rcases hS_cover z hz with h|⟨F,hF,hzF⟩
   ·exact Finset.mem_union_left _ h
   ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨F,Multiset.mem_toFinset.mpr hF,hzF⟩)
  have hcard:=(Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hpos:=union_degree linearCap1 linearCap2 quadCap cubicCap facs1 SF hn
   (fun F hF=> (Multiset.mem_filter.mp hF).2) hdeg hc
  have hcap:=joint_budget65 linearCap1 linearCap2 quadCap cubicCap _ hdeg hlinear1
  exact_mod_cast hcard.trans ((Nat.add_le_add hs0 hpos).trans hcap)
 have hS_nat:S.card≤lineCap linearCap1 linearCap2 quadCap cubicCap:=by exact_mod_cast hS_card
 refine ⟨S,by exact_mod_cast hS_nat, ?_⟩
 intro z hz P hPdeg hA
 have hPnat:P.natDegree≤wY:=by
  by_cases hP0:P=0
  ·simp[hP0]
  ·have:=(Polynomial.natDegree_lt_iff_degree_lt hP0).mpr hPdeg;omega
 have hnot_bad: ¬ BadOn6410 u₀ u₁ (agr z P):=by
  intro hbad
  exact hz ((hS_mem z).mpr ⟨P,hPnat,hA,hbad⟩)
 unfold BadOn6410 B6407HybridP64.BadOn6407 at hnot_bad;push Not at hnot_bad
 obtain ⟨P₀,P₁,hP₀_deg,hP₁_deg,hagree⟩:=hnot_bad
 have hP₀_lt:P₀.degree<(wY+1:ℕ):=by
  by_cases h0:P₀=0
  ·simp[h0]
  ·exact (Polynomial.natDegree_lt_iff_degree_lt h0).mp (by omega)
 have hP₁_lt:P₁.degree<(wY+1:ℕ):=by
  by_cases h0:P₁=0
  ·simp[h0]
  ·exact (Polynomial.natDegree_lt_iff_degree_lt h0).mp (by omega)
 have hP_eq:P=P₀+Polynomial.C z*P₁:=by
  let D:=P-(P₀+Polynomial.C z*P₁)
  have hD_deg:D.natDegree≤wY:=by
   refine (Polynomial.natDegree_sub_le _ _).trans (max_le hPnat ?_)
   exact (Polynomial.natDegree_add_le _ _).trans (max_le hP₀_deg ((Polynomial.natDegree_C_mul_le _ _).trans hP₁_deg))
  have hD_zero:D=0:=by
   by_contra hDne
   let roots_im:=(agr z P).image BinaryIRSProfile.domain
   have hsub:roots_im ⊆ D.roots.toFinset:=by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i,hi,rfl⟩
    rw[Multiset.mem_toFinset,Polynomial.mem_roots hDne,Polynomial.IsRoot.def]
    have hPi:P.eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i:=
     (mem_polynomialAgreementSet _ _ _ _).mp hi
    have ⟨h0i,h1i⟩:=hagree i hi
    simp[D,Polynomial.eval_sub,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,hPi,h0i,h1i]
   have hcard_r:A≤D.natDegree:=by
    calc
     A≤(agr z P).card:=hA
     _=roots_im.card:=(Finset.card_image_of_injective _ BinaryIRSProfile.domain.injective).symm
     _≤D.roots.toFinset.card:=Finset.card_le_card hsub
     _≤D.roots.card:=Multiset.toFinset_card_le _
     _≤D.natDegree:=Polynomial.card_roots' D
   norm_num[A,wY] at hcard_r hD_deg;omega
  exact sub_eq_zero.mp hD_zero
 refine ⟨P₀,P₁,hP₀_lt,hP₁_lt,hP_eq, ?_⟩
 ext i
 rw[mem_polynomialAgreementSet,mem_commonPolynomialAgreementSet]
 constructor
 ·intro hi;exact hagree i ((mem_polynomialAgreementSet _ _ _ _).mpr hi)
 ·rintro ⟨h0i,h1i⟩;rw[hP_eq];simp[h0i,h1i]
theorem assemble_s3 {linearCap1 linearCap2 quadCap cubicCap listCap:ℕ}
  (linearBound:LinearFactorBound linearCap1 linearCap2)
  (quadraticBound:QuadraticCount quadCap) (cubicBound:CubicCount cubicCap)
  (hlinear1:12000000000000≤linearCap1) (hlinear2:10000000000000≤linearCap2)
  (hbudget:lineCap linearCap1 linearCap2 quadCap cubicCap+listCap≤2^64):
  ∃ mcaCap:ℕ,mcaCap+listCap≤2^64 ∧
   LineExactAgreementBound BinaryIRSProfile.domain (wY+1) A (mcaCap:ℝ):=
 ⟨_,hbudget,line_bound_of_factors hlinear1 (positive_s3 linearBound quadraticBound cubicBound ((by decide : 10000000000000≤12000000000000).trans hlinear1) hlinear2)⟩
end ProximityPrize.SubmissionBinaryLower.B6410FactorAssembly
end UnitFactorAssemblyS36410
