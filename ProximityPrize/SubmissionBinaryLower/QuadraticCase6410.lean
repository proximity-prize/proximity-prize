import ProximityPrize.SubmissionBinaryLower.CertifiedPoint683
import ProximityPrize.SubmissionBinaryLower.GroupOfBinary6410CertsT3Part0
import ProximityPrize.SubmissionBinaryLower.Binary6410CertsT3Part3
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uAnr
open ubl
open uke
open ukI
open uxT
open u1S
open Polynomial ubi ubw umb
open ucn ukp udo
open u3V hiding wdegBiDom
open utP (wdegBiDom)
open ucq u1P ukA
open uAnm
open ukM (A)
open ubx (ufs linePow udz)
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary BCHKSSubstitutionVanish uiw ucV
open scoped BigOperators
local notation (priority := high) "X" => Polynomial.X
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
open udD (uxs u3t uvk
 uqg uxR u5x uu2)
private lemma X_sub_C_pow_dvd_resultant_of_biMultGE {F:Type*} [Field F]
  (x0 y0:F) (f g:BiPoly F) (df mf dg mg:ℕ)
  (hf:biMultGE x0 y0 f mf) (hg:biMultGE x0 y0 g mg)
  (hdf:f.natDegree≤ df) (hdg:g.natDegree≤ dg):
  (X-C x0)^ug0 df mf dg mg∣Polynomial.resultant f g df dg:=by
 have h:=uAHM x0 y0 f g df mf dg mg hf hg hdf hdg
 rw[u8a x0 y0 f g df dg hdf hdg] at h
 exact X_sub_C_pow_dvd_of_comp_shift x0 _ _ h
private lemma uAZ4 {F:Type*} [Field F] {x0 y0:F} {f:BiPoly F} {m1 m2:ℕ}
  (hle:m1≤ m2) (h:biMultGE x0 y0 f m2):biMultGE x0 y0 f m1:=
 fun i j hij=> h i j (lt_of_lt_of_le hij hle)
private lemma uBbt {F:Type*} [Field F] [CharP F 2] (f0:BiPoly F):
  let A0:BiPoly F:= ∑ j∈Finset.range (f0.natDegree/2+1),Polynomial.monomial j (f0.coeff (2*j))
  (∀ j,A0.coeff j=f0.coeff (2*j)) ∧
  f0=Polynomial.expand (Polynomial F) 2 A0+Polynomial.X*f0.derivative:=by
 intro A0
 have hA0_c: ∀ j,A0.coeff j=f0.coeff (2*j):=by
  intro j;dsimp[A0];rw[udi]
  by_cases hj:j<f0.natDegree/2+1
  ·rw[Finset.sum_eq_single j]
   ·simp
   ·intro l _ hne;simp[Polynomial.coeff_monomial,hne]
   ·intro h;exact absurd (Finset.mem_range.mpr hj) h
  ·rw[Finset.sum_eq_zero,Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
   intro l hl;have:=Finset.mem_range.mp hl;simp[Polynomial.coeff_monomial,show l≠j by omega]
 refine ⟨hA0_c, ?_⟩
 rw[Polynomial.ext_iff];intro n
 rw[Polynomial.coeff_add,Polynomial.coeff_expand (by norm_num:0<2)]
 cases n with
 | zero=> simp[hA0_c 0]
 | succ m=>
   rw[Polynomial.coeff_X_mul,Polynomial.coeff_derivative,← Nat.cast_succ]
   by_cases hev:2∣m+1
   ·rw[if_pos hev,hA0_c,show 2*((m+1)/2)=m+1 by omega]
    have hm0:((m+1:ℕ):Polynomial F)=0:=by
     obtain ⟨q,hq⟩:=hev;rw[hq,Nat.cast_mul,Nat.cast_ofNat,CharTwo.two_eq_zero,zero_mul]
    rw[hm0,mul_zero,add_zero]
   ·rw[if_neg hev,zero_add]
    have hm1:((m+1:ℕ):Polynomial F)=1:=by
     have:m+1=2*((m+1)/2)+1:=by omega
     rw[this,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,
      CharTwo.two_eq_zero,zero_mul,zero_add]
    rw[hm1,mul_one]
set_option maxHeartbeats 2000000
set_option maxRecDepth 65536
private lemma uAD5_pars (c:T2Cert) (hchk:ukI.uAD5 c=true) (hm0:c.m≠0) :
  2≤ c.s∧0<c.cHiDen∧0<c.δNum∧0<c.δDen:=by
 unfold ukI.uAD5 at hchk
 have hmne:(c.m != 0)=true:=bne_iff_ne.mpr hm0
 by_contra hbad
 push Not at hbad
 have hfail:(c.cLoDen == 0 || c.cHiDen == 0)=true ∨
   (c.m != 0 && (c.s<2 || c.vx == 0 || c.δNum == 0 || c.δDen == 0))=true:=by
  rcases lt_or_ge c.s 2 with hs | hs
  ·exact Or.inr (by simp[hmne,hs])
  ·rcases Nat.eq_zero_or_pos c.cHiDen with hd | hd
   ·exact Or.inl (by simp[hd])
   ·rcases Nat.eq_zero_or_pos c.δNum with hdn | hdn
    ·exact Or.inr (by simp[hmne,hdn])
    ·rcases Nat.eq_zero_or_pos c.δDen with hdd | hdd
     ·exact Or.inr (by simp[hmne,hdd])
     ·exfalso;have:=hbad hs hd hdn;omega
 rcases hfail with hf | hf
 ·rw[if_pos hf] at hchk; cases hchk
 ·split_ifs at hchk <;> simp_all

private lemma uAD6_pars (c:T3Cert) (hchk:ukI.uAD6 c=true) (hm0:c.m≠0) :
  2≤ c.s∧0<c.cHiDen∧0<c.δNum∧0<c.δDen:=by
 unfold ukI.uAD6 at hchk
 have hmne:(c.m != 0)=true:=bne_iff_ne.mpr hm0
 by_contra hbad;push Not at hbad
 have hfail:(c.cLoDen == 0 || c.cHiDen == 0 || c.dg == 0 || c.dg>c.d1 || c.dg>c.d2)=true ∨
   (c.m != 0 && (c.s<2 || c.vx == 0 || c.δNum == 0 || c.δDen == 0))=true:=by
  rcases lt_or_ge c.s 2 with hs | hs
  ·exact Or.inr (by simp[hmne,hs])
  ·rcases Nat.eq_zero_or_pos c.cHiDen with hd | hd
   ·exact Or.inl (by simp[hd])
   ·rcases Nat.eq_zero_or_pos c.δNum with hdn | hdn
    ·exact Or.inr (by simp[hmne,hdn])
    ·rcases Nat.eq_zero_or_pos c.δDen with hdd | hdd
     ·exact Or.inr (by simp[hmne,hdd])
     ·exfalso;have:=hbad hs hd hdn;omega
 rcases hfail with hf | hf
 ·rw[if_pos hf] at hchk; cases hchk
 ·split_ifs at hchk <;> simp_all

private lemma uBOw_rf0_std {W_F d0 dg dStar W_g:ℕ}
  (hwYpos:0<wY) (hwYQ:(0:ℚ)<(wY:ℚ))
  (f_coord:KerDIdx wY W_F 2→Fld) (y:Idx→Fld) (k:Idx→ℕ)
  (hvan: ∀ i:Idx,twOrdGE (∑ e:KerDIdx wY W_F 2,locC (f_coord e)*udF (BinaryIRSProfile.domain i) (y i) e.1) (k i))
  (g h1 h2:BiPoly Fld)
  (hf0_ne:(∑ e:KerDIdx wY W_F 2,cC (f_coord e)*ucS e.1).coeff 0≠0)
  (hg_ne:g≠0) (hd0_eq:((∑ e:KerDIdx wY W_F 2,cC (f_coord e)*ucS e.1).coeff 0).natDegree=d0)
  (hdg_g:g.natDegree=dg) (hdg_ev:dg % 2=0)
  (hdStar_ge:max ((∑ e:KerDIdx wY W_F 2,cC (f_coord e)*ucS e.1).coeff 0).natDegree
    (max (((∑ e:KerDIdx wY W_F 2,cC (f_coord e)*ucS e.1).coeff 2).natDegree+2)
         (((∑ e:KerDIdx wY W_F 2,cC (f_coord e)*ucS e.1).coeff 1).natDegree+1)) ≤ dStar)
  (hWf0:wdegBi wY ((∑ e:KerDIdx wY W_F 2,cC (f_coord e)*ucS e.1).coeff 0)≤ W_F)
  (hWg_eq:wdegBi wY g=W_g) (hWg_lo:dg*wY≤ W_g)
  (hf1_fac:(∑ e:KerDIdx wY W_F 2,cC (f_coord e)*ucS e.1).coeff 1=g*h1)
  (hf2_fac:(∑ e:KerDIdx wY W_F 2,cC (f_coord e)*ucS e.1).coeff 2=g*h2)
  (hg_d:g.derivative=0)
  (hcop_all: ∀ p:Polynomial (RatFunc Fld),
   p∣((∑ e:KerDIdx wY W_F 2,cC (f_coord e)*ucS e.1).coeff 0).map (algebraMap (Polynomial Fld) (RatFunc Fld)) →
   p∣((∑ e:KerDIdx wY W_F 2,cC (f_coord e)*ucS e.1).coeff 1).map (algebraMap (Polynomial Fld) (RatFunc Fld)) →
   p∣((∑ e:KerDIdx wY W_F 2,cC (f_coord e)*ucS e.1).coeff 2).map (algebraMap (Polynomial Fld) (RatFunc Fld)) →
   IsUnit p)
  (mode:ℕ) (hmode:mode=0∨mode=1) :
  (∑ i:Idx,(uja mode dg dStar (k i) (min (2*k i) (biMult (BinaryIRSProfile.domain i) (y i) g)):ℚ)) ≤
   ((dg:ℚ)*((W_F:ℚ)/(wY:ℚ)-(dStar:ℚ))+(dStar:ℚ)*((W_g:ℚ)/(wY:ℚ)))*(wY:ℚ):=by
 let f0:BiPoly Fld:=(∑ e:KerDIdx wY W_F 2,cC (f_coord e)*ucS e.1).coeff 0
 let ι:Polynomial Fld →+* RatFunc Fld:=algebraMap (Polynomial Fld) (RatFunc Fld)
 have hrel_f0g:IsRelPrime (f0.map ι) (g.map ι):=fun p hp0 hpg=>
  hcop_all p hp0 (hpg.trans ⟨h1.map ι,by rw[hf1_fac,Polynomial.map_mul]⟩)
   (hpg.trans ⟨h2.map ι,by rw[hf2_fac,Polynomial.map_mul]⟩)
 let R:Polynomial Fld:=g.leadingCoeff^(dStar-d0)*Polynomial.resultant f0 g d0 dg
 have hRne:R≠0:=mul_ne_zero (pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.mpr hg_ne))
  (by rw[← hd0_eq,← hdg_g];exact u8Z f0 g hf0_ne hg_ne hrel_f0g)
 have hg_ev: ∀ j,j % 2=1→ g.coeff j=0:=(u1w g).mp hg_d
 have hdvd1:g∣(∑ e:KerDIdx wY W_F 2,cC (f_coord e)*ucS e.1).coeff 1:=by rw[hf1_fac];exact dvd_mul_right _ _
 have hdvd2:g∣(∑ e:KerDIdx wY W_F 2,cC (f_coord e)*ucS e.1).coeff 2:=by rw[hf2_fac];exact dvd_mul_right _ _
 have hd0_le:d0≤ dStar:=hd0_eq ▸ (le_max_left _ _).trans hdStar_ge
 have hdvd: ∀ i∈(Finset.univ:Finset Idx),
   (X-C (BinaryIRSProfile.domain i))^uja mode dg dStar (k i) (min (2*k i) (biMult (BinaryIRSProfile.domain i) (y i) g))∣R:=by
  intro i _
  have hmono:=uDhd mode dg dStar (k i) (by omega)
   (Nat.min_le_right (2*k i) (biMult (BinaryIRSProfile.domain i) (y i) g))
  refine (pow_dvd_pow _ hmono).trans ?_
  have ⟨hvk,hvp⟩:=uCRq hwYpos (BinaryIRSProfile.domain i) (y i) f_coord (hvan i)
   g hg_ne hg_ev hdvd1 hdvd2 dStar hdStar_ge
  rw[hd0_eq,hdg_g] at hvk hvp
  by_cases hk0:k i=0
  ·simp[uja,hk0]
  ·have hk0b:(k i == 0)=false:=beq_false_of_ne hk0
   rcases hmode with rfl | rfl
   ·unfold uja;simp only[hk0b,Bool.false_eq_true, ↓reduceIte,
     show (0 == 3)=false by decide,show (0 == 1 || 0 == 2)=false by decide,uABq]
    exact hvk
   ·unfold uja;simp only[hk0b,Bool.false_eq_true, ↓reduceIte,
     show (1 == 3)=false by decide,show (1 == 1 || 1 == 2)=true by decide,uABq]
    rcases le_total (uk7 dStar (4*k i+4) (dg/2) (biMult (BinaryIRSProfile.domain i) (y i) g) 2-2*dg)
      (((List.range (dStar+1)).map (fun d0'=>
       ug0 d0' (2*k i-2) dg (biMult (BinaryIRSProfile.domain i) (y i) g) +
        (dStar-d0')*(biMult (BinaryIRSProfile.domain i) (y i) g-dg))).foldl Nat.min
         (ug0 0 (2*k i-2) dg (biMult (BinaryIRSProfile.domain i) (y i) g) +
          dStar*(biMult (BinaryIRSProfile.domain i) (y i) g-dg))) with hle | hle
    ·rw[Nat.max_eq_right hle]
     refine (pow_dvd_pow _ (uAvM _ (List.range (dStar+1)) _ d0
      (List.mem_range.mpr (by omega)))).trans hvp
    ·rw[Nat.max_eq_left hle];exact hvk
 have hdeg_lc:g.leadingCoeff.natDegree≤ W_g-dg*wY:=by
  have hnz:=Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hg_ne)
  have hle:=(uoe wY W_g g).mp (le_of_eq hWg_eq) dg _ (by rwa [← hdg_g]);omega
 have hdeg_res:=urX wY W_F W_g d0 dg f0 g hWf0 (le_of_eq hWg_eq) (le_of_eq hd0_eq) (le_of_eq hdg_g)
 have hdeg_R:R.natDegree+dg*dStar*wY≤ dg*W_F+dStar*W_g:=by
  have h1:R.natDegree≤(dStar-d0)*g.leadingCoeff.natDegree+(Polynomial.resultant f0 g d0 dg).natDegree:=
   Polynomial.natDegree_mul_le.trans (Nat.add_le_add_right Polynomial.natDegree_pow_le _)
  have h2:(dStar-d0)*g.leadingCoeff.natDegree≤(dStar-d0)*(W_g-dg*wY):=
   Nat.mul_le_mul_left _ hdeg_lc
  have hmul_le:d0*dg*wY≤ d0*W_g:=by rw[mul_assoc];exact Nat.mul_le_mul_left d0 hWg_lo
  have hsub1:(dStar-d0)*(W_g-dg*wY)+(dStar-d0)*(dg*wY)=(dStar-d0)*W_g:=by
   rw[← mul_add,Nat.sub_add_cancel hWg_lo]
  have hsum_d:(dStar-d0)*W_g+d0*W_g=dStar*W_g:=by rw[← add_mul,Nat.sub_add_cancel hd0_le]
  have hsum_w:(dStar-d0)*(dg*wY)+d0*dg*wY=dg*dStar*wY:=by
   rw[mul_assoc d0,← add_mul,Nat.sub_add_cancel hd0_le];ring
  omega
 have hnat:=uxL BinaryIRSProfile.domain Finset.univ R hRne _ hdvd
 have htot:(∑ i:Idx,uja mode dg dStar (k i) (min (2*k i) (biMult (BinaryIRSProfile.domain i) (y i) g)))+dg*dStar*wY≤ dg*W_F+dStar*W_g:=by omega
 have hQ:((∑ i:Idx,uja mode dg dStar (k i) (min (2*k i) (biMult (BinaryIRSProfile.domain i) (y i) g)):ℕ):ℚ)+(dg:ℚ)*(dStar:ℚ)*(wY:ℚ) ≤
   (dg:ℚ)*(W_F:ℚ)+(dStar:ℚ)*(W_g:ℚ):=by
  have htotQ:(((∑ i:Idx,uja mode dg dStar (k i) (min (2*k i) (biMult (BinaryIRSProfile.domain i) (y i) g)))+dg*dStar*wY:ℕ):ℚ) ≤
    ((dg*W_F+dStar*W_g:ℕ):ℚ):=by exact_mod_cast htot
  rw[Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul] at htotQ
  exact htotQ
 rw[Nat.cast_sum] at hQ
 have heq:((dg:ℚ)*((W_F:ℚ)/(wY:ℚ)-(dStar:ℚ))+(dStar:ℚ)*((W_g:ℚ)/(wY:ℚ)))*(wY:ℚ) =
   (dg:ℚ)*(W_F:ℚ)+(dStar:ℚ)*(W_g:ℚ)-(dg:ℚ)*(dStar:ℚ)*(wY:ℚ):=by
  linear_combination (dg:ℚ)*div_mul_cancel₀ (W_F:ℚ) hwYQ.ne'+(dStar:ℚ)*div_mul_cancel₀ (W_g:ℚ) hwYQ.ne'
 linarith only[hQ,heq]

private lemma uBOw_rf0_2A {W_F d0 d1 d2 dg W_g:ℕ}
  (hwYpos:0<wY) (hwYQ:(0:ℚ)<(wY:ℚ))
  (f_coord:KerDIdx wY W_F 2→Fld) (y:Idx→Fld) (k:Idx→ℕ)
  (hvan: ∀ i:Idx,twOrdGE (∑ e:KerDIdx wY W_F 2,locC (f_coord e)*udF (BinaryIRSProfile.domain i) (y i) e.1) (k i))
  (qX:Polynomial Fld) (gPrim h1 h2:BiPoly Fld)
  (hqX_ne:qX≠0) (hgP_ne:gPrim≠0)
  (hd0_eq:((∑ e:KerDIdx wY W_F 2,cC (f_coord e)*ucS e.1).coeff 0).natDegree=d0)
  (hd1_eq:((∑ e:KerDIdx wY W_F 2,cC (f_coord e)*ucS e.1).coeff 1).natDegree=d1)
  (hd2_eq:((∑ e:KerDIdx wY W_F 2,cC (f_coord e)*ucS e.1).coeff 2).natDegree=d2)
  (hdg_g:(C qX*gPrim).natDegree=dg) (hdg_lo:2≤ dg)
  (hd0_le11:d0≤11) (hd1_le10:d1≤10) (hd2_le8:d2+2≤10)
  (hWf0:wdegBi wY ((∑ e:KerDIdx wY W_F 2,cC (f_coord e)*ucS e.1).coeff 0)≤ W_F)
  (hWg_eq:wdegBi wY (C qX*gPrim)=W_g) (hWg_lo:dg*wY≤ W_g)
  (hf0_d:((∑ e:KerDIdx wY W_F 2,cC (f_coord e)*ucS e.1).coeff 0).derivative=ubi.dXBi ((∑ e:KerDIdx wY W_F 2,cC (f_coord e)*ucS e.1).coeff 1))
  (hf1_fac:(∑ e:KerDIdx wY W_F 2,cC (f_coord e)*ucS e.1).coeff 1=(C qX*gPrim)*h1)
  (hf2_fac:(∑ e:KerDIdx wY W_F 2,cC (f_coord e)*ucS e.1).coeff 2=(C qX*gPrim)*h2)
  (hcop_all: ∀ p:Polynomial (RatFunc Fld),
   p∣((∑ e:KerDIdx wY W_F 2,cC (f_coord e)*ucS e.1).coeff 0).map (algebraMap (Polynomial Fld) (RatFunc Fld)) →
   p∣((∑ e:KerDIdx wY W_F 2,cC (f_coord e)*ucS e.1).coeff 1).map (algebraMap (Polynomial Fld) (RatFunc Fld)) →
   p∣((∑ e:KerDIdx wY W_F 2,cC (f_coord e)*ucS e.1).coeff 2).map (algebraMap (Polynomial Fld) (RatFunc Fld)) →
   IsUnit p)
  (hgP_X2Y2:∀ j i,(gPrim.coeff j).coeff i≠0→i % 2=0∧j % 2=0) :
  (∑ i:Idx,(uja 3 dg 10 (k i) (min (2*k i) (biMult (BinaryIRSProfile.domain i) (y i) (C qX*gPrim))):ℚ)) ≤
   ((dg:ℚ)*((W_F:ℚ)/(wY:ℚ)-(10:ℚ))+(10:ℚ)*((W_g:ℚ)/(wY:ℚ)))*(wY:ℚ):=by
 let f0:BiPoly Fld:=(∑ e:KerDIdx wY W_F 2,cC (f_coord e)*ucS e.1).coeff 0
 let g:BiPoly Fld:=C qX*gPrim
 let ι:Polynomial Fld →+* RatFunc Fld:=algebraMap (Polynomial Fld) (RatFunc Fld)
 have hι:Function.Injective ι:=IsFractionRing.injective (Polynomial Fld) (RatFunc Fld)
 have hg_ne:g≠0:=mul_ne_zero (Polynomial.C_ne_zero.mpr hqX_ne) hgP_ne
 let A0:BiPoly Fld:= ∑ j∈Finset.range (f0.natDegree/2+1),Polynomial.monomial j (f0.coeff (2*j))
 have ⟨hA0_c,hf0_sp⟩:=uBbt f0
 let A0exp:BiPoly Fld:=Polynomial.expand (Polynomial Fld) 2 A0
 have hA0_deg:2*A0.natDegree≤10:=by
  have hle:A0.natDegree≤ f0.natDegree/2:=by
   rw[Polynomial.natDegree_le_iff_coeff_eq_zero];intro j hj
   rw[hA0_c];exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hf0_d:f0.natDegree=d0:=hd0_eq
  omega
 have hdA_eq:A0exp.natDegree=2*A0.natDegree:=by dsimp[A0exp];rw[Polynomial.natDegree_expand,mul_comm]
 have hWA0:wdegBi wY A0exp≤ W_F:=by
  rw[uoe];intro j i hnz
  dsimp[A0exp] at hnz
  rw[Polynomial.coeff_expand (by norm_num:0<2)] at hnz
  split_ifs at hnz with hj
  ·rw[hA0_c,show 2*(j/2)=j by omega] at hnz
   exact (uoe wY W_F f0).mp hWf0 j i hnz
  ·simp at hnz
 have hgP_dvd_dX:gPrim∣f0.derivative:=by
  rw[hf0_d,hf1_fac]
  rw[mul_assoc,ubi.dXBi_mul]
  have hdX_gP:ubi.dXBi gPrim=0:=
   (uAss gPrim).mpr fun j i hi=> by
    by_contra hnz;have:=hgP_X2Y2 j i hnz;omega
  rw[ubi.dXBi_mul,hdX_gP,zero_mul,zero_add]
  exact dvd_add ⟨ubi.dXBi (C qX)*h1,by ring⟩ ⟨C qX*ubi.dXBi h1,by ring⟩
 have hrel_A0g:IsRelPrime (A0exp.map ι) (g.map ι):=by
  intro p hpA hpg
  have hqU:IsUnit (C (ι qX):Polynomial (RatFunc Fld)):=
   Polynomial.isUnit_C.mpr (IsUnit.mk0 _ (fun h=> hqX_ne (hι (h.trans (map_zero ι).symm))))
  have hpgP:p∣gPrim.map ι:=by
   dsimp[g] at hpg;rw[Polynomial.map_mul,Polynomial.map_C] at hpg
   rcases hqU with ⟨u,hu⟩;rw[← hu] at hpg
   rcases hpg with ⟨w,hw⟩
   exact ⟨(↑u⁻¹:Polynomial (RatFunc Fld))*w,by
    have:=congrArg ((↑u⁻¹:Polynomial (RatFunc Fld)) * ·) hw
    simp only[← mul_assoc,Units.inv_mul,one_mul] at this
    rw[this];ring⟩
  have hp_f0:p∣f0.map ι:=by
   rw[hf0_sp,Polynomial.map_add,Polynomial.map_mul]
   refine dvd_add hpA (dvd_mul_of_dvd_right (hpgP.trans ?_) _)
   rcases hgP_dvd_dX with ⟨w,hw⟩;exact ⟨w.map ι,by rw[hw,Polynomial.map_mul]⟩
  exact hcop_all p hp_f0
   (hpg.trans ⟨h1.map ι,by rw[hf1_fac,Polynomial.map_mul]⟩)
   (hpg.trans ⟨h2.map ι,by rw[hf2_fac,Polynomial.map_mul]⟩)
 have hA0_ne:A0exp≠0:=by
  intro h0
  have hg_nu: ¬ IsUnit (g.map ι):=by
   intro hu;have:=Polynomial.natDegree_eq_zero_of_isUnit hu
   rw[Polynomial.natDegree_map_eq_of_injective hι,hdg_g] at this;omega
  exact hg_nu (hrel_A0g (by rw[h0,Polynomial.map_zero];exact dvd_zero _) dvd_rfl)
 let R:Polynomial Fld:=g.leadingCoeff^(10-A0exp.natDegree)*Polynomial.resultant A0exp g A0exp.natDegree dg
 have hRne:R≠0:=mul_ne_zero (pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.mpr hg_ne))
  (by rw[← hdg_g];exact u8Z A0exp g hA0_ne hg_ne hrel_A0g)
 have hdvd1:gPrim∣(∑ e:KerDIdx wY W_F 2,cC (f_coord e)*ucS e.1).coeff 1:=by rw[hf1_fac];exact ⟨C qX*h1,by ring⟩
 have hdvd2:gPrim∣(∑ e:KerDIdx wY W_F 2,cC (f_coord e)*ucS e.1).coeff 2:=by rw[hf2_fac];exact ⟨C qX*h2,by ring⟩
 have hdvd: ∀ i∈(Finset.univ:Finset Idx),
   (X-C (BinaryIRSProfile.domain i))^uja 3 dg 10 (k i) (min (2*k i) (biMult (BinaryIRSProfile.domain i) (y i) g))∣R:=by
  intro i _
  refine (pow_dvd_pow _ (uDhc dg 10 (k i) _)).trans ?_
  have hord:=uCRp hwYpos (BinaryIRSProfile.domain i) (y i) f_coord (hvan i)
   qX gPrim A0 hqX_ne hgP_ne hgP_X2Y2 hA0_c hdvd1 hdvd2
   10 (by decide) hA0_deg (hd1_eq ▸ hd1_le10) (hd2_eq ▸ hd2_le8)
  simpa only [g,A0exp,hdg_g] using hord
 have hdeg_lc:g.leadingCoeff.natDegree≤ W_g-dg*wY:=by
  have hnz:=Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hg_ne)
  have hle:=(uoe wY W_g g).mp (le_of_eq hWg_eq) dg _ (by rwa [← hdg_g]);omega
 have hdeg_res:=urX wY W_F W_g A0exp.natDegree dg A0exp g hWA0 (le_of_eq hWg_eq) le_rfl (le_of_eq hdg_g)
 have hdeg_R:R.natDegree+dg*10*wY≤ dg*W_F+10*W_g:=by
  have h1:R.natDegree≤(10-A0exp.natDegree)*g.leadingCoeff.natDegree +
    (Polynomial.resultant A0exp g A0exp.natDegree dg).natDegree:=
   Polynomial.natDegree_mul_le.trans (Nat.add_le_add_right Polynomial.natDegree_pow_le _)
  have h2:(10-A0exp.natDegree)*g.leadingCoeff.natDegree≤(10-A0exp.natDegree)*(W_g-dg*wY):=
   Nat.mul_le_mul_left _ hdeg_lc
  have hdA_le:A0exp.natDegree≤10:=by omega
  have hmul_le:A0exp.natDegree*dg*wY≤ A0exp.natDegree*W_g:=by
   rw[mul_assoc];exact Nat.mul_le_mul_left A0exp.natDegree hWg_lo
  have hsub1:(10-A0exp.natDegree)*(W_g-dg*wY)+(10-A0exp.natDegree)*(dg*wY) =
    (10-A0exp.natDegree)*W_g:=by rw[← mul_add,Nat.sub_add_cancel hWg_lo]
  have hsum_d:(10-A0exp.natDegree)*W_g+A0exp.natDegree*W_g=10*W_g:=by
   rw[← add_mul,Nat.sub_add_cancel hdA_le]
  have hsum_w:(10-A0exp.natDegree)*(dg*wY)+A0exp.natDegree*dg*wY=dg*10*wY:=by
   rw[mul_assoc A0exp.natDegree,← add_mul,Nat.sub_add_cancel hdA_le];ring
  omega
 have hnat:=uxL BinaryIRSProfile.domain Finset.univ R hRne _ hdvd
 have htot:(∑ i:Idx,uja 3 dg 10 (k i) (min (2*k i) (biMult (BinaryIRSProfile.domain i) (y i) g)))+dg*10*wY≤ dg*W_F+10*W_g:=by omega
 have hQ:((∑ i:Idx,uja 3 dg 10 (k i) (min (2*k i) (biMult (BinaryIRSProfile.domain i) (y i) g)):ℕ):ℚ)+(dg:ℚ)*10*(wY:ℚ) ≤
   (dg:ℚ)*(W_F:ℚ)+10*(W_g:ℚ):=by
  have htotQ:(((∑ i:Idx,uja 3 dg 10 (k i) (min (2*k i) (biMult (BinaryIRSProfile.domain i) (y i) g)))+dg*10*wY:ℕ):ℚ) ≤
    ((dg*W_F+10*W_g:ℕ):ℚ):=by exact_mod_cast htot
  rw[Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat] at htotQ
  exact htotQ
 rw[Nat.cast_sum] at hQ
 have heq:((dg:ℚ)*((W_F:ℚ)/(wY:ℚ)-10)+10*((W_g:ℚ)/(wY:ℚ)))*(wY:ℚ) =
   (dg:ℚ)*(W_F:ℚ)+10*(W_g:ℚ)-(dg:ℚ)*10*(wY:ℚ):=by
  linear_combination (dg:ℚ)*div_mul_cancel₀ (W_F:ℚ) hwYQ.ne'+10*div_mul_cancel₀ (W_g:ℚ) hwYQ.ne'
 linarith only[hQ,heq]

theorem uBOw {W_F:ℕ} (f_coord:KerDIdx wY W_F 2→Fld)
  (y:Idx→Fld) (k:Idx→ℕ)
  (hvan: ∀ i:Idx,twOrdGE (∑ e:KerDIdx wY W_F 2,locC (f_coord e)*udF (BinaryIRSProfile.domain i) (y i) e.1) (k i))
  (P:Polynomial Fld) (hPdeg:P.natDegree≤ wY)
  (Az:Finset Idx) (hAz:A≤ Az.card)
  (hagree: ∀ i∈Az,P.eval (BinaryIRSProfile.domain i)=y i)
  (hf1_ne:(∑ e:KerDIdx wY W_F 2,cC (f_coord e)*ucS e.1).coeff 1≠0)
  (hf2_ne:(∑ e:KerDIdx wY W_F 2,cC (f_coord e)*ucS e.1).coeff 2≠0)
  (hf1_P_ne:((∑ e:KerDIdx wY W_F 2,cC (f_coord e)*ucS e.1).coeff 1).eval P≠0)
  (hf2_P_ne:((∑ e:KerDIdx wY W_F 2,cC (f_coord e)*ucS e.1).coeff 2).eval P≠0)
  (hWF_hi:(W_F:ℚ)/(wY:ℚ)≤ cMax)
  (hcop_all: ∀ p:Polynomial (RatFunc Fld),
   p∣((∑ e:KerDIdx wY W_F 2,cC (f_coord e)*ucS e.1).coeff 0).map (algebraMap (Polynomial Fld) (RatFunc Fld)) →
   p∣((∑ e:KerDIdx wY W_F 2,cC (f_coord e)*ucS e.1).coeff 1).map (algebraMap (Polynomial Fld) (RatFunc Fld)) →
   p∣((∑ e:KerDIdx wY W_F 2,cC (f_coord e)*ucS e.1).coeff 2).map (algebraMap (Polynomial Fld) (RatFunc Fld)) →
   IsUnit p):
  (∃ (m s cHiNum cHiDen δNum δDen:ℕ),
   0 < m∧2≤ s∧0<cHiDen∧0<δNum∧0<δDen ∧
   (W_F:ℚ)/(wY:ℚ)≤(cHiNum:ℚ)/(cHiDen:ℚ) ∧
   (δNum:ℚ)/(δDen:ℚ) <
    ukI.vquotLbQ 2 m s ((W_F:ℚ)/(wY:ℚ))-(∑ i:Idx,rankDiffQ 2 m s (k i))/(N:ℚ) ∧
   checkPrice 2 m s cHiNum cHiDen δNum δDen 1=true)∨uje.Recovery W_F k Az:=by
 set Fpoly:ContactPoly Fld:= ∑ e:KerDIdx wY W_F 2,cC (f_coord e)*ucS e.1
 set f0:BiPoly Fld:=Fpoly.coeff 0
 set f1:BiPoly Fld:=Fpoly.coeff 1
 set f2:BiPoly Fld:=Fpoly.coeff 2
 set d0:ℕ:=f0.natDegree
 set d1:ℕ:=f1.natDegree
 set d2:ℕ:=f2.natDegree
 let ι:Polynomial Fld →+* RatFunc Fld:=algebraMap (Polynomial Fld) (RatFunc Fld)
 have hι:Function.Injective ι:=IsFractionRing.injective (Polynomial Fld) (RatFunc Fld)
 have hwYpos:0<wY:=by norm_num[wY]
 have hwYQ:(0:ℚ)<(wY:ℚ):=by exact_mod_cast hwYpos
 have hFmem:contactDeriv Fpoly=0∧Fpoly.natDegree≤2∧wdeg wY Fpoly≤ W_F:=
  (upr (by norm_num[wY]) Fpoly).mpr ⟨f_coord,rfl,fun c' hc'=> by
   funext ⟨⟨k',r',b',a'⟩,he⟩
   have hr:=((uew wY W_F 2 hwYpos k' r' b' a').mp he).1
   rcases (show r'=0∨r'=1 by omega) with rfl | rfl
   ·have h:=congrArg (fun Q:ContactPoly Fld=> ((Q.coeff k').coeff (2*b')).coeff (2*a')) hc'
    dsimp only[Fpoly] at h;rw[uha hwYpos,uha hwYpos] at h
    simpa [he] using h.symm
   ·have h:=congrArg (fun Q:ContactPoly Fld=> ((Q.coeff k').coeff (2*b'+1)).coeff (2*a')) hc'
    dsimp only[Fpoly] at h;rw[uha hwYpos,uha hwYpos] at h
    have h1:(2*b'+1) % 2=1:=by omega
    have h2:(2*a') % 2=0:=by omega
    have h3:(2*b'+1)/2=b':=by omega
    have h4:(2*a')/2=a':=by omega
    simpa [h1,h2,h3,h4,he] using h.symm⟩
 have ⟨_,hd2_ev,_,hd1_par,hf0_d,hd0_par⟩:=uAUY hFmem.1 hFmem.2.1
 have hWf0:wdegBi wY f0≤ W_F:=by simpa using uACg hFmem.2.2 0
 have hWf1:wdegBi wY f1+(wY-1)≤ W_F:=by
  simpa only [one_mul] using u3Q hFmem.2.2 1 hf1_ne
 have hWf2:wdegBi wY f2+2*(wY-1)≤ W_F:=u3Q hFmem.2.2 2 hf2_ne
 have hWF_le_nat:2*W_F≤51*wY:=by
  have:2*(W_F:ℚ)≤51*(wY:ℚ):=by
   have hlegacy:(W_F:ℚ)/(wY:ℚ)≤51/2:=hWF_hi.trans (by norm_num[cMax])
   have:=(div_le_div_iff₀ hwYQ (by norm_num:(0:ℚ)<2)).mp hlegacy;linarith
  exact_mod_cast this
 have hd_wdeg: ∀ h:BiPoly Fld,h≠0→h.natDegree*wY≤ wdegBi wY h:=fun h hne=> by
  have hlc:=Polynomial.leadingCoeff_ne_zero.mpr hne
  have hle:=(uoe wY (wdegBi wY h) h).mp le_rfl h.natDegree _ (Polynomial.leadingCoeff_ne_zero.mpr hlc)
  omega
 have hd1_wY:d1*wY≤ wdegBi wY f1:=hd_wdeg f1 hf1_ne
 have hd2_wY:d2*wY≤ wdegBi wY f2:=hd_wdeg f2 hf2_ne
 have hWf1':wdegBi wY f1+1048574≤ W_F:=hWf1
 have hWf2':wdegBi wY f2+2*1048574≤ W_F:=hWf2
 have hd1_wY':d1*1048575≤ wdegBi wY f1:=hd1_wY
 have hd2_wY':d2*1048575≤ wdegBi wY f2:=hd2_wY
 have hWF_le':2*W_F≤51*1048575:=hWF_le_nat
 change d2 % 2=0 at hd2_ev
 have hd2_le22:d2≤22:=by omega
 have hd1_le24:d1≤24:=by omega
 have hords_all: ∀ i:Idx,
   biMultGE (BinaryIRSProfile.domain i) (y i) f1 (2*k i-1) ∧
   biMultGE (BinaryIRSProfile.domain i) (y i) f2 (2*k i-2):=fun i=> by
  have h:=uAUX hwYpos (BinaryIRSProfile.domain i) (y i) f_coord (hvan i)
  exact ⟨h.2.1,h.2.2.1⟩
 obtain ⟨qX,gPrim,h1,h2,hqX_ne,hgP_prim,hgP_ne,hh1_ne,hh2_ne,
  hf1_fac,hf2_fac,hrel_h,hgP_d,hg_d,hh2_d,hdg_eq,hdg_ev,hdvd_dX⟩:=
  uCRo hFmem.1 hFmem.2.1 hf1_ne hf2_ne
 set g:BiPoly Fld:=C qX*gPrim
 change f1=g*h1 at hf1_fac
 change f2=g*h2 at hf2_fac
 change f0.derivative=ubi.dXBi f1 at hf0_d
 set dg:ℕ:=gPrim.natDegree
 have hg_ne:g≠0:=mul_ne_zero (Polynomial.C_ne_zero.mpr hqX_ne) hgP_ne
 have hdg_g:g.natDegree=dg:=hdg_eq
 have hd1_eq:d1=dg+h1.natDegree:=by
  dsimp[d1];rw[hf1_fac,Polynomial.natDegree_mul hg_ne hh1_ne,hdg_g]
 have hd2_eq:d2=dg+h2.natDegree:=by
  dsimp[d2];rw[hf2_fac,Polynomial.natDegree_mul hg_ne hh2_ne,hdg_g]
 have hsum_lc: ∀ (h:BiPoly Fld) (hne:h≠0) (W_h:ℕ) (hWh:wdegBi wY h≤ W_h) (r:Idx→ℕ),
   (∀ i,biMultGE (BinaryIRSProfile.domain i) (y i) h (r i)) →
   ∑ i:Idx,(r i-h.natDegree)≤ W_h-h.natDegree*wY:=by
  intro h hne W_h hWh r hr
  have hdvd: ∀ i∈(Finset.univ:Finset Idx),
    (X-C (BinaryIRSProfile.domain i))^(r i-h.natDegree)∣h.leadingCoeff:=fun i _=>
   u8C (BinaryIRSProfile.domain i) (y i) h h.natDegree (r i) rfl (hr i)
  have hdeg_lc:h.leadingCoeff.natDegree≤ W_h-h.natDegree*wY:=by
   have hnz:=Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hne)
   have hle:=(uoe wY W_h h).mp hWh h.natDegree _ hnz;omega
  exact (uxL BinaryIRSProfile.domain Finset.univ h.leadingCoeff
   (Polynomial.leadingCoeff_ne_zero.mpr hne) _ hdvd).trans hdeg_lc
 by_cases hdg0:dg=0
 ·
  have hlo_t2:((max (d2+2) (d1+1)*wY-2:ℕ):ℚ)/(wY:ℚ)≤(W_F:ℚ)/(wY:ℚ):=by
   apply div_le_div_of_nonneg_right _ hwYQ.le
   have h1:(d2+2)*wY-2≤ W_F:=by change (d2+2)*1048575-2≤ W_F;omega
   have h2:(d1+1)*wY-2≤ W_F:=by change (d1+1)*1048575-2≤ W_F;omega
   have h3:max (d2+2) (d1+1)*wY-2≤ W_F:=by
    rcases le_total (d2+2) (d1+1) with hle | hle
    ·rw[Nat.max_eq_right hle];exact h2
    ·rw[Nat.max_eq_left hle];exact h1
   exact_mod_cast h3
  obtain ⟨c,hc_mem,hcd1,hcd2,hc_entry,hc_lo,hc_hi⟩:=
   uCBq d1 d2 hd2_le22 hd2_ev hd1_le24 hd1_par ((W_F:ℚ)/(wY:ℚ)) hlo_t2 hWF_hi
  have hf1_sum:(∑ i∈Az,((2*k i-1:ℕ):ℚ))≤((W_F:ℚ)/(wY:ℚ)-1)*(wY:ℚ)+1:=by
   have hnat:=u8v BinaryIRSProfile.domain Az wY (W_F-(wY-1)) f1 P
    (fun i=> 2*k i-1) hPdeg (by omega) hf1_P_ne (fun i hi=> by rw[hagree i hi];exact (hords_all i).1)
   have hQ:((∑ i∈Az,(2*k i-1):ℕ):ℚ)≤((W_F-(wY-1):ℕ):ℚ):=by exact_mod_cast hnat
   rw[Nat.cast_sum,Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one] at hQ
   have heq:((W_F:ℚ)/(wY:ℚ)-1)*(wY:ℚ)+1=(W_F:ℚ)-((wY:ℚ)-1):=by
    linear_combination div_mul_cancel₀ (W_F:ℚ) hwYQ.ne'
   linarith only[hQ,heq]
  have hf2_sum:(∑ i∈Az,((2*k i-2:ℕ):ℚ))≤((W_F:ℚ)/(wY:ℚ)-2)*(wY:ℚ)+2:=by
   have hnat:=u8v BinaryIRSProfile.domain Az wY (W_F-2*(wY-1)) f2 P
    (fun i=> 2*k i-2) hPdeg (by omega) hf2_P_ne (fun i hi=> by rw[hagree i hi];exact (hords_all i).2)
   have hQ:((∑ i∈Az,(2*k i-2):ℕ):ℚ)≤((W_F-2*(wY-1):ℕ):ℚ):=by exact_mod_cast hnat
   rw[Nat.cast_sum,Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_ofNat,Nat.cast_one] at hQ
   have heq:((W_F:ℚ)/(wY:ℚ)-2)*(wY:ℚ)+2=(W_F:ℚ)-2*((wY:ℚ)-1):=by
    linear_combination div_mul_cancel₀ (W_F:ℚ) hwYQ.ne'
   linarith only[hQ,heq]
  have hlc1_sum:(∑ i:Idx,((2*k i-1-c.d1:ℕ):ℚ)) ≤
    ((W_F:ℚ)/(wY:ℚ)-1-(c.d1:ℚ))*(wY:ℚ)+1:=by
   rw[hcd1]
   have hnat:=hsum_lc f1 hf1_ne (W_F-(wY-1)) (by omega) (fun i=> 2*k i-1) (fun i=> (hords_all i).1)
   have hQ:((∑ i:Idx,(2*k i-1-d1):ℕ):ℚ)≤((W_F-(wY-1)-d1*wY:ℕ):ℚ):=by
    exact_mod_cast hnat
   rw[Nat.cast_sum,Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_sub (by omega),
    Nat.cast_mul,Nat.cast_one] at hQ
   have heq:((W_F:ℚ)/(wY:ℚ)-1-(d1:ℚ))*(wY:ℚ)+1 =
     (W_F:ℚ)-((wY:ℚ)-1)-(d1:ℚ)*(wY:ℚ):=by linear_combination div_mul_cancel₀ (W_F:ℚ) hwYQ.ne'
   linarith only[hQ,heq]
  have hlc2_sum:(∑ i:Idx,((2*k i-2-c.d2:ℕ):ℚ)) ≤
    ((W_F:ℚ)/(wY:ℚ)-2-(c.d2:ℚ))*(wY:ℚ)+2:=by
   rw[hcd2]
   have hnat:=hsum_lc f2 hf2_ne (W_F-2*(wY-1)) (by omega) (fun i=> 2*k i-2) (fun i=> (hords_all i).2)
   have hQ:((∑ i:Idx,(2*k i-2-d2):ℕ):ℚ)≤((W_F-2*(wY-1)-d2*wY:ℕ):ℚ):=by
    exact_mod_cast hnat
   rw[Nat.cast_sum,Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_mul,
    Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at hQ
   have heq:((W_F:ℚ)/(wY:ℚ)-2-(d2:ℚ))*(wY:ℚ)+2 =
     (W_F:ℚ)-2*((wY:ℚ)-1)-(d2:ℚ)*(wY:ℚ):=by linear_combination div_mul_cancel₀ (W_F:ℚ) hwYQ.ne'
   linarith only[hQ,heq]
  have hres_sum:1≤ c.d1∧2≤ c.d2 →
    (∑ i:Idx,(ug0 c.d1 (2*k i-1) c.d2 (2*k i-2):ℚ)) ≤
     ((c.d2:ℚ)*((W_F:ℚ)/(wY:ℚ)-1)+(c.d1:ℚ)*((W_F:ℚ)/(wY:ℚ)-2) -
      (c.d1:ℚ)*(c.d2:ℚ))*(wY:ℚ)+((c.d2:ℚ)+2*(c.d1:ℚ)):=by
   rw[hcd1,hcd2];intro _
   have hgU:IsUnit (g.map ι):=by
    have hgd0:(g.map ι).natDegree=0:=by
     rw[Polynomial.natDegree_map_eq_of_injective hι,hdg_g,hdg0]
    have hC:=Polynomial.eq_C_of_natDegree_eq_zero hgd0
    have hc0:(g.map ι).coeff 0≠0:=fun h0=>
     ((Polynomial.map_ne_zero_iff hι).mpr hg_ne) (by rw[hC,h0,map_zero])
    rw[hC];exact Polynomial.isUnit_C.mpr (IsUnit.mk0 _ hc0)
   have hrel_f:IsRelPrime (f1.map ι) (f2.map ι):=by
    intro p hp1 hp2
    have h1:p∣h1.map ι:=by
     rw[hf1_fac,Polynomial.map_mul] at hp1
     rcases hgU with ⟨u,hu⟩;rw[← hu] at hp1
     rcases hp1 with ⟨w,hw⟩
     exact ⟨(↑u⁻¹:Polynomial (RatFunc Fld))*w,by
      have:=congrArg ((↑u⁻¹:Polynomial (RatFunc Fld)) * ·) hw
      simp only[← mul_assoc,Units.inv_mul,one_mul] at this
      rw[this];ring⟩
    have h2:p∣h2.map ι:=by
     rw[hf2_fac,Polynomial.map_mul] at hp2
     rcases hgU with ⟨u,hu⟩;rw[← hu] at hp2
     rcases hp2 with ⟨w,hw⟩
     exact ⟨(↑u⁻¹:Polynomial (RatFunc Fld))*w,by
      have:=congrArg ((↑u⁻¹:Polynomial (RatFunc Fld)) * ·) hw
      simp only[← mul_assoc,Units.inv_mul,one_mul] at this
      rw[this];ring⟩
    exact hrel_h h1 h2
   have hRne:Polynomial.resultant f1 f2 d1 d2≠0:=
    u8Z f1 f2 hf1_ne hf2_ne hrel_f
   have hdvd: ∀ i∈(Finset.univ:Finset Idx),
     (X-C (BinaryIRSProfile.domain i))^ug0 d1 (2*k i-1) d2 (2*k i-2) ∣
      Polynomial.resultant f1 f2 d1 d2:=fun i _=>
    X_sub_C_pow_dvd_resultant_of_biMultGE (BinaryIRSProfile.domain i) (y i) f1 f2 d1 (2*k i-1) d2 (2*k i-2)
     (hords_all i).1 (hords_all i).2 le_rfl le_rfl
   have hdeg_R:=urX wY (W_F-(wY-1)) (W_F-2*(wY-1)) d1 d2 f1 f2
    (by omega) (by omega) le_rfl le_rfl
   have hnat:=(uxL BinaryIRSProfile.domain Finset.univ _ hRne _ hdvd).trans hdeg_R
   have hQ:((∑ i:Idx,ug0 d1 (2*k i-1) d2 (2*k i-2):ℕ):ℚ) ≤
     ((d2*(W_F-(wY-1))+d1*(W_F-2*(wY-1))-d1*d2*wY:ℕ):ℚ):=by
    exact_mod_cast hnat
   rw[Nat.cast_sum] at hQ
   have hsub_ge:d1*d2*wY≤ d2*(W_F-(wY-1))+d1*(W_F-2*(wY-1)):=
    calc
     d1*d2*wY=d2*(d1*wY):=by ring
     _≤ d2*(W_F-(wY-1)):=Nat.mul_le_mul_left d2 (by omega)
     _≤_:=Nat.le_add_right _ _
   rw[Nat.cast_sub hsub_ge,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,
    Nat.cast_sub (by omega:wY-1≤ W_F),Nat.cast_sub (by omega:2*(wY-1)≤ W_F),Nat.cast_mul,
    Nat.cast_sub (by omega:1≤ wY),Nat.cast_one,show ((2:ℕ):ℚ)=2 by norm_num] at hQ
   have heq:((d2:ℚ)*((W_F:ℚ)/(wY:ℚ)-1)+(d1:ℚ)*((W_F:ℚ)/(wY:ℚ)-2) -
     (d1:ℚ)*(d2:ℚ))*(wY:ℚ)+((d2:ℚ)+2*(d1:ℚ)) =
     (d2:ℚ)*((W_F:ℚ)-((wY:ℚ)-1))+(d1:ℚ)*((W_F:ℚ)-2*((wY:ℚ)-1)) -
      (d1:ℚ)*(d2:ℚ)*(wY:ℚ):=by linear_combination ((d2:ℚ)+(d1:ℚ))*div_mul_cancel₀ (W_F:ℚ) hwYQ.ne'
   linarith only[hQ,heq]
  by_cases recover:uje.recover77 c=true
  ·exact Or.inr (uje.uDhZ c W_F d1 d2 k Az recover hcd1 hc_lo hc_hi hAz hf1_sum hlc1_sum)
  have hchk:ukI.uAD5 c=true:=by
   have hfalse:=Bool.eq_false_iff.mpr recover
   simpa only [uls,hfalse,Bool.false_or] using hc_entry
  have ⟨hm0,hsurp_fn⟩:=ukI.uBcz c hchk ((W_F:ℚ)/(wY:ℚ)) hc_lo hc_hi Az hAz k
   hf1_sum hf2_sum hlc1_sum hlc2_sum hres_sum
  have hmpos:0<c.m:=Nat.pos_of_ne_zero hm0
  have ⟨hsurp,hcap⟩:=hsurp_fn hmpos
  have hpars:=uAD5_pars c hchk hm0
  exact Or.inl ⟨c.m,c.s,c.cHiNum,c.cHiDen,c.δNum,c.δDen,hmpos,hpars.1,
   hpars.2.1,hpars.2.2.1,hpars.2.2.2,hc_hi,hsurp,hcap⟩
 ·
  have hdg_lo:2≤ dg:=by omega
  have hf0_ne:f0≠0:=by
   intro h0
   have hg_nu: ¬ IsUnit (g.map ι):=by
    intro hu;have:=Polynomial.natDegree_eq_zero_of_isUnit hu
    rw[Polynomial.natDegree_map_eq_of_injective hι,hdg_g] at this;omega
   exact hg_nu (hcop_all (g.map ι) (by rw[h0,Polynomial.map_zero];exact dvd_zero _)
    ⟨h1.map ι,by rw[hf1_fac,Polynomial.map_mul]⟩
    ⟨h2.map ι,by rw[hf2_fac,Polynomial.map_mul]⟩)
  set dStar:ℕ:=max d0 (max (d2+2) (d1+1))
  have hdStar_spec:dStar=max (d2+2) (d1+1) ∨
    (max (d2+2) (d1+1)<dStar∧dStar≤24∧dStar % 2=0):=by
   by_cases hle:d0≤ max (d2+2) (d1+1)
   ·exact Or.inl (Nat.max_eq_right hle)
   ·right
    have heq:dStar=d0:=Nat.max_eq_left (by omega)
    change d0≤ d1+1∨d0 % 2=0 at hd0_par
    have hd0_ev:d0 % 2=0:=hd0_par.resolve_left (by omega)
    have hd0_wY:d0*1048575≤ W_F:=(hd_wdeg f0 hf0_ne).trans hWf0
    exact ⟨by omega,by omega,by omega⟩
  have hlo_t3:((dStar*wY-2:ℕ):ℚ)/(wY:ℚ)≤(W_F:ℚ)/(wY:ℚ):=by
   apply div_le_div_of_nonneg_right _ hwYQ.le
   have h1:(d2+2)*wY-2≤ W_F:=by change (d2+2)*1048575-2≤ W_F;omega
   have h2:(d1+1)*wY-2≤ W_F:=by change (d1+1)*1048575-2≤ W_F;omega
   have h0:d0*wY-2≤ W_F:=by
    have h:=(hd_wdeg f0 hf0_ne).trans hWf0;change d0*wY≤ W_F at h;omega
   have h3:dStar*wY-2≤ W_F:=by
    rcases le_total d0 (max (d2+2) (d1+1)) with hle | hle
    ·rw[show dStar=max (d2+2) (d1+1) from Nat.max_eq_right hle]
     rcases le_total (d2+2) (d1+1) with h' | h'
     ·rw[Nat.max_eq_right h'];exact h2
     ·rw[Nat.max_eq_left h'];exact h1
    ·rw[show dStar=d0 from Nat.max_eq_left hle];exact h0
   exact_mod_cast h3
  set W_g:ℕ:=wdegBi wY g
  set cgVal:ℚ:=(W_g:ℚ)/(wY:ℚ)
  have hg_P_ne:g.eval P≠0:=by
   intro h0;apply hf1_P_ne;rw[hf1_fac,Polynomial.eval_mul,h0,zero_mul]
  have hh1_P_ne:h1.eval P≠0:=by
   intro h0;apply hf1_P_ne;rw[hf1_fac,Polynomial.eval_mul,h0,mul_zero]
  have hh2_P_ne:h2.eval P≠0:=by
   intro h0;apply hf2_P_ne;rw[hf2_fac,Polynomial.eval_mul,h0,mul_zero]
  have hWf1_eq:wdegBi wY f1=W_g+wdegBi wY h1:=by
   rw[hf1_fac];exact uACf wY hg_ne hh1_ne
  have hWf2_eq:wdegBi wY f2=W_g+wdegBi wY h2:=by
   rw[hf2_fac];exact uACf wY hg_ne hh2_ne
  have hWg_lo:dg*wY≤ W_g:=by rw[← hdg_g];exact hd_wdeg g hg_ne
  have hWh1_lo:(d1-dg)*wY≤ wdegBi wY h1:=by
   rw[show d1-dg=h1.natDegree by omega];exact hd_wdeg h1 hh1_ne
  have hWh2_lo:(d2-dg)*wY≤ wdegBi wY h2:=by
   rw[show d2-dg=h2.natDegree by omega];exact hd_wdeg h2 hh2_ne
  have hWh1_lo':(d1-dg)*1048575≤ wdegBi wY h1:=hWh1_lo
  have hWh2_lo':(d2-dg)*1048575≤ wdegBi wY h2:=hWh2_lo
  have hcg_lo:(dg:ℚ)≤ cgVal:=by
   dsimp[cgVal];rw[le_div_iff₀ hwYQ];exact_mod_cast hWg_lo
  have hcg_hi:cgVal≤ max (dg:ℚ) ((W_F:ℚ)/(wY:ℚ) -
    ((max (2+(d2-dg)) (1+(d1-dg)):ℕ):ℚ)+2/(wY:ℚ)):=by
   refine le_max_of_le_right ?_
   have h1:W_g+(2+(d2-dg))*wY≤ W_F+2:=by
    change W_g+(2+(d2-dg))*1048575≤ W_F+2;omega
   have h2:W_g+(1+(d1-dg))*wY≤ W_F+2:=by
    change W_g+(1+(d1-dg))*1048575≤ W_F+2;omega
   have h3:W_g+max (2+(d2-dg)) (1+(d1-dg))*wY≤ W_F+2:=by
    rcases le_total (2+(d2-dg)) (1+(d1-dg)) with hle | hle
    ·rw[Nat.max_eq_right hle];exact h2
    ·rw[Nat.max_eq_left hle];exact h1
   have hQ:(W_g:ℚ)+((max (2+(d2-dg)) (1+(d1-dg)):ℕ):ℚ)*(wY:ℚ)≤(W_F:ℚ)+2:=by
    exact_mod_cast h3
   dsimp[cgVal]
   have heq:(W_F:ℚ)/(wY:ℚ)-((max (2+(d2-dg)) (1+(d1-dg)):ℕ):ℚ)+2/(wY:ℚ) =
     ((W_F:ℚ)+2-((max (2+(d2-dg)) (1+(d1-dg)):ℕ):ℚ)*(wY:ℚ))/(wY:ℚ):=by
    rw[sub_div,add_div,mul_div_cancel_right₀ _ hwYQ.ne'];ring
   rw[heq];exact div_le_div_of_nonneg_right (by linarith only[hQ]) hwYQ.le
  set rr:Idx→ℕ:=fun i=> min (2*k i) (biMult (BinaryIRSProfile.domain i) (y i) g)
  have hrr_le: ∀ i,rr i≤2*k i:=fun i=> Nat.min_le_left _ _
  have hbm_g: ∀ i,biMultGE (BinaryIRSProfile.domain i) (y i) g (rr i):=fun i=>
   uAZ4 (Nat.min_le_right _ _) (um7 _ _ g)
  have hbm_h1: ∀ i,biMultGE (BinaryIRSProfile.domain i) (y i) h1 (2*k i-1-rr i):=fun i=> by
   have hmul:=biMult_mul (BinaryIRSProfile.domain i) (y i) hg_ne hh1_ne
   rw[← hf1_fac] at hmul
   have hge:=uAF1 (BinaryIRSProfile.domain i) (y i) hf1_ne (hords_all i).1
   exact uAZ4 (by dsimp[rr];omega) (um7 _ _ h1)
  have hbm_h2: ∀ i,biMultGE (BinaryIRSProfile.domain i) (y i) h2 (2*k i-2-rr i):=fun i=> by
   have hmul:=biMult_mul (BinaryIRSProfile.domain i) (y i) hg_ne hh2_ne
   rw[← hf2_fac] at hmul
   have hge:=uAF1 (BinaryIRSProfile.domain i) (y i) hf2_ne (hords_all i).2
   exact uAZ4 (by dsimp[rr];omega) (um7 _ _ h2)
  have hg_sum:(∑ i∈Az,(rr i:ℚ))≤ cgVal*(wY:ℚ):=by
   have hnat:=u8v BinaryIRSProfile.domain Az wY W_g g P rr hPdeg le_rfl hg_P_ne
    (fun i hi=> by rw[hagree i hi];exact hbm_g i)
   have hQ:((∑ i∈Az,rr i:ℕ):ℚ)≤(W_g:ℚ):=by exact_mod_cast hnat
   rw[Nat.cast_sum] at hQ;dsimp[cgVal];rw[div_mul_cancel₀ _ hwYQ.ne'];exact hQ
  have hh1_sum:(∑ i∈Az,((2*k i-1-rr i:ℕ):ℚ))≤((W_F:ℚ)/(wY:ℚ)-1-cgVal)*(wY:ℚ)+1:=by
   have hnat:=u8v BinaryIRSProfile.domain Az wY (W_F-(wY-1)-W_g) h1 P
    (fun i=> 2*k i-1-rr i) hPdeg (by omega) hh1_P_ne
    (fun i hi=> by rw[hagree i hi];exact hbm_h1 i)
   have hQ:((∑ i∈Az,(2*k i-1-rr i):ℕ):ℚ)≤((W_F-(wY-1)-W_g:ℕ):ℚ):=by exact_mod_cast hnat
   rw[Nat.cast_sum,Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one] at hQ
   dsimp[cgVal]
   have heq:((W_F:ℚ)/(wY:ℚ)-1-(W_g:ℚ)/(wY:ℚ))*(wY:ℚ)+1 =
     (W_F:ℚ)-((wY:ℚ)-1)-(W_g:ℚ):=by linear_combination div_mul_cancel₀ (W_F:ℚ) hwYQ.ne'-div_mul_cancel₀ (W_g:ℚ) hwYQ.ne'
   linarith only[hQ,heq]
  have hh2_sum:(∑ i∈Az,((2*k i-2-rr i:ℕ):ℚ))≤((W_F:ℚ)/(wY:ℚ)-2-cgVal)*(wY:ℚ)+2:=by
   have hnat:=u8v BinaryIRSProfile.domain Az wY (W_F-2*(wY-1)-W_g) h2 P
    (fun i=> 2*k i-2-rr i) hPdeg (by omega) hh2_P_ne
    (fun i hi=> by rw[hagree i hi];exact hbm_h2 i)
   have hQ:((∑ i∈Az,(2*k i-2-rr i):ℕ):ℚ)≤((W_F-2*(wY-1)-W_g:ℕ):ℚ):=by exact_mod_cast hnat
   rw[Nat.cast_sum,Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_mul,
    Nat.cast_sub (by omega),Nat.cast_ofNat,Nat.cast_one] at hQ
   dsimp[cgVal]
   have heq:((W_F:ℚ)/(wY:ℚ)-2-(W_g:ℚ)/(wY:ℚ))*(wY:ℚ)+2 =
     (W_F:ℚ)-2*((wY:ℚ)-1)-(W_g:ℚ):=by linear_combination div_mul_cancel₀ (W_F:ℚ) hwYQ.ne'-div_mul_cancel₀ (W_g:ℚ) hwYQ.ne'
   linarith only[hQ,heq]
  have hlcg_sum:(∑ i:Idx,((ul8.charge d2 dg d1 (rr i)):ℚ))≤(cgVal-(dg:ℚ))*(wY:ℚ):=by
   have hnat:(∑ i:Idx,ul8.charge d2 dg d1 (rr i))≤ W_g-dg*wY:=by
    by_cases shape:d2=8∧dg=8∧d1=9
    ·have hh2_0:h2.natDegree=0:=by have:=shape.1;have:=shape.2.1;omega
     have even:=(uA2l hgP_prim hgP_ne hh1_ne hh2_ne hgP_d hh2_d hrel_h hdvd_dX).1 hh2_0
     have paid:=ul8.uCSG wY BinaryIRSProfile.domain y k qX gPrim hqX_ne hgP_ne even
     change (∑ i:Idx,max (rr i-g.natDegree) (rr i%2))≤ W_g-g.natDegree*wY at paid
     rw[hdg_g] at paid
     simpa only [ul8.charge,if_pos shape] using paid
    ·have paid:=hsum_lc g hg_ne W_g le_rfl rr hbm_g
     rw[hdg_g] at paid
     simpa only [ul8.charge,if_neg shape] using paid
   have hQ:((∑ i:Idx,(ul8.charge d2 dg d1 (rr i)):ℕ):ℚ)≤((W_g-dg*wY:ℕ):ℚ):=by exact_mod_cast hnat
   rw[Nat.cast_sum,Nat.cast_sub hWg_lo,Nat.cast_mul] at hQ
   dsimp[cgVal];have heq:((W_g:ℚ)/(wY:ℚ)-(dg:ℚ))*(wY:ℚ)=(W_g:ℚ)-(dg:ℚ)*(wY:ℚ):=by
    linear_combination div_mul_cancel₀ (W_g:ℚ) hwYQ.ne'
   linarith only[hQ,heq]
  have hlch1_sum:(∑ i:Idx,((2*k i-1-rr i-(d1-dg):ℕ):ℚ)) ≤
    ((W_F:ℚ)/(wY:ℚ)-1-cgVal-((d1-dg:ℕ):ℚ))*(wY:ℚ)+1:=by
   have hnat:=hsum_lc h1 hh1_ne (W_F-(wY-1)-W_g) (by omega) (fun i=> 2*k i-1-rr i) hbm_h1
   rw[show h1.natDegree=d1-dg by omega] at hnat
   have hQ:((∑ i:Idx,(2*k i-1-rr i-(d1-dg)):ℕ):ℚ) ≤
     ((W_F-(wY-1)-W_g-(d1-dg)*wY:ℕ):ℚ):=by exact_mod_cast hnat
   rw[Nat.cast_sum,Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_sub (by omega),
    Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_one] at hQ
   dsimp[cgVal]
   have heq:((W_F:ℚ)/(wY:ℚ)-1-(W_g:ℚ)/(wY:ℚ)-((d1-dg:ℕ):ℚ))*(wY:ℚ)+1 =
     (W_F:ℚ)-((wY:ℚ)-1)-(W_g:ℚ)-((d1-dg:ℕ):ℚ)*(wY:ℚ):=by
    linear_combination div_mul_cancel₀ (W_F:ℚ) hwYQ.ne'-div_mul_cancel₀ (W_g:ℚ) hwYQ.ne'
   linarith only[hQ,heq]
  have hlch2_sum:(∑ i:Idx,((2*k i-2-rr i-(d2-dg):ℕ):ℚ)) ≤
    ((W_F:ℚ)/(wY:ℚ)-2-cgVal-((d2-dg:ℕ):ℚ))*(wY:ℚ)+2:=by
   have hnat:=hsum_lc h2 hh2_ne (W_F-2*(wY-1)-W_g) (by omega) (fun i=> 2*k i-2-rr i) hbm_h2
   rw[show h2.natDegree=d2-dg by omega] at hnat
   have hQ:((∑ i:Idx,(2*k i-2-rr i-(d2-dg)):ℕ):ℚ) ≤
     ((W_F-2*(wY-1)-W_g-(d2-dg)*wY:ℕ):ℚ):=by exact_mod_cast hnat
   rw[Nat.cast_sum,Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_sub (by omega),
    Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at hQ
   dsimp[cgVal]
   have heq:((W_F:ℚ)/(wY:ℚ)-2-(W_g:ℚ)/(wY:ℚ)-((d2-dg:ℕ):ℚ))*(wY:ℚ)+2 =
     (W_F:ℚ)-2*((wY:ℚ)-1)-(W_g:ℚ)-((d2-dg:ℕ):ℚ)*(wY:ℚ):=by
    linear_combination div_mul_cancel₀ (W_F:ℚ) hwYQ.ne'-div_mul_cancel₀ (W_g:ℚ) hwYQ.ne'
   linarith only[hQ,heq]
  have hrh_sum:1≤ d1-dg∧2≤ d2-dg →
    (∑ i:Idx,(ug0 (d1-dg) (2*k i-1-rr i) (d2-dg) (2*k i-2-rr i):ℚ)) ≤
     (((d2-dg:ℕ):ℚ)*((W_F:ℚ)/(wY:ℚ)-1-cgVal) +
      ((d1-dg:ℕ):ℚ)*((W_F:ℚ)/(wY:ℚ)-2-cgVal) -
      ((d1-dg:ℕ):ℚ)*((d2-dg:ℕ):ℚ))*(wY:ℚ) +
      (((d2-dg:ℕ):ℚ)+2*((d1-dg:ℕ):ℚ)):=by
   intro _
   have hRne:Polynomial.resultant h1 h2 (d1-dg) (d2-dg)≠0:=by
    rw[show d1-dg=h1.natDegree by omega,show d2-dg=h2.natDegree by omega]
    exact u8Z h1 h2 hh1_ne hh2_ne hrel_h
   have hdvd: ∀ i∈(Finset.univ:Finset Idx),
     (X-C (BinaryIRSProfile.domain i)) ^
      ug0 (d1-dg) (2*k i-1-rr i) (d2-dg) (2*k i-2-rr i) ∣
      Polynomial.resultant h1 h2 (d1-dg) (d2-dg):=fun i _=>
    X_sub_C_pow_dvd_resultant_of_biMultGE (BinaryIRSProfile.domain i) (y i) h1 h2
     (d1-dg) (2*k i-1-rr i) (d2-dg) (2*k i-2-rr i)
     (hbm_h1 i) (hbm_h2 i) (by omega) (by omega)
   have hdeg_R:=urX wY (W_F-(wY-1)-W_g) (W_F-2*(wY-1)-W_g)
    (d1-dg) (d2-dg) h1 h2 (by omega) (by omega) (by omega) (by omega)
   have hnat:=(uxL BinaryIRSProfile.domain Finset.univ _ hRne _ hdvd).trans hdeg_R
   have hQ:((∑ i:Idx,ug0 (d1-dg) (2*k i-1-rr i) (d2-dg) (2*k i-2-rr i):ℕ):ℚ) ≤
     (((d2-dg)*(W_F-(wY-1)-W_g)+(d1-dg)*(W_F-2*(wY-1)-W_g) -
      (d1-dg)*(d2-dg)*wY:ℕ):ℚ):=by exact_mod_cast hnat
   rw[Nat.cast_sum] at hQ
   have hsub_ge:(d1-dg)*(d2-dg)*wY ≤
     (d2-dg)*(W_F-(wY-1)-W_g)+(d1-dg)*(W_F-2*(wY-1)-W_g):=
    calc
     (d1-dg)*(d2-dg)*wY=(d2-dg)*((d1-dg)*wY):=by ring
     _≤(d2-dg)*(W_F-(wY-1)-W_g):=Nat.mul_le_mul_left _ (by omega)
     _≤_:=Nat.le_add_right _ _
   rw[Nat.cast_sub hsub_ge,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,
    Nat.cast_sub (by omega:W_g≤ W_F-(wY-1)),Nat.cast_sub (by omega:wY-1≤ W_F),
    Nat.cast_sub (by omega:W_g≤ W_F-2*(wY-1)),Nat.cast_sub (by omega:2*(wY-1)≤ W_F),
    Nat.cast_mul,Nat.cast_sub (by omega:1≤ wY),Nat.cast_one,show ((2:ℕ):ℚ)=2 by norm_num] at hQ
   dsimp[cgVal]
   have heq:(((d2-dg:ℕ):ℚ)*((W_F:ℚ)/(wY:ℚ)-1-(W_g:ℚ)/(wY:ℚ)) +
     ((d1-dg:ℕ):ℚ)*((W_F:ℚ)/(wY:ℚ)-2-(W_g:ℚ)/(wY:ℚ)) -
     ((d1-dg:ℕ):ℚ)*((d2-dg:ℕ):ℚ))*(wY:ℚ) +
     (((d2-dg:ℕ):ℚ)+2*((d1-dg:ℕ):ℚ)) =
     ((d2-dg:ℕ):ℚ)*((W_F:ℚ)-((wY:ℚ)-1)-(W_g:ℚ)) +
     ((d1-dg:ℕ):ℚ)*((W_F:ℚ)-2*((wY:ℚ)-1)-(W_g:ℚ)) -
     ((d1-dg:ℕ):ℚ)*((d2-dg:ℕ):ℚ)*(wY:ℚ):=by
    linear_combination (((d2-dg:ℕ):ℚ)+((d1-dg:ℕ):ℚ))*(div_mul_cancel₀ (W_F:ℚ) hwYQ.ne'-div_mul_cancel₀ (W_g:ℚ) hwYQ.ne')
   linarith only[hQ,heq]
  have hrf0_std: ∀ (mode:ℕ),mode=0∨mode=1 →
    (∑ i:Idx,(uja mode dg dStar (k i) (rr i):ℚ)) ≤
     ((dg:ℚ)*((W_F:ℚ)/(wY:ℚ)-(dStar:ℚ))+(dStar:ℚ)*cgVal)*(wY:ℚ):=
   uBOw_rf0_std (d0:=d0) (dg:=dg) (dStar:=dStar) (W_g:=W_g) hwYpos hwYQ f_coord y k hvan g h1 h2
    hf0_ne hg_ne rfl hdg_g hdg_ev le_rfl hWf0 rfl hWg_lo hf1_fac hf2_fac hg_d hcop_all
  have hrf0_2A:(∀ j i,(gPrim.coeff j).coeff i≠0→i % 2=0∧j % 2=0) →
    dStar=11 →
    (∑ i:Idx,(uja 3 dg 10 (k i) (rr i):ℚ)) ≤
     ((dg:ℚ)*((W_F:ℚ)/(wY:ℚ)-(10:ℚ))+(10:ℚ)*cgVal)*(wY:ℚ):=fun hgP_X2Y2 hdStar11 =>
   uBOw_rf0_2A (d0:=d0) (d1:=d1) (d2:=d2) (dg:=dg) (W_g:=W_g) hwYpos hwYQ f_coord y k hvan qX gPrim h1 h2
    hqX_ne hgP_ne rfl rfl rfl hdg_g hdg_lo
    (hdStar11 ▸ le_max_left _ _)
    (by have h:d1+1≤11:=hdStar11 ▸ le_trans (le_max_right _ _) (le_max_right _ _);exact Nat.le_of_succ_le_succ h)
    (by have h:d2+2≤11:=hdStar11 ▸ le_trans (le_max_left _ _) (le_max_right _ _);have h2:=hd2_ev;clear * - h h2;omega)
    hWf0 rfl hWg_lo hf0_d hf1_fac hf2_fac hcop_all hgP_X2Y2
  have hfinish_t3: ∀ c∈u6R,c.d2=d2→ c.dg=dg→ c.d1=d1→ ujj c=true →
    (c.cLoNum:ℚ)/(c.cLoDen:ℚ)≤(W_F:ℚ)/(wY:ℚ) →
    (W_F:ℚ)/(wY:ℚ)≤(c.cHiNum:ℚ)/(c.cHiDen:ℚ) →
    c.mode≠2 →
    (c.hasDStar=true →
     let dStarEff:ℕ:=if c.mode == 3 then c.dStar-1 else c.dStar
     (∑ i:Idx,(uja c.mode c.dg dStarEff (k i) (rr i):ℚ)) ≤
      ((c.dg:ℚ)*((W_F:ℚ)/(wY:ℚ)-(dStarEff:ℚ))+(dStarEff:ℚ)*cgVal)*(wY:ℚ)) →
    (∃ (m s cHiNum cHiDen δNum δDen:ℕ),
     0 < m∧2≤ s∧0<cHiDen∧0<δNum∧0<δDen ∧
     (W_F:ℚ)/(wY:ℚ)≤(cHiNum:ℚ)/(cHiDen:ℚ) ∧
     (δNum:ℚ)/(δDen:ℚ) <
      ukI.vquotLbQ 2 m s ((W_F:ℚ)/(wY:ℚ))-(∑ i:Idx,rankDiffQ 2 m s (k i))/(N:ℚ) ∧
     checkPrice 2 m s cHiNum cHiDen δNum δDen 1=true)∨uje.Recovery W_F k Az:=by
   intro c hc_mem hcd2 hcdg hcd1 hc_entry hc_lo hc_hi hmode2 hrf0
   by_cases recover:uje.recoveryRow c=true
   ·exact Or.inr (uje.uDGk c W_F d2 dg d1 k rr Az cgVal recover
     hcd2 hcdg hcd1 hc_lo hc_hi hcg_lo hcg_hi hrr_le hAz hg_sum hh1_sum hh2_sum hlcg_sum hlch1_sum hlch2_sum hrf0)
   ·have hchk:ukI.uAD6 c=true:=by
     have hfalse:=Bool.eq_false_iff.mpr recover
     simpa only [ujj,hfalse,Bool.false_or] using hc_entry
    have ⟨hm0,hsurp_fn⟩:=ukI.uBc1 c hchk ((W_F:ℚ)/(wY:ℚ)) cgVal hc_lo hc_hi
     (by rw[hcdg];exact hcg_lo) (by rw[hcd2,hcd1,hcdg];exact hcg_hi)
     Az hAz k rr hrr_le hg_sum hh1_sum hh2_sum
     (by rw[hcd2,hcdg,hcd1];exact hlcg_sum) (by rw[hcd1,hcdg];exact hlch1_sum)
     (by rw[hcd2,hcdg];exact hlch2_sum) (by rw[hcd1,hcd2,hcdg];exact hrh_sum)
     hrf0 (fun h2=> absurd h2 hmode2)
    have hmpos:0<c.m:=Nat.pos_of_ne_zero hm0
    have ⟨hsurp,hcap⟩:=hsurp_fn hmpos
    have hpars:=uAD6_pars c hchk hm0
    exact Or.inl ⟨c.m,c.s,c.cHiNum,c.cHiDen,c.δNum,c.δDen,hmpos,hpars.1,
     hpars.2.1,hpars.2.2.1,hpars.2.2.2,hc_hi,hsurp,hcap⟩
  rcases uCBr d2 dg d1 dStar (by omega) hd2_le22 hd2_ev hdg_lo (by omega) hdg_ev
    (by omega) hd1_le24 hd1_par hdStar_spec ((W_F:ℚ)/(wY:ℚ)) hlo_t3 hWF_hi with
   ⟨c,hc_mem,hcd2,hcdg,hcd1,hc_entry,hmode_cases,hc_lo,hc_hi⟩
  rcases hmode_cases with ⟨hno,hm0⟩ | ⟨hhas,hcds,hm_cases⟩
  ·exact hfinish_t3 c hc_mem hcd2 hcdg hcd1 hc_entry hc_lo hc_hi (by omega) (fun h=> by rw[hno] at h;cases h)
  ·rcases hm_cases with hm0 | hm1 | ⟨hd2_8,hdg_8,hd1_10,hds_11,hm3⟩
   ·refine hfinish_t3 c hc_mem hcd2 hcdg hcd1 hc_entry hc_lo hc_hi (by omega) (fun _=> ?_)
    dsimp only;rw[hm0,hcds,hcdg];simp only[show (0 == 3)=false by decide,Bool.false_eq_true, ↓reduceIte]
    exact hrf0_std 0 (Or.inl rfl)
   ·refine hfinish_t3 c hc_mem hcd2 hcdg hcd1 hc_entry hc_lo hc_hi (by omega) (fun _=> ?_)
    dsimp only;rw[hm1,hcds,hcdg];simp only[show (1 == 3)=false by decide,Bool.false_eq_true, ↓reduceIte]
    exact hrf0_std 1 (Or.inr rfl)
   ·have hh2_0:h2.natDegree=0:=by omega
    have hgP_X2Y2:=(uA2l hgP_prim hgP_ne hh1_ne hh2_ne hgP_d hh2_d hrel_h hdvd_dX).1 hh2_0
    refine hfinish_t3 c hc_mem hcd2 hcdg hcd1 hc_entry hc_lo hc_hi (by omega) (fun _=> ?_)
    dsimp only;rw[hm3,hcds,hcdg,hds_11]
    simp only[beq_self_eq_true, ↓reduceIte]
    exact hrf0_2A hgP_X2Y2 hds_11
lemma uAqC {B D_ZF:ℕ} (hB:B≤24) (hDZ:D_ZF≤195):
  max (D_ZF:ℚ) (urM.uhQ 1 B D_ZF)≤(4000000000000:ℚ):=by
 have hBQ:(B:ℚ)≤24:=by exact_mod_cast hB
 have hB0:(0:ℚ)≤(B:ℚ):=Nat.cast_nonneg B
 have hDZQ:(D_ZF:ℚ)≤195:=by exact_mod_cast hDZ
 have hDZ0:(0:ℚ)≤(D_ZF:ℚ):=Nat.cast_nonneg D_ZF
 apply max_le
 ·linarith
 ·unfold urM.uhQ
  have hsub0:B-(2*wY+1)=0:=by norm_num[wY];omega
  rw[hsub0,Nat.cast_zero]
  have hmul:(B:ℚ)*(D_ZF:ℚ)≤24*195:=
   mul_le_mul hBQ hDZQ hDZ0 (by norm_num)
  norm_num[N,wY,A]
  ring_nf at hmul ⊢
  linarith [hmul,hBQ,hDZ0]
theorem uAsw
  (u₀ u₁:Idx→Fld) {W_F D_ZF:ℕ}
  (hWF_bound:W_F≤20692293)
  (hDZ_le:D_ZF≤195)
  (f_coord:KerDIdx wY W_F 2→Polynomial Fld)
  (sourceIrred:Irreducible (∑ e:KerDIdx wY W_F 2,cC (f_coord e)*ucS e.1))
  (sourceInvariant:contactDeriv (∑ e:KerDIdx wY W_F 2,cC (f_coord e)*ucS e.1)=0)
  (hirr:Irreducible (liftCRat (∑ e:KerDIdx wY W_F 2,cC (f_coord e)*ucS e.1)))
  (hFdeg:(∑ e:KerDIdx wY W_F 2,cC (f_coord e)*ucS e.1).natDegree=2)
  (hf1_ne:(∑ e:KerDIdx wY W_F 2,cC (f_coord e)*ucS e.1).coeff 1≠0)
  (hFwdeg:wdeg wY (∑ e:KerDIdx wY W_F 2,cC (f_coord e)*ucS e.1)=W_F)
  (hf_wYZ:wYZ 1 (∑ e:KerDIdx wY W_F 2,cC (f_coord e)*ucS e.1)≤ D_ZF)
  (S:Finset Fld) (P:Fld→Polynomial Fld) (Az:Fld→Finset Idx)
  (hP: ∀ z∈S,(P z).natDegree≤ wY)
  (hFvan: ∀ z∈S,evalContact (ubu (∑ e:KerDIdx wY W_F 2,cC (f_coord e)*ucS e.1) z) (P z)=0)
  (hcard: ∀ z∈S,A≤(Az z).card)
  (hmatch: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i)
  (hbad: ∀ z∈S,ufs u₀ u₁ (Az z)):
  (S.card:ℚ)≤9000000000000000000:=by
 classical
 have hWF_hi:(W_F:ℚ)/(wY:ℚ)≤ cMax:=by
  apply (div_le_iff₀ (by decide:(0:ℚ)< wY)).mpr
  have hw:(W_F:ℚ)≤20692293:=by exact_mod_cast hWF_bound
  exact hw.trans (by norm_num[cMax,wY])
 let Fpoly:ContactPoly (Polynomial Fld):= ∑ e:KerDIdx wY W_F 2,cC (f_coord e)*ucS e.1
 have hFne:Fpoly≠0:=fun h0=> hirr.ne_zero (by change liftCRat Fpoly=0;rw[h0,map_zero])
 have hf2_ne:Fpoly.coeff 2≠0:=by
  rw[← hFdeg,Polynomial.coeff_natDegree];exact Polynomial.leadingCoeff_ne_zero.mpr hFne
 have hWF_lo:2*(wY-1)≤ W_F:=by
  have h1:=uxR (le_of_eq hFwdeg) 2 hf2_ne;omega
 have hZ_F: ∀ k' j' i',(((Fpoly.coeff k').coeff j').coeff i').natDegree≤ D_ZF:=
  unG hf_wYZ
 let f0:=Fpoly.coeff 0
 let f1:=Fpoly.coeff 1
 let f2:=Fpoly.coeff 2
 have hWF_25:2*W_F≤51*wY:=by
  have hwQ:(0:ℚ)<(wY:ℚ):=by norm_num[wY]
  have hlegacy:(W_F:ℚ)/(wY:ℚ)≤51/2:=hWF_hi.trans (by norm_num[cMax])
  have:=(div_le_div_iff₀ hwQ (by norm_num:(0:ℚ)<2)).mp hlegacy
  exact_mod_cast (show (2:ℚ)*(W_F:ℚ)≤51*(wY:ℚ) by linarith)
 have hd0_le25:f0.natDegree≤25:=by
  by_cases h0:f0=0
  ·simp[h0]
  ·have hw0:wdegBiDom wY f0≤ W_F:=by
    simpa only [Nat.zero_mul,Nat.sub_zero] using u5x (le_of_eq hFwdeg) 0
   have h1:=uu2 wY f0 h0
   have hwY:wY=1048575:=rfl
   rw[hwY] at hw0 h1 hWF_25;omega
 have hd1_le24:f1.natDegree≤24:=by
  have hw1:wdegBiDom wY f1+(wY-1)≤ W_F:=by
   simpa only [one_mul] using uxR (le_of_eq hFwdeg) 1 hf1_ne
  have h1:=uu2 wY f1 hf1_ne
  have hwY:wY=1048575:=rfl
  rw[hwY] at hw1 h1 hWF_25;omega
 have hd2_le24:f2.natDegree≤24:=by
  have hw2:wdegBiDom wY f2+2*(wY-1)≤ W_F:=uxR (le_of_eq hFwdeg) 2 hf2_ne
  have h1:=uu2 wY f2 hf2_ne
  have hwY:wY=1048575:=rfl
  rw[hwY] at hw2 h1 hWF_25;omega
 obtain ⟨hf0_ne,t,hht_ne,hres_ne⟩:=uCBs Fpoly hirr hFdeg hf1_ne hf2_ne hd0_le25
 let ht:BiPoly (Polynomial Fld):=f1+Polynomial.C (Polynomial.C (Polynomial.C t))*f2
 have hht_deg:ht.natDegree≤24:=by
  refine (Polynomial.natDegree_add_le _ _).trans (max_le hd1_le24 ?_)
  exact (Polynomial.natDegree_C_mul_le _ _).trans hd2_le24
 have hht_degZ: ∀ j a,((ht.coeff j).coeff a).natDegree≤ D_ZF:=by
  intro j a
  dsimp only[ht]
  rw[Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_add,Polynomial.coeff_C_mul]
  refine (Polynomial.natDegree_add_le _ _).trans (max_le (hZ_F 1 j a) ?_)
  exact (Polynomial.natDegree_C_mul_le _ _).trans (hZ_F 2 j a)
 let R:Polynomial (Polynomial Fld):=Polynomial.resultant f0 ht f0.natDegree ht.natDegree
 let S_f1:=S.filter fun z=> triEval f1 z (P z)=0
 let S_f2:=S.filter fun z=> triEval f2 z (P z)=0
 let S_d0:=S.filter fun z=> ¬ (uep f0 z≠0∧(uep f0 z).natDegree=f0.natDegree)
 let S_dh:=S.filter fun z=> ¬ (uep ht z≠0∧(uep ht z).natDegree=ht.natDegree)
 let S_R:=S.filter fun z=> R.map (Polynomial.evalRingHom z)=0
 let S_clean:=S.filter fun z=>
  triEval f1 z (P z)≠0∧triEval f2 z (P z)≠0 ∧
  (uep f0 z≠0∧(uep f0 z).natDegree=f0.natDegree) ∧
  (uep ht z≠0∧(uep ht z).natDegree=ht.natDegree) ∧
  R.map (Polynomial.evalRingHom z)≠0
 have hmatch1: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^1*u₁ i:=fun z hz i hi=> by
  simpa only [pow_one] using (hmatch z hz i).mp hi
 have hSf1_card:(S_f1.card:ℚ)≤(4000000000000:ℚ):=
  (urM.un4 u₀ u₁ 1 le_rfl f1 24 D_ZF hf1_ne hd1_le24 (fun j a=> hZ_F 1 j a)
   S_f1 P Az (fun z hz=> hP z (Finset.mem_filter.mp hz).1) (fun z hz=> (Finset.mem_filter.mp hz).2)
   (fun z hz=> hcard z (Finset.mem_filter.mp hz).1) (fun z hz=> hmatch1 z (Finset.mem_filter.mp hz).1)
   (fun z hz=> hbad z (Finset.mem_filter.mp hz).1)).trans (uAqC le_rfl hDZ_le)
 have hSf2_card:(S_f2.card:ℚ)≤(4000000000000:ℚ):=
  (urM.un4 u₀ u₁ 1 le_rfl f2 24 D_ZF hf2_ne hd2_le24 (fun j a=> hZ_F 2 j a)
   S_f2 P Az (fun z hz=> hP z (Finset.mem_filter.mp hz).1) (fun z hz=> (Finset.mem_filter.mp hz).2)
   (fun z hz=> hcard z (Finset.mem_filter.mp hz).1) (fun z hz=> hmatch1 z (Finset.mem_filter.mp hz).1)
   (fun z hz=> hbad z (Finset.mem_filter.mp hz).1)).trans (uAqC le_rfl hDZ_le)
 have hSd0_card:S_d0.card≤ D_ZF:=u3t f0 hf0_ne (fun j a=> hZ_F 0 j a) S
 have hSdh_card:S_dh.card≤ D_ZF:=u3t ht hht_ne hht_degZ S
 have hSR_card:S_R.card≤49*D_ZF:=
  (uqg R hres_ne
   (udD.uvk f0 ht f0.natDegree ht.natDegree D_ZF (fun j a=> hZ_F 0 j a) hht_degZ) S).trans
   (Nat.mul_le_mul_right D_ZF (by omega))
 have hS_split:S.card≤ S_clean.card+S_f1.card+S_f2.card+S_d0.card+S_dh.card+S_R.card:=by
  have hsub:S ⊆ S_clean ∪ (S_f1 ∪ (S_f2 ∪ (S_d0 ∪ (S_dh ∪ S_R)))):=by
   intro z hz;simp only[Finset.mem_union,S_clean,S_f1,S_f2,S_d0,S_dh,S_R,Finset.mem_filter]
   by_cases h1:triEval f1 z (P z)=0
   ·exact Or.inr (Or.inl ⟨hz,h1⟩)
   ·by_cases h2:triEval f2 z (P z)=0
    ·exact Or.inr (Or.inr (Or.inl ⟨hz,h2⟩))
    ·by_cases h3:uep f0 z≠0∧(uep f0 z).natDegree=f0.natDegree
     ·by_cases h4:uep ht z≠0∧(uep ht z).natDegree=ht.natDegree
      ·by_cases h5:R.map (Polynomial.evalRingHom z)=0
       ·exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hz,h5⟩))))
       ·exact Or.inl ⟨hz,h1,h2,h3,h4,h5⟩
      ·exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hz,h4⟩))))
     ·exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hz,h3⟩)))
  have hle:=(Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
   (Nat.add_le_add_left ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left ((Finset.card_union_le _ _).trans
     (Nat.add_le_add_left ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (Finset.card_union_le _ _) _)) _)) _)) _))
  omega
 let Loc (i:Idx):LocalPoly (Polynomial Fld):=
  ∑ e:KerDIdx wY W_F 2,locC (f_coord e)*udF (Polynomial.C (BinaryIRSProfile.domain i)) (linePow u₀ u₁ 1 i) e.1
 have hLoc_ne: ∀ i:Idx,Loc i≠0:=fun i=>
  u4m (Polynomial.C (BinaryIRSProfile.domain i)) (linePow u₀ u₁ 1 i) f_coord hFne
 let k:Idx→ℕ:=fun i=> exactTwOrd (Loc i)
 have hk_exact: ∀ i:Idx,twOrdGE (Loc i) (k i)∧(∀ m,k i < m → ∃ p q,p+q=k i∧twCoeff (Loc i) p q≠0):=
  fun i=> ⟨u5r (hLoc_ne i),fun _ _=> uyc (hLoc_ne i)⟩
 have hS_clean_card:(S_clean.card:ℚ)≤(priceLimit 2:ℚ):=by
  by_cases hemp:S_clean.Nonempty
  ·obtain ⟨z0,hz0⟩:=hemp
   obtain ⟨hz0S,hf1P,hf2P,⟨hf0z_ne,hd0z⟩,⟨hhtz_ne,hdhz⟩,hRz_ne⟩:=Finset.mem_filter.mp hz0
   have hFz0:ubu Fpoly z0 = ∑ e:KerDIdx wY W_F 2,cC ((f_coord e).eval z0)*ucS e.1:=
    usp f_coord z0
   have hf0z:(∑ e:KerDIdx wY W_F 2,cC ((f_coord e).eval z0)*ucS e.1).coeff 0=uep f0 z0:=by
    rw[← hFz0];simp only[ubu,uep,Polynomial.coeff_map,Polynomial.coe_mapRingHom,f0]
   have hf1z:(∑ e:KerDIdx wY W_F 2,cC ((f_coord e).eval z0)*ucS e.1).coeff 1=uep f1 z0:=by
    rw[← hFz0];simp only[ubu,uep,Polynomial.coeff_map,Polynomial.coe_mapRingHom,f1]
   have hf2z:(∑ e:KerDIdx wY W_F 2,cC ((f_coord e).eval z0)*ucS e.1).coeff 2=uep f2 z0:=by
    rw[← hFz0];simp only[ubu,uep,Polynomial.coeff_map,Polynomial.coe_mapRingHom,f2]
   have hhtz_eq:uep ht z0=uep f1 z0+Polynomial.C (Polynomial.C t)*uep f2 z0:=by
    unfold uep ht;simp[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C]
   have hcop_all: ∀ p:Polynomial (RatFunc Fld),
     p∣(uep f0 z0).map (algebraMap (Polynomial Fld) (RatFunc Fld)) →
     p∣(uep f1 z0).map (algebraMap (Polynomial Fld) (RatFunc Fld)) →
     p∣(uep f2 z0).map (algebraMap (Polynomial Fld) (RatFunc Fld)) →
     IsUnit p:=by
    intro p hp0 hp1 hp2
    let ι:Polynomial Fld →+* RatFunc Fld:=algebraMap (Polynomial Fld) (RatFunc Fld)
    have hι:Function.Injective ι:=IsFractionRing.injective (Polynomial Fld) (RatFunc Fld)
    have hp_ht:p∣(uep ht z0).map ι:=by
     rw[hhtz_eq,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C]
     exact dvd_add hp1 (dvd_mul_of_dvd_right hp2 _)
    have hres_z:Polynomial.resultant (uep f0 z0) (uep ht z0)
      (uep f0 z0).natDegree (uep ht z0).natDegree≠0:=by
     rw[hd0z,hdhz]
     have hm:=Polynomial.resultant_map_map f0 ht f0.natDegree ht.natDegree
      (Polynomial.mapRingHom (Polynomial.evalRingHom z0))
     dsimp only[R] at hRz_ne
     rw[← Polynomial.coe_mapRingHom,← hm] at hRz_ne
     exact hRz_ne
    have hres_rat:Polynomial.resultant ((uep f0 z0).map ι) ((uep ht z0).map ι)
      ((uep f0 z0).map ι).natDegree ((uep ht z0).map ι).natDegree≠0:=by
     rw[Polynomial.natDegree_map_eq_of_injective hι,Polynomial.natDegree_map_eq_of_injective hι,
      Polynomial.resultant_map_map]
     exact fun h0=> hres_z (hι (h0.trans (map_zero ι).symm))
    by_contra hnu
    apply hres_rat
    have hf0L_ne:(uep f0 z0).map ι≠0:=(Polynomial.map_ne_zero_iff hι).mpr hf0z_ne
    have hhtL_ne:(uep ht z0).map ι≠0:=(Polynomial.map_ne_zero_iff hι).mpr hhtz_ne
    have hp_ne:p≠0:=fun h0=> hf0L_ne (zero_dvd_iff.mp (h0 ▸ hp0))
    have hp_pos:0<p.natDegree:=Nat.pos_of_ne_zero fun h0=>
     hnu (Polynomial.isUnit_iff_degree_eq_zero.mpr (by rw[Polynomial.degree_eq_natDegree hp_ne,h0];rfl))
    rcases hp0 with ⟨a,ha⟩
    rcases hp_ht with ⟨b,hb⟩
    have ha_ne:a≠0:=fun h0=> hf0L_ne (by rw[ha,h0,mul_zero])
    have hb_ne:b≠0:=fun h0=> hhtL_ne (by rw[hb,h0,mul_zero])
    have hres_pp:Polynomial.resultant p p p.natDegree p.natDegree=0:=by
     have h0:=uAHk (0:Polynomial (RatFunc Fld)) p 1 p.natDegree p.natDegree
      (by simp) (by simp) rfl
     rw[zero_add,one_mul] at h0;rw[h0]
     exact Matrix.det_eq_zero_of_column_eq_zero (Fin.natAdd p.natDegree ⟨0,hp_pos⟩)
      (fun _=> by simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases_right];split_ifs<;>simp)
    rw[ha,hb,Polynomial.natDegree_mul hp_ne ha_ne,Polynomial.natDegree_mul hp_ne hb_ne,
     Polynomial.resultant_mul_left p a (p*b) (p.natDegree+b.natDegree) (by rw[Polynomial.natDegree_mul hp_ne hb_ne]),
     Polynomial.resultant_mul_right p p b p.natDegree le_rfl,hres_pp,zero_mul,zero_mul]
   have hvan_z0: ∀ i:Idx,twOrdGE (∑ e:KerDIdx wY W_F 2,
     locC ((f_coord e).eval z0)*udF (BinaryIRSProfile.domain i) (u₀ i+z0*u₁ i) e.1) (k i):=fun i=> by
    have h1:=u1H (BinaryIRSProfile.domain i) (linePow u₀ u₁ 1 i) f_coord z0 (hk_exact i).1
    simpa [udz] using h1
   have hf1z_ne:uep f1 z0≠0:=fun h0=> hf1P (by change (uep f1 z0).eval (P z0)=0;rw[h0,Polynomial.eval_zero])
   have hf2z_ne:uep f2 z0≠0:=fun h0=> hf2P (by change (uep f2 z0).eval (P z0)=0;rw[h0,Polynomial.eval_zero])
   rcases (uBOw (fun e=> (f_coord e).eval z0) (fun i=> u₀ i+z0*u₁ i) k
     hvan_z0 (P z0) (hP z0 hz0S) (Az z0) (hcard z0 hz0S) (fun i hi=> (hmatch z0 hz0S i).mp hi)
     (by rw[hf1z];exact hf1z_ne) (by rw[hf2z];exact hf2z_ne)
     (by rw[hf1z];exact hf1P) (by rw[hf2z];exact hf2P)
     hWF_hi (by simpa only [hf0z,hf1z,hf2z] using hcop_all)) with ordinary | recovery
   ·obtain ⟨m,s,cHiN,cHiD,δN,δD,hm,hs,hcHiD,hδN,hδD,hcHi,hsurp,hcap⟩:=ordinary
    exact ukI.uAqG u₀ u₁ hcap (Or.inl rfl) (by omega) hs hm
     hcHiD hδN hδD hWF_lo hcHi f_coord hirr hFdeg hFwdeg hf_wYZ k
     (fun i=> ⟨(hk_exact i).1,(hk_exact i).2 m⟩) hsurp S_clean P Az
     (fun z hz=> hP z (Finset.mem_filter.mp hz).1) (fun z hz=> hFvan z (Finset.mem_filter.mp hz).1)
     (fun z hz=> hcard z (Finset.mem_filter.mp hz).1)
     (fun z hz i=> by simpa only [pow_one] using hmatch z (Finset.mem_filter.mp hz).1 i)
     (fun z hz=> hbad z (Finset.mem_filter.mp hz).1) hDZ_le
   ·
    let model:up4.Model u₀ u₁:={
     WF:=W_F,fc:=f_coord,F:=Fpoly,eq:=rfl,weight:=hFwdeg,slope:=hFdeg,
     invariant:=sourceInvariant,irreducible:=sourceIrred,lifted:=hirr,k:=k,
     ord:=fun i=> (hk_exact i).1,
     exactOrd:=fun i=> uyc (hLoc_ne i),lower:=hWF_lo }
    have seed:ucK.mixed 1 Fpoly≤197:=by
     apply (ucK.uADo 1 Fpoly).trans
     rw[hFdeg,one_mul]
     exact Nat.add_le_add_right (hf_wYZ.trans hDZ_le) _
    have count {d2 dg d1 ds mode:ℕ} {l u:ℚ} (cov:uje.Covers d2 dg d1 ds mode l u)
      (rr:Idx→ℕ) (g:ℚ)
      (lo:l≤(W_F:ℚ)/wY) (hi:(W_F:ℚ)/wY≤ u) (gl:(dg:ℚ)≤ g)
      (gu:g≤ uje.top d2 dg d1 ((W_F:ℚ)/wY))
      (prof:uje.Profile d2 dg d1 ds mode k rr (Az z0) ((W_F:ℚ)/wY) g):
      (S_clean.card:ℚ)≤ priceLimit 2:=by
     have counted:=uje.uCRy cov model seed rr (Az z0) g lo hi gl gu prof
      S_clean P Az (fun z hz=> hP z (Finset.mem_filter.mp hz).1)
      (fun z hz=> hcard z (Finset.mem_filter.mp hz).1)
      (fun z hz i hi=> (hmatch z (Finset.mem_filter.mp hz).1 i).mp hi)
      (fun z hz=> hFvan z (Finset.mem_filter.mp hz).1)
      (fun z hz=> (Finset.mem_filter.mp hz).2.1)
      (fun z hz=> hbad z (Finset.mem_filter.mp hz).1)
     exact counted.trans (by decide +kernel)
    rcases recovery with ⟨_,_,_,_,_,_,_,cov,rr,g,lo,hi,gl,gu,prof⟩ | ⟨lo,hi⟩ | ⟨lo,hi,prof⟩
    ·exact count cov rr g lo hi gl gu prof
    ·exact (uje.win76.cover76 model seed lo hi
      S_clean P Az (fun z hz=> hP z (Finset.mem_filter.mp hz).1)
      (fun z hz=> hcard z (Finset.mem_filter.mp hz).1)
      (fun z hz i hi=> (hmatch z (Finset.mem_filter.mp hz).1 i).mp hi)
      (fun z hz=> hFvan z (Finset.mem_filter.mp hz).1)
      (fun z hz=> (Finset.mem_filter.mp hz).2.1)
      (fun z hz=> hbad z (Finset.mem_filter.mp hz).1)).trans (by decide +kernel)
    ·exact (uje.u4h model seed (Az z0) lo hi prof
      S_clean P Az (fun z hz=> hP z (Finset.mem_filter.mp hz).1)
      (fun z hz=> hcard z (Finset.mem_filter.mp hz).1)
      (fun z hz i hi=> (hmatch z (Finset.mem_filter.mp hz).1 i).mp hi)
      (fun z hz=> hFvan z (Finset.mem_filter.mp hz).1)
      (fun z hz=> (Finset.mem_filter.mp hz).2.1)
      (fun z hz=> hbad z (Finset.mem_filter.mp hz).1)).trans (by decide +kernel)
  ·rw[Finset.not_nonempty_iff_eq_empty.mp hemp,Finset.card_empty,Nat.cast_zero];positivity
 have hsplitQ:(S.card:ℚ)≤(S_clean.card:ℚ)+(S_f1.card:ℚ)+(S_f2.card:ℚ) +
   (S_d0.card:ℚ)+(S_dh.card:ℚ)+(S_R.card:ℚ):=by exact_mod_cast hS_split
 have hd0Q:(S_d0.card:ℚ)≤195:=by exact_mod_cast (hSd0_card.trans hDZ_le)
 have hdhQ:(S_dh.card:ℚ)≤195:=by exact_mod_cast (hSdh_card.trans hDZ_le)
 have hRQ:(S_R.card:ℚ)≤49*195:=by exact_mod_cast (hSR_card.trans (Nat.mul_le_mul_left 49 hDZ_le))
 dsimp only[priceLimit] at hS_clean_card;norm_num at hS_clean_card
 have hS_cleanQ:(S_clean.card:ℚ)≤8999990000000000000:=by exact_mod_cast hS_clean_card
 linarith
theorem quadratic
  (u₀ u₁:Idx→Fld) (F:ContactPoly (Polynomial Fld))
  (hirr:Irreducible F) (hD:contactDeriv F=0)
  (hdeg:F.natDegree=2) (hsep:F.coeff 1≠0)
  (hweight:wdeg wY F≤20692293) (hheight:wYZ 1 F≤195)
  (S:Finset Fld) (P:Fld→Polynomial Fld) (Az:Fld→Finset Idx)
  (hP: ∀ z∈S,(P z).natDegree≤ wY∧A≤(Az z).card∧ufs u₀ u₁ (Az z))
  (hmatch: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i)
  (onF: ∀ z∈S,evalContact (ubu F z) (P z)=0):
  S.card≤9000000000000000000:=by
 let W:=wdeg wY F
 obtain ⟨c,eq,_⟩:=
  (upr (wY:=wY) (W:=W) (s:=2) (by decide) F).mp
   ⟨hD,hdeg.le,le_rfl⟩
 have hW:W≤20692293:=hweight
 have count:=uAsw (D_ZF:=195) u₀ u₁ hW le_rfl c (eq ▸ hirr) (eq ▸ hD)
  (eq ▸ uzn.u7W hirr (by omega)) (eq ▸ hdeg)
  (eq ▸ hsep) (by rw[← eq]) (eq ▸ hheight) S P Az
  (fun z hz=> (hP z hz).1) (eq ▸ onF)
  (fun z hz=> (hP z hz).2.1) hmatch (fun z hz=> (hP z hz).2.2)
 exact_mod_cast count
