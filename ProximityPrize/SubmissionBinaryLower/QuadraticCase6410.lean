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
local notation (priority:=high) "X" => Polynomial.X
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
open udD (uxs u3t uvk
 uqg uxR u5x uu2)
private lemma a7 {F:Type*} [Field F]
  (x0 y0:F) (f g:Jas F) (df mf dg mg:ℕ)
  (hf:YL2 x0 y0 f mf) (hg:YL2 x0 y0 g mg)
  (ai:f.natDegree<=df) (ab:g.natDegree<=dg):
  (X-C x0)^ug0 df mf dg mg∣Polynomial.resultant f g df dg:=by
 have h:=YMY x0 y0 f g df mf dg mg hf hg ai ab
 rw[u8a x0 y0 f g df dg ai ab] at h
 exact kGI x0 _ _ h
private lemma a8 {F:Type*} [Field F] {x0 y0:F} {f:Jas F} {m1 m2:ℕ}
  (ab:m1<=m2) (h:YL2 x0 y0 f m2):YL2 x0 y0 f m1:=
 fun i j hij=> h i j (lt_of_lt_of_le hij ab)
private lemma a9 {F:Type*} [Field F] [CharP F 2] (f0:Jas F):
  let A0:Jas F:= ∑ j∈Finset.range (f0.natDegree/2+1),Polynomial.monomial j (f0.coeff (2*j))
  (∀ j,A0.coeff j=f0.coeff (2*j))/\
  f0=Polynomial.expand (Polynomial F) 2 A0+Polynomial.X*f0.derivative:=by
 intro A0
 have ab: ∀ j,A0.coeff j=f0.coeff (2*j):=by
  intro j;dsimp[A0];rw[udi]
  by_cases hj:j<f0.natDegree/2+1
  ·rw[Finset.sum_eq_single j]
   ·simp
   ·intro l _ hne;simp[Polynomial.coeff_monomial,hne]
   ·intro h;exact absurd (Finset.mem_range.mpr hj) h
  ·rw[Finset.sum_eq_zero,Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
   intro l hl;have:=Finset.mem_range.mp hl;simp[Polynomial.coeff_monomial,show l≠j by omega]
 refine ⟨ab,?_⟩
 rw[Polynomial.ext_iff];intro n
 rw[Polynomial.coeff_add,Polynomial.coeff_expand (by norm_num:0<2)]
 cases n with
 | zero=> simp[ab 0]
 | succ m=>
   rw[Polynomial.coeff_X_mul,Polynomial.coeff_derivative,← Nat.cast_succ]
   by_cases hev:2∣m+1
   ·rw[if_pos hev,ab,show 2*((m+1)/2)=m+1 by omega]
    have aj:((m+1:ℕ):Polynomial F)=0:=by
     obtain ⟨q,hq⟩:=hev;rw[hq,Nat.cast_mul,Nat.cast_ofNat,CharTwo.two_eq_zero,zero_mul]
    rw[aj,mul_zero,add_zero]
   ·rw[if_neg hev,zero_add]
    have ai:((m+1:ℕ):Polynomial F)=1:=by
     have:m+1=2*((m+1)/2)+1:=by omega
     rw[this,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,
      CharTwo.two_eq_zero,zero_mul,zero_add]
    rw[ai,mul_one]
set_option maxHeartbeats 2000000
set_option maxRecDepth 65536
theorem KcD {W_F:ℕ} (f_coord:Jsx wY W_F 2->Fld)
  (y:Idx->Fld) (k:Idx->ℕ)
  (hvan: ∀ i:Idx,JsG (∑ e:Jsx wY W_F 2,JQF (f_coord e)*udF (BinaryIRSProfile.domain i) (y i) e.1) (k i))
  (P:Polynomial Fld) (hPdeg:P.natDegree<=wY)
  (Az:Finset Idx) (e8:A<=Az.card)
  (hagree: ∀ i∈Az,P.eval (BinaryIRSProfile.domain i)=y i)
  (aO:(∑ e:Jsx wY W_F 2,cC (f_coord e)*ucS e.1).coeff 1≠0)
  (aQ:(∑ e:Jsx wY W_F 2,cC (f_coord e)*ucS e.1).coeff 2≠0)
  (aW:((∑ e:Jsx wY W_F 2,cC (f_coord e)*ucS e.1).coeff 1).eval P≠0)
  (bm:((∑ e:Jsx wY W_F 2,cC (f_coord e)*ucS e.1).coeff 2).eval P≠0)
  (hWF_hi:(W_F:ℚ)/(wY:ℚ)<=cMax)
  (aX: ∀ p:Polynomial (RatFunc Fld),
   p∣((∑ e:Jsx wY W_F 2,cC (f_coord e)*ucS e.1).coeff 0).map (algebraMap (Polynomial Fld) (RatFunc Fld)) →
   p∣((∑ e:Jsx wY W_F 2,cC (f_coord e)*ucS e.1).coeff 1).map (algebraMap (Polynomial Fld) (RatFunc Fld)) →
   p∣((∑ e:Jsx wY W_F 2,cC (f_coord e)*ucS e.1).coeff 2).map (algebraMap (Polynomial Fld) (RatFunc Fld)) →
   IsUnit p):
  (∃ (m s cHiNum cHiDen δNum δDen:ℕ),
   0 < m/\2<=s/\0<cHiDen/\0<δNum/\0<δDen/\
   (W_F:ℚ)/(wY:ℚ)<=(cHiNum:ℚ)/(cHiDen:ℚ)/\
   (δNum:ℚ)/(δDen:ℚ) <
    ukI.vquotLbQ 2 m s ((W_F:ℚ)/(wY:ℚ))-(∑ i:Idx,kgI 2 m s (k i))/(N:ℚ)/\
   kl6 2 m s cHiNum cHiDen δNum δDen 1=true)\/uje.kUl W_F k Az:=by
 set Fpoly:Jf9 Fld:= ∑ e:Jsx wY W_F 2,cC (f_coord e)*ucS e.1
 set f0:Jas Fld:=Fpoly.coeff 0
 set f1:Jas Fld:=Fpoly.coeff 1
 set f2:Jas Fld:=Fpoly.coeff 2
 set d0:ℕ:=f0.natDegree
 set d1:ℕ:=f1.natDegree
 set d2:ℕ:=f2.natDegree
 let ι:Polynomial Fld →+* RatFunc Fld:=algebraMap (Polynomial Fld) (RatFunc Fld)
 have hι:Function.Injective ι:=IsFractionRing.injective (Polynomial Fld) (RatFunc Fld)
 have av:0<wY:=by norm_num[wY]
 have ao:(0:ℚ)<(wY:ℚ):=by exact_mod_cast av
 have aR:JfU Fpoly=0/\Fpoly.natDegree<=2/\wdeg wY Fpoly<=W_F:=
  (upr (by norm_num[wY]) Fpoly).mpr ⟨f_coord,rfl,fun c' hc'=> by
   funext ⟨⟨k',r',b',a'⟩,he⟩
   have hr:=((uew wY W_F 2 av k' r' b' a').mp he).1
   rcases (show r'=0\/r'=1 by omega) with rfl|rfl
   ·have h:=congrArg (fun Q:Jf9 Fld=> ((Q.coeff k').coeff (2*b')).coeff (2*a')) hc'
    dsimp only[Fpoly] at h;rw[uha av,uha av] at h
    simpa [he] using h.symm
   ·have h:=congrArg (fun Q:Jf9 Fld=> ((Q.coeff k').coeff (2*b'+1)).coeff (2*a')) hc'
    dsimp only[Fpoly] at h;rw[uha av,uha av] at h
    have h1:(2*b'+1) % 2=1:=by omega
    have h2:(2*a') % 2=0:=by omega
    have h3:(2*b'+1)/2=b':=by omega
    have h4:(2*a')/2=a':=by omega
    simpa [h1,h2,h3,h4,he] using h.symm⟩
 have ⟨_,hd2_ev,_,hd1_par,hf0_d,hd0_par⟩:=uAUY aR.1 aR.2.1
 have cU:wdegBi wY f0<=W_F:=by simpa using uACg aR.2.2 0
 have eg:wdegBi wY f1+(wY-1)<=W_F:=by
  simpa only [one_mul] using u3Q aR.2.2 1 aO
 have ei:wdegBi wY f2+2*(wY-1)<=W_F:=u3Q aR.2.2 2 aQ
 have ch:2*W_F<=51*wY:=by
  have:2*(W_F:ℚ)<=51*(wY:ℚ):=by
   have dC:(W_F:ℚ)/(wY:ℚ)<=51/2:=hWF_hi.trans (by norm_num[cMax])
   have:=(div_le_div_iff₀ ao (by norm_num:(0:ℚ)<2)).mp dC;linarith
  exact_mod_cast this
 have aw: ∀ h:Jas Fld,h≠0->h.natDegree*wY<=wdegBi wY h:=fun h dN=> by
  have eU:=Polynomial.leadingCoeff_ne_zero.mpr dN
  have aA:=(uoe wY (wdegBi wY h) h).mp le_rfl h.natDegree _ (Polynomial.leadingCoeff_ne_zero.mpr eU)
  omega
 have cW:d1*wY<=wdegBi wY f1:=aw f1 aO
 have cF:d2*wY<=wdegBi wY f2:=aw f2 aQ
 have eg':wdegBi wY f1+1048574<=W_F:=eg
 have ei':wdegBi wY f2+2*1048574<=W_F:=ei
 have cW':d1*1048575<=wdegBi wY f1:=cW
 have cF':d2*1048575<=wdegBi wY f2:=cF
 have hWF_le':2*W_F<=51*1048575:=ch
 change d2 % 2=0 at hd2_ev
 have bA:d2<=22:=by omega
 have bu:d1<=24:=by omega
 have aj: ∀ i:Idx,
   YL2 (BinaryIRSProfile.domain i) (y i) f1 (2*k i-1)/\
   YL2 (BinaryIRSProfile.domain i) (y i) f2 (2*k i-2):=fun i=> by
  have h:=K48 av (BinaryIRSProfile.domain i) (y i) f_coord (hvan i)
  exact ⟨h.2.1,h.2.2.1⟩
 obtain ⟨qX,gPrim,h1,h2,a_,bD,aU,aC,aD,
  ai,ak,aZ,dK,eJ,dP,e9,e5,cj⟩:=
  kQj aR.1 aR.2.1 aO aQ
 set g:Jas Fld:=C qX*gPrim
 change f1=g*h1 at ai
 change f2=g*h2 at ak
 change f0.derivative=ubi.dXBi f1 at hf0_d
 set dg:ℕ:=gPrim.natDegree
 have am:g≠0:=mul_ne_zero (Polynomial.C_ne_zero.mpr a_) aU
 have al:g.natDegree=dg:=e9
 have hd1_eq:d1=dg+h1.natDegree:=by
  dsimp[d1];rw[ai,Polynomial.natDegree_mul am aC,al]
 have hd2_eq:d2=dg+h2.natDegree:=by
  dsimp[d2];rw[ak,Polynomial.natDegree_mul am aD,al]
 have aK: ∀ (h:Jas Fld) (dN:h≠0) (W_h:ℕ) (eB:wdegBi wY h<=W_h) (r:Idx->ℕ),
   (∀ i,YL2 (BinaryIRSProfile.domain i) (y i) h (r i)) →
   ∑ i:Idx,(r i-h.natDegree)<=W_h-h.natDegree*wY:=by
  intro h dN W_h eB r hr
  have aT: ∀ i∈(Finset.univ:Finset Idx),
    (X-C (BinaryIRSProfile.domain i))^(r i-h.natDegree)∣h.leadingCoeff:=fun i _=>
   u8C (BinaryIRSProfile.domain i) (y i) h h.natDegree (r i) rfl (hr i)
  have aJ:h.leadingCoeff.natDegree<=W_h-h.natDegree*wY:=by
   have aY:=Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr dN)
   have aA:=(uoe wY W_h h).mp eB h.natDegree _ aY;omega
  exact (uxL BinaryIRSProfile.domain Finset.univ h.leadingCoeff
   (Polynomial.leadingCoeff_ne_zero.mpr dN) _ aT).trans aJ
 by_cases hdg0:dg=0
 ·
  have dW:((max (d2+2) (d1+1)*wY-2:ℕ):ℚ)/(wY:ℚ)<=(W_F:ℚ)/(wY:ℚ):=by
   apply div_le_div_of_nonneg_right _ ao.le
   have h1:(d2+2)*wY-2<=W_F:=by change (d2+2)*1048575-2<=W_F;omega
   have h2:(d1+1)*wY-2<=W_F:=by change (d1+1)*1048575-2<=W_F;omega
   have h3:max (d2+2) (d1+1)*wY-2<=W_F:=by
    rcases le_total (d2+2) (d1+1) with aA|aA
    ·rw[Nat.max_eq_right aA];exact h2
    ·rw[Nat.max_eq_left aA];exact h1
   exact_mod_cast h3
  obtain ⟨c,aP,aF,aH,ap,aG,aq⟩:=
   K7P d1 d2 bA hd2_ev bu hd1_par ((W_F:ℚ)/(wY:ℚ)) dW hWF_hi
  have cw:(∑ i∈Az,((2*k i-1:ℕ):ℚ))<=((W_F:ℚ)/(wY:ℚ)-1)*(wY:ℚ)+1:=by
   have ab:=u8v BinaryIRSProfile.domain Az wY (W_F-(wY-1)) f1 P
    (fun i=> 2*k i-1) hPdeg (by omega) aW (fun i hi=> by rw[hagree i hi];exact (aj i).1)
   have hQ:((∑ i∈Az,(2*k i-1):ℕ):ℚ)<=((W_F-(wY-1):ℕ):ℚ):=by exact_mod_cast ab
   rw[Nat.cast_sum,Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one] at hQ
   have aL:((W_F:ℚ)/(wY:ℚ)-1)*(wY:ℚ)+1=(W_F:ℚ)-((wY:ℚ)-1):=by
    field_simp[ao.ne'];ring
   linarith
  have dH:(∑ i∈Az,((2*k i-2:ℕ):ℚ))<=((W_F:ℚ)/(wY:ℚ)-2)*(wY:ℚ)+2:=by
   have ab:=u8v BinaryIRSProfile.domain Az wY (W_F-2*(wY-1)) f2 P
    (fun i=> 2*k i-2) hPdeg (by omega) bm (fun i hi=> by rw[hagree i hi];exact (aj i).2)
   have hQ:((∑ i∈Az,(2*k i-2):ℕ):ℚ)<=((W_F-2*(wY-1):ℕ):ℚ):=by exact_mod_cast ab
   rw[Nat.cast_sum,Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_ofNat,Nat.cast_one] at hQ
   have aL:((W_F:ℚ)/(wY:ℚ)-2)*(wY:ℚ)+2=(W_F:ℚ)-2*((wY:ℚ)-1):=by
    field_simp[ao.ne'];ring
   linarith
  have bt:(∑ i:Idx,((2*k i-1-c.d1:ℕ):ℚ))<=
    ((W_F:ℚ)/(wY:ℚ)-1-(c.d1:ℚ))*(wY:ℚ)+1:=by
   rw[aF]
   have ab:=aK f1 aO (W_F-(wY-1)) (by omega) (fun i=> 2*k i-1) (fun i=> (aj i).1)
   have hQ:((∑ i:Idx,(2*k i-1-d1):ℕ):ℚ)<=((W_F-(wY-1)-d1*wY:ℕ):ℚ):=by
    exact_mod_cast ab
   rw[Nat.cast_sum,Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_sub (by omega),
    Nat.cast_mul,Nat.cast_one] at hQ
   have aL:((W_F:ℚ)/(wY:ℚ)-1-(d1:ℚ))*(wY:ℚ)+1 =
     (W_F:ℚ)-((wY:ℚ)-1)-(d1:ℚ)*(wY:ℚ):=by field_simp[ao.ne'];ring
   linarith
  have dB:(∑ i:Idx,((2*k i-2-c.d2:ℕ):ℚ))<=
    ((W_F:ℚ)/(wY:ℚ)-2-(c.d2:ℚ))*(wY:ℚ)+2:=by
   rw[aH]
   have ab:=aK f2 aQ (W_F-2*(wY-1)) (by omega) (fun i=> 2*k i-2) (fun i=> (aj i).2)
   have hQ:((∑ i:Idx,(2*k i-2-d2):ℕ):ℚ)<=((W_F-2*(wY-1)-d2*wY:ℕ):ℚ):=by
    exact_mod_cast ab
   rw[Nat.cast_sum,Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_mul,
    Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at hQ
   have aL:((W_F:ℚ)/(wY:ℚ)-2-(d2:ℚ))*(wY:ℚ)+2 =
     (W_F:ℚ)-2*((wY:ℚ)-1)-(d2:ℚ)*(wY:ℚ):=by field_simp[ao.ne'];ring
   linarith
  have dj:1<=c.d1/\2<=c.d2 →
    (∑ i:Idx,(ug0 c.d1 (2*k i-1) c.d2 (2*k i-2):ℚ))<=
     ((c.d2:ℚ)*((W_F:ℚ)/(wY:ℚ)-1)+(c.d1:ℚ)*((W_F:ℚ)/(wY:ℚ)-2) -
      (c.d1:ℚ)*(c.d2:ℚ))*(wY:ℚ)+((c.d2:ℚ)+2*(c.d1:ℚ)):=by
   rw[aF,aH];intro _
   have eA:IsUnit (g.map ι):=by
    have eF:(g.map ι).natDegree=0:=by
     rw[Polynomial.natDegree_map_eq_of_injective hι,al,hdg0]
    have hC:=Polynomial.eq_C_of_natDegree_eq_zero eF
    have fb:(g.map ι).coeff 0≠0:=fun h0=>
     ((Polynomial.map_ne_zero_iff hι).mpr am) (by rw[hC,h0,map_zero])
    rw[hC];exact Polynomial.isUnit_C.mpr (IsUnit.mk0 _ fb)
   have dV:IsRelPrime (f1.map ι) (f2.map ι):=by
    intro p hp1 hp2
    have h1:p∣h1.map ι:=by
     rw[ai,Polynomial.map_mul] at hp1
     rcases eA with ⟨u,hu⟩;rw[← hu] at hp1
     rcases hp1 with ⟨w,hw⟩
     exact ⟨(↑u⁻¹:Polynomial (RatFunc Fld))*w,by
      have:=congrArg ((↑u⁻¹:Polynomial (RatFunc Fld)) * ·) hw
      simp only[← mul_assoc,Units.inv_mul,one_mul] at this
      rw[this];ring⟩
    have h2:p∣h2.map ι:=by
     rw[ak,Polynomial.map_mul] at hp2
     rcases eA with ⟨u,hu⟩;rw[← hu] at hp2
     rcases hp2 with ⟨w,hw⟩
     exact ⟨(↑u⁻¹:Polynomial (RatFunc Fld))*w,by
      have:=congrArg ((↑u⁻¹:Polynomial (RatFunc Fld)) * ·) hw
      simp only[← mul_assoc,Units.inv_mul,one_mul] at this
      rw[this];ring⟩
    exact aZ h1 h2
   have bl:Polynomial.resultant f1 f2 d1 d2≠0:=
    u8Z f1 f2 aO aQ dV
   have aT: ∀ i∈(Finset.univ:Finset Idx),
     (X-C (BinaryIRSProfile.domain i))^ug0 d1 (2*k i-1) d2 (2*k i-2) ∣
      Polynomial.resultant f1 f2 d1 d2:=fun i _=>
    a7 (BinaryIRSProfile.domain i) (y i) f1 f2 d1 (2*k i-1) d2 (2*k i-2)
     (aj i).1 (aj i).2 le_rfl le_rfl
   have aS:=urX wY (W_F-(wY-1)) (W_F-2*(wY-1)) d1 d2 f1 f2
    (by omega) (by omega) le_rfl le_rfl
   have ab:=(uxL BinaryIRSProfile.domain Finset.univ _ bl _ aT).trans aS
   have hQ:((∑ i:Idx,ug0 d1 (2*k i-1) d2 (2*k i-2):ℕ):ℚ)<=
     ((d2*(W_F-(wY-1))+d1*(W_F-2*(wY-1))-d1*d2*wY:ℕ):ℚ):=by
    exact_mod_cast ab
   rw[Nat.cast_sum] at hQ
   have b9:d1*d2*wY<=d2*(W_F-(wY-1))+d1*(W_F-2*(wY-1)):=
    calc
     d1*d2*wY=d2*(d1*wY):=by ring
     _<=d2*(W_F-(wY-1)):=Nat.mul_le_mul_left d2 (by omega)
     _<=_:=Nat.le_add_right _ _
   rw[Nat.cast_sub b9,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,
    Nat.cast_sub (by omega:wY-1<=W_F),Nat.cast_sub (by omega:2*(wY-1)<=W_F),Nat.cast_mul,
    Nat.cast_sub (by omega:1<=wY),Nat.cast_one,show ((2:ℕ):ℚ)=2 by norm_num] at hQ
   have aL:((d2:ℚ)*((W_F:ℚ)/(wY:ℚ)-1)+(d1:ℚ)*((W_F:ℚ)/(wY:ℚ)-2) -
     (d1:ℚ)*(d2:ℚ))*(wY:ℚ)+((d2:ℚ)+2*(d1:ℚ)) =
     (d2:ℚ)*((W_F:ℚ)-((wY:ℚ)-1))+(d1:ℚ)*((W_F:ℚ)-2*((wY:ℚ)-1)) -
      (d1:ℚ)*(d2:ℚ)*(wY:ℚ):=by field_simp[ao.ne'];ring
   linarith [hQ,aL]
  by_cases recover:uje.ky2 c=true
  ·exact Or.inr (uje.kUq c W_F d1 d2 k Az recover aF aG aq e8 cw bt)
  have aV:ukI.klp c=true:=by
   have cg:=Bool.eq_false_iff.mpr recover
   simpa only [uls,cg,Bool.false_or] using ap
  have ⟨hm0,hsurp_fn⟩:=ukI.KcW c aV ((W_F:ℚ)/(wY:ℚ)) aG aq Az e8 k
   cw dH bt dB dj
  have b7:0<c.m:=Nat.pos_of_ne_zero hm0
  have ⟨hsurp,hcap⟩:=hsurp_fn b7
  have aI:2<=c.s/\0<c.cHiDen/\0<c.δNum/\0<c.δDen:=by
   unfold ukI.klp at aV
   have ba:(c.m != 0)=true:=bne_iff_ne.mpr hm0
   by_contra hbad
   push Not at hbad
   have cB:(c.cLoDen == 0 || c.cHiDen == 0)=true\/
     (c.m != 0 && (c.s<2 || c.vx == 0 || c.δNum == 0 || c.δDen == 0))=true:=by
    rcases lt_or_ge c.s 2 with hs|hs
    ·exact Or.inr (by simp[ba,hs])
    ·rcases Nat.eq_zero_or_pos c.cHiDen with hd|hd
     ·exact Or.inl (by simp[hd])
     ·rcases Nat.eq_zero_or_pos c.δNum with hdn|hdn
      ·exact Or.inr (by simp[ba,hdn])
      ·rcases Nat.eq_zero_or_pos c.δDen with hdd|hdd
       ·exact Or.inr (by simp[ba,hdd])
       ·exfalso;have:=hbad hs hd hdn;omega
   rcases cB with hf|hf
   ·simp[hf] at aV
   ·split_ifs at aV<;>simp_all
  exact Or.inl ⟨c.m,c.s,c.cHiNum,c.cHiDen,c.δNum,c.δDen,b7,aI.1,
   aI.2.1,aI.2.2.1,aI.2.2.2,aq,hsurp,hcap⟩
 ·
  have e7:2<=dg:=by omega
  have c9:f0≠0:=by
   intro h0
   have cx: ¬ IsUnit (g.map ι):=by
    intro hu;have:=Polynomial.natDegree_eq_zero_of_isUnit hu
    rw[Polynomial.natDegree_map_eq_of_injective hι,al] at this;omega
   exact cx (aX (g.map ι) (by rw[h0,Polynomial.map_zero];exact dvd_zero _)
    ⟨h1.map ι,by rw[ai,Polynomial.map_mul]⟩
    ⟨h2.map ι,by rw[ak,Polynomial.map_mul]⟩)
  set dStar:ℕ:=max d0 (max (d2+2) (d1+1))
  have bH:dStar=max (d2+2) (d1+1)\/
    (max (d2+2) (d1+1)<dStar/\dStar<=24/\dStar % 2=0):=by
   by_cases aA:d0<=max (d2+2) (d1+1)
   ·exact Or.inl (Nat.max_eq_right aA)
   ·right
    have aL:dStar=d0:=Nat.max_eq_left (by omega)
    change d0<=d1+1\/d0 % 2=0 at hd0_par
    have hd0_ev:d0 % 2=0:=hd0_par.resolve_left (by omega)
    have hd0_wY:d0*1048575<=W_F:=(aw f0 c9).trans cU
    exact ⟨by omega,by omega,by omega⟩
  have ee:((dStar*wY-2:ℕ):ℚ)/(wY:ℚ)<=(W_F:ℚ)/(wY:ℚ):=by
   apply div_le_div_of_nonneg_right _ ao.le
   have h1:(d2+2)*wY-2<=W_F:=by change (d2+2)*1048575-2<=W_F;omega
   have h2:(d1+1)*wY-2<=W_F:=by change (d1+1)*1048575-2<=W_F;omega
   have h0:d0*wY-2<=W_F:=by
    have h:=(aw f0 c9).trans cU;change d0*wY<=W_F at h;omega
   have h3:dStar*wY-2<=W_F:=by
    rcases le_total d0 (max (d2+2) (d1+1)) with aA|aA
    ·rw[show dStar=max (d2+2) (d1+1) from Nat.max_eq_right aA]
     rcases le_total (d2+2) (d1+1) with h' | h'
     ·rw[Nat.max_eq_right h'];exact h2
     ·rw[Nat.max_eq_left h'];exact h1
    ·rw[show dStar=d0 from Nat.max_eq_left aA];exact h0
   exact_mod_cast h3
  set W_g:ℕ:=wdegBi wY g
  set cgVal:ℚ:=(W_g:ℚ)/(wY:ℚ)
  have dL:g.eval P≠0:=by
   intro h0;apply aW;rw[ai,Polynomial.eval_mul,h0,zero_mul]
  have di:h1.eval P≠0:=by
   intro h0;apply aW;rw[ai,Polynomial.eval_mul,h0,mul_zero]
  have dp:h2.eval P≠0:=by
   intro h0;apply bm;rw[ak,Polynomial.eval_mul,h0,mul_zero]
  have hWf1_eq:wdegBi wY f1=W_g+wdegBi wY h1:=by
   rw[ai];exact kPN wY am aC
  have hWf2_eq:wdegBi wY f2=W_g+wdegBi wY h2:=by
   rw[ak];exact kPN wY am aD
  have aN:dg*wY<=W_g:=by rw[← al];exact aw g am
  have cv:(d1-dg)*wY<=wdegBi wY h1:=by
   rw[show d1-dg=h1.natDegree by omega];exact aw h1 aC
  have ci:(d2-dg)*wY<=wdegBi wY h2:=by
   rw[show d2-dg=h2.natDegree by omega];exact aw h2 aD
  have cv':(d1-dg)*1048575<=wdegBi wY h1:=cv
  have ci':(d2-dg)*1048575<=wdegBi wY h2:=ci
  have cH:(dg:ℚ)<=cgVal:=by
   dsimp[cgVal];rw[le_div_iff₀ ao];exact_mod_cast aN
  have cQ:cgVal<=max (dg:ℚ) ((W_F:ℚ)/(wY:ℚ) -
    ((max (2+(d2-dg)) (1+(d1-dg)):ℕ):ℚ)+2/(wY:ℚ)):=by
   refine le_max_of_le_right ?_
   have h1:W_g+(2+(d2-dg))*wY<=W_F+2:=by
    change W_g+(2+(d2-dg))*1048575<=W_F+2;omega
   have h2:W_g+(1+(d1-dg))*wY<=W_F+2:=by
    change W_g+(1+(d1-dg))*1048575<=W_F+2;omega
   have h3:W_g+max (2+(d2-dg)) (1+(d1-dg))*wY<=W_F+2:=by
    rcases le_total (2+(d2-dg)) (1+(d1-dg)) with aA|aA
    ·rw[Nat.max_eq_right aA];exact h2
    ·rw[Nat.max_eq_left aA];exact h1
   have hQ:(W_g:ℚ)+((max (2+(d2-dg)) (1+(d1-dg)):ℕ):ℚ)*(wY:ℚ)<=(W_F:ℚ)+2:=by
    exact_mod_cast h3
   dsimp[cgVal]
   have aL:(W_F:ℚ)/(wY:ℚ)-((max (2+(d2-dg)) (1+(d1-dg)):ℕ):ℚ)+2/(wY:ℚ) =
     ((W_F:ℚ)+2-((max (2+(d2-dg)) (1+(d1-dg)):ℕ):ℚ)*(wY:ℚ))/(wY:ℚ):=by
    field_simp[ao.ne'];ring
   rw[aL];exact div_le_div_of_nonneg_right (by linarith) ao.le
  set rr:Idx->ℕ:=fun i=> min (2*k i) (biMult (BinaryIRSProfile.domain i) (y i) g)
  have cT: ∀ i,rr i<=2*k i:=fun i=> Nat.min_le_left _ _
  have dD: ∀ i,YL2 (BinaryIRSProfile.domain i) (y i) g (rr i):=fun i=>
   a8 (Nat.min_le_right _ _) (um7 _ _ g)
  have bN: ∀ i,YL2 (BinaryIRSProfile.domain i) (y i) h1 (2*k i-1-rr i):=fun i=> by
   have hmul:=biMult_mul (BinaryIRSProfile.domain i) (y i) am aC
   rw[← ai] at hmul
   have eV:=uAF1 (BinaryIRSProfile.domain i) (y i) aO (aj i).1
   exact a8 (by dsimp[rr];omega) (um7 _ _ h1)
  have bZ: ∀ i,YL2 (BinaryIRSProfile.domain i) (y i) h2 (2*k i-2-rr i):=fun i=> by
   have hmul:=biMult_mul (BinaryIRSProfile.domain i) (y i) am aD
   rw[← ak] at hmul
   have eV:=uAF1 (BinaryIRSProfile.domain i) (y i) aQ (aj i).2
   exact a8 (by dsimp[rr];omega) (um7 _ _ h2)
  have cN:(∑ i∈Az,(rr i:ℚ))<=cgVal*(wY:ℚ):=by
   have ab:=u8v BinaryIRSProfile.domain Az wY W_g g P rr hPdeg le_rfl dL
    (fun i hi=> by rw[hagree i hi];exact dD i)
   have hQ:((∑ i∈Az,rr i:ℕ):ℚ)<=(W_g:ℚ):=by exact_mod_cast ab
   rw[Nat.cast_sum] at hQ;dsimp[cgVal];rw[div_mul_cancel₀ _ ao.ne'];exact hQ
  have cm:(∑ i∈Az,((2*k i-1-rr i:ℕ):ℚ))<=((W_F:ℚ)/(wY:ℚ)-1-cgVal)*(wY:ℚ)+1:=by
   have ab:=u8v BinaryIRSProfile.domain Az wY (W_F-(wY-1)-W_g) h1 P
    (fun i=> 2*k i-1-rr i) hPdeg (by omega) di
    (fun i hi=> by rw[hagree i hi];exact bN i)
   have hQ:((∑ i∈Az,(2*k i-1-rr i):ℕ):ℚ)<=((W_F-(wY-1)-W_g:ℕ):ℚ):=by exact_mod_cast ab
   rw[Nat.cast_sum,Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one] at hQ
   dsimp[cgVal]
   have aL:((W_F:ℚ)/(wY:ℚ)-1-(W_g:ℚ)/(wY:ℚ))*(wY:ℚ)+1 =
     (W_F:ℚ)-((wY:ℚ)-1)-(W_g:ℚ):=by field_simp[ao.ne'];ring
   linarith
  have cs:(∑ i∈Az,((2*k i-2-rr i:ℕ):ℚ))<=((W_F:ℚ)/(wY:ℚ)-2-cgVal)*(wY:ℚ)+2:=by
   have ab:=u8v BinaryIRSProfile.domain Az wY (W_F-2*(wY-1)-W_g) h2 P
    (fun i=> 2*k i-2-rr i) hPdeg (by omega) dp
    (fun i hi=> by rw[hagree i hi];exact bZ i)
   have hQ:((∑ i∈Az,(2*k i-2-rr i):ℕ):ℚ)<=((W_F-2*(wY-1)-W_g:ℕ):ℚ):=by exact_mod_cast ab
   rw[Nat.cast_sum,Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_mul,
    Nat.cast_sub (by omega),Nat.cast_ofNat,Nat.cast_one] at hQ
   dsimp[cgVal]
   have aL:((W_F:ℚ)/(wY:ℚ)-2-(W_g:ℚ)/(wY:ℚ))*(wY:ℚ)+2 =
     (W_F:ℚ)-2*((wY:ℚ)-1)-(W_g:ℚ):=by field_simp[ao.ne'];ring
   linarith
  have bo:(∑ i:Idx,((ul8.charge d2 dg d1 (rr i)):ℚ))<=(cgVal-(dg:ℚ))*(wY:ℚ):=by
   have ab:(∑ i:Idx,ul8.charge d2 dg d1 (rr i))<=W_g-dg*wY:=by
    by_cases shape:d2=8/\dg=8/\d1=9
    ·have cy:h2.natDegree=0:=by have:=shape.1;have:=shape.2.1;omega
     have even:=(kQa bD aU aC aD dK dP aZ cj).1 cy
     have paid:=ul8.kLG wY BinaryIRSProfile.domain y k qX gPrim a_ aU even
     change (∑ i:Idx,max (rr i-g.natDegree) (rr i%2))<=W_g-g.natDegree*wY at paid
     rw[al] at paid
     simpa only [ul8.charge,if_pos shape] using paid
    ·have paid:=aK g am W_g le_rfl rr dD
     rw[al] at paid
     simpa only [ul8.charge,if_neg shape] using paid
   have hQ:((∑ i:Idx,(ul8.charge d2 dg d1 (rr i)):ℕ):ℚ)<=((W_g-dg*wY:ℕ):ℚ):=by exact_mod_cast ab
   rw[Nat.cast_sum,Nat.cast_sub aN,Nat.cast_mul] at hQ
   dsimp[cgVal];have aL:((W_g:ℚ)/(wY:ℚ)-(dg:ℚ))*(wY:ℚ)=(W_g:ℚ)-(dg:ℚ)*(wY:ℚ):=by
    field_simp[ao.ne']
   linarith
  have bj:(∑ i:Idx,((2*k i-1-rr i-(d1-dg):ℕ):ℚ))<=
    ((W_F:ℚ)/(wY:ℚ)-1-cgVal-((d1-dg:ℕ):ℚ))*(wY:ℚ)+1:=by
   have ab:=aK h1 aC (W_F-(wY-1)-W_g) (by omega) (fun i=> 2*k i-1-rr i) bN
   rw[show h1.natDegree=d1-dg by omega] at ab
   have hQ:((∑ i:Idx,(2*k i-1-rr i-(d1-dg)):ℕ):ℚ)<=
     ((W_F-(wY-1)-W_g-(d1-dg)*wY:ℕ):ℚ):=by exact_mod_cast ab
   rw[Nat.cast_sum,Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_sub (by omega),
    Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_one] at hQ
   dsimp[cgVal]
   have aL:((W_F:ℚ)/(wY:ℚ)-1-(W_g:ℚ)/(wY:ℚ)-((d1-dg:ℕ):ℚ))*(wY:ℚ)+1 =
     (W_F:ℚ)-((wY:ℚ)-1)-(W_g:ℚ)-((d1-dg:ℕ):ℚ)*(wY:ℚ):=by
    field_simp[ao.ne'];ring
   linarith
  have bf:(∑ i:Idx,((2*k i-2-rr i-(d2-dg):ℕ):ℚ))<=
    ((W_F:ℚ)/(wY:ℚ)-2-cgVal-((d2-dg:ℕ):ℚ))*(wY:ℚ)+2:=by
   have ab:=aK h2 aD (W_F-2*(wY-1)-W_g) (by omega) (fun i=> 2*k i-2-rr i) bZ
   rw[show h2.natDegree=d2-dg by omega] at ab
   have hQ:((∑ i:Idx,(2*k i-2-rr i-(d2-dg)):ℕ):ℚ)<=
     ((W_F-2*(wY-1)-W_g-(d2-dg)*wY:ℕ):ℚ):=by exact_mod_cast ab
   rw[Nat.cast_sum,Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_sub (by omega),
    Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at hQ
   dsimp[cgVal]
   have aL:((W_F:ℚ)/(wY:ℚ)-2-(W_g:ℚ)/(wY:ℚ)-((d2-dg:ℕ):ℚ))*(wY:ℚ)+2 =
     (W_F:ℚ)-2*((wY:ℚ)-1)-(W_g:ℚ)-((d2-dg:ℕ):ℚ)*(wY:ℚ):=by
    field_simp[ao.ne'];ring
   linarith
  have dF:1<=d1-dg/\2<=d2-dg →
    (∑ i:Idx,(ug0 (d1-dg) (2*k i-1-rr i) (d2-dg) (2*k i-2-rr i):ℚ))<=
     (((d2-dg:ℕ):ℚ)*((W_F:ℚ)/(wY:ℚ)-1-cgVal) +
      ((d1-dg:ℕ):ℚ)*((W_F:ℚ)/(wY:ℚ)-2-cgVal) -
      ((d1-dg:ℕ):ℚ)*((d2-dg:ℕ):ℚ))*(wY:ℚ) +
      (((d2-dg:ℕ):ℚ)+2*((d1-dg:ℕ):ℚ)):=by
   intro _
   have bl:Polynomial.resultant h1 h2 (d1-dg) (d2-dg)≠0:=by
    rw[show d1-dg=h1.natDegree by omega,show d2-dg=h2.natDegree by omega]
    exact u8Z h1 h2 aC aD aZ
   have aT: ∀ i∈(Finset.univ:Finset Idx),
     (X-C (BinaryIRSProfile.domain i)) ^
      ug0 (d1-dg) (2*k i-1-rr i) (d2-dg) (2*k i-2-rr i) ∣
      Polynomial.resultant h1 h2 (d1-dg) (d2-dg):=fun i _=>
    a7 (BinaryIRSProfile.domain i) (y i) h1 h2
     (d1-dg) (2*k i-1-rr i) (d2-dg) (2*k i-2-rr i)
     (bN i) (bZ i) (by omega) (by omega)
   have aS:=urX wY (W_F-(wY-1)-W_g) (W_F-2*(wY-1)-W_g)
    (d1-dg) (d2-dg) h1 h2 (by omega) (by omega) (by omega) (by omega)
   have ab:=(uxL BinaryIRSProfile.domain Finset.univ _ bl _ aT).trans aS
   have hQ:((∑ i:Idx,ug0 (d1-dg) (2*k i-1-rr i) (d2-dg) (2*k i-2-rr i):ℕ):ℚ)<=
     (((d2-dg)*(W_F-(wY-1)-W_g)+(d1-dg)*(W_F-2*(wY-1)-W_g) -
      (d1-dg)*(d2-dg)*wY:ℕ):ℚ):=by exact_mod_cast ab
   rw[Nat.cast_sum] at hQ
   have b9:(d1-dg)*(d2-dg)*wY<=
     (d2-dg)*(W_F-(wY-1)-W_g)+(d1-dg)*(W_F-2*(wY-1)-W_g):=
    calc
     (d1-dg)*(d2-dg)*wY=(d2-dg)*((d1-dg)*wY):=by ring
     _<=(d2-dg)*(W_F-(wY-1)-W_g):=Nat.mul_le_mul_left _ (by omega)
     _<=_:=Nat.le_add_right _ _
   rw[Nat.cast_sub b9,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,
    Nat.cast_sub (by omega:W_g<=W_F-(wY-1)),Nat.cast_sub (by omega:wY-1<=W_F),
    Nat.cast_sub (by omega:W_g<=W_F-2*(wY-1)),Nat.cast_sub (by omega:2*(wY-1)<=W_F),
    Nat.cast_mul,Nat.cast_sub (by omega:1<=wY),Nat.cast_one,show ((2:ℕ):ℚ)=2 by norm_num] at hQ
   dsimp[cgVal]
   have aL:(((d2-dg:ℕ):ℚ)*((W_F:ℚ)/(wY:ℚ)-1-(W_g:ℚ)/(wY:ℚ)) +
     ((d1-dg:ℕ):ℚ)*((W_F:ℚ)/(wY:ℚ)-2-(W_g:ℚ)/(wY:ℚ)) -
     ((d1-dg:ℕ):ℚ)*((d2-dg:ℕ):ℚ))*(wY:ℚ) +
     (((d2-dg:ℕ):ℚ)+2*((d1-dg:ℕ):ℚ)) =
     ((d2-dg:ℕ):ℚ)*((W_F:ℚ)-((wY:ℚ)-1)-(W_g:ℚ)) +
     ((d1-dg:ℕ):ℚ)*((W_F:ℚ)-2*((wY:ℚ)-1)-(W_g:ℚ)) -
     ((d1-dg:ℕ):ℚ)*((d2-dg:ℕ):ℚ)*(wY:ℚ):=by field_simp[ao.ne'];ring
   linarith [hQ,aL]
  have bq: ∀ (mode:ℕ),mode=0\/mode=1 →
    (∑ i:Idx,(uja mode dg dStar (k i) (rr i):ℚ))<=
     ((dg:ℚ)*((W_F:ℚ)/(wY:ℚ)-(dStar:ℚ))+(dStar:ℚ)*cgVal)*(wY:ℚ):=by
   intro mode hmode
   have cZ:IsRelPrime (f0.map ι) (g.map ι):=fun p hp0 hpg=>
    aX p hp0 (hpg.trans ⟨h1.map ι,by rw[ai,Polynomial.map_mul]⟩)
     (hpg.trans ⟨h2.map ι,by rw[ak,Polynomial.map_mul]⟩)
   set R:Polynomial Fld:=g.leadingCoeff^(dStar-d0)*Polynomial.resultant f0 g d0 dg
   have bl:R≠0:=mul_ne_zero (pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.mpr am))
    (by rw[← al];exact u8Z f0 g c9 am cZ)
   have aT: ∀ i∈(Finset.univ:Finset Idx),
     (X-C (BinaryIRSProfile.domain i))^uja mode dg dStar (k i) (rr i)∣R:=by
    intro i _
    have ep:=kQl mode dg dStar (k i) (by omega)
     (Nat.min_le_right (2*k i) (biMult (BinaryIRSProfile.domain i) (y i) g))
    refine (pow_dvd_pow _ ep).trans ?_
    have es: ∀ j,j % 2=1->g.coeff j=0:=(u1w g).mp eJ
    have ⟨hvk,hvp⟩:=kQg av (BinaryIRSProfile.domain i) (y i) f_coord (hvan i)
     g am es (by change g∣f1;rw[ai];exact dvd_mul_right _ _)
     (by change g∣f2;rw[ak];exact dvd_mul_right _ _)
     dStar le_rfl
    rw[al] at hvk hvp
    by_cases hk0:k i=0
    ·simp[uja,hk0]
    ·have eh:(k i == 0)=false:=beq_false_of_ne hk0
     rcases hmode with rfl|rfl
     ·unfold uja;simp only[eh,Bool.false_eq_true,↓reduceIte,
       show (0 == 3)=false by decide,show (0 == 1 || 0 == 2)=false by decide,kLw]
      exact hvk
     ·unfold uja;simp only[eh,Bool.false_eq_true,↓reduceIte,
       show (1 == 3)=false by decide,show (1 == 1 || 1 == 2)=true by decide,kLw]
      rcases le_total (uk7 dStar (4*k i+4) (dg/2) (biMult (BinaryIRSProfile.domain i) (y i) g) 2-2*dg)
        (((List.range (dStar+1)).map (fun d0'=>
         ug0 d0' (2*k i-2) dg (biMult (BinaryIRSProfile.domain i) (y i) g) +
          (dStar-d0')*(biMult (BinaryIRSProfile.domain i) (y i) g-dg))).foldl Nat.min
           (ug0 0 (2*k i-2) dg (biMult (BinaryIRSProfile.domain i) (y i) g) +
            dStar*(biMult (BinaryIRSProfile.domain i) (y i) g-dg))) with aA|aA
      ·rw[Nat.max_eq_right aA]
       refine (pow_dvd_pow _ (kQe _ (List.range (dStar+1)) _ d0
        (List.mem_range.mpr (by omega)))).trans hvp
      ·rw[Nat.max_eq_left aA];exact hvk
   have aJ:g.leadingCoeff.natDegree<=W_g-dg*wY:=by
    have aY:=Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr am)
    have aA:=(uoe wY W_g g).mp le_rfl dg _ (by rwa [← al]);omega
   have dk:=urX wY W_F W_g d0 dg f0 g cU le_rfl le_rfl (le_of_eq al)
   have aS:R.natDegree+dg*dStar*wY<=dg*W_F+dStar*W_g:=by
    have h1:R.natDegree<=(dStar-d0)*g.leadingCoeff.natDegree+(Polynomial.resultant f0 g d0 dg).natDegree:=
     Polynomial.natDegree_mul_le.trans (Nat.add_le_add_right Polynomial.natDegree_pow_le _)
    have h2:(dStar-d0)*g.leadingCoeff.natDegree<=(dStar-d0)*(W_g-dg*wY):=
     Nat.mul_le_mul_left _ aJ
    have cO:d0<=dStar:=le_max_left _ _
    have dJ:d0*dg*wY<=d0*W_g:=by
     rw[mul_assoc];exact Nat.mul_le_mul_left d0 aN
    have eo:(dStar-d0)*(W_g-dg*wY)+(dStar-d0)*(dg*wY)=(dStar-d0)*W_g:=by
     rw[← mul_add,Nat.sub_add_cancel aN]
    have e6:(dStar-d0)*W_g+d0*W_g=dStar*W_g:=by
     rw[← add_mul,Nat.sub_add_cancel cO]
    have dU:(dStar-d0)*(dg*wY)+d0*dg*wY=dg*dStar*wY:=by
     rw[mul_assoc d0,← add_mul,Nat.sub_add_cancel cO];ring
    omega
   have ab:=uxL BinaryIRSProfile.domain Finset.univ R bl _ aT
   have hQ:((∑ i:Idx,uja mode dg dStar (k i) (rr i):ℕ):ℚ)+(dg:ℚ)*(dStar:ℚ)*(wY:ℚ)<=
     (dg:ℚ)*(W_F:ℚ)+(dStar:ℚ)*(W_g:ℚ):=by
    have dQ:(∑ i:Idx,uja mode dg dStar (k i) (rr i))+dg*dStar*wY<=dg*W_F+dStar*W_g:=by omega
    have be:(((∑ i:Idx,uja mode dg dStar (k i) (rr i))+dg*dStar*wY:ℕ):ℚ)<=
      ((dg*W_F+dStar*W_g:ℕ):ℚ):=by exact_mod_cast dQ
    rw[Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul] at be
    exact be
   rw[Nat.cast_sum] at hQ
   dsimp[cgVal]
   have aL:((dg:ℚ)*((W_F:ℚ)/(wY:ℚ)-(dStar:ℚ))+(dStar:ℚ)*((W_g:ℚ)/(wY:ℚ)))*(wY:ℚ) =
     (dg:ℚ)*(W_F:ℚ)+(dStar:ℚ)*(W_g:ℚ)-(dg:ℚ)*(dStar:ℚ)*(wY:ℚ):=by
    field_simp[ao.ne'];ring
   linarith
  have dI:(∀ j i,(gPrim.coeff j).coeff i≠0->i % 2=0/\j % 2=0) →
    dStar=11 →
    (∑ i:Idx,(uja 3 dg 10 (k i) (rr i):ℚ))<=
     ((dg:ℚ)*((W_F:ℚ)/(wY:ℚ)-(10:ℚ))+(10:ℚ)*cgVal)*(wY:ℚ):=by
   intro aM hdStar11
   set A0:Jas Fld:= ∑ j∈Finset.range (f0.natDegree/2+1),Polynomial.monomial j (f0.coeff (2*j))
   have ⟨hA0_c,hf0_sp⟩:=a9 f0
   set A0exp:Jas Fld:=Polynomial.expand (Polynomial Fld) 2 A0
   have dM:2*A0.natDegree<=10:=by
    have aA:A0.natDegree<=f0.natDegree/2:=by
     rw[Polynomial.natDegree_le_iff_coeff_eq_zero];intro j hj
     rw[hA0_c];exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hd0_le11:d0<=11:=by have:d0<=dStar:=le_max_left _ _;omega
    omega
   have hdA_eq:A0exp.natDegree=2*A0.natDegree:=by
    dsimp[A0exp];rw[Polynomial.natDegree_expand,mul_comm]
   have eD:wdegBi wY A0exp<=W_F:=by
    rw[uoe];intro j i aY
    dsimp[A0exp] at aY
    rw[Polynomial.coeff_expand (by norm_num:0<2)] at aY
    split_ifs at aY with hj
    ·rw[hA0_c,show 2*(j/2)=j by omega] at aY
     exact (uoe wY W_F f0).mp cU j i aY
    ·simp at aY
   have cq:gPrim∣f0.derivative:=by
    rw[hf0_d,ai];dsimp only[g]
    rw[mul_assoc,ubi.dXBi_mul]
    have ef:ubi.dXBi gPrim=0:=
     (kPZ gPrim).mpr fun j i hi=> by
      by_contra aY;have:=aM j i aY;omega
    rw[ubi.dXBi_mul,ef,zero_mul,zero_add]
    exact dvd_add ⟨ubi.dXBi (C qX)*h1,by ring⟩ ⟨C qX*ubi.dXBi h1,by ring⟩
   have bx:IsRelPrime (A0exp.map ι) (g.map ι):=by
    intro p hpA hpg
    have fi:IsUnit (C (ι qX):Polynomial (RatFunc Fld)):=
     Polynomial.isUnit_C.mpr (IsUnit.mk0 _ (fun h=> a_ (hι (h.trans (map_zero ι).symm))))
    have eH:p∣gPrim.map ι:=by
     dsimp[g] at hpg;rw[Polynomial.map_mul,Polynomial.map_C] at hpg
     rcases fi with ⟨u,hu⟩;rw[← hu] at hpg
     rcases hpg with ⟨w,hw⟩
     exact ⟨(↑u⁻¹:Polynomial (RatFunc Fld))*w,by
      have:=congrArg ((↑u⁻¹:Polynomial (RatFunc Fld)) * ·) hw
      simp only[← mul_assoc,Units.inv_mul,one_mul] at this
      rw[this];ring⟩
    have el:p∣f0.map ι:=by
     rw[hf0_sp,Polynomial.map_add,Polynomial.map_mul]
     refine dvd_add hpA (dvd_mul_of_dvd_right (eH.trans ?_) _)
     rcases cq with ⟨w,hw⟩;exact ⟨w.map ι,by rw[hw,Polynomial.map_mul]⟩
    exact aX p el
     (hpg.trans ⟨h1.map ι,by rw[ai,Polynomial.map_mul]⟩)
     (hpg.trans ⟨h2.map ι,by rw[ak,Polynomial.map_mul]⟩)
   have dZ:A0exp≠0:=by
    intro h0
    have cx: ¬ IsUnit (g.map ι):=by
     intro hu;have:=Polynomial.natDegree_eq_zero_of_isUnit hu
     rw[Polynomial.natDegree_map_eq_of_injective hι,al] at this;omega
    exact cx (bx (by rw[h0,Polynomial.map_zero];exact dvd_zero _) dvd_rfl)
   set R:Polynomial Fld:=g.leadingCoeff^(10-A0exp.natDegree)*Polynomial.resultant A0exp g A0exp.natDegree dg
   have bl:R≠0:=mul_ne_zero (pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.mpr am))
    (by rw[← al];exact u8Z A0exp g dZ am bx)
   have aT: ∀ i∈(Finset.univ:Finset Idx),
     (X-C (BinaryIRSProfile.domain i))^uja 3 dg 10 (k i) (rr i)∣R:=by
    intro i _
    refine (pow_dvd_pow _ (kQm dg 10 (k i) _)).trans ?_
    have eC:=kQh av (BinaryIRSProfile.domain i) (y i) f_coord (hvan i)
     qX gPrim A0 a_ aU aM hA0_c
     (by change gPrim∣f1;rw[ai];dsimp only[g];exact ⟨C qX*h1,by ring⟩)
     (by change gPrim∣f2;rw[ak];dsimp only[g];exact ⟨C qX*h2,by ring⟩)
     10 (by decide) dM
     (by change d1<=10;have:d1+1<=dStar:=le_trans (le_max_right _ _) (le_max_right _ _);omega)
     (by change d2+2<=10;have:d2+2<=dStar:=le_trans (le_max_left _ _) (le_max_right _ _);omega)
    simpa only [g,dg,A0exp,al] using eC
   have aJ:g.leadingCoeff.natDegree<=W_g-dg*wY:=by
    have aY:=Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr am)
    have aA:=(uoe wY W_g g).mp le_rfl dg _ (by rwa [← al]);omega
   have dk:=urX wY W_F W_g A0exp.natDegree dg A0exp g eD le_rfl le_rfl (le_of_eq al)
   have aS:R.natDegree+dg*10*wY<=dg*W_F+10*W_g:=by
    have h1:R.natDegree<=(10-A0exp.natDegree)*g.leadingCoeff.natDegree +
      (Polynomial.resultant A0exp g A0exp.natDegree dg).natDegree:=
     Polynomial.natDegree_mul_le.trans (Nat.add_le_add_right Polynomial.natDegree_pow_le _)
    have h2:(10-A0exp.natDegree)*g.leadingCoeff.natDegree<=(10-A0exp.natDegree)*(W_g-dg*wY):=
     Nat.mul_le_mul_left _ aJ
    have cP:A0exp.natDegree<=10:=by omega
    have dJ:A0exp.natDegree*dg*wY<=A0exp.natDegree*W_g:=by
     rw[mul_assoc];exact Nat.mul_le_mul_left A0exp.natDegree aN
    have eo:(10-A0exp.natDegree)*(W_g-dg*wY)+(10-A0exp.natDegree)*(dg*wY) =
      (10-A0exp.natDegree)*W_g:=by rw[← mul_add,Nat.sub_add_cancel aN]
    have e6:(10-A0exp.natDegree)*W_g+A0exp.natDegree*W_g=10*W_g:=by
     rw[← add_mul,Nat.sub_add_cancel cP]
    have dU:(10-A0exp.natDegree)*(dg*wY)+A0exp.natDegree*dg*wY=dg*10*wY:=by
     rw[mul_assoc A0exp.natDegree,← add_mul,Nat.sub_add_cancel cP];ring
    omega
   have ab:=uxL BinaryIRSProfile.domain Finset.univ R bl _ aT
   have dQ:(∑ i:Idx,uja 3 dg 10 (k i) (rr i))+dg*10*wY<=dg*W_F+10*W_g:=by omega
   have hQ:((∑ i:Idx,uja 3 dg 10 (k i) (rr i):ℕ):ℚ)+(dg:ℚ)*10*(wY:ℚ)<=
     (dg:ℚ)*(W_F:ℚ)+10*(W_g:ℚ):=by
    have be:(((∑ i:Idx,uja 3 dg 10 (k i) (rr i))+dg*10*wY:ℕ):ℚ)<=
      ((dg*W_F+10*W_g:ℕ):ℚ):=by exact_mod_cast dQ
    rw[Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat] at be
    exact be
   rw[Nat.cast_sum] at hQ
   dsimp[cgVal]
   have aL:((dg:ℚ)*((W_F:ℚ)/(wY:ℚ)-10)+10*((W_g:ℚ)/(wY:ℚ)))*(wY:ℚ) =
     (dg:ℚ)*(W_F:ℚ)+10*(W_g:ℚ)-(dg:ℚ)*10*(wY:ℚ):=by
    field_simp[ao.ne'];ring
   linarith
  have aB: ∀ c∈u6R,c.d2=d2->c.dg=dg->c.d1=d1->ujj c=true →
    (c.cLoNum:ℚ)/(c.cLoDen:ℚ)<=(W_F:ℚ)/(wY:ℚ) →
    (W_F:ℚ)/(wY:ℚ)<=(c.cHiNum:ℚ)/(c.cHiDen:ℚ) →
    c.mode≠2 →
    (c.hasDStar=true →
     let dStarEff:ℕ:=if c.mode == 3 then c.dStar-1 else c.dStar
     (∑ i:Idx,(uja c.mode c.dg dStarEff (k i) (rr i):ℚ))<=
      ((c.dg:ℚ)*((W_F:ℚ)/(wY:ℚ)-(dStarEff:ℚ))+(dStarEff:ℚ)*cgVal)*(wY:ℚ)) →
    (∃ (m s cHiNum cHiDen δNum δDen:ℕ),
     0 < m/\2<=s/\0<cHiDen/\0<δNum/\0<δDen/\
     (W_F:ℚ)/(wY:ℚ)<=(cHiNum:ℚ)/(cHiDen:ℚ)/\
     (δNum:ℚ)/(δDen:ℚ) <
      ukI.vquotLbQ 2 m s ((W_F:ℚ)/(wY:ℚ))-(∑ i:Idx,kgI 2 m s (k i))/(N:ℚ)/\
     kl6 2 m s cHiNum cHiDen δNum δDen 1=true)\/uje.kUl W_F k Az:=by
   intro c aP aH hcdg aF ap aG aq hmode2 hrf0
   by_cases recover:uje.ky1 c=true
   ·exact Or.inr (uje.kUr c W_F d2 dg d1 k rr Az cgVal recover
     aH hcdg aF aG aq cH cQ cT e8 cN cm cs bo bj bf hrf0)
   ·have aV:ukI.klq c=true:=by
     have cg:=Bool.eq_false_iff.mpr recover
     simpa only [ujj,cg,Bool.false_or] using ap
    have ⟨hm0,hsurp_fn⟩:=ukI.KcX c aV ((W_F:ℚ)/(wY:ℚ)) cgVal aG aq
     (by rw[hcdg];exact cH) (by rw[aH,aF,hcdg];exact cQ)
     Az e8 k rr cT cN cm cs
     (by rw[aH,hcdg,aF];exact bo) (by rw[aF,hcdg];exact bj)
     (by rw[aH,hcdg];exact bf) (by rw[aF,aH,hcdg];exact dF)
     hrf0 (fun h2=> absurd h2 hmode2)
    have b7:0<c.m:=Nat.pos_of_ne_zero hm0
    have ⟨hsurp,hcap⟩:=hsurp_fn b7
    have aI:2<=c.s/\0<c.cHiDen/\0<c.δNum/\0<c.δDen:=by
     unfold ukI.klq at aV
     have ba:(c.m != 0)=true:=bne_iff_ne.mpr hm0
     by_contra hbad;push Not at hbad
     have cB:(c.cLoDen == 0 || c.cHiDen == 0 || c.dg == 0 || c.dg>c.d1 || c.dg>c.d2)=true\/
       (c.m != 0 && (c.s<2 || c.vx == 0 || c.δNum == 0 || c.δDen == 0))=true:=by
      rcases lt_or_ge c.s 2 with hs|hs
      ·exact Or.inr (by simp[ba,hs])
      ·rcases Nat.eq_zero_or_pos c.cHiDen with hd|hd
       ·exact Or.inl (by simp[hd])
       ·rcases Nat.eq_zero_or_pos c.δNum with hdn|hdn
        ·exact Or.inr (by simp[ba,hdn])
        ·rcases Nat.eq_zero_or_pos c.δDen with hdd|hdd
         ·exact Or.inr (by simp[ba,hdd])
         ·exfalso;have:=hbad hs hd hdn;omega
     rcases cB with hf|hf
     ·simp[hf] at aV
     ·split_ifs at aV<;>simp_all
    exact Or.inl ⟨c.m,c.s,c.cHiNum,c.cHiDen,c.δNum,c.δDen,b7,aI.1,
     aI.2.1,aI.2.2.1,aI.2.2.2,aq,hsurp,hcap⟩
  rcases KcS d2 dg d1 dStar (by omega) bA hd2_ev e7 (by omega) e5
    (by omega) bu hd1_par bH ((W_F:ℚ)/(wY:ℚ)) ee hWF_hi with
   ⟨c,aP,aH,hcdg,aF,ap,hmode_cases,aG,aq⟩
  rcases hmode_cases with ⟨hno,hm0⟩|⟨hhas,hcds,hm_cases⟩
  ·exact aB c aP aH hcdg aF ap aG aq (by omega) (fun h=> by rw[hno] at h;cases h)
  ·rcases hm_cases with hm0|hm1|⟨hd2_8,hdg_8,hd1_10,hds_11,hm3⟩
   ·refine aB c aP aH hcdg aF ap aG aq (by omega) (fun _=> ?_)
    dsimp only;rw[hm0,hcds,hcdg];simp only[show (0 == 3)=false by decide,Bool.false_eq_true,↓reduceIte]
    exact bq 0 (Or.inl rfl)
   ·refine aB c aP aH hcdg aF ap aG aq (by omega) (fun _=> ?_)
    dsimp only;rw[hm1,hcds,hcdg];simp only[show (1 == 3)=false by decide,Bool.false_eq_true,↓reduceIte]
    exact bq 1 (Or.inr rfl)
   ·have cy:h2.natDegree=0:=by omega
    have aM:=(kQa bD aU aC aD dK dP aZ cj).1 cy
    refine aB c aP aH hcdg aF ap aG aq (by omega) (fun _=> ?_)
    dsimp only;rw[hm3,hcds,hcdg,hds_11]
    simp only[beq_self_eq_true,↓reduceIte]
    exact dI aM hds_11
lemma jtr {B D_ZF:ℕ} (hB:B<=24) (al:D_ZF<=195):
  max (D_ZF:ℚ) (urM.uhQ 1 B D_ZF)<=(4000000000000:ℚ):=by
 have ak:(B:ℚ)<=24:=by exact_mod_cast hB
 have hB0:(0:ℚ)<=(B:ℚ):=Nat.cast_nonneg B
 have aj:(D_ZF:ℚ)<=195:=by exact_mod_cast al
 have ab:(0:ℚ)<=(D_ZF:ℚ):=Nat.cast_nonneg D_ZF
 apply max_le
 ·linarith
 ·unfold urM.uhQ
  have ai:B-(2*wY+1)=0:=by norm_num[wY];omega
  rw[ai,Nat.cast_zero]
  have hmul:(B:ℚ)*(D_ZF:ℚ)<=24*195:=
   mul_le_mul ak aj ab (by norm_num)
  norm_num[N,wY,A]
  ring_nf at hmul ⊢
  linarith [hmul,ak,ab]
theorem jvb
  (u₀ u₁:Idx->Fld) {W_F D_ZF:ℕ}
  (aN:W_F<=20692293)
  (ai:D_ZF<=195)
  (f_coord:Jsx wY W_F 2->Polynomial Fld)
  (sourceIrred:Irreducible (∑ e:Jsx wY W_F 2,cC (f_coord e)*ucS e.1))
  (sourceInvariant:JfU (∑ e:Jsx wY W_F 2,cC (f_coord e)*ucS e.1)=0)
  (aQ:Irreducible (kd2 (∑ e:Jsx wY W_F 2,cC (f_coord e)*ucS e.1)))
  (aq:(∑ e:Jsx wY W_F 2,cC (f_coord e)*ucS e.1).natDegree=2)
  (ap:(∑ e:Jsx wY W_F 2,cC (f_coord e)*ucS e.1).coeff 1≠0)
  (ak:wdeg wY (∑ e:Jsx wY W_F 2,cC (f_coord e)*ucS e.1)=W_F)
  (aI:wYZ 1 (∑ e:Jsx wY W_F 2,cC (f_coord e)*ucS e.1)<=D_ZF)
  (S:Finset Fld) (P:Fld->Polynomial Fld) (Az:Fld->Finset Idx)
  (hP: ∀ z∈S,(P z).natDegree<=wY)
  (hFvan: ∀ z∈S,Jsy (ubu (∑ e:Jsx wY W_F 2,cC (f_coord e)*ucS e.1) z) (P z)=0)
  (ao: ∀ z∈S,A<=(Az z).card)
  (al: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i)
  (aK: ∀ z∈S,ufs u₀ u₁ (Az z)):
  (S.card:ℚ)<=0x7ce66c50e2840000:=by
 classical
 have hWF_hi:(W_F:ℚ)/(wY:ℚ)<=cMax:=by
  apply (div_le_iff₀ (by decide:(0:ℚ)< wY)).mpr
  have hw:(W_F:ℚ)<=20692293:=by exact_mod_cast aN
  exact hw.trans (by norm_num[cMax,wY])
 let Fpoly:Jf9 (Polynomial Fld):= ∑ e:Jsx wY W_F 2,cC (f_coord e)*ucS e.1
 have bD:Fpoly≠0:=fun h0=> aQ.ne_zero (by change kd2 Fpoly=0;rw[h0,map_zero])
 have am:Fpoly.coeff 2≠0:=by
  rw[← aq,Polynomial.coeff_natDegree];exact Polynomial.leadingCoeff_ne_zero.mpr bD
 have hWF_lo:2*(wY-1)<=W_F:=by
  have h1:=uxR (le_of_eq ak) 2 am;omega
 have aD: ∀ k' j' i',(((Fpoly.coeff k').coeff j').coeff i').natDegree<=D_ZF:=
  unG aI
 let f0:=Fpoly.coeff 0
 let f1:=Fpoly.coeff 1
 let f2:=Fpoly.coeff 2
 have aJ:2*W_F<=51*wY:=by
  have cF:(0:ℚ)<(wY:ℚ):=by norm_num[wY]
  have aY:(W_F:ℚ)/(wY:ℚ)<=51/2:=hWF_hi.trans (by norm_num[cMax])
  have:=(div_le_div_iff₀ cF (by norm_num:(0:ℚ)<2)).mp aY
  exact_mod_cast (show (2:ℚ)*(W_F:ℚ)<=51*(wY:ℚ) by linarith)
 have aU:f0.natDegree<=25:=by
  by_cases h0:f0=0
  ·simp[h0]
  ·have cB:wdegBiDom wY f0<=W_F:=by
    simpa only [Nat.zero_mul,Nat.sub_zero] using u5x (le_of_eq ak) 0
   have h1:=uu2 wY f0 h0
   have b9:wY=1048575:=rfl
   rw[b9] at cB h1 aJ;omega
 have aw:f1.natDegree<=24:=by
  have cH:wdegBiDom wY f1+(wY-1)<=W_F:=by
   simpa only [one_mul] using uxR (le_of_eq ak) 1 ap
  have h1:=uu2 wY f1 ap
  have b9:wY=1048575:=rfl
  rw[b9] at cH h1 aJ;omega
 have aC:f2.natDegree<=24:=by
  have cy:wdegBiDom wY f2+2*(wY-1)<=W_F:=uxR (le_of_eq ak) 2 am
  have h1:=uu2 wY f2 am
  have b9:wY=1048575:=rfl
  rw[b9] at cy h1 aJ;omega
 obtain ⟨bA,t,bt,aW⟩:=kQn Fpoly aQ aq ap am aU
 let ht:Jas (Polynomial Fld):=f1+Polynomial.C (Polynomial.C (Polynomial.C t))*f2
 have hht_deg:ht.natDegree<=24:=by
  refine (Polynomial.natDegree_add_le _ _).trans (max_le aw ?_)
  exact (Polynomial.natDegree_C_mul_le _ _).trans aC
 have aB: ∀ j a,((ht.coeff j).coeff a).natDegree<=D_ZF:=by
  intro j a
  dsimp only[ht]
  rw[Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_add,Polynomial.coeff_C_mul]
  refine (Polynomial.natDegree_add_le _ _).trans (max_le (aD 1 j a) ?_)
  exact (Polynomial.natDegree_C_mul_le _ _).trans (aD 2 j a)
 let R:Polynomial (Polynomial Fld):=Polynomial.resultant f0 ht f0.natDegree ht.natDegree
 let aA:=S.filter fun z=> triEval f1 z (P z)=0
 let aF:=S.filter fun z=> triEval f2 z (P z)=0
 let aG:=S.filter fun z=> ¬ (uep f0 z≠0/\(uep f0 z).natDegree=f0.natDegree)
 let S_dh:=S.filter fun z=> ¬ (uep ht z≠0/\(uep ht z).natDegree=ht.natDegree)
 let S_R:=S.filter fun z=> R.map (Polynomial.evalRingHom z)=0
 let S_clean:=S.filter fun z=>
  triEval f1 z (P z)≠0/\triEval f2 z (P z)≠0/\
  (uep f0 z≠0/\(uep f0 z).natDegree=f0.natDegree)/\
  (uep ht z≠0/\(uep ht z).natDegree=ht.natDegree)/\
  R.map (Polynomial.evalRingHom z)≠0
 have aL: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^1*u₁ i:=fun z hz i hi=> by
  simpa only [pow_one] using (al z hz i).mp hi
 have hSf1_card:(aA.card:ℚ)<=(4000000000000:ℚ):=
  (urM.un4 u₀ u₁ 1 le_rfl f1 24 D_ZF ap aw (fun j a=> aD 1 j a)
   aA P Az (fun z hz=> hP z (Finset.mem_filter.mp hz).1) (fun z hz=> (Finset.mem_filter.mp hz).2)
   (fun z hz=> ao z (Finset.mem_filter.mp hz).1) (fun z hz=> aL z (Finset.mem_filter.mp hz).1)
   (fun z hz=> aK z (Finset.mem_filter.mp hz).1)).trans (jtr le_rfl ai)
 have hSf2_card:(aF.card:ℚ)<=(4000000000000:ℚ):=
  (urM.un4 u₀ u₁ 1 le_rfl f2 24 D_ZF am aC (fun j a=> aD 2 j a)
   aF P Az (fun z hz=> hP z (Finset.mem_filter.mp hz).1) (fun z hz=> (Finset.mem_filter.mp hz).2)
   (fun z hz=> ao z (Finset.mem_filter.mp hz).1) (fun z hz=> aL z (Finset.mem_filter.mp hz).1)
   (fun z hz=> aK z (Finset.mem_filter.mp hz).1)).trans (jtr le_rfl ai)
 have aP:aG.card<=D_ZF:=u3t f0 bA (fun j a=> aD 0 j a) S
 have aO:S_dh.card<=D_ZF:=u3t ht bt aB S
 have aS:S_R.card<=49*D_ZF:=
  (uqg R aW
   (udD.uvk f0 ht f0.natDegree ht.natDegree D_ZF (fun j a=> aD 0 j a) aB) S).trans
   (Nat.mul_le_mul_right D_ZF (by omega))
 have aV:S.card<=S_clean.card+aA.card+aF.card+aG.card+S_dh.card+S_R.card:=by
  have hsub:S ⊆ S_clean ∪ (aA ∪ (aF ∪ (aG ∪ (S_dh ∪ S_R)))):=by
   intro z hz;simp only[Finset.mem_union,S_clean,aA,aF,aG,S_dh,S_R,Finset.mem_filter]
   by_cases h1:triEval f1 z (P z)=0
   ·exact Or.inr (Or.inl ⟨hz,h1⟩)
   ·by_cases h2:triEval f2 z (P z)=0
    ·exact Or.inr (Or.inr (Or.inl ⟨hz,h2⟩))
    ·by_cases h3:uep f0 z≠0/\(uep f0 z).natDegree=f0.natDegree
     ·by_cases h4:uep ht z≠0/\(uep ht z).natDegree=ht.natDegree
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
 let Loc (i:Idx):JsD (Polynomial Fld):=
  ∑ e:Jsx wY W_F 2,JQF (f_coord e)*udF (Polynomial.C (BinaryIRSProfile.domain i)) (linePow u₀ u₁ 1 i) e.1
 have av: ∀ i:Idx,Loc i≠0:=fun i=>
  u4m (Polynomial.C (BinaryIRSProfile.domain i)) (linePow u₀ u₁ 1 i) f_coord bD
 let k:Idx->ℕ:=fun i=> exactTwOrd (Loc i)
 have aj: ∀ i:Idx,JsG (Loc i) (k i)/\(∀ m,k i < m-> ∃ p q,p+q=k i/\JQK (Loc i) p q≠0):=
  fun i=> ⟨u5r (av i),fun _ _=> uyc (av i)⟩
 have ab:(S_clean.card:ℚ)<=(klm 2:ℚ):=by
  by_cases hemp:S_clean.Nonempty
  ·obtain ⟨z0,cN⟩:=hemp
   obtain ⟨bj,bH,bN,⟨aX,cx⟩,⟨hhtz_ne,hdhz⟩,hRz_ne⟩:=Finset.mem_filter.mp cN
   have bl:ubu Fpoly z0 = ∑ e:Jsx wY W_F 2,cC ((f_coord e).eval z0)*ucS e.1:=
    usp f_coord z0
   have cw:(∑ e:Jsx wY W_F 2,cC ((f_coord e).eval z0)*ucS e.1).coeff 0=uep f0 z0:=by
    rw[← bl];simp only[ubu,uep,Polynomial.coeff_map,Polynomial.coe_mapRingHom,f0]
   have bm:(∑ e:Jsx wY W_F 2,cC ((f_coord e).eval z0)*ucS e.1).coeff 1=uep f1 z0:=by
    rw[← bl];simp only[ubu,uep,Polynomial.coeff_map,Polynomial.coe_mapRingHom,f1]
   have bq:(∑ e:Jsx wY W_F 2,cC ((f_coord e).eval z0)*ucS e.1).coeff 2=uep f2 z0:=by
    rw[← bl];simp only[ubu,uep,Polynomial.coeff_map,Polynomial.coe_mapRingHom,f2]
   have ba:uep ht z0=uep f1 z0+Polynomial.C (Polynomial.C t)*uep f2 z0:=by
    unfold uep ht;simp[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C]
   have aR: ∀ p:Polynomial (RatFunc Fld),
     p∣(uep f0 z0).map (algebraMap (Polynomial Fld) (RatFunc Fld)) →
     p∣(uep f1 z0).map (algebraMap (Polynomial Fld) (RatFunc Fld)) →
     p∣(uep f2 z0).map (algebraMap (Polynomial Fld) (RatFunc Fld)) →
     IsUnit p:=by
    intro p hp0 hp1 hp2
    let ι:Polynomial Fld →+* RatFunc Fld:=algebraMap (Polynomial Fld) (RatFunc Fld)
    have hι:Function.Injective ι:=IsFractionRing.injective (Polynomial Fld) (RatFunc Fld)
    have bZ:p∣(uep ht z0).map ι:=by
     rw[ba,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C]
     exact dvd_add hp1 (dvd_mul_of_dvd_right hp2 _)
    have bx:Polynomial.resultant (uep f0 z0) (uep ht z0)
      (uep f0 z0).natDegree (uep ht z0).natDegree≠0:=by
     rw[cx,hdhz]
     have hm:=Polynomial.resultant_map_map f0 ht f0.natDegree ht.natDegree
      (Polynomial.mapRingHom (Polynomial.evalRingHom z0))
     dsimp only[R] at hRz_ne
     rw[← Polynomial.coe_mapRingHom,← hm] at hRz_ne
     exact hRz_ne
    have aT:Polynomial.resultant ((uep f0 z0).map ι) ((uep ht z0).map ι)
      ((uep f0 z0).map ι).natDegree ((uep ht z0).map ι).natDegree≠0:=by
     rw[Polynomial.natDegree_map_eq_of_injective hι,Polynomial.natDegree_map_eq_of_injective hι,
      Polynomial.resultant_map_map]
     exact fun h0=> bx (hι (h0.trans (map_zero ι).symm))
    by_contra hnu
    apply aT
    have aM:(uep f0 z0).map ι≠0:=(Polynomial.map_ne_zero_iff hι).mpr aX
    have bo:(uep ht z0).map ι≠0:=(Polynomial.map_ne_zero_iff hι).mpr hhtz_ne
    have aH:p≠0:=fun h0=> aM (zero_dvd_iff.mp (h0 ▸ hp0))
    have bu:0<p.natDegree:=Nat.pos_of_ne_zero fun h0=>
     hnu (Polynomial.isUnit_iff_degree_eq_zero.mpr (by rw[Polynomial.degree_eq_natDegree aH,h0];rfl))
    rcases hp0 with ⟨a,ha⟩
    rcases bZ with ⟨b,hb⟩
    have cj:a≠0:=fun h0=> aM (by rw[ha,h0,mul_zero])
    have aZ:b≠0:=fun h0=> bo (by rw[hb,h0,mul_zero])
    have b7:Polynomial.resultant p p p.natDegree p.natDegree=0:=by
     have h0:=kPQ (0:Polynomial (RatFunc Fld)) p 1 p.natDegree p.natDegree
      (by simp) (by simp) rfl
     rw[zero_add,one_mul] at h0;rw[h0]
     exact Matrix.det_eq_zero_of_column_eq_zero (Fin.natAdd p.natDegree ⟨0,bu⟩)
      (fun _=> by simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases_right];split_ifs<;>simp)
    rw[ha,hb,Polynomial.natDegree_mul aH cj,Polynomial.natDegree_mul aH aZ,
     Polynomial.resultant_mul_left p a (p*b) (p.natDegree+b.natDegree) (by rw[Polynomial.natDegree_mul aH aZ]),
     Polynomial.resultant_mul_right p p b p.natDegree le_rfl,b7,zero_mul,zero_mul]
   have be: ∀ i:Idx,JsG (∑ e:Jsx wY W_F 2,
     JQF ((f_coord e).eval z0)*udF (BinaryIRSProfile.domain i) (u₀ i+z0*u₁ i) e.1) (k i):=fun i=> by
    have h1:=u1H (BinaryIRSProfile.domain i) (linePow u₀ u₁ 1 i) f_coord z0 (aj i).1
    simpa [udz] using h1
   have bf:uep f1 z0≠0:=fun h0=> bH (by change (uep f1 z0).eval (P z0)=0;rw[h0,Polynomial.eval_zero])
   have a_:uep f2 z0≠0:=fun h0=> bN (by change (uep f2 z0).eval (P z0)=0;rw[h0,Polynomial.eval_zero])
   rcases (KcD (fun e=> (f_coord e).eval z0) (fun i=> u₀ i+z0*u₁ i) k
     be (P z0) (hP z0 bj) (Az z0) (ao z0 bj) (fun i hi=> (al z0 bj i).mp hi)
     (by rw[bm];exact bf) (by rw[bq];exact a_)
     (by rw[bm];exact bH) (by rw[bq];exact bN)
     hWF_hi (by simpa only [cw,bm,bq] using aR)) with ordinary|recovery
   ·obtain ⟨m,s,cHiN,cHiD,δN,δD,hm,hs,cg,hδN,hδD,cv,ch,hcap⟩:=ordinary
    exact ukI.KcC u₀ u₁ hcap (Or.inl rfl) (by omega) hs hm
     cg hδN hδD hWF_lo cv f_coord aQ aq ak aI k
     (fun i=> ⟨(aj i).1,(aj i).2 m⟩) ch S_clean P Az
     (fun z hz=> hP z (Finset.mem_filter.mp hz).1) (fun z hz=> hFvan z (Finset.mem_filter.mp hz).1)
     (fun z hz=> ao z (Finset.mem_filter.mp hz).1)
     (fun z hz i=> by simpa only [pow_one] using al z (Finset.mem_filter.mp hz).1 i)
     (fun z hz=> aK z (Finset.mem_filter.mp hz).1) ai
   ·
    let model:up4.Model u₀ u₁:={
     WF:=W_F,fc:=f_coord,F:=Fpoly,eq:=rfl,weight:=ak,slope:=aq,
     invariant:=sourceInvariant,irreducible:=sourceIrred,lifted:=aQ,k:=k,
     ord:=fun i=> (aj i).1,
     exactOrd:=fun i=> uyc (av i),lower:=hWF_lo }
    have seed:ucK.mixed 1 Fpoly<=197:=by
     apply (ucK.kGX 1 Fpoly).trans
     rw[aq,one_mul]
     exact Nat.add_le_add_right (aI.trans ai) _
    have count {d2 dg d1 ds mode:ℕ} {l u:ℚ} (cov:uje.Covers d2 dg d1 ds mode l u)
      (rr:Idx->ℕ) (g:ℚ)
      (lo:l<=(W_F:ℚ)/wY) (hi:(W_F:ℚ)/wY<=u) (gl:(dg:ℚ)<=g)
      (gu:g<=uje.top d2 dg d1 ((W_F:ℚ)/wY))
      (prof:uje.Profile d2 dg d1 ds mode k rr (Az z0) ((W_F:ℚ)/wY) g):
      (S_clean.card:ℚ)<=klm 2:=by
     have counted:=uje.YPd cov model seed rr (Az z0) g lo hi gl gu prof
      S_clean P Az (fun z hz=> hP z (Finset.mem_filter.mp hz).1)
      (fun z hz=> ao z (Finset.mem_filter.mp hz).1)
      (fun z hz i hi=> (al z (Finset.mem_filter.mp hz).1 i).mp hi)
      (fun z hz=> hFvan z (Finset.mem_filter.mp hz).1)
      (fun z hz=> (Finset.mem_filter.mp hz).2.1)
      (fun z hz=> aK z (Finset.mem_filter.mp hz).1)
     exact counted.trans (by decide +kernel)
    rcases recovery with ⟨_,_,_,_,_,_,_,cov,rr,g,lo,hi,gl,gu,prof⟩|⟨lo,hi,prof⟩
    ·exact count cov rr g lo hi gl gu prof
    ·exact (uje.u4h model seed (Az z0) lo hi prof
      S_clean P Az (fun z hz=> hP z (Finset.mem_filter.mp hz).1)
      (fun z hz=> ao z (Finset.mem_filter.mp hz).1)
      (fun z hz i hi=> (al z (Finset.mem_filter.mp hz).1 i).mp hi)
      (fun z hz=> hFvan z (Finset.mem_filter.mp hz).1)
      (fun z hz=> (Finset.mem_filter.mp hz).2.1)
      (fun z hz=> aK z (Finset.mem_filter.mp hz).1)).trans (by decide +kernel)
  ·rw[Finset.not_nonempty_iff_eq_empty.mp hemp,Finset.card_empty,Nat.cast_zero];positivity
 have hsplitQ:(S.card:ℚ)<=(S_clean.card:ℚ)+(aA.card:ℚ)+(aF.card:ℚ) +
   (aG.card:ℚ)+(S_dh.card:ℚ)+(S_R.card:ℚ):=by exact_mod_cast aV
 have hd0Q:(aG.card:ℚ)<=195:=by exact_mod_cast (aP.trans ai)
 have hdhQ:(S_dh.card:ℚ)<=195:=by exact_mod_cast (aO.trans ai)
 have hRQ:(S_R.card:ℚ)<=49*195:=by exact_mod_cast (aS.trans (Nat.mul_le_mul_left 49 ai))
 dsimp only[klm] at ab;norm_num at ab
 have hS_cleanQ:(S_clean.card:ℚ)<=0x7ce6633894116000:=by exact_mod_cast ab
 linarith
theorem quadratic
  (u₀ u₁:Idx->Fld) (F:Jf9 (Polynomial Fld))
  (ak:Irreducible F) (hD:JfU F=0)
  (hdeg:F.natDegree=2) (al:F.coeff 1≠0)
  (ab:wdeg wY F<=20692293) (ai:wYZ 1 F<=195)
  (S:Finset Fld) (P:Fld->Polynomial Fld) (Az:Fld->Finset Idx)
  (hP: ∀ z∈S,(P z).natDegree<=wY/\A<=(Az z).card/\ufs u₀ u₁ (Az z))
  (aj: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i)
  (onF: ∀ z∈S,Jsy (ubu F z) (P z)=0):
  S.card<=0x7ce66c50e2840000:=by
 let W:=wdeg wY F
 obtain ⟨c,eq,_⟩:=
  (upr (wY:=wY) (W:=W) (s:=2) (by decide) F).mp
   ⟨hD,hdeg.le,le_rfl⟩
 have hW:W<=20692293:=ab
 have count:=jvb (D_ZF:=195) u₀ u₁ hW le_rfl c (eq ▸ ak) (eq ▸ hD)
  (eq ▸ uzn.u7W ak (by omega)) (eq ▸ hdeg)
  (eq ▸ al) (by rw[← eq]) (eq ▸ ai) S P Az
  (fun z hz=> (hP z hz).1) (eq ▸ onF)
  (fun z hz=> (hP z hz).2.1) aj (fun z hz=> (hP z hz).2.2)
 exact_mod_cast count
