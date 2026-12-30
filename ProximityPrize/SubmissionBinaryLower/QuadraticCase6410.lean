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
private lemma X_sub_C_pow_dvd_resultant_of_biMultGE {F:Type*} [Field F](x0 y0:F)(f g:BiPoly F)(a c b d:ℕ)(j:biMultGE x0 y0 f c)(k:biMultGE x0 y0 g d)(e:f.natDegree<= a)(i:g.natDegree<= b):
  (X-C x0)^ug0 a c b d∣Polynomial.resultant f g a b:=by
 have h:=uAHM x0 y0 f g a c b d j k e i;rw[u8a x0 y0 f g a b e i] at h;exact X_sub_C_pow_dvd_of_comp_shift x0 _ _ h
private lemma uAZ4 {F:Type*} [Field F] {x0 y0:F} {f:BiPoly F} {a b:ℕ}(c:a<= b)(h:biMultGE x0 y0 f b):biMultGE x0 y0 f a:=
 fun i j hij=> h i j (lt_of_lt_of_le hij c)
private lemma uBbt {F:Type*} [Field F] [CharP F 2](a:BiPoly F):
  let b:BiPoly F:=∑ j∈Finset.range (a.natDegree/2+1),Polynomial.monomial j (a.coeff (2*j))
  (∀ j,b.coeff j=a.coeff (2*j)) /\
  a=Polynomial.expand (Polynomial F) 2 b+Polynomial.X*a.derivative:=by
 intro b
 have c: ∀ j,b.coeff j=a.coeff (2*j):=by
  intro j;dsimp[b];rw[udi]
  by_cases g:j<a.natDegree/2+1
  .rw[Finset.sum_eq_single j]
   .simp
   .intro l _ hne;simp[Polynomial.coeff_monomial,hne]
   .intro h;exact absurd (Finset.mem_range.mpr g) h
  .rw[Finset.sum_eq_zero,Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
   intro l hl;have:=Finset.mem_range.mp hl;simp[Polynomial.coeff_monomial,show l≠j by omega]
 refine ⟨c,?_⟩;rw[Polynomial.ext_iff];intro n
 rw[Polynomial.coeff_add,Polynomial.coeff_expand (by norm_num:0<2)]
 cases n with
 | zero=> simp[c 0]
 | succ m=>
   rw[Polynomial.coeff_X_mul,Polynomial.coeff_derivative,<- Nat.cast_succ]
   by_cases d:2∣m+1
   .rw[if_pos d,c,show 2*((m+1)/2)=m+1 by omega]
    have e:((m+1:ℕ):Polynomial F)=0:=by
     obtain ⟨q,hq⟩:=d;rw[hq,Nat.cast_mul,Nat.cast_ofNat,CharTwo.two_eq_zero,zero_mul]
    rw[e,mul_zero,add_zero]
   .rw[if_neg d,zero_add]
    have f:((m+1:ℕ):Polynomial F)=1:=by
     have:m+1=2*((m+1)/2)+1:=by omega
     rw[this,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,
      CharTwo.two_eq_zero,zero_mul,zero_add]
    rw[f,mul_one]
set_option maxHeartbeats 2000000
set_option maxRecDepth 65536
lemma uBOw {W_F:ℕ}(o:KerDIdx wY W_F 2->Fld)(y:Idx->Fld)(k:Idx->ℕ)(aM: ∀ i:Idx,twOrdGE (∑ e:KerDIdx wY W_F 2,locC (o e)*udF (BinaryIRSProfile.domain i) (y i) e.1) (k i))(P:Polynomial Fld)(an:P.natDegree<= wY)(Az:Finset Idx)(ax:A<= Az.card)(al: ∀ i∈Az,P.eval (BinaryIRSProfile.domain i)=y i)(af:(∑ e:KerDIdx wY W_F 2,cC (o e)*ucS e.1).coeff 1≠0)(ag:(∑ e:KerDIdx wY W_F 2,cC (o e)*ucS e.1).coeff 2≠0)(aA:((∑ e:KerDIdx wY W_F 2,cC (o e)*ucS e.1).coeff 1).eval P≠0)(aR:((∑ e:KerDIdx wY W_F 2,cC (o e)*ucS e.1).coeff 2).eval P≠0)(aC:(W_F:ℚ)/(wY:ℚ)<= cMax)(az: ∀ p:Polynomial (RatFunc Fld),
   p∣((∑ e:KerDIdx wY W_F 2,cC (o e)*ucS e.1).coeff 0).map (algebraMap (Polynomial Fld) (RatFunc Fld)) ->
   p∣((∑ e:KerDIdx wY W_F 2,cC (o e)*ucS e.1).coeff 1).map (algebraMap (Polynomial Fld) (RatFunc Fld)) ->
   p∣((∑ e:KerDIdx wY W_F 2,cC (o e)*ucS e.1).coeff 2).map (algebraMap (Polynomial Fld) (RatFunc Fld)) ->
   IsUnit p):
  (∃ (m s cHiNum cHiDen δNum δDen:ℕ),
   0 < m/\2<= s/\0<cHiDen/\0<δNum/\0<δDen /\
   (W_F:ℚ)/(wY:ℚ)<=(cHiNum:ℚ)/(cHiDen:ℚ) /\
   (δNum:ℚ)/(δDen:ℚ) <
    ukI.vquotLbQ 2 m s ((W_F:ℚ)/(wY:ℚ))-(∑ i:Idx,rankDiffQ 2 m s (k i))/(N:ℚ) /\
   checkPrice 2 m s cHiNum cHiDen δNum δDen 1=true)\/uje.Recovery W_F k Az:=by
 set Fpoly:ContactPoly Fld:=∑ e:KerDIdx wY W_F 2,cC (o e)*ucS e.1
 set f0:BiPoly Fld:=Fpoly.coeff 0
 set f1:BiPoly Fld:=Fpoly.coeff 1
 set f2:BiPoly Fld:=Fpoly.coeff 2
 set d0:ℕ:=f0.natDegree
 set d1:ℕ:=f1.natDegree
 set d2:ℕ:=f2.natDegree
 let ι:Polynomial Fld →+* RatFunc Fld:=algebraMap (Polynomial Fld) (RatFunc Fld)
 have aq:Function.Injective ι:=IsFractionRing.injective (Polynomial Fld) (RatFunc Fld)
 have t:0<wY:=by norm_num[wY]
 have f:(0:ℚ)<(wY:ℚ):=by exact_mod_cast t
 have ab:contactDeriv Fpoly=0/\Fpoly.natDegree<=2/\wdeg wY Fpoly<= W_F:=
  (upr (by norm_num[wY]) Fpoly).mpr ⟨o,rfl,fun c' hc'=> by
   funext ⟨⟨k',r',b',a'⟩,he⟩
   have hr:=((uew wY W_F 2 t k' r' b' a').mp he).1
   rcases (show r'=0\/r'=1 by omega) with rfl | rfl
   .have h:=congrArg (fun Q:ContactPoly Fld=> ((Q.coeff k').coeff (2*b')).coeff (2*a')) hc'
    dsimp only[Fpoly] at h;rw[uha t,uha t] at h
    simpa [he] using h.symm
   .have h:=congrArg (fun Q:ContactPoly Fld=> ((Q.coeff k').coeff (2*b'+1)).coeff (2*a')) hc'
    dsimp only[Fpoly] at h;rw[uha t,uha t] at h
    have h1:(2*b'+1) % 2=1:=by omega
    have h2:(2*a') % 2=0:=by omega
    have h3:(2*b'+1)/2=b':=by omega
    have h4:(2*a')/2=a':=by omega
    simpa [h1,h2,h3,h4,he] using h.symm⟩
 have ⟨_,hd2_ev,_,hd1_par,hf0_d,hd0_par⟩:=uAUY ab.1 ab.2.1
 have aw:wdegBi wY f0<= W_F:=by simpa using uACg ab.2.2 0
 have bI:wdegBi wY f1+(wY-1)<= W_F:=by
  simpa only [one_mul] using u3Q ab.2.2 1 af
 have bJ:wdegBi wY f2+2*(wY-1)<= W_F:=u3Q ab.2.2 2 ag
 have ba:2*W_F<=51*wY:=by
  have:2*(W_F:ℚ)<=51*(wY:ℚ):=by
   have bn:(W_F:ℚ)/(wY:ℚ)<=51/2:=aC.trans (by norm_num[cMax])
   have:=(div_le_div_iff₀ f (by norm_num:(0:ℚ)<2)).mp bn;linarith
  exact_mod_cast this
 have aa: ∀ h:BiPoly Fld,h≠0->h.natDegree*wY<= wdegBi wY h:=fun h hne=> by
  have bP:=Polynomial.leadingCoeff_ne_zero.mpr hne
  have hle:=(uoe wY (wdegBi wY h) h).mp le_rfl h.natDegree _ (Polynomial.leadingCoeff_ne_zero.mpr bP)
  omega
 have bs:d1*wY<= wdegBi wY f1:=aa f1 af
 have bt:d2*wY<= wdegBi wY f2:=aa f2 ag
 have b4:wdegBi wY f1+1048574<= W_F:=bI
 have b5:wdegBi wY f2+2*1048574<= W_F:=bJ
 have bX:d1*1048575<= wdegBi wY f1:=bs
 have bY:d2*1048575<= wdegBi wY f2:=bt
 have bU:2*W_F<=51*1048575:=ba
 change d2 % 2=0 at hd2_ev
 have aQ:d2<=22:=by omega
 have aP:d1<=24:=by omega
 have z: ∀ i:Idx,
   biMultGE (BinaryIRSProfile.domain i) (y i) f1 (2*k i-1) /\
   biMultGE (BinaryIRSProfile.domain i) (y i) f2 (2*k i-2):=fun i=> by
  have h:=uAUX t (BinaryIRSProfile.domain i) (y i) o (aM i)
  exact ⟨h.2.1,h.2.2.1⟩
 obtain ⟨qX,gPrim,h1,h2,hqX_ne,hgP_prim,hgP_ne,hh1_ne,hh2_ne,
  hf1_fac,hf2_fac,hrel_h,hgP_d,hg_d,hh2_d,hdg_eq,hdg_ev,hdvd_dX⟩:=
  uCRo ab.1 ab.2.1 af ag
 set g:BiPoly Fld:=C qX*gPrim
 change f1=g*h1 at hf1_fac
 change f2=g*h2 at hf2_fac
 change f0.derivative=ubi.dXBi f1 at hf0_d
 set dg:ℕ:=gPrim.natDegree
 have n:g≠0:=mul_ne_zero (Polynomial.C_ne_zero.mpr hqX_ne) hgP_ne
 have l:g.natDegree=dg:=hdg_eq
 have b1:d1=dg+h1.natDegree:=by
  dsimp[d1];rw[hf1_fac,Polynomial.natDegree_mul n hh1_ne,l]
 have b2:d2=dg+h2.natDegree:=by
  dsimp[d2];rw[hf2_fac,Polynomial.natDegree_mul n hh2_ne,l]
 have aj: ∀ (h:BiPoly Fld) (hne:h≠0) (W_h:ℕ) (hWh:wdegBi wY h<= W_h) (r:Idx->ℕ),
   (∀ i,biMultGE (BinaryIRSProfile.domain i) (y i) h (r i)) ->
   ∑ i:Idx,(r i-h.natDegree)<= W_h-h.natDegree*wY:=by
  intro h hne W_h hWh r hr
  have hdvd: ∀ i∈(Finset.univ:Finset Idx),
    (X-C (BinaryIRSProfile.domain i))^(r i-h.natDegree)∣h.leadingCoeff:=fun i _=>
   u8C (BinaryIRSProfile.domain i) (y i) h h.natDegree (r i) rfl (hr i)
  have ai:h.leadingCoeff.natDegree<= W_h-h.natDegree*wY:=by
   have q:=Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hne)
   have hle:=(uoe wY W_h h).mp hWh h.natDegree _ q;omega
  exact (uxL BinaryIRSProfile.domain Finset.univ h.leadingCoeff
   (Polynomial.leadingCoeff_ne_zero.mpr hne) _ hdvd).trans ai
 by_cases bK:dg=0
 ·
  have bw:((max (d2+2) (d1+1)*wY-2:ℕ):ℚ)/(wY:ℚ)<=(W_F:ℚ)/(wY:ℚ):=by
   apply div_le_div_of_nonneg_right _ f.le
   have h1:(d2+2)*wY-2<= W_F:=by change (d2+2)*1048575-2<= W_F;omega
   have h2:(d1+1)*wY-2<= W_F:=by change (d1+1)*1048575-2<= W_F;omega
   have h3:max (d2+2) (d1+1)*wY-2<= W_F:=by
    rcases le_total (d2+2) (d1+1) with hle | hle
    .rw[Nat.max_eq_right hle];exact h2
    .rw[Nat.max_eq_left hle];exact h1
   exact_mod_cast h3
  obtain ⟨c,hc_mem,hcd1,hcd2,hc_entry,hc_lo,hc_hi⟩:=
   uCBq d1 d2 aQ hd2_ev aP hd1_par ((W_F:ℚ)/(wY:ℚ)) bw aC
  have aW:(∑ i∈Az,((2*k i-1:ℕ):ℚ))<=((W_F:ℚ)/(wY:ℚ)-1)*(wY:ℚ)+1:=by
   have d:=u8v BinaryIRSProfile.domain Az wY (W_F-(wY-1)) f1 P
    (fun i=> 2*k i-1) an (by omega) aA (fun i hi=> by rw[al i hi];exact (z i).1)
   have a:((∑ i∈Az,(2*k i-1):ℕ):ℚ)<=((W_F-(wY-1):ℕ):ℚ):=by exact_mod_cast d
   rw[Nat.cast_sum,Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one] at a
   have b:((W_F:ℚ)/(wY:ℚ)-1)*(wY:ℚ)+1=(W_F:ℚ)-((wY:ℚ)-1):=by
    linear_combination div_mul_cancel₀ (W_F:ℚ) f.ne'
   linarith only[a,b]
  have bl:(∑ i∈Az,((2*k i-2:ℕ):ℚ))<=((W_F:ℚ)/(wY:ℚ)-2)*(wY:ℚ)+2:=by
   have d:=u8v BinaryIRSProfile.domain Az wY (W_F-2*(wY-1)) f2 P
    (fun i=> 2*k i-2) an (by omega) aR (fun i hi=> by rw[al i hi];exact (z i).2)
   have a:((∑ i∈Az,(2*k i-2):ℕ):ℚ)<=((W_F-2*(wY-1):ℕ):ℚ):=by exact_mod_cast d
   rw[Nat.cast_sum,Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_ofNat,Nat.cast_one] at a
   have b:((W_F:ℚ)/(wY:ℚ)-2)*(wY:ℚ)+2=(W_F:ℚ)-2*((wY:ℚ)-1):=by
    linear_combination div_mul_cancel₀ (W_F:ℚ) f.ne'
   linarith only[a,b]
  have aS:(∑ i:Idx,((2*k i-1-c.d1:ℕ):ℚ)) <=
    ((W_F:ℚ)/(wY:ℚ)-1-(c.d1:ℚ))*(wY:ℚ)+1:=by
   rw[hcd1]
   have d:=aj f1 af (W_F-(wY-1)) (by omega) (fun i=> 2*k i-1) (fun i=> (z i).1)
   have a:((∑ i:Idx,(2*k i-1-d1):ℕ):ℚ)<=((W_F-(wY-1)-d1*wY:ℕ):ℚ):=by
    exact_mod_cast d
   rw[Nat.cast_sum,Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_sub (by omega),
    Nat.cast_mul,Nat.cast_one] at a
   have b:((W_F:ℚ)/(wY:ℚ)-1-(d1:ℚ))*(wY:ℚ)+1 =
     (W_F:ℚ)-((wY:ℚ)-1)-(d1:ℚ)*(wY:ℚ):=by linear_combination div_mul_cancel₀ (W_F:ℚ) f.ne'
   linarith only[a,b]
  have bf:(∑ i:Idx,((2*k i-2-c.d2:ℕ):ℚ)) <=
    ((W_F:ℚ)/(wY:ℚ)-2-(c.d2:ℚ))*(wY:ℚ)+2:=by
   rw[hcd2]
   have d:=aj f2 ag (W_F-2*(wY-1)) (by omega) (fun i=> 2*k i-2) (fun i=> (z i).2)
   have a:((∑ i:Idx,(2*k i-2-d2):ℕ):ℚ)<=((W_F-2*(wY-1)-d2*wY:ℕ):ℚ):=by
    exact_mod_cast d
   rw[Nat.cast_sum,Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_mul,
    Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at a
   have b:((W_F:ℚ)/(wY:ℚ)-2-(d2:ℚ))*(wY:ℚ)+2 =
     (W_F:ℚ)-2*((wY:ℚ)-1)-(d2:ℚ)*(wY:ℚ):=by linear_combination div_mul_cancel₀ (W_F:ℚ) f.ne'
   linarith only[a,b]
  have bh:1<= c.d1/\2<= c.d2 ->
    (∑ i:Idx,(ug0 c.d1 (2*k i-1) c.d2 (2*k i-2):ℚ)) <=
     ((c.d2:ℚ)*((W_F:ℚ)/(wY:ℚ)-1)+(c.d1:ℚ)*((W_F:ℚ)/(wY:ℚ)-2) -
      (c.d1:ℚ)*(c.d2:ℚ))*(wY:ℚ)+((c.d2:ℚ)+2*(c.d1:ℚ)):=by
   rw[hcd1,hcd2];intro _
   have a7:IsUnit (g.map ι):=by
    have bL:(g.map ι).natDegree=0:=by
     rw[Polynomial.natDegree_map_eq_of_injective aq,l,bK]
    have hC:=Polynomial.eq_C_of_natDegree_eq_zero bL
    have bN:(g.map ι).coeff 0≠0:=fun h0=>
     ((Polynomial.map_ne_zero_iff aq).mpr n) (by rw[hC,h0,map_zero])
    rw[hC];exact Polynomial.isUnit_C.mpr (IsUnit.mk0 _ bN)
   have bz:IsRelPrime (f1.map ι) (f2.map ι):=by
    intro p hp1 hp2
    have h1:p∣h1.map ι:=by
     rw[hf1_fac,Polynomial.map_mul] at hp1
     rcases a7 with ⟨u,hu⟩;rw[<- hu] at hp1
     rcases hp1 with ⟨w,hw⟩
     exact ⟨(↑u⁻¹:Polynomial (RatFunc Fld))*w,by
      have:=congrArg ((↑u⁻¹:Polynomial (RatFunc Fld)) * ·) hw
      simp only[<- mul_assoc,Units.inv_mul,one_mul] at this
      rw[this];ring⟩
    have h2:p∣h2.map ι:=by
     rw[hf2_fac,Polynomial.map_mul] at hp2
     rcases a7 with ⟨u,hu⟩;rw[<- hu] at hp2
     rcases hp2 with ⟨w,hw⟩
     exact ⟨(↑u⁻¹:Polynomial (RatFunc Fld))*w,by
      have:=congrArg ((↑u⁻¹:Polynomial (RatFunc Fld)) * ·) hw
      simp only[<- mul_assoc,Units.inv_mul,one_mul] at this
      rw[this];ring⟩
    exact hrel_h h1 h2
   have ac:Polynomial.resultant f1 f2 d1 d2≠0:=
    u8Z f1 f2 af ag bz
   have hdvd: ∀ i∈(Finset.univ:Finset Idx),
     (X-C (BinaryIRSProfile.domain i))^ug0 d1 (2*k i-1) d2 (2*k i-2) ∣
      Polynomial.resultant f1 f2 d1 d2:=fun i _=>
    X_sub_C_pow_dvd_resultant_of_biMultGE (BinaryIRSProfile.domain i) (y i) f1 f2 d1 (2*k i-1) d2 (2*k i-2)
     (z i).1 (z i).2 le_rfl le_rfl
   have am:=urX wY (W_F-(wY-1)) (W_F-2*(wY-1)) d1 d2 f1 f2
    (by omega) (by omega) le_rfl le_rfl
   have d:=(uxL BinaryIRSProfile.domain Finset.univ _ ac _ hdvd).trans am
   have a:((∑ i:Idx,ug0 d1 (2*k i-1) d2 (2*k i-2):ℕ):ℚ) <=
     ((d2*(W_F-(wY-1))+d1*(W_F-2*(wY-1))-d1*d2*wY:ℕ):ℚ):=by
    exact_mod_cast d
   rw[Nat.cast_sum] at a
   have aB:d1*d2*wY<= d2*(W_F-(wY-1))+d1*(W_F-2*(wY-1)):=
    calc
     d1*d2*wY=d2*(d1*wY):=by ring
     _<= d2*(W_F-(wY-1)):=Nat.mul_le_mul_left d2 (by omega)
     _<=_:=Nat.le_add_right _ _
   rw[Nat.cast_sub aB,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,
    Nat.cast_sub (by omega:wY-1<= W_F),Nat.cast_sub (by omega:2*(wY-1)<= W_F),Nat.cast_mul,
    Nat.cast_sub (by omega:1<= wY),Nat.cast_one,show ((2:ℕ):ℚ)=2 by norm_num] at a
   have b:((d2:ℚ)*((W_F:ℚ)/(wY:ℚ)-1)+(d1:ℚ)*((W_F:ℚ)/(wY:ℚ)-2) -
     (d1:ℚ)*(d2:ℚ))*(wY:ℚ)+((d2:ℚ)+2*(d1:ℚ)) =
     (d2:ℚ)*((W_F:ℚ)-((wY:ℚ)-1))+(d1:ℚ)*((W_F:ℚ)-2*((wY:ℚ)-1)) -
      (d1:ℚ)*(d2:ℚ)*(wY:ℚ):=by linear_combination ((d2:ℚ)+(d1:ℚ))*div_mul_cancel₀ (W_F:ℚ) f.ne'
   linarith only[a,b]
  by_cases ak:uje.recover77 c=true
  .exact Or.inr (uje.uDhZ c W_F d1 d2 k Az ak hcd1 hc_lo hc_hi ax aW aS)
  have x:ukI.uAD5 c=true:=by
   have aG:=Bool.eq_false_iff.mpr ak
   simpa only [uls,aG,Bool.false_or] using hc_entry
  have ⟨hm0,hsurp_fn⟩:=ukI.uBcz c x ((W_F:ℚ)/(wY:ℚ)) hc_lo hc_hi Az ax k
   aW bl aS bf bh
  have ao:0<c.m:=Nat.pos_of_ne_zero hm0
  have ⟨hsurp,hcap⟩:=hsurp_fn ao
  have v:2<= c.s/\0<c.cHiDen/\0<c.δNum/\0<c.δDen:=by
   unfold ukI.uAD5 at x
   have ad:(c.m != 0)=true:=bne_iff_ne.mpr hm0
   by_contra hbad
   push Not at hbad
   have aH:(c.cLoDen == 0 || c.cHiDen == 0)=true \/
     (c.m != 0 && (c.s<2 || c.vx == 0 || c.δNum == 0 || c.δDen == 0))=true:=by
    rcases lt_or_ge c.s 2 with hs | hs
    .exact Or.inr (by simp[ad,hs])
    .rcases Nat.eq_zero_or_pos c.cHiDen with hd | hd
     .exact Or.inl (by simp[hd])
     .rcases Nat.eq_zero_or_pos c.δNum with hdn | hdn
      .exact Or.inr (by simp[ad,hdn])
      .rcases Nat.eq_zero_or_pos c.δDen with hdd | hdd
       .exact Or.inr (by simp[ad,hdd])
       .exfalso;have:=hbad hs hd hdn;omega
   rcases aH with hf | hf
   .simp[hf] at x
   .split_ifs at x<;>simp_all
  exact Or.inl ⟨c.m,c.s,c.cHiNum,c.cHiDen,c.δNum,c.δDen,ao,v.1,
   v.2.1,v.2.2.1,v.2.2.2,hc_hi,hsurp,hcap⟩
 ·
  have bv:2<= dg:=by omega
  have aF:f0≠0:=by
   intro h0
   have aI: ¬ IsUnit (g.map ι):=by
    intro hu;have:=Polynomial.natDegree_eq_zero_of_isUnit hu
    rw[Polynomial.natDegree_map_eq_of_injective aq,l] at this;omega
   exact aI (az (g.map ι) (by rw[h0,Polynomial.map_zero];exact dvd_zero _)
    ⟨h1.map ι,by rw[hf1_fac,Polynomial.map_mul]⟩
    ⟨h2.map ι,by rw[hf2_fac,Polynomial.map_mul]⟩)
  set dStar:ℕ:=max d0 (max (d2+2) (d1+1))
  have a9:dStar=max (d2+2) (d1+1) \/
    (max (d2+2) (d1+1)<dStar/\dStar<=24/\dStar % 2=0):=by
   by_cases hle:d0<= max (d2+2) (d1+1)
   .exact Or.inl (Nat.max_eq_right hle)
   .right
    have b:dStar=d0:=Nat.max_eq_left (by omega)
    change d0<= d1+1\/d0 % 2=0 at hd0_par
    have bZ:d0 % 2=0:=hd0_par.resolve_left (by omega)
    have b0:d0*1048575<= W_F:=(aa f0 aF).trans aw
    exact ⟨by omega,by omega,by omega⟩
  have bx:((dStar*wY-2:ℕ):ℚ)/(wY:ℚ)<=(W_F:ℚ)/(wY:ℚ):=by
   apply div_le_div_of_nonneg_right _ f.le
   have h1:(d2+2)*wY-2<= W_F:=by change (d2+2)*1048575-2<= W_F;omega
   have h2:(d1+1)*wY-2<= W_F:=by change (d1+1)*1048575-2<= W_F;omega
   have h0:d0*wY-2<= W_F:=by
    have h:=(aa f0 aF).trans aw;change d0*wY<= W_F at h;omega
   have h3:dStar*wY-2<= W_F:=by
    rcases le_total d0 (max (d2+2) (d1+1)) with hle | hle
    .rw[show dStar=max (d2+2) (d1+1) from Nat.max_eq_right hle]
     rcases le_total (d2+2) (d1+1) with h' | h'
     .rw[Nat.max_eq_right h'];exact h2
     .rw[Nat.max_eq_left h'];exact h1
    .rw[show dStar=d0 from Nat.max_eq_left hle];exact h0
   exact_mod_cast h3
  set W_g:ℕ:=wdegBi wY g
  set cgVal:ℚ:=(W_g:ℚ)/(wY:ℚ)
  have bm:g.eval P≠0:=by
   intro h0;apply aA;rw[hf1_fac,Polynomial.eval_mul,h0,zero_mul]
  have bd:h1.eval P≠0:=by
   intro h0;apply aA;rw[hf1_fac,Polynomial.eval_mul,h0,mul_zero]
  have be:h2.eval P≠0:=by
   intro h0;apply aR;rw[hf2_fac,Polynomial.eval_mul,h0,mul_zero]
  have bV:wdegBi wY f1=W_g+wdegBi wY h1:=by
   rw[hf1_fac];exact uACf wY n hh1_ne
  have bW:wdegBi wY f2=W_g+wdegBi wY h2:=by
   rw[hf2_fac];exact uACf wY n hh2_ne
  have ae:dg*wY<= W_g:=by rw[<- l];exact aa g n
  have bj:(d1-dg)*wY<= wdegBi wY h1:=by
   rw[show d1-dg=h1.natDegree by omega];exact aa h1 hh1_ne
  have bk:(d2-dg)*wY<= wdegBi wY h2:=by
   rw[show d2-dg=h2.natDegree by omega];exact aa h2 hh2_ne
  have bR:(d1-dg)*1048575<= wdegBi wY h1:=bj
  have bS:(d2-dg)*1048575<= wdegBi wY h2:=bk
  have a0:(dg:ℚ)<= cgVal:=by
   dsimp[cgVal];rw[le_div_iff₀ f];exact_mod_cast ae
  have aZ:cgVal<= max (dg:ℚ) ((W_F:ℚ)/(wY:ℚ) -
    ((max (2+(d2-dg)) (1+(d1-dg)):ℕ):ℚ)+2/(wY:ℚ)):=by
   refine le_max_of_le_right ?_
   have h1:W_g+(2+(d2-dg))*wY<= W_F+2:=by
    change W_g+(2+(d2-dg))*1048575<= W_F+2;omega
   have h2:W_g+(1+(d1-dg))*wY<= W_F+2:=by
    change W_g+(1+(d1-dg))*1048575<= W_F+2;omega
   have h3:W_g+max (2+(d2-dg)) (1+(d1-dg))*wY<= W_F+2:=by
    rcases le_total (2+(d2-dg)) (1+(d1-dg)) with hle | hle
    .rw[Nat.max_eq_right hle];exact h2
    .rw[Nat.max_eq_left hle];exact h1
   have a:(W_g:ℚ)+((max (2+(d2-dg)) (1+(d1-dg)):ℕ):ℚ)*(wY:ℚ)<=(W_F:ℚ)+2:=by
    exact_mod_cast h3
   dsimp[cgVal]
   have b:(W_F:ℚ)/(wY:ℚ)-((max (2+(d2-dg)) (1+(d1-dg)):ℕ):ℚ)+2/(wY:ℚ) =
     ((W_F:ℚ)+2-((max (2+(d2-dg)) (1+(d1-dg)):ℕ):ℚ)*(wY:ℚ))/(wY:ℚ):=by
    rw[sub_div,add_div,mul_div_cancel_right₀ _ f.ne'];ring
   rw[b];exact div_le_div_of_nonneg_right (by linarith only[a]) f.le
  set rr:Idx->ℕ:=fun i=> min (2*k i) (biMult (BinaryIRSProfile.domain i) (y i) g)
  have a4: ∀ i,rr i<=2*k i:=fun i=> Nat.min_le_left _ _
  have a5: ∀ i,biMultGE (BinaryIRSProfile.domain i) (y i) g (rr i):=fun i=>
   uAZ4 (Nat.min_le_right _ _) (um7 _ _ g)
  have aD: ∀ i,biMultGE (BinaryIRSProfile.domain i) (y i) h1 (2*k i-1-rr i):=fun i=> by
   have aK:=biMult_mul (BinaryIRSProfile.domain i) (y i) n hh1_ne
   rw[<- hf1_fac] at aK
   have bO:=uAF1 (BinaryIRSProfile.domain i) (y i) af (z i).1
   exact uAZ4 (by dsimp[rr];omega) (um7 _ _ h1)
  have aE: ∀ i,biMultGE (BinaryIRSProfile.domain i) (y i) h2 (2*k i-2-rr i):=fun i=> by
   have aK:=biMult_mul (BinaryIRSProfile.domain i) (y i) n hh2_ne
   rw[<- hf2_fac] at aK
   have bO:=uAF1 (BinaryIRSProfile.domain i) (y i) ag (z i).2
   exact uAZ4 (by dsimp[rr];omega) (um7 _ _ h2)
  have a3:(∑ i∈Az,(rr i:ℚ))<= cgVal*(wY:ℚ):=by
   have d:=u8v BinaryIRSProfile.domain Az wY W_g g P rr an le_rfl bm
    (fun i hi=> by rw[al i hi];exact a5 i)
   have a:((∑ i∈Az,rr i:ℕ):ℚ)<=(W_g:ℚ):=by exact_mod_cast d
   rw[Nat.cast_sum] at a;dsimp[cgVal];rw[div_mul_cancel₀ _ f.ne'];exact a
  have aX:(∑ i∈Az,((2*k i-1-rr i:ℕ):ℚ))<=((W_F:ℚ)/(wY:ℚ)-1-cgVal)*(wY:ℚ)+1:=by
   have d:=u8v BinaryIRSProfile.domain Az wY (W_F-(wY-1)-W_g) h1 P
    (fun i=> 2*k i-1-rr i) an (by omega) bd
    (fun i hi=> by rw[al i hi];exact aD i)
   have a:((∑ i∈Az,(2*k i-1-rr i):ℕ):ℚ)<=((W_F-(wY-1)-W_g:ℕ):ℚ):=by exact_mod_cast d
   rw[Nat.cast_sum,Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one] at a
   dsimp[cgVal]
   have b:((W_F:ℚ)/(wY:ℚ)-1-(W_g:ℚ)/(wY:ℚ))*(wY:ℚ)+1 =
     (W_F:ℚ)-((wY:ℚ)-1)-(W_g:ℚ):=by linear_combination div_mul_cancel₀ (W_F:ℚ) f.ne'-div_mul_cancel₀ (W_g:ℚ) f.ne'
   linarith only[a,b]
  have aY:(∑ i∈Az,((2*k i-2-rr i:ℕ):ℚ))<=((W_F:ℚ)/(wY:ℚ)-2-cgVal)*(wY:ℚ)+2:=by
   have d:=u8v BinaryIRSProfile.domain Az wY (W_F-2*(wY-1)-W_g) h2 P
    (fun i=> 2*k i-2-rr i) an (by omega) be
    (fun i hi=> by rw[al i hi];exact aE i)
   have a:((∑ i∈Az,(2*k i-2-rr i):ℕ):ℚ)<=((W_F-2*(wY-1)-W_g:ℕ):ℚ):=by exact_mod_cast d
   rw[Nat.cast_sum,Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_mul,
    Nat.cast_sub (by omega),Nat.cast_ofNat,Nat.cast_one] at a
   dsimp[cgVal]
   have b:((W_F:ℚ)/(wY:ℚ)-2-(W_g:ℚ)/(wY:ℚ))*(wY:ℚ)+2 =
     (W_F:ℚ)-2*((wY:ℚ)-1)-(W_g:ℚ):=by linear_combination div_mul_cancel₀ (W_F:ℚ) f.ne'-div_mul_cancel₀ (W_g:ℚ) f.ne'
   linarith only[a,b]
  have aT:(∑ i:Idx,((ul8.charge d2 dg d1 (rr i)):ℚ))<=(cgVal-(dg:ℚ))*(wY:ℚ):=by
   have d:(∑ i:Idx,ul8.charge d2 dg d1 (rr i))<= W_g-dg*wY:=by
    by_cases av:d2=8/\dg=8/\d1=9
    .have aJ:h2.natDegree=0:=by have:=av.1;have:=av.2.1;omega
     have bG:=(uA2l hgP_prim hgP_ne hh1_ne hh2_ne hgP_d hh2_d hrel_h hdvd_dX).1 aJ
     have ah:=ul8.uCSG wY BinaryIRSProfile.domain y k qX gPrim hqX_ne hgP_ne bG
     change (∑ i:Idx,max (rr i-g.natDegree) (rr i%2))<= W_g-g.natDegree*wY at ah
     rw[l] at ah
     simpa only [ul8.charge,if_pos av] using ah
    .have ah:=aj g n W_g le_rfl rr a5
     rw[l] at ah
     simpa only [ul8.charge,if_neg av] using ah
   have a:((∑ i:Idx,(ul8.charge d2 dg d1 (rr i)):ℕ):ℚ)<=((W_g-dg*wY:ℕ):ℚ):=by exact_mod_cast d
   rw[Nat.cast_sum,Nat.cast_sub ae,Nat.cast_mul] at a
   dsimp[cgVal];have b:((W_g:ℚ)/(wY:ℚ)-(dg:ℚ))*(wY:ℚ)=(W_g:ℚ)-(dg:ℚ)*(wY:ℚ):=by
    linear_combination div_mul_cancel₀ (W_g:ℚ) f.ne'
   linarith only[a,b]
  have aN:(∑ i:Idx,((2*k i-1-rr i-(d1-dg):ℕ):ℚ)) <=
    ((W_F:ℚ)/(wY:ℚ)-1-cgVal-((d1-dg:ℕ):ℚ))*(wY:ℚ)+1:=by
   have d:=aj h1 hh1_ne (W_F-(wY-1)-W_g) (by omega) (fun i=> 2*k i-1-rr i) aD
   rw[show h1.natDegree=d1-dg by omega] at d
   have a:((∑ i:Idx,(2*k i-1-rr i-(d1-dg)):ℕ):ℚ) <=
     ((W_F-(wY-1)-W_g-(d1-dg)*wY:ℕ):ℚ):=by exact_mod_cast d
   rw[Nat.cast_sum,Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_sub (by omega),
    Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_one] at a
   dsimp[cgVal]
   have b:((W_F:ℚ)/(wY:ℚ)-1-(W_g:ℚ)/(wY:ℚ)-((d1-dg:ℕ):ℚ))*(wY:ℚ)+1 =
     (W_F:ℚ)-((wY:ℚ)-1)-(W_g:ℚ)-((d1-dg:ℕ):ℚ)*(wY:ℚ):=by
    linear_combination div_mul_cancel₀ (W_F:ℚ) f.ne'-div_mul_cancel₀ (W_g:ℚ) f.ne'
   linarith only[a,b]
  have aO:(∑ i:Idx,((2*k i-2-rr i-(d2-dg):ℕ):ℚ)) <=
    ((W_F:ℚ)/(wY:ℚ)-2-cgVal-((d2-dg:ℕ):ℚ))*(wY:ℚ)+2:=by
   have d:=aj h2 hh2_ne (W_F-2*(wY-1)-W_g) (by omega) (fun i=> 2*k i-2-rr i) aE
   rw[show h2.natDegree=d2-dg by omega] at d
   have a:((∑ i:Idx,(2*k i-2-rr i-(d2-dg)):ℕ):ℚ) <=
     ((W_F-2*(wY-1)-W_g-(d2-dg)*wY:ℕ):ℚ):=by exact_mod_cast d
   rw[Nat.cast_sum,Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_sub (by omega),
    Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at a
   dsimp[cgVal]
   have b:((W_F:ℚ)/(wY:ℚ)-2-(W_g:ℚ)/(wY:ℚ)-((d2-dg:ℕ):ℚ))*(wY:ℚ)+2 =
     (W_F:ℚ)-2*((wY:ℚ)-1)-(W_g:ℚ)-((d2-dg:ℕ):ℚ)*(wY:ℚ):=by
    linear_combination div_mul_cancel₀ (W_F:ℚ) f.ne'-div_mul_cancel₀ (W_g:ℚ) f.ne'
   linarith only[a,b]
  have bq:1<= d1-dg/\2<= d2-dg ->
    (∑ i:Idx,(ug0 (d1-dg) (2*k i-1-rr i) (d2-dg) (2*k i-2-rr i):ℚ)) <=
     (((d2-dg:ℕ):ℚ)*((W_F:ℚ)/(wY:ℚ)-1-cgVal) +
      ((d1-dg:ℕ):ℚ)*((W_F:ℚ)/(wY:ℚ)-2-cgVal) -
      ((d1-dg:ℕ):ℚ)*((d2-dg:ℕ):ℚ))*(wY:ℚ) +
      (((d2-dg:ℕ):ℚ)+2*((d1-dg:ℕ):ℚ)):=by
   intro _
   have ac:Polynomial.resultant h1 h2 (d1-dg) (d2-dg)≠0:=by
    rw[show d1-dg=h1.natDegree by omega,show d2-dg=h2.natDegree by omega]
    exact u8Z h1 h2 hh1_ne hh2_ne hrel_h
   have hdvd: ∀ i∈(Finset.univ:Finset Idx),
     (X-C (BinaryIRSProfile.domain i)) ^
      ug0 (d1-dg) (2*k i-1-rr i) (d2-dg) (2*k i-2-rr i) ∣
      Polynomial.resultant h1 h2 (d1-dg) (d2-dg):=fun i _=>
    X_sub_C_pow_dvd_resultant_of_biMultGE (BinaryIRSProfile.domain i) (y i) h1 h2
     (d1-dg) (2*k i-1-rr i) (d2-dg) (2*k i-2-rr i)
     (aD i) (aE i) (by omega) (by omega)
   have am:=urX wY (W_F-(wY-1)-W_g) (W_F-2*(wY-1)-W_g)
    (d1-dg) (d2-dg) h1 h2 (by omega) (by omega) (by omega) (by omega)
   have d:=(uxL BinaryIRSProfile.domain Finset.univ _ ac _ hdvd).trans am
   have a:((∑ i:Idx,ug0 (d1-dg) (2*k i-1-rr i) (d2-dg) (2*k i-2-rr i):ℕ):ℚ) <=
     (((d2-dg)*(W_F-(wY-1)-W_g)+(d1-dg)*(W_F-2*(wY-1)-W_g) -
      (d1-dg)*(d2-dg)*wY:ℕ):ℚ):=by exact_mod_cast d
   rw[Nat.cast_sum] at a
   have aB:(d1-dg)*(d2-dg)*wY <=
     (d2-dg)*(W_F-(wY-1)-W_g)+(d1-dg)*(W_F-2*(wY-1)-W_g):=
    calc
     (d1-dg)*(d2-dg)*wY=(d2-dg)*((d1-dg)*wY):=by ring
     _<=(d2-dg)*(W_F-(wY-1)-W_g):=Nat.mul_le_mul_left _ (by omega)
     _<=_:=Nat.le_add_right _ _
   rw[Nat.cast_sub aB,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,
    Nat.cast_sub (by omega:W_g<= W_F-(wY-1)),Nat.cast_sub (by omega:wY-1<= W_F),
    Nat.cast_sub (by omega:W_g<= W_F-2*(wY-1)),Nat.cast_sub (by omega:2*(wY-1)<= W_F),
    Nat.cast_mul,Nat.cast_sub (by omega:1<= wY),Nat.cast_one,show ((2:ℕ):ℚ)=2 by norm_num] at a
   dsimp[cgVal]
   have b:(((d2-dg:ℕ):ℚ)*((W_F:ℚ)/(wY:ℚ)-1-(W_g:ℚ)/(wY:ℚ)) +
     ((d1-dg:ℕ):ℚ)*((W_F:ℚ)/(wY:ℚ)-2-(W_g:ℚ)/(wY:ℚ)) -
     ((d1-dg:ℕ):ℚ)*((d2-dg:ℕ):ℚ))*(wY:ℚ) +
     (((d2-dg:ℕ):ℚ)+2*((d1-dg:ℕ):ℚ)) =
     ((d2-dg:ℕ):ℚ)*((W_F:ℚ)-((wY:ℚ)-1)-(W_g:ℚ)) +
     ((d1-dg:ℕ):ℚ)*((W_F:ℚ)-2*((wY:ℚ)-1)-(W_g:ℚ)) -
     ((d1-dg:ℕ):ℚ)*((d2-dg:ℕ):ℚ)*(wY:ℚ):=by
    linear_combination (((d2-dg:ℕ):ℚ)+((d1-dg:ℕ):ℚ))*(div_mul_cancel₀ (W_F:ℚ) f.ne'-div_mul_cancel₀ (W_g:ℚ) f.ne')
   linarith only[a,b]
  have aV: ∀ (mode:ℕ),mode=0\/mode=1 ->
    (∑ i:Idx,(uja mode dg dStar (k i) (rr i):ℚ)) <=
     ((dg:ℚ)*((W_F:ℚ)/(wY:ℚ)-(dStar:ℚ))+(dStar:ℚ)*cgVal)*(wY:ℚ):=by
   intro mode hmode
   have bg:IsRelPrime (f0.map ι) (g.map ι):=fun p hp0 hpg=>
    az p hp0 (hpg.trans ⟨h1.map ι,by rw[hf1_fac,Polynomial.map_mul]⟩)
     (hpg.trans ⟨h2.map ι,by rw[hf2_fac,Polynomial.map_mul]⟩)
   set R:Polynomial Fld:=g.leadingCoeff^(dStar-d0)*Polynomial.resultant f0 g d0 dg
   have ac:R≠0:=mul_ne_zero (pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.mpr n))
    (by rw[<- l];exact u8Z f0 g aF n bg)
   have hdvd: ∀ i∈(Finset.univ:Finset Idx),
     (X-C (BinaryIRSProfile.domain i))^uja mode dg dStar (k i) (rr i)∣R:=by
    intro i _
    have bD:=uDhd mode dg dStar (k i) (by omega)
     (Nat.min_le_right (2*k i) (biMult (BinaryIRSProfile.domain i) (y i) g))
    refine (pow_dvd_pow _ bD).trans ?_
    have bC: ∀ j,j % 2=1-> g.coeff j=0:=(u1w g).mp hg_d
    have ⟨hvk,hvp⟩:=uCRq t (BinaryIRSProfile.domain i) (y i) o (aM i)
     g n bC (by change g∣f1;rw[hf1_fac];exact dvd_mul_right _ _)
     (by change g∣f2;rw[hf2_fac];exact dvd_mul_right _ _)
     dStar le_rfl
    rw[l] at hvk hvp
    by_cases a8:k i=0
    .simp[uja,a8]
    .have a6:(k i == 0)=false:=beq_false_of_ne a8
     rcases hmode with rfl | rfl
     .unfold uja;simp only[a6,Bool.false_eq_true,↓reduceIte,
       show (0 == 3)=false by decide,show (0 == 1 || 0 == 2)=false by decide,uABq]
      exact hvk
     .unfold uja;simp only[a6,Bool.false_eq_true,↓reduceIte,
       show (1 == 3)=false by decide,show (1 == 1 || 1 == 2)=true by decide,uABq]
      rcases le_total (uk7 dStar (4*k i+4) (dg/2) (biMult (BinaryIRSProfile.domain i) (y i) g) 2-2*dg)
        (((List.range (dStar+1)).map (fun d0'=>
         ug0 d0' (2*k i-2) dg (biMult (BinaryIRSProfile.domain i) (y i) g) +
          (dStar-d0')*(biMult (BinaryIRSProfile.domain i) (y i) g-dg))).foldl Nat.min
           (ug0 0 (2*k i-2) dg (biMult (BinaryIRSProfile.domain i) (y i) g) +
            dStar*(biMult (BinaryIRSProfile.domain i) (y i) g-dg))) with hle | hle
      .rw[Nat.max_eq_right hle]
       refine (pow_dvd_pow _ (uAvM _ (List.range (dStar+1)) _ d0
        (List.mem_range.mpr (by omega)))).trans hvp
      .rw[Nat.max_eq_left hle];exact hvk
   have ai:g.leadingCoeff.natDegree<= W_g-dg*wY:=by
    have q:=Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr n)
    have hle:=(uoe wY W_g g).mp le_rfl dg _ (by rwa [<- l]);omega
   have bc:=urX wY W_F W_g d0 dg f0 g aw le_rfl le_rfl (le_of_eq l)
   have am:R.natDegree+dg*dStar*wY<= dg*W_F+dStar*W_g:=by
    have h1:R.natDegree<=(dStar-d0)*g.leadingCoeff.natDegree+(Polynomial.resultant f0 g d0 dg).natDegree:=
     Polynomial.natDegree_mul_le.trans (Nat.add_le_add_right Polynomial.natDegree_pow_le _)
    have h2:(dStar-d0)*g.leadingCoeff.natDegree<=(dStar-d0)*(W_g-dg*wY):=
     Nat.mul_le_mul_left _ ai
    have a1:d0<= dStar:=le_max_left _ _
    have bo:d0*dg*wY<= d0*W_g:=by
     rw[mul_assoc];exact Nat.mul_le_mul_left d0 ae
    have bF:(dStar-d0)*(W_g-dg*wY)+(dStar-d0)*(dg*wY)=(dStar-d0)*W_g:=by
     rw[<- mul_add,Nat.sub_add_cancel ae]
    have bA:(dStar-d0)*W_g+d0*W_g=dStar*W_g:=by
     rw[<- add_mul,Nat.sub_add_cancel a1]
    have bB:(dStar-d0)*(dg*wY)+d0*dg*wY=dg*dStar*wY:=by
     rw[mul_assoc d0,<- add_mul,Nat.sub_add_cancel a1];ring
    omega
   have d:=uxL BinaryIRSProfile.domain Finset.univ R ac _ hdvd
   have a:((∑ i:Idx,uja mode dg dStar (k i) (rr i):ℕ):ℚ)+(dg:ℚ)*(dStar:ℚ)*(wY:ℚ) <=
     (dg:ℚ)*(W_F:ℚ)+(dStar:ℚ)*(W_g:ℚ):=by
    have aL:(∑ i:Idx,uja mode dg dStar (k i) (rr i))+dg*dStar*wY<= dg*W_F+dStar*W_g:=by omega
    have ap:(((∑ i:Idx,uja mode dg dStar (k i) (rr i))+dg*dStar*wY:ℕ):ℚ) <=
      ((dg*W_F+dStar*W_g:ℕ):ℚ):=by exact_mod_cast aL
    rw[Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul] at ap
    exact ap
   rw[Nat.cast_sum] at a
   dsimp[cgVal]
   have b:((dg:ℚ)*((W_F:ℚ)/(wY:ℚ)-(dStar:ℚ))+(dStar:ℚ)*((W_g:ℚ)/(wY:ℚ)))*(wY:ℚ) =
     (dg:ℚ)*(W_F:ℚ)+(dStar:ℚ)*(W_g:ℚ)-(dg:ℚ)*(dStar:ℚ)*(wY:ℚ):=by
    linear_combination (dg:ℚ)*div_mul_cancel₀ (W_F:ℚ) f.ne'+(dStar:ℚ)*div_mul_cancel₀ (W_g:ℚ) f.ne'
   linarith only[a,b]
  have bp:(∀ j i,(gPrim.coeff j).coeff i≠0→i % 2=0/\j % 2=0) ->
    dStar=11 ->
    (∑ i:Idx,(uja 3 dg 10 (k i) (rr i):ℚ)) <=
     ((dg:ℚ)*((W_F:ℚ)/(wY:ℚ)-(10:ℚ))+(10:ℚ)*cgVal)*(wY:ℚ):=by
   intro au hdStar11
   set A0:BiPoly Fld:=∑ j∈Finset.range (f0.natDegree/2+1),Polynomial.monomial j (f0.coeff (2*j))
   have ⟨hA0_c,hf0_sp⟩:=uBbt f0
   set A0exp:BiPoly Fld:=Polynomial.expand (Polynomial Fld) 2 A0
   have bi:2*A0.natDegree<=10:=by
    have hle:A0.natDegree<= f0.natDegree/2:=by
     rw[Polynomial.natDegree_le_iff_coeff_eq_zero];intro j hj
     rw[hA0_c];exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have bT:d0<=11:=by have:d0<= dStar:=le_max_left _ _;omega
    omega
   have b3:A0exp.natDegree=2*A0.natDegree:=by
    dsimp[A0exp];rw[Polynomial.natDegree_expand,mul_comm]
   have bH:wdegBi wY A0exp<= W_F:=by
    rw[uoe];intro j i q
    dsimp[A0exp] at q
    rw[Polynomial.coeff_expand (by norm_num:0<2)] at q
    split_ifs at q with hj
    .rw[hA0_c,show 2*(j/2)=j by omega] at q
     exact (uoe wY W_F f0).mp aw j i q
    .simp at q
   have bb:gPrim∣f0.derivative:=by
    rw[hf0_d,hf1_fac];dsimp only[g]
    rw[mul_assoc,ubi.dXBi_mul]
    have bu:ubi.dXBi gPrim=0:=
     (uAss gPrim).mpr fun j i hi=> by
      by_contra q;have:=au j i q;omega
    rw[ubi.dXBi_mul,bu,zero_mul,zero_add]
    exact dvd_add ⟨ubi.dXBi (C qX)*h1,by ring⟩ ⟨C qX*ubi.dXBi h1,by ring⟩
   have aU:IsRelPrime (A0exp.map ι) (g.map ι):=by
    intro p hpA hpg
    have bQ:IsUnit (C (ι qX):Polynomial (RatFunc Fld)):=
     Polynomial.isUnit_C.mpr (IsUnit.mk0 _ (fun h=> hqX_ne (aq (h.trans (map_zero ι).symm))))
    have bM:p∣gPrim.map ι:=by
     dsimp[g] at hpg;rw[Polynomial.map_mul,Polynomial.map_C] at hpg
     rcases bQ with ⟨u,hu⟩;rw[<- hu] at hpg
     rcases hpg with ⟨w,hw⟩
     exact ⟨(↑u⁻¹:Polynomial (RatFunc Fld))*w,by
      have:=congrArg ((↑u⁻¹:Polynomial (RatFunc Fld)) * ·) hw
      simp only[<- mul_assoc,Units.inv_mul,one_mul] at this
      rw[this];ring⟩
    have bE:p∣f0.map ι:=by
     rw[hf0_sp,Polynomial.map_add,Polynomial.map_mul]
     refine dvd_add hpA (dvd_mul_of_dvd_right (bM.trans ?_) _)
     rcases bb with ⟨w,hw⟩;exact ⟨w.map ι,by rw[hw,Polynomial.map_mul]⟩
    exact az p bE
     (hpg.trans ⟨h1.map ι,by rw[hf1_fac,Polynomial.map_mul]⟩)
     (hpg.trans ⟨h2.map ι,by rw[hf2_fac,Polynomial.map_mul]⟩)
   have br:A0exp≠0:=by
    intro h0
    have aI: ¬ IsUnit (g.map ι):=by
     intro hu;have:=Polynomial.natDegree_eq_zero_of_isUnit hu
     rw[Polynomial.natDegree_map_eq_of_injective aq,l] at this;omega
    exact aI (aU (by rw[h0,Polynomial.map_zero];exact dvd_zero _) dvd_rfl)
   set R:Polynomial Fld:=g.leadingCoeff^(10-A0exp.natDegree)*Polynomial.resultant A0exp g A0exp.natDegree dg
   have ac:R≠0:=mul_ne_zero (pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.mpr n))
    (by rw[<- l];exact u8Z A0exp g br n aU)
   have hdvd: ∀ i∈(Finset.univ:Finset Idx),
     (X-C (BinaryIRSProfile.domain i))^uja 3 dg 10 (k i) (rr i)∣R:=by
    intro i _
    refine (pow_dvd_pow _ (uDhc dg 10 (k i) _)).trans ?_
    have hord:=uCRp t (BinaryIRSProfile.domain i) (y i) o (aM i)
     qX gPrim A0 hqX_ne hgP_ne au hA0_c
     (by change gPrim∣f1;rw[hf1_fac];dsimp only[g];exact ⟨C qX*h1,by ring⟩)
     (by change gPrim∣f2;rw[hf2_fac];dsimp only[g];exact ⟨C qX*h2,by ring⟩)
     10 (by decide) bi
     (by change d1<=10;have:d1+1<= dStar:=le_trans (le_max_right _ _) (le_max_right _ _);omega)
     (by change d2+2<=10;have:d2+2<= dStar:=le_trans (le_max_left _ _) (le_max_right _ _);omega)
    simpa only [g,dg,A0exp,l] using hord
   have ai:g.leadingCoeff.natDegree<= W_g-dg*wY:=by
    have q:=Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr n)
    have hle:=(uoe wY W_g g).mp le_rfl dg _ (by rwa [<- l]);omega
   have bc:=urX wY W_F W_g A0exp.natDegree dg A0exp g bH le_rfl le_rfl (le_of_eq l)
   have am:R.natDegree+dg*10*wY<= dg*W_F+10*W_g:=by
    have h1:R.natDegree<=(10-A0exp.natDegree)*g.leadingCoeff.natDegree +
      (Polynomial.resultant A0exp g A0exp.natDegree dg).natDegree:=
     Polynomial.natDegree_mul_le.trans (Nat.add_le_add_right Polynomial.natDegree_pow_le _)
    have h2:(10-A0exp.natDegree)*g.leadingCoeff.natDegree<=(10-A0exp.natDegree)*(W_g-dg*wY):=
     Nat.mul_le_mul_left _ ai
    have a2:A0exp.natDegree<=10:=by omega
    have bo:A0exp.natDegree*dg*wY<= A0exp.natDegree*W_g:=by
     rw[mul_assoc];exact Nat.mul_le_mul_left A0exp.natDegree ae
    have bF:(10-A0exp.natDegree)*(W_g-dg*wY)+(10-A0exp.natDegree)*(dg*wY) =
      (10-A0exp.natDegree)*W_g:=by rw[<- mul_add,Nat.sub_add_cancel ae]
    have bA:(10-A0exp.natDegree)*W_g+A0exp.natDegree*W_g=10*W_g:=by
     rw[<- add_mul,Nat.sub_add_cancel a2]
    have bB:(10-A0exp.natDegree)*(dg*wY)+A0exp.natDegree*dg*wY=dg*10*wY:=by
     rw[mul_assoc A0exp.natDegree,<- add_mul,Nat.sub_add_cancel a2];ring
    omega
   have d:=uxL BinaryIRSProfile.domain Finset.univ R ac _ hdvd
   have aL:(∑ i:Idx,uja 3 dg 10 (k i) (rr i))+dg*10*wY<= dg*W_F+10*W_g:=by omega
   have a:((∑ i:Idx,uja 3 dg 10 (k i) (rr i):ℕ):ℚ)+(dg:ℚ)*10*(wY:ℚ) <=
     (dg:ℚ)*(W_F:ℚ)+10*(W_g:ℚ):=by
    have ap:(((∑ i:Idx,uja 3 dg 10 (k i) (rr i))+dg*10*wY:ℕ):ℚ) <=
      ((dg*W_F+10*W_g:ℕ):ℚ):=by exact_mod_cast aL
    rw[Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat] at ap
    exact ap
   rw[Nat.cast_sum] at a
   dsimp[cgVal]
   have b:((dg:ℚ)*((W_F:ℚ)/(wY:ℚ)-10)+10*((W_g:ℚ)/(wY:ℚ)))*(wY:ℚ) =
     (dg:ℚ)*(W_F:ℚ)+10*(W_g:ℚ)-(dg:ℚ)*10*(wY:ℚ):=by
    linear_combination (dg:ℚ)*div_mul_cancel₀ (W_F:ℚ) f.ne'+10*div_mul_cancel₀ (W_g:ℚ) f.ne'
   linarith only[a,b]
  have ar: ∀ c∈u6R,c.d2=d2-> c.dg=dg-> c.d1=d1-> ujj c=true ->
    (c.cLoNum:ℚ)/(c.cLoDen:ℚ)<=(W_F:ℚ)/(wY:ℚ) ->
    (W_F:ℚ)/(wY:ℚ)<=(c.cHiNum:ℚ)/(c.cHiDen:ℚ) ->
    c.mode≠2 ->
    (c.hasDStar=true ->
     let ay:ℕ:=if c.mode == 3 then c.dStar-1 else c.dStar
     (∑ i:Idx,(uja c.mode c.dg ay (k i) (rr i):ℚ)) <=
      ((c.dg:ℚ)*((W_F:ℚ)/(wY:ℚ)-(ay:ℚ))+(ay:ℚ)*cgVal)*(wY:ℚ)) ->
    (∃ (m s cHiNum cHiDen δNum δDen:ℕ),
     0 < m/\2<= s/\0<cHiDen/\0<δNum/\0<δDen /\
     (W_F:ℚ)/(wY:ℚ)<=(cHiNum:ℚ)/(cHiDen:ℚ) /\
     (δNum:ℚ)/(δDen:ℚ) <
      ukI.vquotLbQ 2 m s ((W_F:ℚ)/(wY:ℚ))-(∑ i:Idx,rankDiffQ 2 m s (k i))/(N:ℚ) /\
     checkPrice 2 m s cHiNum cHiDen δNum δDen 1=true)\/uje.Recovery W_F k Az:=by
   intro c hc_mem hcd2 hcdg hcd1 hc_entry hc_lo hc_hi hmode2 hrf0
   by_cases ak:uje.recoveryRow c=true
   .exact Or.inr (uje.uDGk c W_F d2 dg d1 k rr Az cgVal ak
     hcd2 hcdg hcd1 hc_lo hc_hi a0 aZ a4 ax a3 aX aY aT aN aO hrf0)
   .have x:ukI.uAD6 c=true:=by
     have aG:=Bool.eq_false_iff.mpr ak
     simpa only [ujj,aG,Bool.false_or] using hc_entry
    have ⟨hm0,hsurp_fn⟩:=ukI.uBc1 c x ((W_F:ℚ)/(wY:ℚ)) cgVal hc_lo hc_hi
     (by rw[hcdg];exact a0) (by rw[hcd2,hcd1,hcdg];exact aZ)
     Az ax k rr a4 a3 aX aY
     (by rw[hcd2,hcdg,hcd1];exact aT) (by rw[hcd1,hcdg];exact aN)
     (by rw[hcd2,hcdg];exact aO) (by rw[hcd1,hcd2,hcdg];exact bq)
     hrf0 (fun h2=> absurd h2 hmode2)
    have ao:0<c.m:=Nat.pos_of_ne_zero hm0
    have ⟨hsurp,hcap⟩:=hsurp_fn ao
    have v:2<= c.s/\0<c.cHiDen/\0<c.δNum/\0<c.δDen:=by
     unfold ukI.uAD6 at x
     have ad:(c.m != 0)=true:=bne_iff_ne.mpr hm0
     by_contra hbad;push Not at hbad
     have aH:(c.cLoDen == 0 || c.cHiDen == 0 || c.dg == 0 || c.dg>c.d1 || c.dg>c.d2)=true \/
       (c.m != 0 && (c.s<2 || c.vx == 0 || c.δNum == 0 || c.δDen == 0))=true:=by
      rcases lt_or_ge c.s 2 with hs | hs
      .exact Or.inr (by simp[ad,hs])
      .rcases Nat.eq_zero_or_pos c.cHiDen with hd | hd
       .exact Or.inl (by simp[hd])
       .rcases Nat.eq_zero_or_pos c.δNum with hdn | hdn
        .exact Or.inr (by simp[ad,hdn])
        .rcases Nat.eq_zero_or_pos c.δDen with hdd | hdd
         .exact Or.inr (by simp[ad,hdd])
         .exfalso;have:=hbad hs hd hdn;omega
     rcases aH with hf | hf
     .simp[hf] at x
     .split_ifs at x<;>simp_all
    exact Or.inl ⟨c.m,c.s,c.cHiNum,c.cHiDen,c.δNum,c.δDen,ao,v.1,
     v.2.1,v.2.2.1,v.2.2.2,hc_hi,hsurp,hcap⟩
  rcases uCBr d2 dg d1 dStar (by omega) aQ hd2_ev bv (by omega) hdg_ev
    (by omega) aP hd1_par a9 ((W_F:ℚ)/(wY:ℚ)) bx aC with
   ⟨c,hc_mem,hcd2,hcdg,hcd1,hc_entry,hmode_cases,hc_lo,hc_hi⟩
  rcases hmode_cases with ⟨hno,hm0⟩ | ⟨hhas,hcds,hm_cases⟩
  .exact ar c hc_mem hcd2 hcdg hcd1 hc_entry hc_lo hc_hi (by omega) (fun h=> by rw[hno] at h;cases h)
  .rcases hm_cases with hm0 | hm1 | ⟨hd2_8,hdg_8,hd1_10,hds_11,hm3⟩
   .refine ar c hc_mem hcd2 hcdg hcd1 hc_entry hc_lo hc_hi (by omega) (fun _=> ?_)
    dsimp only;rw[hm0,hcds,hcdg];simp only[show (0 == 3)=false by decide,Bool.false_eq_true,↓reduceIte]
    exact aV 0 (Or.inl rfl)
   .refine ar c hc_mem hcd2 hcdg hcd1 hc_entry hc_lo hc_hi (by omega) (fun _=> ?_)
    dsimp only;rw[hm1,hcds,hcdg];simp only[show (1 == 3)=false by decide,Bool.false_eq_true,↓reduceIte]
    exact aV 1 (Or.inr rfl)
   .have aJ:h2.natDegree=0:=by omega
    have au:=(uA2l hgP_prim hgP_ne hh1_ne hh2_ne hgP_d hh2_d hrel_h hdvd_dX).1 aJ
    refine ar c hc_mem hcd2 hcdg hcd1 hc_entry hc_lo hc_hi (by omega) (fun _=> ?_)
    dsimp only;rw[hm3,hcds,hcdg,hds_11]
    simp only[beq_self_eq_true,↓reduceIte]
    exact bp au hds_11
lemma uAqC {B D_ZF:ℕ}(g:B<=24)(f:D_ZF<=195):
  max (D_ZF:ℚ) (urM.uhQ 1 B D_ZF)<=(4000000000000:ℚ):=by
 have c:(B:ℚ)<=24:=by exact_mod_cast g
 have h:(0:ℚ)<=(B:ℚ):=Nat.cast_nonneg B;have e:(D_ZF:ℚ)<=195:=by exact_mod_cast f
 have a:(0:ℚ)<=(D_ZF:ℚ):=Nat.cast_nonneg D_ZF;apply max_le
 .linarith
 .unfold urM.uhQ
  have d:B-(2*wY+1)=0:=by norm_num[wY];omega
  rw[d,Nat.cast_zero]
  have b:(B:ℚ)*(D_ZF:ℚ)<=24*195:=
   mul_le_mul c e a (by norm_num)
  norm_num[N,wY,A]
  ring_nf at b ⊢
  linarith [b,c,a]
lemma uAsw
  (u₀ u₁:Idx->Fld) {W_F D_ZF:ℕ}(aN:W_F<=20691173)(h:D_ZF<=195)(d:KerDIdx wY W_F 2->Polynomial Fld)(aK:Irreducible (∑ e:KerDIdx wY W_F 2,cC (d e)*ucS e.1))(aJ:contactDeriv (∑ e:KerDIdx wY W_F 2,cC (d e)*ucS e.1)=0)(am:Irreducible (liftCRat (∑ e:KerDIdx wY W_F 2,cC (d e)*ucS e.1)))(af:(∑ e:KerDIdx wY W_F 2,cC (d e)*ucS e.1).natDegree=2)(aj:(∑ e:KerDIdx wY W_F 2,cC (d e)*ucS e.1).coeff 1≠0)(r:wdeg wY (∑ e:KerDIdx wY W_F 2,cC (d e)*ucS e.1)=W_F)(ar:wYZ 1 (∑ e:KerDIdx wY W_F 2,cC (d e)*ucS e.1)<= D_ZF)(S:Finset Fld)(P:Fld->Polynomial Fld)(Az:Fld->Finset Idx)(o: ∀ z∈S,(P z).natDegree<= wY)(ak: ∀ z∈S,evalContact (ubu (∑ e:KerDIdx wY W_F 2,cC (d e)*ucS e.1) z) (P z)=0)(n: ∀ z∈S,A<=(Az z).card)(v: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i)(ac: ∀ z∈S,ufs u₀ u₁ (Az z)):
  (S.card:ℚ)<=0x7ce66c50e2840000:=by
 classical
 have aE:(W_F:ℚ)/(wY:ℚ)<= cMax:=by
  apply (div_le_iff₀ (by decide:(0:ℚ)< wY)).mpr
  have hw:(W_F:ℚ)<=20691173:=by exact_mod_cast aN
  exact hw.trans (by norm_num[cMax,wY])
 let Fpoly:ContactPoly (Polynomial Fld):=∑ e:KerDIdx wY W_F 2,cC (d e)*ucS e.1
 have aH:Fpoly≠0:=fun h0=> am.ne_zero (by change liftCRat Fpoly=0;rw[h0,map_zero])
 have ae:Fpoly.coeff 2≠0:=by
  rw[<- af,Polynomial.coeff_natDegree];exact Polynomial.leadingCoeff_ne_zero.mpr aH
 have aF:2*(wY-1)<= W_F:=by
  have h1:=uxR (le_of_eq r) 2 ae;omega
 have ab: ∀ k' j' i',(((Fpoly.coeff k').coeff j').coeff i').natDegree<= D_ZF:=
  unG ar
 let c:=Fpoly.coeff 0
 let f1:=Fpoly.coeff 1
 let f2:=Fpoly.coeff 2
 have aq:2*W_F<=51*wY:=by
  have ba:(0:ℚ)<(wY:ℚ):=by norm_num[wY]
  have aY:(W_F:ℚ)/(wY:ℚ)<=51/2:=aE.trans (by norm_num[cMax])
  have:=(div_le_div_iff₀ ba (by norm_num:(0:ℚ)<2)).mp aY
  exact_mod_cast (show (2:ℚ)*(W_F:ℚ)<=51*(wY:ℚ) by linarith)
 have aR:c.natDegree<=25:=by
  by_cases h0:c=0
  .simp[h0]
  .have a7:wdegBiDom wY c<= W_F:=by
    simpa only [Nat.zero_mul,Nat.sub_zero] using u5x (le_of_eq r) 0
   have h1:=uu2 wY c h0
   have ag:wY=1048575:=rfl
   rw[ag] at a7 h1 aq;omega
 have az:f1.natDegree<=24:=by
  have a8:wdegBiDom wY f1+(wY-1)<= W_F:=by
   simpa only [one_mul] using uxR (le_of_eq r) 1 aj
  have h1:=uu2 wY f1 aj
  have ag:wY=1048575:=rfl
  rw[ag] at a8 h1 aq;omega
 have aA:f2.natDegree<=24:=by
  have a9:wdegBiDom wY f2+2*(wY-1)<= W_F:=uxR (le_of_eq r) 2 ae
  have h1:=uu2 wY f2 ae
  have ag:wY=1048575:=rfl
  rw[ag] at a9 h1 aq;omega
 obtain ⟨hf0_ne,t,hht_ne,hres_ne⟩:=uCBs Fpoly am af aj ae aR
 let ht:BiPoly (Polynomial Fld):=f1+Polynomial.C (Polynomial.C (Polynomial.C t))*f2
 have be:ht.natDegree<=24:=by
  refine (Polynomial.natDegree_add_le _ _).trans (max_le az ?_)
  exact (Polynomial.natDegree_C_mul_le _ _).trans aA
 have aB: ∀ j a,((ht.coeff j).coeff a).natDegree<= D_ZF:=by
  intro j a
  dsimp only[ht]
  rw[Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_add,Polynomial.coeff_C_mul]
  refine (Polynomial.natDegree_add_le _ _).trans (max_le (ab 1 j a) ?_)
  exact (Polynomial.natDegree_C_mul_le _ _).trans (ab 2 j a)
 let R:Polynomial (Polynomial Fld):=Polynomial.resultant c ht c.natDegree ht.natDegree
 let y:=S.filter fun z=> triEval f1 z (P z)=0
 let aa:=S.filter fun z=> triEval f2 z (P z)=0
 let w:=S.filter fun z=> ¬ (uep c z≠0/\(uep c z).natDegree=c.natDegree)
 let x:=S.filter fun z=> ¬ (uep ht z≠0/\(uep ht z).natDegree=ht.natDegree)
 let ad:=S.filter fun z=> R.map (Polynomial.evalRingHom z)=0
 let f:=S.filter fun z=>
  triEval f1 z (P z)≠0/\triEval f2 z (P z)≠0 /\
  (uep c z≠0/\(uep c z).natDegree=c.natDegree) /\
  (uep ht z≠0/\(uep ht z).natDegree=ht.natDegree) /\
  R.map (Polynomial.evalRingHom z)≠0
 have aD: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^1*u₁ i:=fun z hz i hi=> by
  simpa only [pow_one] using (v z hz i).mp hi
 have bc:(y.card:ℚ)<=(4000000000000:ℚ):=
  (urM.un4 u₀ u₁ 1 le_rfl f1 24 D_ZF aj az (fun j a=> ab 1 j a)
   y P Az (fun z hz=> o z (Finset.mem_filter.mp hz).1) (fun z hz=> (Finset.mem_filter.mp hz).2)
   (fun z hz=> n z (Finset.mem_filter.mp hz).1) (fun z hz=> aD z (Finset.mem_filter.mp hz).1)
   (fun z hz=> ac z (Finset.mem_filter.mp hz).1)).trans (uAqC le_rfl h)
 have bd:(aa.card:ℚ)<=(4000000000000:ℚ):=
  (urM.un4 u₀ u₁ 1 le_rfl f2 24 D_ZF ae aA (fun j a=> ab 2 j a)
   aa P Az (fun z hz=> o z (Finset.mem_filter.mp hz).1) (fun z hz=> (Finset.mem_filter.mp hz).2)
   (fun z hz=> n z (Finset.mem_filter.mp hz).1) (fun z hz=> aD z (Finset.mem_filter.mp hz).1)
   (fun z hz=> ac z (Finset.mem_filter.mp hz).1)).trans (uAqC le_rfl h)
 have aL:w.card<= D_ZF:=u3t c hf0_ne (fun j a=> ab 0 j a) S
 have aM:x.card<= D_ZF:=u3t ht hht_ne aB S
 have aO:ad.card<=49*D_ZF:=
  (uqg R hres_ne
   (udD.uvk c ht c.natDegree ht.natDegree D_ZF (fun j a=> ab 0 j a) aB) S).trans
   (Nat.mul_le_mul_right D_ZF (by omega))
 have aP:S.card<= f.card+y.card+aa.card+w.card+x.card+ad.card:=by
  have a6:S ⊆ f ∪ (y ∪ (aa ∪ (w ∪ (x ∪ ad)))):=by
   intro z hz;simp only[Finset.mem_union,f,y,aa,w,x,ad,Finset.mem_filter]
   by_cases h1:triEval f1 z (P z)=0
   .exact Or.inr (Or.inl ⟨hz,h1⟩)
   .by_cases h2:triEval f2 z (P z)=0
    .exact Or.inr (Or.inr (Or.inl ⟨hz,h2⟩))
    .by_cases h3:uep c z≠0/\(uep c z).natDegree=c.natDegree
     .by_cases h4:uep ht z≠0/\(uep ht z).natDegree=ht.natDegree
      .by_cases h5:R.map (Polynomial.evalRingHom z)=0
       .exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hz,h5⟩))))
       .exact Or.inl ⟨hz,h1,h2,h3,h4,h5⟩
      .exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hz,h4⟩))))
     .exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hz,h3⟩)))
  have hle:=(Finset.card_le_card a6).trans ((Finset.card_union_le _ _).trans
   (Nat.add_le_add_left ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left ((Finset.card_union_le _ _).trans
     (Nat.add_le_add_left ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (Finset.card_union_le _ _) _)) _)) _)) _))
  omega
 let an (i:Idx):LocalPoly (Polynomial Fld):=
  ∑ e:KerDIdx wY W_F 2,locC (d e)*udF (Polynomial.C (BinaryIRSProfile.domain i)) (linePow u₀ u₁ 1 i) e.1
 have ap: ∀ i:Idx,an i≠0:=fun i=>
  u4m (Polynomial.C (BinaryIRSProfile.domain i)) (linePow u₀ u₁ 1 i) d aH
 let k:Idx->ℕ:=fun i=> exactTwOrd (an i)
 have ai: ∀ i:Idx,twOrdGE (an i) (k i)/\(∀ m,k i < m -> ∃ p q,p+q=k i/\twCoeff (an i) p q≠0):=
  fun i=> ⟨u5r (ap i),fun _ _=> uyc (ap i)⟩
 have ao:(f.card:ℚ)<=(priceLimit 2:ℚ):=by
  by_cases aI:f.Nonempty
  .obtain ⟨z0,hz0⟩:=aI
   obtain ⟨hz0S,hf1P,hf2P,⟨hf0z_ne,hd0z⟩,⟨hhtz_ne,hdhz⟩,hRz_ne⟩:=Finset.mem_filter.mp hz0
   have av:ubu Fpoly z0 = ∑ e:KerDIdx wY W_F 2,cC ((d e).eval z0)*ucS e.1:=
    usp d z0
   have hf0z:(∑ e:KerDIdx wY W_F 2,cC ((d e).eval z0)*ucS e.1).coeff 0=uep c z0:=by
    rw[<- av];simp only[ubu,uep,Polynomial.coeff_map,Polynomial.coe_mapRingHom,c]
   have aw:(∑ e:KerDIdx wY W_F 2,cC ((d e).eval z0)*ucS e.1).coeff 1=uep f1 z0:=by
    rw[<- av];simp only[ubu,uep,Polynomial.coeff_map,Polynomial.coe_mapRingHom,f1]
   have ax:(∑ e:KerDIdx wY W_F 2,cC ((d e).eval z0)*ucS e.1).coeff 2=uep f2 z0:=by
    rw[<- av];simp only[ubu,uep,Polynomial.coeff_map,Polynomial.coe_mapRingHom,f2]
   have aX:uep ht z0=uep f1 z0+Polynomial.C (Polynomial.C t)*uep f2 z0:=by
    unfold uep ht;simp[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C]
   have aQ: ∀ p:Polynomial (RatFunc Fld),
     p∣(uep c z0).map (algebraMap (Polynomial Fld) (RatFunc Fld)) ->
     p∣(uep f1 z0).map (algebraMap (Polynomial Fld) (RatFunc Fld)) ->
     p∣(uep f2 z0).map (algebraMap (Polynomial Fld) (RatFunc Fld)) ->
     IsUnit p:=by
    intro p hp0 hp1 hp2
    let ι:Polynomial Fld →+* RatFunc Fld:=algebraMap (Polynomial Fld) (RatFunc Fld)
    have ah:Function.Injective ι:=IsFractionRing.injective (Polynomial Fld) (RatFunc Fld)
    have a5:p∣(uep ht z0).map ι:=by
     rw[aX,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C]
     exact dvd_add hp1 (dvd_mul_of_dvd_right hp2 _)
    have a2:Polynomial.resultant (uep c z0) (uep ht z0)
      (uep c z0).natDegree (uep ht z0).natDegree≠0:=by
     rw[hd0z,hdhz]
     have hm:=Polynomial.resultant_map_map c ht c.natDegree ht.natDegree
      (Polynomial.mapRingHom (Polynomial.evalRingHom z0))
     dsimp only[R] at hRz_ne
     rw[<- Polynomial.coe_mapRingHom,<- hm] at hRz_ne
     exact hRz_ne
    have aS:Polynomial.resultant ((uep c z0).map ι) ((uep ht z0).map ι)
      ((uep c z0).map ι).natDegree ((uep ht z0).map ι).natDegree≠0:=by
     rw[Polynomial.natDegree_map_eq_of_injective ah,Polynomial.natDegree_map_eq_of_injective ah,
      Polynomial.resultant_map_map]
     exact fun h0=> a2 (ah (h0.trans (map_zero ι).symm))
    by_contra hnu
    apply aS
    have aC:(uep c z0).map ι≠0:=(Polynomial.map_ne_zero_iff ah).mpr hf0z_ne
    have aW:(uep ht z0).map ι≠0:=(Polynomial.map_ne_zero_iff ah).mpr hhtz_ne
    have al:p≠0:=fun h0=> aC (zero_dvd_iff.mp (h0 ▸ hp0))
    have a1:0<p.natDegree:=Nat.pos_of_ne_zero fun h0=>
     hnu (Polynomial.isUnit_iff_degree_eq_zero.mpr (by rw[Polynomial.degree_eq_natDegree al,h0];rfl))
    rcases hp0 with ⟨a,ha⟩
    rcases a5 with ⟨b,hb⟩
    have a4:a≠0:=fun h0=> aC (by rw[ha,h0,mul_zero])
    have aG:b≠0:=fun h0=> aW (by rw[hb,h0,mul_zero])
    have aZ:Polynomial.resultant p p p.natDegree p.natDegree=0:=by
     have h0:=uAHk (0:Polynomial (RatFunc Fld)) p 1 p.natDegree p.natDegree
      (by simp) (by simp) rfl
     rw[zero_add,one_mul] at h0;rw[h0]
     exact Matrix.det_eq_zero_of_column_eq_zero (Fin.natAdd p.natDegree ⟨0,a1⟩)
      (fun _=> by simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases_right];split_ifs<;>simp)
    rw[ha,hb,Polynomial.natDegree_mul al a4,Polynomial.natDegree_mul al aG,
     Polynomial.resultant_mul_left p a (p*b) (p.natDegree+b.natDegree) (by rw[Polynomial.natDegree_mul al aG]),
     Polynomial.resultant_mul_right p p b p.natDegree le_rfl,aZ,zero_mul,zero_mul]
   have a0: ∀ i:Idx,twOrdGE (∑ e:KerDIdx wY W_F 2,
     locC ((d e).eval z0)*udF (BinaryIRSProfile.domain i) (u₀ i+z0*u₁ i) e.1) (k i):=fun i=> by
    have h1:=u1H (BinaryIRSProfile.domain i) (linePow u₀ u₁ 1 i) d z0 (ai i).1
    simpa [udz] using h1
   have aU:uep f1 z0≠0:=fun h0=> hf1P (by change (uep f1 z0).eval (P z0)=0;rw[h0,Polynomial.eval_zero])
   have aV:uep f2 z0≠0:=fun h0=> hf2P (by change (uep f2 z0).eval (P z0)=0;rw[h0,Polynomial.eval_zero])
   rcases (uBOw (fun e=> (d e).eval z0) (fun i=> u₀ i+z0*u₁ i) k
     a0 (P z0) (o z0 hz0S) (Az z0) (n z0 hz0S) (fun i hi=> (v z0 hz0S i).mp hi)
     (by rw[aw];exact aU) (by rw[ax];exact aV)
     (by rw[aw];exact hf1P) (by rw[ax];exact hf2P)
     aE (by simpa only [hf0z,aw,ax] using aQ)) with ordinary | recovery
   .obtain ⟨m,s,cHiN,cHiD,δN,δD,hm,hs,hcHiD,hδN,hδD,hcHi,hsurp,hcap⟩:=ordinary
    exact ukI.uAqG u₀ u₁ hcap (Or.inl rfl) (by omega) hs hm
     hcHiD hδN hδD aF hcHi d am af r ar k
     (fun i=> ⟨(ai i).1,(ai i).2 m⟩) hsurp f P Az
     (fun z hz=> o z (Finset.mem_filter.mp hz).1) (fun z hz=> ak z (Finset.mem_filter.mp hz).1)
     (fun z hz=> n z (Finset.mem_filter.mp hz).1)
     (fun z hz i=> by simpa only [pow_one] using v z (Finset.mem_filter.mp hz).1 i)
     (fun z hz=> ac z (Finset.mem_filter.mp hz).1) h
   ·
    let au:up4.Model u₀ u₁:={
     WF:=W_F,fc:=d,F:=Fpoly,eq:=rfl,weight:=r,slope:=af,
     invariant:=aJ,irreducible:=aK,lifted:=am,k:=k,
     ord:=fun i=> (ai i).1,
     exactOrd:=fun i=> uyc (ap i),lower:=aF }
    have ay:ucK.mixed 1 Fpoly<=197:=by
     apply (ucK.uADo 1 Fpoly).trans
     rw[af,one_mul]
     exact Nat.add_le_add_right (ar.trans h) _
    have a3 {d2 dg d1 ds mode:ℕ} {l u:ℚ} (cov:uje.Covers d2 dg d1 ds mode l u)
      (rr:Idx->ℕ) (g:ℚ)
      (lo:l<=(W_F:ℚ)/wY) (hi:(W_F:ℚ)/wY<= u) (gl:(dg:ℚ)<= g)
      (gu:g<= uje.top d2 dg d1 ((W_F:ℚ)/wY))
      (prof:uje.Profile d2 dg d1 ds mode k rr (Az z0) ((W_F:ℚ)/wY) g):
      (f.card:ℚ)<= priceLimit 2:=by
     have aT:=uje.uCRy cov au ay rr (Az z0) g lo hi gl gu prof
      f P Az (fun z hz=> o z (Finset.mem_filter.mp hz).1)
      (fun z hz=> n z (Finset.mem_filter.mp hz).1)
      (fun z hz i hi=> (v z (Finset.mem_filter.mp hz).1 i).mp hi)
      (fun z hz=> ak z (Finset.mem_filter.mp hz).1)
      (fun z hz=> (Finset.mem_filter.mp hz).2.1)
      (fun z hz=> ac z (Finset.mem_filter.mp hz).1)
     exact aT.trans (by decide +kernel)
    rcases recovery with ⟨_,_,_,_,_,_,_,cov,rr,g,lo,hi,gl,gu,prof⟩ | ⟨lo,hi⟩ | ⟨lo,hi,prof⟩
    .exact a3 cov rr g lo hi gl gu prof
    .exact (uje.win76.cover76 au ay lo hi
      f P Az (fun z hz=> o z (Finset.mem_filter.mp hz).1)
      (fun z hz=> n z (Finset.mem_filter.mp hz).1)
      (fun z hz i hi=> (v z (Finset.mem_filter.mp hz).1 i).mp hi)
      (fun z hz=> ak z (Finset.mem_filter.mp hz).1)
      (fun z hz=> (Finset.mem_filter.mp hz).2.1)
      (fun z hz=> ac z (Finset.mem_filter.mp hz).1)).trans (by decide +kernel)
    .exact (uje.u4h au ay (Az z0) lo hi prof
      f P Az (fun z hz=> o z (Finset.mem_filter.mp hz).1)
      (fun z hz=> n z (Finset.mem_filter.mp hz).1)
      (fun z hz i hi=> (v z (Finset.mem_filter.mp hz).1 i).mp hi)
      (fun z hz=> ak z (Finset.mem_filter.mp hz).1)
      (fun z hz=> (Finset.mem_filter.mp hz).2.1)
      (fun z hz=> ac z (Finset.mem_filter.mp hz).1)).trans (by decide +kernel)
  .rw[Finset.not_nonempty_iff_eq_empty.mp aI,Finset.card_empty,Nat.cast_zero];positivity
 have bf:(S.card:ℚ)<=(f.card:ℚ)+(y.card:ℚ)+(aa.card:ℚ) +
   (w.card:ℚ)+(x.card:ℚ)+(ad.card:ℚ):=by exact_mod_cast aP
 have bg:(w.card:ℚ)<=195:=by exact_mod_cast (aL.trans h)
 have bh:(x.card:ℚ)<=195:=by exact_mod_cast (aM.trans h)
 have bi:(ad.card:ℚ)<=49*195:=by exact_mod_cast (aO.trans (Nat.mul_le_mul_left 49 h))
 dsimp only[priceLimit] at ao;norm_num at ao
 have bb:(f.card:ℚ)<=0x7ce6633894116000:=by exact_mod_cast ao
 linarith
lemma quadratic
  (u₀ u₁:Idx->Fld)(F:ContactPoly (Polynomial Fld))(d:Irreducible F)(e:contactDeriv F=0)(b:F.natDegree=2)(k:F.coeff 1≠0)(g:wdeg wY F<=20691173)(f:wYZ 1 F<=195)(S:Finset Fld)(P:Fld->Polynomial Fld)(Az:Fld->Finset Idx)(a: ∀ z∈S,(P z).natDegree<= wY/\A<=(Az z).card/\ufs u₀ u₁ (Az z))(h: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z*u₁ i)(l: ∀ z∈S,evalContact (ubu F z) (P z)=0):
  S.card<=0x7ce66c50e2840000:=by
 let W:=wdeg wY F
 obtain ⟨c,eq,_⟩:=
  (upr (wY:=wY) (W:=W) (s:=2) (by decide) F).mp
   ⟨e,b.le,le_rfl⟩
 have m:W<=20691173:=g
 have j:=uAsw (D_ZF:=195) u₀ u₁ m le_rfl c (eq ▸ d) (eq ▸ e)
  (eq ▸ uzn.u7W d (by omega)) (eq ▸ b)
  (eq ▸ k) (by rw[<- eq]) (eq ▸ f) S P Az
  (fun z hz=> (a z hz).1) (eq ▸ l)
  (fun z hz=> (a z hz).2.1) h (fun z hz=> (a z hz).2.2)
 exact_mod_cast j
