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
open u3V hiding AiB
open utP (AiB)
open ucq u1P ukA
open uAnm
open ukM (A)
open ubx (ufs Tg udz)
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary BCHKSSubstitutionVanish uiw ucV
open scoped BigOperators
local notation (priority := high) "X" => Polynomial.X
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
open udD (uxs u3t uvk
 uqg uxR u5x uu2)
private lemma Ln {F:Type*} [Field F]
  (x0 y0:F) (f g:Nd F) (df mf dg mg:ℕ)
  (hf:BR8 x0 y0 f mf) (hg:BR8 x0 y0 g mg)
  (hdf:f.natDegree<=df) (hdg:g.natDegree<=dg):
  (X-C x0)^ug0 df mf dg mg∣Polynomial.resultant f g df dg:=by
 have h:=G3n x0 y0 f g df mf dg mg hf hg hdf hdg
 rw[u8a x0 y0 f g df dg hdf hdg] at h
 exact EpN x0 _ _ h
private lemma Lg {F:Type*} [Field F] {x0 y0:F} {f:Nd F} {m1 m2:ℕ}
  (hle:m1<=m2) (h:BR8 x0 y0 f m2):BR8 x0 y0 f m1:=
 fun i j hij=>h i j (lt_of_lt_of_le hij hle)
private lemma Q3 {F:Type*} [Field F] [CharP F 2] (f0:Nd F):
  let A0:Nd F:=∑ j∈Finset.range (f0.natDegree/2+1),Polynomial.monomial j (f0.coeff (2*j))
  (∀ j,A0.coeff j=f0.coeff (2*j))/\
  f0=Polynomial.expand (Polynomial F) 2 A0+Polynomial.X*f0.derivative:=by
 intro A0
 have EI1:∀ j,A0.coeff j=f0.coeff (2*j):=by
  intro j;dsimp[A0];rw[udi]
  by_cases hj:j<f0.natDegree/2+1
  .rw[Finset.sum_eq_single j]
   .simp
   .intro l _ UA;simp[Polynomial.coeff_monomial,UA]
   .intro h;exact absurd (Finset.mem_range.mpr hj) h
  .rw[Finset.sum_eq_zero,Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
   intro l hl;have:=Finset.mem_range.mp hl;simp[Polynomial.coeff_monomial,show l≠j by omega]
 refine ⟨EI1,?_⟩
 rw[Polynomial.ext_iff];intro n
 rw[Polynomial.coeff_add,Polynomial.coeff_expand (by norm_num:0<2)]
 cases n with
 | zero=>simp[EI1 0]
 | succ m=>
   rw[Polynomial.coeff_X_mul,Polynomial.coeff_derivative,<-Nat.cast_succ]
   by_cases hev:2∣m+1
   .rw[if_pos hev,EI1,show 2*((m+1)/2)=m+1 by omega]
    have hm0:((m+1:ℕ):Polynomial F)=0:=by
     obtain ⟨q,hq⟩:=hev;rw[hq,Nat.cast_mul,Nat.cast_ofNat,CharTwo.two_eq_zero,zero_mul]
    rw[hm0,mul_zero,add_zero]
   .rw[if_neg hev,zero_add]
    have hm1:((m+1:ℕ):Polynomial F)=1:=by
     have:m+1=2*((m+1)/2)+1:=by omega
     rw[this,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,
      CharTwo.two_eq_zero,zero_mul,zero_add]
    rw[hm1,mul_one]
set_option maxHeartbeats 2000000
set_option maxRecDepth 65536
theorem M6B {Mg:ℕ} (WZ:UK wY Mg 2->Fld)
  (y:Idx->Fld) (k:Idx->ℕ)
  (Amv:∀ i:Idx,AHM (∑ e:UK wY Mg 2,YS (WZ e)*udF (BinaryIRSProfile.domain i) (y i) e.1) (k i))
  (P:Polynomial Fld) (Azg:P.natDegree<=wY)
  (Az:Finset Idx) (hAz:A<=Az.card)
  (BSG:∀ i∈Az,P.eval (BinaryIRSProfile.domain i)=y i)
  (A92:(∑ e:UK wY Mg 2,cC (WZ e)*ucS e.1).coeff 1≠0)
  (ByE:(∑ e:UK wY Mg 2,cC (WZ e)*ucS e.1).coeff 2≠0)
  (GU6:((∑ e:UK wY Mg 2,cC (WZ e)*ucS e.1).coeff 1).eval P≠0)
  (Ls:((∑ e:UK wY Mg 2,cC (WZ e)*ucS e.1).coeff 2).eval P≠0)
  (ByD:(Mg:ℚ)/(wY:ℚ)<=CeM)
  (FFc:∀ p:Polynomial (RatFunc Fld),
   p∣((∑ e:UK wY Mg 2,cC (WZ e)*ucS e.1).coeff 0).map (algebraMap (Polynomial Fld) (RatFunc Fld)) ->
   p∣((∑ e:UK wY Mg 2,cC (WZ e)*ucS e.1).coeff 1).map (algebraMap (Polynomial Fld) (RatFunc Fld)) ->
   p∣((∑ e:UK wY Mg 2,cC (WZ e)*ucS e.1).coeff 2).map (algebraMap (Polynomial Fld) (RatFunc Fld)) ->
   IsUnit p):
  (∃ (m s AIs AGM Agy AYm:ℕ),
   0<m/\2<=s/\0<AGM/\0<Agy/\0<AYm/\
   (Mg:ℚ)/(wY:ℚ)<=(AIs:ℚ)/(AGM:ℚ)/\
   (Agy:ℚ)/(AYm:ℚ)<
    ukI.BF0 2 m s ((Mg:ℚ)/(wY:ℚ))-(∑ i:Idx,A1f 2 m s (k i))/(N:ℚ)/\
   Cwu 2 m s AIs AGM Agy AYm 1=true)\/uje.HT3 Mg k Az:=by
 set XB:Wa Fld:=∑ e:UK wY Mg 2,cC (WZ e)*ucS e.1
 set f0:Nd Fld:=XB.coeff 0
 set f1:Nd Fld:=XB.coeff 1
 set f2:Nd Fld:=XB.coeff 2
 set d0:ℕ:=f0.natDegree
 set d1:ℕ:=f1.natDegree
 set d2:ℕ:=f2.natDegree
 let ι:Polynomial Fld→+*RatFunc Fld:=algebraMap (Polynomial Fld) (RatFunc Fld)
 have hι:Function.Injective ι:=IsFractionRing.injective (Polynomial Fld) (RatFunc Fld)
 have AsN:0<wY:=by norm_num[wY]
 have BMh:(0:ℚ)<(wY:ℚ):=by exact_mod_cast AsN
 have Dod:ADM XB=0/\XB.natDegree<=2/\AAE wY XB<=Mg:=
  (upr (by norm_num[wY]) XB).mpr ⟨WZ,rfl,fun c' hc'=>by
   funext ⟨⟨k',r',b',a'⟩,he⟩
   have hr:=((uew wY Mg 2 AsN k' r' b' a').mp he).1
   rcases (show r'=0\/r'=1 by omega) with rfl | rfl
   .have h:=congrArg (fun Q:Wa Fld=>((Q.coeff k').coeff (2*b')).coeff (2*a')) hc'
    dsimp only[XB] at h;rw[uha AsN,uha AsN] at h
    simpa [he] using h.symm
   .have h:=congrArg (fun Q:Wa Fld=>((Q.coeff k').coeff (2*b'+1)).coeff (2*a')) hc'
    dsimp only[XB] at h;rw[uha AsN,uha AsN] at h
    have h1:(2*b'+1) % 2=1:=by omega
    have h2:(2*a') % 2=0:=by omega
    have h3:(2*b'+1)/2=b':=by omega
    have h4:(2*a')/2=a':=by omega
    simpa [h1,h2,h3,h4,he] using h.symm⟩
 have ⟨_,Foy,_,FnJ,hf0_d,hd0_par⟩:=IB5 Dod.1 Dod.2.1
 have EzW:Arr wY f0<=Mg:=by simpa using GA4 Dod.2.2 0
 have I79:Arr wY f1+(wY-1)<=Mg:=by
  simpa only [one_mul] using u3Q Dod.2.2 1 A92
 have Q0:Arr wY f2+2*(wY-1)<=Mg:=u3Q Dod.2.2 2 ByE
 have Ib4:2*Mg<=51*wY:=by
  have:2*(Mg:ℚ)<=51*(wY:ℚ):=by
   have DEj:(Mg:ℚ)/(wY:ℚ)<=51/2:=ByD.trans (by norm_num[CeM])
   have:=(div_le_div_iff₀ BMh (by norm_num:(0:ℚ)<2)).mp DEj;linarith
  exact_mod_cast this
 have K4:∀ h:Nd Fld,h≠0->h.natDegree*wY<=Arr wY h:=fun h UA=>by
  have hlc:=Polynomial.leadingCoeff_ne_zero.mpr UA
  have hle:=(uoe wY (Arr wY h) h).mp le_rfl h.natDegree _ (Polynomial.leadingCoeff_ne_zero.mpr hlc)
  omega
 have Iln:d1*wY<=Arr wY f1:=K4 f1 A92
 have P7:d2*wY<=Arr wY f2:=K4 f2 ByE
 have O9O:Arr wY f1+1048574<=Mg:=I79
 have Rt:Arr wY f2+2*1048574<=Mg:=Q0
 have Osf:d1*1048575<=Arr wY f1:=Iln
 have RK:d2*1048575<=Arr wY f2:=P7
 have Ose:2*Mg<=51*1048575:=Ib4
 change d2 % 2=0 at Foy
 have Lo:d2<=22:=by omega
 have FFd:d1<=24:=by omega
 have K3:∀ i:Idx,
   BR8 (BinaryIRSProfile.domain i) (y i) f1 (2*k i-1)/\
   BR8 (BinaryIRSProfile.domain i) (y i) f2 (2*k i-2):=fun i=>by
  have h:=IB4 AsN (BinaryIRSProfile.domain i) (y i) WZ (Amv i)
  exact ⟨h.2.1,h.2.2.1⟩
 obtain ⟨qX,ARe,h1,h2,Da7,EG3,Ciy,D1y,C6o,
  Cil,Cco,hrel_h,EI3,Gpz,Fr4,Fo0,HaB,FGl⟩:=
  SNj Dod.1 Dod.2.1 A92 ByE
 set g:Nd Fld:=C qX*ARe
 change f1=g*h1 at Cil
 change f2=g*h2 at Cco
 change f0.derivative=ubi.ABp f1 at hf0_d
 set dg:ℕ:=ARe.natDegree
 have BML:g≠0:=mul_ne_zero (Polynomial.C_ne_zero.mpr Da7) Ciy
 have K2:g.natDegree=dg:=Fo0
 have HZ9:d1=dg+h1.natDegree:=by
  dsimp[d1];rw[Cil,Polynomial.natDegree_mul BML D1y,K2]
 have Rh:d2=dg+h2.natDegree:=by
  dsimp[d2];rw[Cco,Polynomial.natDegree_mul BML C6o,K2]
 have L5:∀ (h:Nd Fld) (UA:h≠0) (W_h:ℕ) (hWh:Arr wY h<=W_h) (r:Idx->ℕ),
   (∀ i,BR8 (BinaryIRSProfile.domain i) (y i) h (r i)) ->
   ∑ i:Idx,(r i-h.natDegree)<=W_h-h.natDegree*wY:=by
  intro h UA W_h hWh r hr
  have AuL:∀ i∈(Finset.univ:Finset Idx),
    (X-C (BinaryIRSProfile.domain i))^(r i-h.natDegree)∣h.leadingCoeff:=fun i _=>
   u8C (BinaryIRSProfile.domain i) (y i) h h.natDegree (r i) rfl (hr i)
  have EXf:h.leadingCoeff.natDegree<=W_h-h.natDegree*wY:=by
   have hnz:=Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr UA)
   have hle:=(uoe wY W_h h).mp hWh h.natDegree _ hnz;omega
  exact (uxL BinaryIRSProfile.domain Finset.univ h.leadingCoeff
   (Polynomial.leadingCoeff_ne_zero.mpr UA) _ AuL).trans EXf
 by_cases EMw:dg=0
 ·
  have P9:((max (d2+2) (d1+1)*wY-2:ℕ):ℚ)/(wY:ℚ)<=(Mg:ℚ)/(wY:ℚ):=by
   apply div_le_div_of_nonneg_right _ BMh.le
   have h1:(d2+2)*wY-2<=Mg:=by change (d2+2)*1048575-2<=Mg;omega
   have h2:(d1+1)*wY-2<=Mg:=by change (d1+1)*1048575-2<=Mg;omega
   have h3:max (d2+2) (d1+1)*wY-2<=Mg:=by
    rcases le_total (d2+2) (d1+1) with hle | hle
    .rw[Nat.max_eq_right hle];exact h2
    .rw[Nat.max_eq_left hle];exact h1
   exact_mod_cast h3
  obtain ⟨c,hc_mem,APH,AP0,hc_entry,A0O,Av9⟩:=
   SCZ d1 d2 Lo Foy FFd FnJ ((Mg:ℚ)/(wY:ℚ)) P9 ByD
  have EHR:(∑ i∈Az,((2*k i-1:ℕ):ℚ))<=((Mg:ℚ)/(wY:ℚ)-1)*(wY:ℚ)+1:=by
   have BHX:=u8v BinaryIRSProfile.domain Az wY (Mg-(wY-1)) f1 P
    (fun i=>2*k i-1) Azg (by omega) GU6 (fun i hi=>by rw[BSG i hi];exact (K3 i).1)
   have hQ:((∑ i∈Az,(2*k i-1):ℕ):ℚ)<=((Mg-(wY-1):ℕ):ℚ):=by exact_mod_cast BHX
   rw[Nat.cast_sum,Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one] at hQ
   have heq:((Mg:ℚ)/(wY:ℚ)-1)*(wY:ℚ)+1=(Mg:ℚ)-((wY:ℚ)-1):=by
    linear_combination div_mul_cancel₀ (Mg:ℚ) BMh.ne'
   linarith only[hQ,heq]
  have IiU:(∑ i∈Az,((2*k i-2:ℕ):ℚ))<=((Mg:ℚ)/(wY:ℚ)-2)*(wY:ℚ)+2:=by
   have BHX:=u8v BinaryIRSProfile.domain Az wY (Mg-2*(wY-1)) f2 P
    (fun i=>2*k i-2) Azg (by omega) Ls (fun i hi=>by rw[BSG i hi];exact (K3 i).2)
   have hQ:((∑ i∈Az,(2*k i-2):ℕ):ℚ)<=((Mg-2*(wY-1):ℕ):ℚ):=by exact_mod_cast BHX
   rw[Nat.cast_sum,Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_ofNat,Nat.cast_one] at hQ
   have heq:((Mg:ℚ)/(wY:ℚ)-2)*(wY:ℚ)+2=(Mg:ℚ)-2*((wY:ℚ)-1):=by
    linear_combination div_mul_cancel₀ (Mg:ℚ) BMh.ne'
   linarith only[hQ,heq]
  have FFe:(∑ i:Idx,((2*k i-1-c.d1:ℕ):ℚ))<=
    ((Mg:ℚ)/(wY:ℚ)-1-(c.d1:ℚ))*(wY:ℚ)+1:=by
   rw[APH]
   have BHX:=L5 f1 A92 (Mg-(wY-1)) (by omega) (fun i=>2*k i-1) (fun i=>(K3 i).1)
   have hQ:((∑ i:Idx,(2*k i-1-d1):ℕ):ℚ)<=((Mg-(wY-1)-d1*wY:ℕ):ℚ):=by
    exact_mod_cast BHX
   rw[Nat.cast_sum,Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_sub (by omega),
    Nat.cast_mul,Nat.cast_one] at hQ
   have heq:((Mg:ℚ)/(wY:ℚ)-1-(d1:ℚ))*(wY:ℚ)+1=
     (Mg:ℚ)-((wY:ℚ)-1)-(d1:ℚ)*(wY:ℚ):=by linear_combination div_mul_cancel₀ (Mg:ℚ) BMh.ne'
   linarith only[hQ,heq]
  have N5:(∑ i:Idx,((2*k i-2-c.d2:ℕ):ℚ))<=
    ((Mg:ℚ)/(wY:ℚ)-2-(c.d2:ℚ))*(wY:ℚ)+2:=by
   rw[AP0]
   have BHX:=L5 f2 ByE (Mg-2*(wY-1)) (by omega) (fun i=>2*k i-2) (fun i=>(K3 i).2)
   have hQ:((∑ i:Idx,(2*k i-2-d2):ℕ):ℚ)<=((Mg-2*(wY-1)-d2*wY:ℕ):ℚ):=by
    exact_mod_cast BHX
   rw[Nat.cast_sum,Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_mul,
    Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at hQ
   have heq:((Mg:ℚ)/(wY:ℚ)-2-(d2:ℚ))*(wY:ℚ)+2=
     (Mg:ℚ)-2*((wY:ℚ)-1)-(d2:ℚ)*(wY:ℚ):=by linear_combination div_mul_cancel₀ (Mg:ℚ) BMh.ne'
   linarith only[hQ,heq]
  have Fl4:1<=c.d1/\2<=c.d2 ->
    (∑ i:Idx,(ug0 c.d1 (2*k i-1) c.d2 (2*k i-2):ℚ))<=
     ((c.d2:ℚ)*((Mg:ℚ)/(wY:ℚ)-1)+(c.d1:ℚ)*((Mg:ℚ)/(wY:ℚ)-2) -
      (c.d1:ℚ)*(c.d2:ℚ))*(wY:ℚ)+((c.d2:ℚ)+2*(c.d1:ℚ)):=by
   rw[APH,AP0];intro _
   have MT:IsUnit (g.map ι):=by
    have I8J:(g.map ι).natDegree=0:=by
     rw[Polynomial.natDegree_map_eq_of_injective hι,K2,EMw]
    have hC:=Polynomial.eq_C_of_natDegree_eq_zero I8J
    have hc0:(g.map ι).coeff 0≠0:=fun h0=>
     ((Polynomial.map_ne_zero_iff hι).mpr BML) (by rw[hC,h0,map_zero])
    rw[hC];exact Polynomial.isUnit_C.mpr (IsUnit.mk0 _ hc0)
   have PR:IsRelPrime (f1.map ι) (f2.map ι):=by
    intro p hp1 hp2
    have h1:p∣h1.map ι:=by
     rw[Cil,Polynomial.map_mul] at hp1
     rcases MT with ⟨u,hu⟩;rw[<-hu] at hp1
     rcases hp1 with ⟨w,hw⟩
     exact ⟨(↑u⁻¹:Polynomial (RatFunc Fld))*w,by
      have:=congrArg ((↑u⁻¹:Polynomial (RatFunc Fld))*·) hw
      simp only[<-mul_assoc,Units.inv_mul,one_mul] at this
      rw[this];ring⟩
    have h2:p∣h2.map ι:=by
     rw[Cco,Polynomial.map_mul] at hp2
     rcases MT with ⟨u,hu⟩;rw[<-hu] at hp2
     rcases hp2 with ⟨w,hw⟩
     exact ⟨(↑u⁻¹:Polynomial (RatFunc Fld))*w,by
      have:=congrArg ((↑u⁻¹:Polynomial (RatFunc Fld))*·) hw
      simp only[<-mul_assoc,Units.inv_mul,one_mul] at this
      rw[this];ring⟩
    exact hrel_h h1 h2
   have Ed8:Polynomial.resultant f1 f2 d1 d2≠0:=
    u8Z f1 f2 A92 ByE PR
   have AuL:∀ i∈(Finset.univ:Finset Idx),
     (X-C (BinaryIRSProfile.domain i))^ug0 d1 (2*k i-1) d2 (2*k i-2)∣
      Polynomial.resultant f1 f2 d1 d2:=fun i _=>
    Ln (BinaryIRSProfile.domain i) (y i) f1 f2 d1 (2*k i-1) d2 (2*k i-2)
     (K3 i).1 (K3 i).2 le_rfl le_rfl
   have FHw:=urX wY (Mg-(wY-1)) (Mg-2*(wY-1)) d1 d2 f1 f2
    (by omega) (by omega) le_rfl le_rfl
   have BHX:=(uxL BinaryIRSProfile.domain Finset.univ _ Ed8 _ AuL).trans FHw
   have hQ:((∑ i:Idx,ug0 d1 (2*k i-1) d2 (2*k i-2):ℕ):ℚ)<=
     ((d2*(Mg-(wY-1))+d1*(Mg-2*(wY-1))-d1*d2*wY:ℕ):ℚ):=by
    exact_mod_cast BHX
   rw[Nat.cast_sum] at hQ
   have FGs:d1*d2*wY<=d2*(Mg-(wY-1))+d1*(Mg-2*(wY-1)):=
    calc
     d1*d2*wY=d2*(d1*wY):=by ring
     _<=d2*(Mg-(wY-1)):=Nat.mul_le_mul_left d2 (by omega)
     _<=_:=Nat.le_add_right _ _
   rw[Nat.cast_sub FGs,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,
    Nat.cast_sub (by omega:wY-1<=Mg),Nat.cast_sub (by omega:2*(wY-1)<=Mg),Nat.cast_mul,
    Nat.cast_sub (by omega:1<=wY),Nat.cast_one,show ((2:ℕ):ℚ)=2 by norm_num] at hQ
   have heq:((d2:ℚ)*((Mg:ℚ)/(wY:ℚ)-1)+(d1:ℚ)*((Mg:ℚ)/(wY:ℚ)-2) -
     (d1:ℚ)*(d2:ℚ))*(wY:ℚ)+((d2:ℚ)+2*(d1:ℚ))=
     (d2:ℚ)*((Mg:ℚ)-((wY:ℚ)-1))+(d1:ℚ)*((Mg:ℚ)-2*((wY:ℚ)-1)) -
      (d1:ℚ)*(d2:ℚ)*(wY:ℚ):=by linear_combination ((d2:ℚ)+(d1:ℚ))*div_mul_cancel₀ (Mg:ℚ) BMh.ne'
   linarith only[hQ,heq]
  by_cases recover:uje.HTr c=true
  .exact Or.inr (uje.S1s c Mg d1 d2 k Az recover APH A0O Av9 hAz EHR FFe)
  have AM9:ukI.G1D c=true:=by
   have LL:=Bool.eq_false_iff.mpr recover
   simpa only [uls,LL,Bool.false_or] using hc_entry
  have ⟨hm0,hsurp_fn⟩:=ukI.RoZ c AM9 ((Mg:ℚ)/(wY:ℚ)) A0O Av9 Az hAz k
   EHR IiU FFe N5 Fl4
  have BF6:0<c.m:=Nat.pos_of_ne_zero hm0
  have ⟨A5i,Abb⟩:=hsurp_fn BF6
  have DQV:2<=c.s/\0<c.AGM/\0<c.Agy/\0<c.AYm:=by
   unfold ukI.G1D at AM9
   have BZW:(c.m !=0)=true:=bne_iff_ne.mpr hm0
   by_contra Ar4
   push Not at Ar4
   have A01:(c.ANo==0 || c.AGM==0)=true \/
     (c.m !=0 && (c.s<2 || c.vx==0 || c.Agy==0 || c.AYm==0))=true:=by
    rcases lt_or_ge c.s 2 with hs | hs
    .exact Or.inr (by simp[BZW,hs])
    .rcases Nat.eq_zero_or_pos c.AGM with hd | hd
     .exact Or.inl (by simp[hd])
     .rcases Nat.eq_zero_or_pos c.Agy with hdn | hdn
      .exact Or.inr (by simp[BZW,hdn])
      .rcases Nat.eq_zero_or_pos c.AYm with hdd | hdd
       .exact Or.inr (by simp[BZW,hdd])
       .exfalso;have:=Ar4 hs hd hdn;omega
   rcases A01 with hf | hf
   .simp[hf] at AM9
   .split_ifs at AM9<;>simp_all
  exact Or.inl ⟨c.m,c.s,c.AIs,c.AGM,c.Agy,c.AYm,BF6,DQV.1,
   DQV.2.1,DQV.2.2.1,DQV.2.2.2,Av9,A5i,Abb⟩
 ·
  have LXO:2<=dg:=by omega
  have B9L:f0≠0:=by
   intro h0
   have LP:¬ IsUnit (g.map ι):=by
    intro hu;have:=Polynomial.natDegree_eq_zero_of_isUnit hu
    rw[Polynomial.natDegree_map_eq_of_injective hι,K2] at this;omega
   exact LP (FFc (g.map ι) (by rw[h0,Polynomial.map_zero];exact dvd_zero _)
    ⟨h1.map ι,by rw[Cil,Polynomial.map_mul]⟩
    ⟨h2.map ι,by rw[Cco,Polynomial.map_mul]⟩)
  set AGg:ℕ:=max d0 (max (d2+2) (d1+1))
  have Mc:AGg=max (d2+2) (d1+1) \/
    (max (d2+2) (d1+1)<AGg/\AGg<=24/\AGg % 2=0):=by
   by_cases hle:d0<=max (d2+2) (d1+1)
   .exact Or.inl (Nat.max_eq_right hle)
   .right
    have heq:AGg=d0:=Nat.max_eq_left (by omega)
    change d0<=d1+1\/d0 % 2=0 at hd0_par
    have Rf:d0 % 2=0:=hd0_par.resolve_left (by omega)
    have Ill:d0*1048575<=Mg:=(K4 f0 B9L).trans EzW
    exact ⟨by omega,by omega,by omega⟩
  have PL:((AGg*wY-2:ℕ):ℚ)/(wY:ℚ)<=(Mg:ℚ)/(wY:ℚ):=by
   apply div_le_div_of_nonneg_right _ BMh.le
   have h1:(d2+2)*wY-2<=Mg:=by change (d2+2)*1048575-2<=Mg;omega
   have h2:(d1+1)*wY-2<=Mg:=by change (d1+1)*1048575-2<=Mg;omega
   have h0:d0*wY-2<=Mg:=by
    have h:=(K4 f0 B9L).trans EzW;change d0*wY<=Mg at h;omega
   have h3:AGg*wY-2<=Mg:=by
    rcases le_total d0 (max (d2+2) (d1+1)) with hle | hle
    .rw[show AGg=max (d2+2) (d1+1) from Nat.max_eq_right hle]
     rcases le_total (d2+2) (d1+1) with h' | h'
     .rw[Nat.max_eq_right h'];exact h2
     .rw[Nat.max_eq_left h'];exact h1
    .rw[show AGg=d0 from Nat.max_eq_left hle];exact h0
   exact_mod_cast h3
  set W_g:ℕ:=Arr wY g
  set AXa:ℚ:=(W_g:ℚ)/(wY:ℚ)
  have Nr:g.eval P≠0:=by
   intro h0;apply GU6;rw[Cil,Polynomial.eval_mul,h0,zero_mul]
  have N2:h1.eval P≠0:=by
   intro h0;apply GU6;rw[Cil,Polynomial.eval_mul,h0,mul_zero]
  have N4:h2.eval P≠0:=by
   intro h0;apply Ls;rw[Cco,Polynomial.eval_mul,h0,mul_zero]
  have Qn:Arr wY f1=W_g+Arr wY h1:=by
   rw[Cil];exact GA3 wY BML D1y
  have Qv:Arr wY f2=W_g+Arr wY h2:=by
   rw[Cco];exact GA3 wY BML C6o
  have K5:dg*wY<=W_g:=by rw[<-K2];exact K4 g BML
  have N9:(d1-dg)*wY<=Arr wY h1:=by
   rw[show d1-dg=h1.natDegree by omega];exact K4 h1 D1y
  have NL:(d2-dg)*wY<=Arr wY h2:=by
   rw[show d2-dg=h2.natDegree by omega];exact K4 h2 C6o
  have Q8:(d1-dg)*1048575<=Arr wY h1:=N9
  have Q9:(d2-dg)*1048575<=Arr wY h2:=NL
  have A5g:(dg:ℚ)<=AXa:=by
   dsimp[AXa];rw[le_div_iff₀ BMh];exact_mod_cast K5
  have A91:AXa<=max (dg:ℚ) ((Mg:ℚ)/(wY:ℚ) -
    ((max (2+(d2-dg)) (1+(d1-dg)):ℕ):ℚ)+2/(wY:ℚ)):=by
   refine le_max_of_le_right ?_
   have h1:W_g+(2+(d2-dg))*wY<=Mg+2:=by
    change W_g+(2+(d2-dg))*1048575<=Mg+2;omega
   have h2:W_g+(1+(d1-dg))*wY<=Mg+2:=by
    change W_g+(1+(d1-dg))*1048575<=Mg+2;omega
   have h3:W_g+max (2+(d2-dg)) (1+(d1-dg))*wY<=Mg+2:=by
    rcases le_total (2+(d2-dg)) (1+(d1-dg)) with hle | hle
    .rw[Nat.max_eq_right hle];exact h2
    .rw[Nat.max_eq_left hle];exact h1
   have hQ:(W_g:ℚ)+((max (2+(d2-dg)) (1+(d1-dg)):ℕ):ℚ)*(wY:ℚ)<=(Mg:ℚ)+2:=by
    exact_mod_cast h3
   dsimp[AXa]
   have heq:(Mg:ℚ)/(wY:ℚ)-((max (2+(d2-dg)) (1+(d1-dg)):ℕ):ℚ)+2/(wY:ℚ)=
     ((Mg:ℚ)+2-((max (2+(d2-dg)) (1+(d1-dg)):ℕ):ℚ)*(wY:ℚ))/(wY:ℚ):=by
    rw[sub_div,add_div,mul_div_cancel_right₀ _ BMh.ne'];ring
   rw[heq];exact div_le_div_of_nonneg_right (by linarith only[hQ]) BMh.le
  set rr:Idx->ℕ:=fun i=>min (2*k i) (BIh (BinaryIRSProfile.domain i) (y i) g)
  have A93:∀ i,rr i<=2*k i:=fun i=>Nat.min_le_left _ _
  have MM:∀ i,BR8 (BinaryIRSProfile.domain i) (y i) g (rr i):=fun i=>
   Lg (Nat.min_le_right _ _) (um7 _ _ g)
  have LC:∀ i,BR8 (BinaryIRSProfile.domain i) (y i) h1 (2*k i-1-rr i):=fun i=>by
   have hmul:=GSr (BinaryIRSProfile.domain i) (y i) BML D1y
   rw[<-Cil] at hmul
   have hge:=G2U (BinaryIRSProfile.domain i) (y i) A92 (K3 i).1
   exact Lg (by dsimp[rr];omega) (um7 _ _ h1)
  have LI:∀ i,BR8 (BinaryIRSProfile.domain i) (y i) h2 (2*k i-2-rr i):=fun i=>by
   have hmul:=GSr (BinaryIRSProfile.domain i) (y i) BML C6o
   rw[<-Cco] at hmul
   have hge:=G2U (BinaryIRSProfile.domain i) (y i) ByE (K3 i).2
   exact Lg (by dsimp[rr];omega) (um7 _ _ h2)
  have A6X:(∑ i∈Az,(rr i:ℚ))<=AXa*(wY:ℚ):=by
   have BHX:=u8v BinaryIRSProfile.domain Az wY W_g g P rr Azg le_rfl Nr
    (fun i hi=>by rw[BSG i hi];exact MM i)
   have hQ:((∑ i∈Az,rr i:ℕ):ℚ)<=(W_g:ℚ):=by exact_mod_cast BHX
   rw[Nat.cast_sum] at hQ;dsimp[AXa];rw[div_mul_cancel₀ _ BMh.ne'];exact hQ
  have A9y:(∑ i∈Az,((2*k i-1-rr i:ℕ):ℚ))<=((Mg:ℚ)/(wY:ℚ)-1-AXa)*(wY:ℚ)+1:=by
   have BHX:=u8v BinaryIRSProfile.domain Az wY (Mg-(wY-1)-W_g) h1 P
    (fun i=>2*k i-1-rr i) Azg (by omega) N2
    (fun i hi=>by rw[BSG i hi];exact LC i)
   have hQ:((∑ i∈Az,(2*k i-1-rr i):ℕ):ℚ)<=((Mg-(wY-1)-W_g:ℕ):ℚ):=by exact_mod_cast BHX
   rw[Nat.cast_sum,Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one] at hQ
   dsimp[AXa]
   have heq:((Mg:ℚ)/(wY:ℚ)-1-(W_g:ℚ)/(wY:ℚ))*(wY:ℚ)+1=
     (Mg:ℚ)-((wY:ℚ)-1)-(W_g:ℚ):=by linear_combination div_mul_cancel₀ (Mg:ℚ) BMh.ne'-div_mul_cancel₀ (W_g:ℚ) BMh.ne'
   linarith only[hQ,heq]
  have A9z:(∑ i∈Az,((2*k i-2-rr i:ℕ):ℚ))<=((Mg:ℚ)/(wY:ℚ)-2-AXa)*(wY:ℚ)+2:=by
   have BHX:=u8v BinaryIRSProfile.domain Az wY (Mg-2*(wY-1)-W_g) h2 P
    (fun i=>2*k i-2-rr i) Azg (by omega) N4
    (fun i hi=>by rw[BSG i hi];exact LI i)
   have hQ:((∑ i∈Az,(2*k i-2-rr i):ℕ):ℚ)<=((Mg-2*(wY-1)-W_g:ℕ):ℚ):=by exact_mod_cast BHX
   rw[Nat.cast_sum,Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_mul,
    Nat.cast_sub (by omega),Nat.cast_ofNat,Nat.cast_one] at hQ
   dsimp[AXa]
   have heq:((Mg:ℚ)/(wY:ℚ)-2-(W_g:ℚ)/(wY:ℚ))*(wY:ℚ)+2=
     (Mg:ℚ)-2*((wY:ℚ)-1)-(W_g:ℚ):=by linear_combination div_mul_cancel₀ (Mg:ℚ) BMh.ne'-div_mul_cancel₀ (W_g:ℚ) BMh.ne'
   linarith only[hQ,heq]
  have BBp:(∑ i:Idx,((ul8.charge d2 dg d1 (rr i)):ℚ))<=(AXa-(dg:ℚ))*(wY:ℚ):=by
   have BHX:(∑ i:Idx,ul8.charge d2 dg d1 (rr i))<=W_g-dg*wY:=by
    by_cases shape:d2=8/\dg=8/\d1=9
    .have GcL:h2.natDegree=0:=by have:=shape.1;have:=shape.2.1;omega
     have even:=(Mpk EG3 Ciy D1y C6o EI3 Fr4 hrel_h FGl).1 GcL
     have RA:=ul8.SN2 wY BinaryIRSProfile.domain y k qX ARe Da7 Ciy even
     change (∑ i:Idx,max (rr i-g.natDegree) (rr i%2))<=W_g-g.natDegree*wY at RA
     rw[K2] at RA
     simpa only [ul8.charge,if_pos shape] using RA
    .have RA:=L5 g BML W_g le_rfl rr MM
     rw[K2] at RA
     simpa only [ul8.charge,if_neg shape] using RA
   have hQ:((∑ i:Idx,(ul8.charge d2 dg d1 (rr i)):ℕ):ℚ)<=((W_g-dg*wY:ℕ):ℚ):=by exact_mod_cast BHX
   rw[Nat.cast_sum,Nat.cast_sub K5,Nat.cast_mul] at hQ
   dsimp[AXa];have heq:((W_g:ℚ)/(wY:ℚ)-(dg:ℚ))*(wY:ℚ)=(W_g:ℚ)-(dg:ℚ)*(wY:ℚ):=by
    linear_combination div_mul_cancel₀ (W_g:ℚ) BMh.ne'
   linarith only[hQ,heq]
  have BBn:(∑ i:Idx,((2*k i-1-rr i-(d1-dg):ℕ):ℚ))<=
    ((Mg:ℚ)/(wY:ℚ)-1-AXa-((d1-dg:ℕ):ℚ))*(wY:ℚ)+1:=by
   have BHX:=L5 h1 D1y (Mg-(wY-1)-W_g) (by omega) (fun i=>2*k i-1-rr i) LC
   rw[show h1.natDegree=d1-dg by omega] at BHX
   have hQ:((∑ i:Idx,(2*k i-1-rr i-(d1-dg)):ℕ):ℚ)<=
     ((Mg-(wY-1)-W_g-(d1-dg)*wY:ℕ):ℚ):=by exact_mod_cast BHX
   rw[Nat.cast_sum,Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_sub (by omega),
    Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_one] at hQ
   dsimp[AXa]
   have heq:((Mg:ℚ)/(wY:ℚ)-1-(W_g:ℚ)/(wY:ℚ)-((d1-dg:ℕ):ℚ))*(wY:ℚ)+1=
     (Mg:ℚ)-((wY:ℚ)-1)-(W_g:ℚ)-((d1-dg:ℕ):ℚ)*(wY:ℚ):=by
    linear_combination div_mul_cancel₀ (Mg:ℚ) BMh.ne'-div_mul_cancel₀ (W_g:ℚ) BMh.ne'
   linarith only[hQ,heq]
  have BBo:(∑ i:Idx,((2*k i-2-rr i-(d2-dg):ℕ):ℚ))<=
    ((Mg:ℚ)/(wY:ℚ)-2-AXa-((d2-dg:ℕ):ℚ))*(wY:ℚ)+2:=by
   have BHX:=L5 h2 C6o (Mg-2*(wY-1)-W_g) (by omega) (fun i=>2*k i-2-rr i) LI
   rw[show h2.natDegree=d2-dg by omega] at BHX
   have hQ:((∑ i:Idx,(2*k i-2-rr i-(d2-dg)):ℕ):ℚ)<=
     ((Mg-2*(wY-1)-W_g-(d2-dg)*wY:ℕ):ℚ):=by exact_mod_cast BHX
   rw[Nat.cast_sum,Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_sub (by omega),
    Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at hQ
   dsimp[AXa]
   have heq:((Mg:ℚ)/(wY:ℚ)-2-(W_g:ℚ)/(wY:ℚ)-((d2-dg:ℕ):ℚ))*(wY:ℚ)+2=
     (Mg:ℚ)-2*((wY:ℚ)-1)-(W_g:ℚ)-((d2-dg:ℕ):ℚ)*(wY:ℚ):=by
    linear_combination div_mul_cancel₀ (Mg:ℚ) BMh.ne'-div_mul_cancel₀ (W_g:ℚ) BMh.ne'
   linarith only[hQ,heq]
  have On:1<=d1-dg/\2<=d2-dg ->
    (∑ i:Idx,(ug0 (d1-dg) (2*k i-1-rr i) (d2-dg) (2*k i-2-rr i):ℚ))<=
     (((d2-dg:ℕ):ℚ)*((Mg:ℚ)/(wY:ℚ)-1-AXa)+
      ((d1-dg:ℕ):ℚ)*((Mg:ℚ)/(wY:ℚ)-2-AXa) -
      ((d1-dg:ℕ):ℚ)*((d2-dg:ℕ):ℚ))*(wY:ℚ)+
      (((d2-dg:ℕ):ℚ)+2*((d1-dg:ℕ):ℚ)):=by
   intro _
   have Ed8:Polynomial.resultant h1 h2 (d1-dg) (d2-dg)≠0:=by
    rw[show d1-dg=h1.natDegree by omega,show d2-dg=h2.natDegree by omega]
    exact u8Z h1 h2 D1y C6o hrel_h
   have AuL:∀ i∈(Finset.univ:Finset Idx),
     (X-C (BinaryIRSProfile.domain i)) ^
      ug0 (d1-dg) (2*k i-1-rr i) (d2-dg) (2*k i-2-rr i)∣
      Polynomial.resultant h1 h2 (d1-dg) (d2-dg):=fun i _=>
    Ln (BinaryIRSProfile.domain i) (y i) h1 h2
     (d1-dg) (2*k i-1-rr i) (d2-dg) (2*k i-2-rr i)
     (LC i) (LI i) (by omega) (by omega)
   have FHw:=urX wY (Mg-(wY-1)-W_g) (Mg-2*(wY-1)-W_g)
    (d1-dg) (d2-dg) h1 h2 (by omega) (by omega) (by omega) (by omega)
   have BHX:=(uxL BinaryIRSProfile.domain Finset.univ _ Ed8 _ AuL).trans FHw
   have hQ:((∑ i:Idx,ug0 (d1-dg) (2*k i-1-rr i) (d2-dg) (2*k i-2-rr i):ℕ):ℚ)<=
     (((d2-dg)*(Mg-(wY-1)-W_g)+(d1-dg)*(Mg-2*(wY-1)-W_g) -
      (d1-dg)*(d2-dg)*wY:ℕ):ℚ):=by exact_mod_cast BHX
   rw[Nat.cast_sum] at hQ
   have FGs:(d1-dg)*(d2-dg)*wY<=
     (d2-dg)*(Mg-(wY-1)-W_g)+(d1-dg)*(Mg-2*(wY-1)-W_g):=
    calc
     (d1-dg)*(d2-dg)*wY=(d2-dg)*((d1-dg)*wY):=by ring
     _<=(d2-dg)*(Mg-(wY-1)-W_g):=Nat.mul_le_mul_left _ (by omega)
     _<=_:=Nat.le_add_right _ _
   rw[Nat.cast_sub FGs,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,
    Nat.cast_sub (by omega:W_g<=Mg-(wY-1)),Nat.cast_sub (by omega:wY-1<=Mg),
    Nat.cast_sub (by omega:W_g<=Mg-2*(wY-1)),Nat.cast_sub (by omega:2*(wY-1)<=Mg),
    Nat.cast_mul,Nat.cast_sub (by omega:1<=wY),Nat.cast_one,show ((2:ℕ):ℚ)=2 by norm_num] at hQ
   dsimp[AXa]
   have heq:(((d2-dg:ℕ):ℚ)*((Mg:ℚ)/(wY:ℚ)-1-(W_g:ℚ)/(wY:ℚ))+
     ((d1-dg:ℕ):ℚ)*((Mg:ℚ)/(wY:ℚ)-2-(W_g:ℚ)/(wY:ℚ)) -
     ((d1-dg:ℕ):ℚ)*((d2-dg:ℕ):ℚ))*(wY:ℚ)+
     (((d2-dg:ℕ):ℚ)+2*((d1-dg:ℕ):ℚ))=
     ((d2-dg:ℕ):ℚ)*((Mg:ℚ)-((wY:ℚ)-1)-(W_g:ℚ))+
     ((d1-dg:ℕ):ℚ)*((Mg:ℚ)-2*((wY:ℚ)-1)-(W_g:ℚ)) -
     ((d1-dg:ℕ):ℚ)*((d2-dg:ℕ):ℚ)*(wY:ℚ):=by
    linear_combination (((d2-dg:ℕ):ℚ)+((d1-dg:ℕ):ℚ))*(div_mul_cancel₀ (Mg:ℚ) BMh.ne'-div_mul_cancel₀ (W_g:ℚ) BMh.ne')
   linarith only[hQ,heq]
  have M5:∀ (mode:ℕ),mode=0\/mode=1 ->
    (∑ i:Idx,(uja mode dg AGg (k i) (rr i):ℚ))<=
     ((dg:ℚ)*((Mg:ℚ)/(wY:ℚ)-(AGg:ℚ))+(AGg:ℚ)*AXa)*(wY:ℚ):=by
   intro mode IuR
   have N6:IsRelPrime (f0.map ι) (g.map ι):=fun p hp0 hpg=>
    FFc p hp0 (hpg.trans ⟨h1.map ι,by rw[Cil,Polynomial.map_mul]⟩)
     (hpg.trans ⟨h2.map ι,by rw[Cco,Polynomial.map_mul]⟩)
   set R:Polynomial Fld:=g.leadingCoeff^(AGg-d0)*Polynomial.resultant f0 g d0 dg
   have Ed8:R≠0:=mul_ne_zero (pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.mpr BML))
    (by rw[<-K2];exact u8Z f0 g B9L BML N6)
   have AuL:∀ i∈(Finset.univ:Finset Idx),
     (X-C (BinaryIRSProfile.domain i))^uja mode dg AGg (k i) (rr i)∣R:=by
    intro i _
    have Fr6:=S1v mode dg AGg (k i) (by omega)
     (Nat.min_le_right (2*k i) (BIh (BinaryIRSProfile.domain i) (y i) g))
    refine (pow_dvd_pow _ Fr6).trans ?_
    have IuJ:∀ j,j % 2=1->g.coeff j=0:=(u1w g).mp Gpz
    have ⟨hvk,hvp⟩:=SNl AsN (BinaryIRSProfile.domain i) (y i) WZ (Amv i)
     g BML IuJ (by change g∣f1;rw[Cil];exact dvd_mul_right _ _)
     (by change g∣f2;rw[Cco];exact dvd_mul_right _ _)
     AGg le_rfl
    rw[K2] at hvk hvp
    by_cases hk0:k i=0
    .simp[uja,hk0]
    .have F1q:(k i==0)=false:=beq_false_of_ne hk0
     rcases IuR with rfl | rfl
     .unfold uja;simp only[F1q,Bool.false_eq_true,↓reduceIte,
       show (0==3)=false by decide,show (0==1 || 0==2)=false by decide,FWn]
      exact hvk
     .unfold uja;simp only[F1q,Bool.false_eq_true,↓reduceIte,
       show (1==3)=false by decide,show (1==1 || 1==2)=true by decide,FWn]
      rcases le_total (uk7 AGg (4*k i+4) (dg/2) (BIh (BinaryIRSProfile.domain i) (y i) g) 2-2*dg)
        (((List.range (AGg+1)).map (fun d0'=>
         ug0 d0' (2*k i-2) dg (BIh (BinaryIRSProfile.domain i) (y i) g)+
          (AGg-d0')*(BIh (BinaryIRSProfile.domain i) (y i) g-dg))).foldl Nat.min
           (ug0 0 (2*k i-2) dg (BIh (BinaryIRSProfile.domain i) (y i) g)+
            AGg*(BIh (BinaryIRSProfile.domain i) (y i) g-dg))) with hle | hle
      .rw[Nat.max_eq_right hle]
       refine (pow_dvd_pow _ (MyM _ (List.range (AGg+1)) _ d0
        (List.mem_range.mpr (by omega)))).trans hvp
      .rw[Nat.max_eq_left hle];exact hvk
   have EXf:g.leadingCoeff.natDegree<=W_g-dg*wY:=by
    have hnz:=Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr BML)
    have hle:=(uoe wY W_g g).mp le_rfl dg _ (by rwa [<-K2]);omega
   have LJ8:=urX wY Mg W_g d0 dg f0 g EzW le_rfl le_rfl (le_of_eq K2)
   have FHw:R.natDegree+dg*AGg*wY<=dg*Mg+AGg*W_g:=by
    have h1:R.natDegree<=(AGg-d0)*g.leadingCoeff.natDegree+(Polynomial.resultant f0 g d0 dg).natDegree:=
     Polynomial.natDegree_mul_le.trans (Nat.add_le_add_right Polynomial.natDegree_pow_le _)
    have h2:(AGg-d0)*g.leadingCoeff.natDegree<=(AGg-d0)*(W_g-dg*wY):=
     Nat.mul_le_mul_left _ EXf
    have FHu:d0<=AGg:=le_max_left _ _
    have LRl:d0*dg*wY<=d0*W_g:=by
     rw[mul_assoc];exact Nat.mul_le_mul_left d0 K5
    have EZw:(AGg-d0)*(W_g-dg*wY)+(AGg-d0)*(dg*wY)=(AGg-d0)*W_g:=by
     rw[<-mul_add,Nat.sub_add_cancel K5]
    have GYl:(AGg-d0)*W_g+d0*W_g=AGg*W_g:=by
     rw[<-add_mul,Nat.sub_add_cancel FHu]
    have LXV:(AGg-d0)*(dg*wY)+d0*dg*wY=dg*AGg*wY:=by
     rw[mul_assoc d0,<-add_mul,Nat.sub_add_cancel FHu];ring
    omega
   have BHX:=uxL BinaryIRSProfile.domain Finset.univ R Ed8 _ AuL
   have hQ:((∑ i:Idx,uja mode dg AGg (k i) (rr i):ℕ):ℚ)+(dg:ℚ)*(AGg:ℚ)*(wY:ℚ)<=
     (dg:ℚ)*(Mg:ℚ)+(AGg:ℚ)*(W_g:ℚ):=by
    have Bko:(∑ i:Idx,uja mode dg AGg (k i) (rr i))+dg*AGg*wY<=dg*Mg+AGg*W_g:=by omega
    have L6:(((∑ i:Idx,uja mode dg AGg (k i) (rr i))+dg*AGg*wY:ℕ):ℚ)<=
      ((dg*Mg+AGg*W_g:ℕ):ℚ):=by exact_mod_cast Bko
    rw[Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul] at L6
    exact L6
   rw[Nat.cast_sum] at hQ
   dsimp[AXa]
   have heq:((dg:ℚ)*((Mg:ℚ)/(wY:ℚ)-(AGg:ℚ))+(AGg:ℚ)*((W_g:ℚ)/(wY:ℚ)))*(wY:ℚ)=
     (dg:ℚ)*(Mg:ℚ)+(AGg:ℚ)*(W_g:ℚ)-(dg:ℚ)*(AGg:ℚ)*(wY:ℚ):=by
    linear_combination (dg:ℚ)*div_mul_cancel₀ (Mg:ℚ) BMh.ne'+(AGg:ℚ)*div_mul_cancel₀ (W_g:ℚ) BMh.ne'
   linarith only[hQ,heq]
  have O2:(∀ j i,(ARe.coeff j).coeff i≠0→i % 2=0/\j % 2=0) ->
    AGg=11 ->
    (∑ i:Idx,(uja 3 dg 10 (k i) (rr i):ℚ))<=
     ((dg:ℚ)*((Mg:ℚ)/(wY:ℚ)-(10:ℚ))+(10:ℚ)*AXa)*(wY:ℚ):=by
   intro EqT hdStar11
   set A0:Nd Fld:=∑ j∈Finset.range (f0.natDegree/2+1),Polynomial.monomial j (f0.coeff (2*j))
   have ⟨EI1,hf0_sp⟩:=Q3 f0
   set A0exp:Nd Fld:=Polynomial.expand (Polynomial Fld) 2 A0
   have N8:2*A0.natDegree<=10:=by
    have hle:A0.natDegree<=f0.natDegree/2:=by
     rw[Polynomial.natDegree_le_iff_coeff_eq_zero];intro j hj
     rw[EI1];exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have QL:d0<=11:=by have:d0<=AGg:=le_max_left _ _;omega
    omega
   have O1g:A0exp.natDegree=2*A0.natDegree:=by
    dsimp[A0exp];rw[Polynomial.natDegree_expand,mul_comm]
   have Py:Arr wY A0exp<=Mg:=by
    rw[uoe];intro j i hnz
    dsimp[A0exp] at hnz
    rw[Polynomial.coeff_expand (by norm_num:0<2)] at hnz
    split_ifs at hnz with hj
    .rw[EI1,show 2*(j/2)=j by omega] at hnz
     exact (uoe wY Mg f0).mp EzW j i hnz
    .simp at hnz
   have Mo:ARe∣f0.derivative:=by
    rw[hf0_d,Cil];dsimp only[g]
    rw[mul_assoc,ubi.BK1]
    have P8:ubi.ABp ARe=0:=
     (Mwa ARe).mpr fun j i hi=>by
      by_contra hnz;have:=EqT j i hnz;omega
    rw[ubi.BK1,P8,zero_mul,zero_add]
    exact dvd_add ⟨ubi.ABp (C qX)*h1,by ring⟩ ⟨C qX*ubi.ABp h1,by ring⟩
   have Lx:IsRelPrime (A0exp.map ι) (g.map ι):=by
    intro p hpA hpg
    have hqU:IsUnit (C (ι qX):Polynomial (RatFunc Fld)):=
     Polynomial.isUnit_C.mpr (IsUnit.mk0 _ (fun h=>Da7 (hι (h.trans (map_zero ι).symm))))
    have Q1:p∣ARe.map ι:=by
     dsimp[g] at hpg;rw[Polynomial.map_mul,Polynomial.map_C] at hpg
     rcases hqU with ⟨u,hu⟩;rw[<-hu] at hpg
     rcases hpg with ⟨w,hw⟩
     exact ⟨(↑u⁻¹:Polynomial (RatFunc Fld))*w,by
      have:=congrArg ((↑u⁻¹:Polynomial (RatFunc Fld))*·) hw
      simp only[<-mul_assoc,Units.inv_mul,one_mul] at this
      rw[this];ring⟩
    have Po:p∣f0.map ι:=by
     rw[hf0_sp,Polynomial.map_add,Polynomial.map_mul]
     refine dvd_add hpA (dvd_mul_of_dvd_right (Q1.trans ?_) _)
     rcases Mo with ⟨w,hw⟩;exact ⟨w.map ι,by rw[hw,Polynomial.map_mul]⟩
    exact FFc p Po
     (hpg.trans ⟨h1.map ι,by rw[Cil,Polynomial.map_mul]⟩)
     (hpg.trans ⟨h2.map ι,by rw[Cco,Polynomial.map_mul]⟩)
   have P6:A0exp≠0:=by
    intro h0
    have LP:¬ IsUnit (g.map ι):=by
     intro hu;have:=Polynomial.natDegree_eq_zero_of_isUnit hu
     rw[Polynomial.natDegree_map_eq_of_injective hι,K2] at this;omega
    exact LP (Lx (by rw[h0,Polynomial.map_zero];exact dvd_zero _) dvd_rfl)
   set R:Polynomial Fld:=g.leadingCoeff^(10-A0exp.natDegree)*Polynomial.resultant A0exp g A0exp.natDegree dg
   have Ed8:R≠0:=mul_ne_zero (pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.mpr BML))
    (by rw[<-K2];exact u8Z A0exp g P6 BML Lx)
   have AuL:∀ i∈(Finset.univ:Finset Idx),
     (X-C (BinaryIRSProfile.domain i))^uja 3 dg 10 (k i) (rr i)∣R:=by
    intro i _
    refine (pow_dvd_pow _ (S1u dg 10 (k i) _)).trans ?_
    have AdN:=SNk AsN (BinaryIRSProfile.domain i) (y i) WZ (Amv i)
     qX ARe A0 Da7 Ciy EqT EI1
     (by change ARe∣f1;rw[Cil];dsimp only[g];exact ⟨C qX*h1,by ring⟩)
     (by change ARe∣f2;rw[Cco];dsimp only[g];exact ⟨C qX*h2,by ring⟩)
     10 (by decide) N8
     (by change d1<=10;have:d1+1<=AGg:=le_trans (le_max_right _ _) (le_max_right _ _);omega)
     (by change d2+2<=10;have:d2+2<=AGg:=le_trans (le_max_left _ _) (le_max_right _ _);omega)
    simpa only [g,dg,A0exp,K2] using AdN
   have EXf:g.leadingCoeff.natDegree<=W_g-dg*wY:=by
    have hnz:=Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr BML)
    have hle:=(uoe wY W_g g).mp le_rfl dg _ (by rwa [<-K2]);omega
   have LJ8:=urX wY Mg W_g A0exp.natDegree dg A0exp g Py le_rfl le_rfl (le_of_eq K2)
   have FHw:R.natDegree+dg*10*wY<=dg*Mg+10*W_g:=by
    have h1:R.natDegree<=(10-A0exp.natDegree)*g.leadingCoeff.natDegree+
      (Polynomial.resultant A0exp g A0exp.natDegree dg).natDegree:=
     Polynomial.natDegree_mul_le.trans (Nat.add_le_add_right Polynomial.natDegree_pow_le _)
    have h2:(10-A0exp.natDegree)*g.leadingCoeff.natDegree<=(10-A0exp.natDegree)*(W_g-dg*wY):=
     Nat.mul_le_mul_left _ EXf
    have M8:A0exp.natDegree<=10:=by omega
    have LRl:A0exp.natDegree*dg*wY<=A0exp.natDegree*W_g:=by
     rw[mul_assoc];exact Nat.mul_le_mul_left A0exp.natDegree K5
    have EZw:(10-A0exp.natDegree)*(W_g-dg*wY)+(10-A0exp.natDegree)*(dg*wY)=
      (10-A0exp.natDegree)*W_g:=by rw[<-mul_add,Nat.sub_add_cancel K5]
    have GYl:(10-A0exp.natDegree)*W_g+A0exp.natDegree*W_g=10*W_g:=by
     rw[<-add_mul,Nat.sub_add_cancel M8]
    have LXV:(10-A0exp.natDegree)*(dg*wY)+A0exp.natDegree*dg*wY=dg*10*wY:=by
     rw[mul_assoc A0exp.natDegree,<-add_mul,Nat.sub_add_cancel M8];ring
    omega
   have BHX:=uxL BinaryIRSProfile.domain Finset.univ R Ed8 _ AuL
   have Bko:(∑ i:Idx,uja 3 dg 10 (k i) (rr i))+dg*10*wY<=dg*Mg+10*W_g:=by omega
   have hQ:((∑ i:Idx,uja 3 dg 10 (k i) (rr i):ℕ):ℚ)+(dg:ℚ)*10*(wY:ℚ)<=
     (dg:ℚ)*(Mg:ℚ)+10*(W_g:ℚ):=by
    have L6:(((∑ i:Idx,uja 3 dg 10 (k i) (rr i))+dg*10*wY:ℕ):ℚ)<=
      ((dg*Mg+10*W_g:ℕ):ℚ):=by exact_mod_cast Bko
    rw[Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat] at L6
    exact L6
   rw[Nat.cast_sum] at hQ
   dsimp[AXa]
   have heq:((dg:ℚ)*((Mg:ℚ)/(wY:ℚ)-10)+10*((W_g:ℚ)/(wY:ℚ)))*(wY:ℚ)=
     (dg:ℚ)*(Mg:ℚ)+10*(W_g:ℚ)-(dg:ℚ)*10*(wY:ℚ):=by
    linear_combination (dg:ℚ)*div_mul_cancel₀ (Mg:ℚ) BMh.ne'+10*div_mul_cancel₀ (W_g:ℚ) BMh.ne'
   linarith only[hQ,heq]
  have L7:∀ c∈u6R,c.d2=d2->c.dg=dg->c.d1=d1->ujj c=true ->
    (c.AP8:ℚ)/(c.ANo:ℚ)<=(Mg:ℚ)/(wY:ℚ) ->
    (Mg:ℚ)/(wY:ℚ)<=(c.AIs:ℚ)/(c.AGM:ℚ) ->
    c.mode≠2 ->
    (c.APQ=true ->
     let ABL:ℕ:=if c.mode==3 then c.AGg-1 else c.AGg
     (∑ i:Idx,(uja c.mode c.dg ABL (k i) (rr i):ℚ))<=
      ((c.dg:ℚ)*((Mg:ℚ)/(wY:ℚ)-(ABL:ℚ))+(ABL:ℚ)*AXa)*(wY:ℚ)) ->
    (∃ (m s AIs AGM Agy AYm:ℕ),
     0<m/\2<=s/\0<AGM/\0<Agy/\0<AYm/\
     (Mg:ℚ)/(wY:ℚ)<=(AIs:ℚ)/(AGM:ℚ)/\
     (Agy:ℚ)/(AYm:ℚ)<
      ukI.BF0 2 m s ((Mg:ℚ)/(wY:ℚ))-(∑ i:Idx,A1f 2 m s (k i))/(N:ℚ)/\
     Cwu 2 m s AIs AGM Agy AYm 1=true)\/uje.HT3 Mg k Az:=by
   intro c hc_mem AP0 AFg APH hc_entry A0O Av9 hmode2 BAM
   by_cases recover:uje.HSp c=true
   .exact Or.inr (uje.Si6 c Mg d2 dg d1 k rr Az AXa recover
     AP0 AFg APH A0O Av9 A5g A91 A93 hAz A6X A9y A9z BBp BBn BBo BAM)
   .have AM9:ukI.G1E c=true:=by
     have LL:=Bool.eq_false_iff.mpr recover
     simpa only [ujj,LL,Bool.false_or] using hc_entry
    have ⟨hm0,hsurp_fn⟩:=ukI.Rno c AM9 ((Mg:ℚ)/(wY:ℚ)) AXa A0O Av9
     (by rw[AFg];exact A5g) (by rw[AP0,APH,AFg];exact A91)
     Az hAz k rr A93 A6X A9y A9z
     (by rw[AP0,AFg,APH];exact BBp) (by rw[APH,AFg];exact BBn)
     (by rw[AP0,AFg];exact BBo) (by rw[APH,AP0,AFg];exact On)
     BAM (fun h2=>absurd h2 hmode2)
    have BF6:0<c.m:=Nat.pos_of_ne_zero hm0
    have ⟨A5i,Abb⟩:=hsurp_fn BF6
    have DQV:2<=c.s/\0<c.AGM/\0<c.Agy/\0<c.AYm:=by
     unfold ukI.G1E at AM9
     have BZW:(c.m !=0)=true:=bne_iff_ne.mpr hm0
     by_contra Ar4;push Not at Ar4
     have A01:(c.ANo==0 || c.AGM==0 || c.dg==0 || c.dg>c.d1 || c.dg>c.d2)=true \/
       (c.m !=0 && (c.s<2 || c.vx==0 || c.Agy==0 || c.AYm==0))=true:=by
      rcases lt_or_ge c.s 2 with hs | hs
      .exact Or.inr (by simp[BZW,hs])
      .rcases Nat.eq_zero_or_pos c.AGM with hd | hd
       .exact Or.inl (by simp[hd])
       .rcases Nat.eq_zero_or_pos c.Agy with hdn | hdn
        .exact Or.inr (by simp[BZW,hdn])
        .rcases Nat.eq_zero_or_pos c.AYm with hdd | hdd
         .exact Or.inr (by simp[BZW,hdd])
         .exfalso;have:=Ar4 hs hd hdn;omega
     rcases A01 with hf | hf
     .simp[hf] at AM9
     .split_ifs at AM9<;>simp_all
    exact Or.inl ⟨c.m,c.s,c.AIs,c.AGM,c.Agy,c.AYm,BF6,DQV.1,
     DQV.2.1,DQV.2.2.1,DQV.2.2.2,Av9,A5i,Abb⟩
  rcases SCa d2 dg d1 AGg (by omega) Lo Foy LXO (by omega) HaB
    (by omega) FFd FnJ Mc ((Mg:ℚ)/(wY:ℚ)) PL ByD with
   ⟨c,hc_mem,AP0,AFg,APH,hc_entry,hmode_cases,A0O,Av9⟩
  rcases hmode_cases with ⟨hno,hm0⟩ | ⟨hhas,hcds,hm_cases⟩
  .exact L7 c hc_mem AP0 AFg APH hc_entry A0O Av9 (by omega) (fun h=>by rw[hno] at h;cases h)
  .rcases hm_cases with hm0 | hm1 | ⟨hd2_8,hdg_8,hd1_10,hds_11,hm3⟩
   .refine L7 c hc_mem AP0 AFg APH hc_entry A0O Av9 (by omega) (fun _=>?_)
    dsimp only;rw[hm0,hcds,AFg];simp only[show (0==3)=false by decide,Bool.false_eq_true,↓reduceIte]
    exact M5 0 (Or.inl rfl)
   .refine L7 c hc_mem AP0 AFg APH hc_entry A0O Av9 (by omega) (fun _=>?_)
    dsimp only;rw[hm1,hcds,AFg];simp only[show (1==3)=false by decide,Bool.false_eq_true,↓reduceIte]
    exact M5 1 (Or.inr rfl)
   .have GcL:h2.natDegree=0:=by omega
    have EqT:=(Mpk EG3 Ciy D1y C6o EI3 Fr4 hrel_h FGl).1 GcL
    refine L7 c hc_mem AP0 AFg APH hc_entry A0O Av9 (by omega) (fun _=>?_)
    dsimp only;rw[hm3,hcds,AFg,hds_11]
    simp only[beq_self_eq_true,↓reduceIte]
    exact O2 EqT hds_11
lemma MuI {B AXI:ℕ} (hB:B<=24) (hDZ:AXI<=195):
  max (AXI:ℚ) (urM.uhQ 1 B AXI)<=(4000000000000:ℚ):=by
 have MP:(B:ℚ)<=24:=by exact_mod_cast hB
 have hB0:(0:ℚ)<=(B:ℚ):=Nat.cast_nonneg B
 have Hru:(AXI:ℚ)<=195:=by exact_mod_cast hDZ
 have MN:(0:ℚ)<=(AXI:ℚ):=Nat.cast_nonneg AXI
 apply max_le
 .linarith
 .unfold urM.uhQ
  have FKW:B-(2*wY+1)=0:=by norm_num[wY];omega
  rw[FKW,Nat.cast_zero]
  have hmul:(B:ℚ)*(AXI:ℚ)<=24*195:=
   mul_le_mul MP Hru MN (by norm_num)
  norm_num[N,wY,A]
  ring_nf at hmul ⊢
  linarith [hmul,MP,MN]
theorem RWJ
  (Kc Kl:Idx->Fld) {Mg AXI:ℕ}
  (Mx:Mg<=20692293)
  (Dnv:AXI<=195)
  (WZ:UK wY Mg 2->Polynomial Fld)
  (Md:Irreducible (∑ e:UK wY Mg 2,cC (WZ e)*ucS e.1))
  (MZ:ADM (∑ e:UK wY Mg 2,cC (WZ e)*ucS e.1)=0)
  (ADE:Irreducible (AZy (∑ e:UK wY Mg 2,cC (WZ e)*ucS e.1)))
  (Bhf:(∑ e:UK wY Mg 2,cC (WZ e)*ucS e.1).natDegree=2)
  (A92:(∑ e:UK wY Mg 2,cC (WZ e)*ucS e.1).coeff 1≠0)
  (ByB:AAE wY (∑ e:UK wY Mg 2,cC (WZ e)*ucS e.1)=Mg)
  (CC3:wYZ 1 (∑ e:UK wY Mg 2,cC (WZ e)*ucS e.1)<=AXI)
  (S:Finset Fld) (P:Fld->Polynomial Fld) (Az:Fld->Finset Idx)
  (hP:∀ z∈S,(P z).natDegree<=wY)
  (A1m:∀ z∈S,ABm (ZG (∑ e:UK wY Mg 2,cC (WZ e)*ucS e.1) z) (P z)=0)
  (AeP:∀ z∈S,A<=(Az z).card)
  (AV1:∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=Kc i+z*Kl i)
  (Ar4:∀ z∈S,ufs Kc Kl (Az z)):
  (S.card:ℚ)<=9000000000000000000:=by
 classical
 have ByD:(Mg:ℚ)/(wY:ℚ)<=CeM:=by
  apply (div_le_iff₀ (by decide:(0:ℚ)<wY)).mpr
  have hw:(Mg:ℚ)<=20692293:=by exact_mod_cast Mx
  exact hw.trans (by norm_num[CeM,wY])
 let XB:Wa (Polynomial Fld):=∑ e:UK wY Mg 2,cC (WZ e)*ucS e.1
 have Bp2:XB≠0:=fun h0=>ADE.ne_zero (by change AZy XB=0;rw[h0,map_zero])
 have ByE:XB.coeff 2≠0:=by
  rw[<-Bhf,Polynomial.coeff_natDegree];exact Polynomial.leadingCoeff_ne_zero.mpr Bp2
 have ARc:2*(wY-1)<=Mg:=by
  have h1:=uxR (le_of_eq ByB) 2 ByE;omega
 have EeB:∀ k' j' i',(((XB.coeff k').coeff j').coeff i').natDegree<=AXI:=
  unG CC3
 let f0:=XB.coeff 0
 let f1:=XB.coeff 1
 let f2:=XB.coeff 2
 have L9:2*Mg<=51*wY:=by
  have hwQ:(0:ℚ)<(wY:ℚ):=by norm_num[wY]
  have DEj:(Mg:ℚ)/(wY:ℚ)<=51/2:=ByD.trans (by norm_num[CeM])
  have:=(div_le_div_iff₀ hwQ (by norm_num:(0:ℚ)<2)).mp DEj
  exact_mod_cast (show (2:ℚ)*(Mg:ℚ)<=51*(wY:ℚ) by linarith)
 have N1:f0.natDegree<=25:=by
  by_cases h0:f0=0
  .simp[h0]
  .have hw0:AiB wY f0<=Mg:=by
    simpa only [Nat.zero_mul,Nat.sub_zero] using u5x (le_of_eq ByB) 0
   have h1:=uu2 wY f0 h0
   have hwY:wY=1048575:=rfl
   rw[hwY] at hw0 h1 L9;omega
 have FFd:f1.natDegree<=24:=by
  have hw1:AiB wY f1+(wY-1)<=Mg:=by
   simpa only [one_mul] using uxR (le_of_eq ByB) 1 A92
  have h1:=uu2 wY f1 A92
  have hwY:wY=1048575:=rfl
  rw[hwY] at hw1 h1 L9;omega
 have Lq:f2.natDegree<=24:=by
  have hw2:AiB wY f2+2*(wY-1)<=Mg:=uxR (le_of_eq ByB) 2 ByE
  have h1:=uu2 wY f2 ByE
  have hwY:wY=1048575:=rfl
  rw[hwY] at hw2 h1 L9;omega
 obtain ⟨B9L,t,Ilt,hres_ne⟩:=SCb XB ADE Bhf A92 ByE N1
 let ht:Nd (Polynomial Fld):=f1+Polynomial.C (Polynomial.C (Polynomial.C t))*f2
 have Rd:ht.natDegree<=24:=by
  refine (Polynomial.natDegree_add_le _ _).trans (max_le FFd ?_)
  exact (Polynomial.natDegree_C_mul_le _ _).trans Lq
 have Lw:∀ j a,((ht.coeff j).coeff a).natDegree<=AXI:=by
  intro j a
  dsimp only[ht]
  rw[Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_add,Polynomial.coeff_C_mul]
  refine (Polynomial.natDegree_add_le _ _).trans (max_le (EeB 1 j a) ?_)
  exact (Polynomial.natDegree_C_mul_le _ _).trans (EeB 2 j a)
 let R:Polynomial (Polynomial Fld):=Polynomial.resultant f0 ht f0.natDegree ht.natDegree
 let K8:=S.filter fun z=>triEval f1 z (P z)=0
 let K9:=S.filter fun z=>triEval f2 z (P z)=0
 let K6:=S.filter fun z=>¬ (uep f0 z≠0/\(uep f0 z).natDegree=f0.natDegree)
 let K7:=S.filter fun z=>¬ (uep ht z≠0/\(uep ht z).natDegree=ht.natDegree)
 let Kj:=S.filter fun z=>R.map (Polynomial.evalRingHom z)=0
 let CL4:=S.filter fun z=>
  triEval f1 z (P z)≠0/\triEval f2 z (P z)≠0/\
  (uep f0 z≠0/\(uep f0 z).natDegree=f0.natDegree)/\
  (uep ht z≠0/\(uep ht z).natDegree=ht.natDegree)/\
  R.map (Polynomial.evalRingHom z)≠0
 have GWh:∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=Kc i+z^1*Kl i:=fun z hz i hi=>by
  simpa only [pow_one] using (AV1 z hz i).mp hi
 have Q6:(K8.card:ℚ)<=(4000000000000:ℚ):=
  (urM.un4 Kc Kl 1 le_rfl f1 24 AXI A92 FFd (fun j a=>EeB 1 j a)
   K8 P Az (fun z hz=>hP z (Finset.mem_filter.mp hz).1) (fun z hz=>(Finset.mem_filter.mp hz).2)
   (fun z hz=>AeP z (Finset.mem_filter.mp hz).1) (fun z hz=>GWh z (Finset.mem_filter.mp hz).1)
   (fun z hz=>Ar4 z (Finset.mem_filter.mp hz).1)).trans (MuI le_rfl Dnv)
 have Q7:(K9.card:ℚ)<=(4000000000000:ℚ):=
  (urM.un4 Kc Kl 1 le_rfl f2 24 AXI ByE Lq (fun j a=>EeB 2 j a)
   K9 P Az (fun z hz=>hP z (Finset.mem_filter.mp hz).1) (fun z hz=>(Finset.mem_filter.mp hz).2)
   (fun z hz=>AeP z (Finset.mem_filter.mp hz).1) (fun z hz=>GWh z (Finset.mem_filter.mp hz).1)
   (fun z hz=>Ar4 z (Finset.mem_filter.mp hz).1)).trans (MuI le_rfl Dnv)
 have Mp:K6.card<=AXI:=u3t f0 B9L (fun j a=>EeB 0 j a) S
 have Mr:K7.card<=AXI:=u3t ht Ilt Lw S
 have N0:Kj.card<=49*AXI:=
  (uqg R hres_ne
   (udD.uvk f0 ht f0.natDegree ht.natDegree AXI (fun j a=>EeB 0 j a) Lw) S).trans
   (Nat.mul_le_mul_right AXI (by omega))
 have Iew:S.card<=CL4.card+K8.card+K9.card+K6.card+K7.card+Kj.card:=by
  have AQ2:S ⊆ CL4 ∪ (K8 ∪ (K9 ∪ (K6 ∪ (K7 ∪ Kj)))):=by
   intro z hz;simp only[Finset.mem_union,CL4,K8,K9,K6,K7,Kj,Finset.mem_filter]
   by_cases h1:triEval f1 z (P z)=0
   .exact Or.inr (Or.inl ⟨hz,h1⟩)
   .by_cases h2:triEval f2 z (P z)=0
    .exact Or.inr (Or.inr (Or.inl ⟨hz,h2⟩))
    .by_cases h3:uep f0 z≠0/\(uep f0 z).natDegree=f0.natDegree
     .by_cases h4:uep ht z≠0/\(uep ht z).natDegree=ht.natDegree
      .by_cases h5:R.map (Polynomial.evalRingHom z)=0
       .exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hz,h5⟩))))
       .exact Or.inl ⟨hz,h1,h2,h3,h4,h5⟩
      .exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hz,h4⟩))))
     .exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hz,h3⟩)))
  have hle:=(Finset.card_le_card AQ2).trans ((Finset.card_union_le _ _).trans
   (Nat.add_le_add_left ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left ((Finset.card_union_le _ _).trans
     (Nat.add_le_add_left ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (Finset.card_union_le _ _) _)) _)) _)) _))
  omega
 let Loc (i:Idx):AHu (Polynomial Fld):=
  ∑ e:UK wY Mg 2,YS (WZ e)*udF (Polynomial.C (BinaryIRSProfile.domain i)) (Tg Kc Kl 1 i) e.1
 have Cxm:∀ i:Idx,Loc i≠0:=fun i=>
  u4m (Polynomial.C (BinaryIRSProfile.domain i)) (Tg Kc Kl 1 i) WZ Bp2
 let k:Idx->ℕ:=fun i=>C57 (Loc i)
 have Bxx:∀ i:Idx,AHM (Loc i) (k i)/\(∀ m,k i<m ->∃ p q,p+q=k i/\AVm (Loc i) p q≠0):=
  fun i=>⟨u5r (Cxm i),fun _ _=>uyc (Cxm i)⟩
 have L8:(CL4.card:ℚ)<=(EV6 2:ℚ):=by
  by_cases DeR:CL4.Nonempty
  .obtain ⟨z0,hz0⟩:=DeR
   obtain ⟨Ezd,hf1P,hf2P,⟨hf0z_ne,hd0z⟩,⟨hhtz_ne,hdhz⟩,hRz_ne⟩:=Finset.mem_filter.mp hz0
   have FRd:ZG XB z0=∑ e:UK wY Mg 2,cC ((WZ e).eval z0)*ucS e.1:=
    usp WZ z0
   have Hr0:(∑ e:UK wY Mg 2,cC ((WZ e).eval z0)*ucS e.1).coeff 0=uep f0 z0:=by
    rw[<-FRd];simp only[ZG,uep,Polynomial.coeff_map,Polynomial.coe_mapRingHom,f0]
   have EMx:(∑ e:UK wY Mg 2,cC ((WZ e).eval z0)*ucS e.1).coeff 1=uep f1 z0:=by
    rw[<-FRd];simp only[ZG,uep,Polynomial.coeff_map,Polynomial.coe_mapRingHom,f1]
   have LR:(∑ e:UK wY Mg 2,cC ((WZ e).eval z0)*ucS e.1).coeff 2=uep f2 z0:=by
    rw[<-FRd];simp only[ZG,uep,Polynomial.coeff_map,Polynomial.coe_mapRingHom,f2]
   have Nz:uep ht z0=uep f1 z0+Polynomial.C (Polynomial.C t)*uep f2 z0:=by
    unfold uep ht;simp[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C]
   have FFc:∀ p:Polynomial (RatFunc Fld),
     p∣(uep f0 z0).map (algebraMap (Polynomial Fld) (RatFunc Fld)) ->
     p∣(uep f1 z0).map (algebraMap (Polynomial Fld) (RatFunc Fld)) ->
     p∣(uep f2 z0).map (algebraMap (Polynomial Fld) (RatFunc Fld)) ->
     IsUnit p:=by
    intro p hp0 hp1 hp2
    let ι:Polynomial Fld→+*RatFunc Fld:=algebraMap (Polynomial Fld) (RatFunc Fld)
    have hι:Function.Injective ι:=IsFractionRing.injective (Polynomial Fld) (RatFunc Fld)
    have Pq:p∣(uep ht z0).map ι:=by
     rw[Nz,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C]
     exact dvd_add hp1 (dvd_mul_of_dvd_right hp2 _)
    have Pe:Polynomial.resultant (uep f0 z0) (uep ht z0)
      (uep f0 z0).natDegree (uep ht z0).natDegree≠0:=by
     rw[hd0z,hdhz]
     have hm:=Polynomial.resultant_map_map f0 ht f0.natDegree ht.natDegree
      (Polynomial.mapRingHom (Polynomial.evalRingHom z0))
     dsimp only[R] at hRz_ne
     rw[<-Polynomial.coe_mapRingHom,<-hm] at hRz_ne
     exact hRz_ne
    have FFi:Polynomial.resultant ((uep f0 z0).map ι) ((uep ht z0).map ι)
      ((uep f0 z0).map ι).natDegree ((uep ht z0).map ι).natDegree≠0:=by
     rw[Polynomial.natDegree_map_eq_of_injective hι,Polynomial.natDegree_map_eq_of_injective hι,
      Polynomial.resultant_map_map]
     exact fun h0=>Pe (hι (h0.trans (map_zero ι).symm))
    by_contra hnu
    apply FFi
    have FGm:(uep f0 z0).map ι≠0:=(Polynomial.map_ne_zero_iff hι).mpr hf0z_ne
    have IiV:(uep ht z0).map ι≠0:=(Polynomial.map_ne_zero_iff hι).mpr hhtz_ne
    have Bu4:p≠0:=fun h0=>FGm (zero_dvd_iff.mp (h0 ▸ hp0))
    have Eru:0<p.natDegree:=Nat.pos_of_ne_zero fun h0=>
     hnu (Polynomial.isUnit_iff_degree_eq_zero.mpr (by rw[Polynomial.degree_eq_natDegree Bu4,h0];rfl))
    rcases hp0 with ⟨a,ha⟩
    rcases Pq with ⟨b,hb⟩
    have Pn:a≠0:=fun h0=>FGm (by rw[ha,h0,mul_zero])
    have M9:b≠0:=fun h0=>IiV (by rw[hb,h0,mul_zero])
    have O0:Polynomial.resultant p p p.natDegree p.natDegree=0:=by
     have h0:=G4E (0:Polynomial (RatFunc Fld)) p 1 p.natDegree p.natDegree
      (by simp) (by simp) rfl
     rw[zero_add,one_mul] at h0;rw[h0]
     exact Matrix.det_eq_zero_of_column_eq_zero (Fin.natAdd p.natDegree ⟨0,Eru⟩)
      (fun _=>by simp only[Polynomial.sylvester,Matrix.of_apply,Fin.addCases_right];split_ifs<;>simp)
    rw[ha,hb,Polynomial.natDegree_mul Bu4 Pn,Polynomial.natDegree_mul Bu4 M9,
     Polynomial.resultant_mul_left p a (p*b) (p.natDegree+b.natDegree) (by rw[Polynomial.natDegree_mul Bu4 M9]),
     Polynomial.resultant_mul_right p p b p.natDegree le_rfl,O0,zero_mul,zero_mul]
   have P5:∀ i:Idx,AHM (∑ e:UK wY Mg 2,
     YS ((WZ e).eval z0)*udF (BinaryIRSProfile.domain i) (Kc i+z0*Kl i) e.1) (k i):=fun i=>by
    have h1:=u1H (BinaryIRSProfile.domain i) (Tg Kc Kl 1 i) WZ z0 (Bxx i).1
    simpa [udz] using h1
   have IiS:uep f1 z0≠0:=fun h0=>hf1P (by change (uep f1 z0).eval (P z0)=0;rw[h0,Polynomial.eval_zero])
   have Nn:uep f2 z0≠0:=fun h0=>hf2P (by change (uep f2 z0).eval (P z0)=0;rw[h0,Polynomial.eval_zero])
   rcases (M6B (fun e=>(WZ e).eval z0) (fun i=>Kc i+z0*Kl i) k
     P5 (P z0) (hP z0 Ezd) (Az z0) (AeP z0 Ezd) (fun i hi=>(AV1 z0 Ezd i).mp hi)
     (by rw[EMx];exact IiS) (by rw[LR];exact Nn)
     (by rw[EMx];exact hf1P) (by rw[LR];exact hf2P)
     ByD (by simpa only [Hr0,EMx,LR] using FFc)) with BmN | recovery
   .obtain ⟨m,s,cHiN,cHiD,δN,δD,hm,hs,Bu3,hδN,DIi,hcHi,A5i,Abb⟩:=BmN
    exact ukI.MuL Kc Kl Abb (Or.inl rfl) (by omega) hs hm
     Bu3 hδN DIi ARc hcHi WZ ADE Bhf ByB CC3 k
     (fun i=>⟨(Bxx i).1,(Bxx i).2 m⟩) A5i CL4 P Az
     (fun z hz=>hP z (Finset.mem_filter.mp hz).1) (fun z hz=>A1m z (Finset.mem_filter.mp hz).1)
     (fun z hz=>AeP z (Finset.mem_filter.mp hz).1)
     (fun z hz i=>by simpa only [pow_one] using AV1 z (Finset.mem_filter.mp hz).1 i)
     (fun z hz=>Ar4 z (Finset.mem_filter.mp hz).1) Dnv
   ·
    let model:up4.Model Kc Kl:={
     WF:=Mg,fc:=WZ,F:=XB,eq:=rfl,weight:=ByB,slope:=Bhf,
     invariant:=MZ,irreducible:=Md,BCh:=ADE,k:=k,
     ord:=fun i=>(Bxx i).1,
     ATb:=fun i=>uyc (Cxm i),lower:=ARc}
    have AAq:ucK.UT 1 XB<=197:=by
     apply (ucK.G1Z 1 XB).trans
     rw[Bhf,one_mul]
     exact Nat.add_le_add_right (CC3.trans Dnv) _
    have count {d2 dg d1 ds mode:ℕ} {l u:ℚ} (cov:uje.UO d2 dg d1 ds mode l u)
      (rr:Idx->ℕ) (g:ℚ)
      (lo:l<=(Mg:ℚ)/wY) (hi:(Mg:ℚ)/wY<=u) (gl:(dg:ℚ)<=g)
      (gu:g<=uje.top d2 dg d1 ((Mg:ℚ)/wY))
      (DJo:uje.Profile d2 dg d1 ds mode k rr (Az z0) ((Mg:ℚ)/wY) g):
      (CL4.card:ℚ)<=EV6 2:=by
     have N7:=uje.SNr cov model AAq rr (Az z0) g lo hi gl gu DJo
      CL4 P Az (fun z hz=>hP z (Finset.mem_filter.mp hz).1)
      (fun z hz=>AeP z (Finset.mem_filter.mp hz).1)
      (fun z hz i hi=>(AV1 z (Finset.mem_filter.mp hz).1 i).mp hi)
      (fun z hz=>A1m z (Finset.mem_filter.mp hz).1)
      (fun z hz=>(Finset.mem_filter.mp hz).2.1)
      (fun z hz=>Ar4 z (Finset.mem_filter.mp hz).1)
     exact N7.trans (by decide+kernel)
    rcases recovery with ⟨_,_,_,_,_,_,_,cov,rr,g,lo,hi,gl,gu,DJo⟩ | ⟨lo,hi⟩ | ⟨lo,hi,DJo⟩
    .exact count cov rr g lo hi gl gu DJo
    .exact (uje.win76.Or8 model AAq lo hi
      CL4 P Az (fun z hz=>hP z (Finset.mem_filter.mp hz).1)
      (fun z hz=>AeP z (Finset.mem_filter.mp hz).1)
      (fun z hz i hi=>(AV1 z (Finset.mem_filter.mp hz).1 i).mp hi)
      (fun z hz=>A1m z (Finset.mem_filter.mp hz).1)
      (fun z hz=>(Finset.mem_filter.mp hz).2.1)
      (fun z hz=>Ar4 z (Finset.mem_filter.mp hz).1)).trans (by decide+kernel)
    .exact (uje.u4h model AAq (Az z0) lo hi DJo
      CL4 P Az (fun z hz=>hP z (Finset.mem_filter.mp hz).1)
      (fun z hz=>AeP z (Finset.mem_filter.mp hz).1)
      (fun z hz i hi=>(AV1 z (Finset.mem_filter.mp hz).1 i).mp hi)
      (fun z hz=>A1m z (Finset.mem_filter.mp hz).1)
      (fun z hz=>(Finset.mem_filter.mp hz).2.1)
      (fun z hz=>Ar4 z (Finset.mem_filter.mp hz).1)).trans (by decide+kernel)
  .rw[Finset.not_nonempty_iff_eq_empty.mp DeR,Finset.card_empty,Nat.cast_zero];positivity
 have Re:(S.card:ℚ)<=(CL4.card:ℚ)+(K8.card:ℚ)+(K9.card:ℚ)+
   (K6.card:ℚ)+(K7.card:ℚ)+(Kj.card:ℚ):=by exact_mod_cast Iew
 have Rv:(K6.card:ℚ)<=195:=by exact_mod_cast (Mp.trans Dnv)
 have S0:(K7.card:ℚ)<=195:=by exact_mod_cast (Mr.trans Dnv)
 have S3:(Kj.card:ℚ)<=49*195:=by exact_mod_cast (N0.trans (Nat.mul_le_mul_left 49 Dnv))
 dsimp only[EV6] at L8;norm_num at L8
 have Q4:(CL4.card:ℚ)<=8999990000000000000:=by exact_mod_cast L8
 linarith
theorem DEA
  (Kc Kl:Idx->Fld) (F:Wa (Polynomial Fld))
  (ADE:Irreducible F) (hD:ADM F=0)
  (AOH:F.natDegree=2) (DeU:F.coeff 1≠0)
  (LRn:AAE wY F<=20692293) (Nt:wYZ 1 F<=195)
  (S:Finset Fld) (P:Fld->Polynomial Fld) (Az:Fld->Finset Idx)
  (hP:∀ z∈S,(P z).natDegree<=wY/\A<=(Az z).card/\ufs Kc Kl (Az z))
  (AV1:∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=Kc i+z*Kl i)
  (onF:∀ z∈S,ABm (ZG F z) (P z)=0):
  S.card<=9000000000000000000:=by
 let W:=AAE wY F
 obtain ⟨c,eq,_⟩:=
  (upr (wY:=wY) (W:=W) (s:=2) (by decide) F).mp
   ⟨hD,AOH.le,le_rfl⟩
 have hW:W<=20692293:=LRn
 have count:=RWJ (AXI:=195) Kc Kl hW le_rfl c (eq ▸ ADE) (eq ▸ hD)
  (eq ▸ uzn.u7W ADE (by omega)) (eq ▸ AOH)
  (eq ▸ DeU) (by rw[<-eq]) (eq ▸ Nt) S P Az
  (fun z hz=>(hP z hz).1) (eq ▸ onF)
  (fun z hz=>(hP z hz).2.1) AV1 (fun z hz=>(hP z hz).2.2)
 exact_mod_cast count
