import ProximityPrize.SubmissionBinaryLower.Binary6410PointSurplus
import ProximityPrize.SubmissionBinaryLower.NativeCompanionSite6432
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ukI
open Polynomial ubi ubw umb ucq
open ubl
open ukM (A)
open u1Q (enabled upper C6F u5v GA1 GA2 GA0)
open usf
open udo
open uke
open u1P
open ubx (Tg ufs)
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open BCHKSSubstitutionVanish uiw ucV
open scoped BigOperators
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
theorem OJP (d m s Mg AXI q₀ AIs AGM Agy AYm:ℕ)
  (hm:0<m) (hd:d<=s) (Bu3:0<AGM) (K5:0<Agy) (K4:0<AYm)
  (ByD:(Mg:ℚ)/(wY:ℚ)<=(AIs:ℚ)/(AGM:ℚ))
  (k:Idx->ℕ)
  (A5i:(Agy:ℚ)/(AYm:ℚ)<
   BF0 d m s ((Mg:ℚ)/(wY:ℚ))-(∑ i:Idx,A1f d m s (k i))/(N:ℚ)):
  ∃ AWW:ℕ,
   AXI<=AWW/\
   q₀*((2*A*m-1)/wY)<=AWW/\
   ((AWW:ℚ)<=max ((AXI:ℚ)+(q₀:ℚ)*(((2*A*m-1)/wY:ℕ):ℚ))
    ((((Qc m (s-d):ℚ)*(AXI:ℚ)+
      (q₀:ℚ)*(((2*A*m-1)/wY:ℕ):ℚ)*
       ((udw wY (2*A*m-1) s -
        udw wY ((2*A*m-1)-CRE (AIs*wY) AGM) (s-d):ℕ):ℚ)/(N:ℚ))/
     (((m:ℚ)*(m:ℚ))*((Agy:ℚ)/(AYm:ℚ))))+1))/\
   (Fintype.card Idx*Qc m s*(AWW+1)+
     q₀*(udw wY (2*A*m-1) s-udw wY (2*A*m-1-Mg) (s-d))*
      ((2*A*m-1)/wY)<
    (udw wY (2*A*m-1) s-udw wY (2*A*m-1-Mg) (s-d))*(AWW+1)+
    (∑ i:Idx,Qc (m-k i) (s-d))*(AWW -AXI+1)):=by
 let W:=2*A*m-1
 let K2:=udw wY W s-udw wY (W-Mg) (s-d)
 let δ:ℚ:=(Agy:ℚ)/(AYm:ℚ)
 have MM:(0:ℚ)<δ:=div_pos (by exact_mod_cast K5) (by exact_mod_cast K4)
 have K9:(0:ℚ)<(N:ℚ):=by norm_num[N]
 have M9:(0:ℚ)<(m:ℚ):=by exact_mod_cast hm
 have K7:(0:ℚ)<(N:ℚ)*(m:ℚ)*(m:ℚ):=by positivity
 let K3:ℚ:=
  ((Qc m (s-d):ℚ)*(AXI:ℚ)+
   (q₀:ℚ)*((W/wY:ℕ):ℚ)*(K2:ℚ)/(N:ℚ))/
   (((m:ℚ)*(m:ℚ))*δ)
 have L8:0<=K3:=by dsimp[K3];positivity
 let AWW:ℕ:=max (AXI+q₀*(W/wY)) (Nat.floor K3+1)
 have Dnv:AXI<=AWW:=(Nat.le_add_right _ _).trans (le_max_left _ _)
 have K8:q₀*(W/wY)<=AWW:=(Nat.le_add_left _ _).trans (le_max_left _ _)
 have GWW:Mg<=CRE (AIs*wY) AGM:=M61 Bu3 ByD
 have Lg:K2<=udw wY W s -
   udw wY (W-CRE (AIs*wY) AGM) (s-d):=by
  have AQ2:W-CRE (AIs*wY) AGM<=W-Mg:=Nat.sub_le_sub_left GWW W
  have Fr6:=E1w wY (s-d) (by norm_num[wY]) AQ2
  exact Nat.sub_le_sub_left Fr6 _
 have K6:(AWW:ℚ)<=max ((AXI:ℚ)+(q₀:ℚ)*((W/wY:ℕ):ℚ))
   ((((Qc m (s-d):ℚ)*(AXI:ℚ)+
     (q₀:ℚ)*((W/wY:ℕ):ℚ)*
      ((udw wY W s -
       udw wY (W-CRE (AIs*wY) AGM) (s-d):ℕ):ℚ)/(N:ℚ))/
    (((m:ℚ)*(m:ℚ))*δ))+1):=by
  dsimp only[AWW]
  rw[Nat.cast_max]
  apply max_le_max
  .push_cast;exact le_rfl
  .have hfl:(Nat.floor K3:ℚ)<=K3:=Nat.floor_le L8
   have Lw:(K2:ℚ)<=((udw wY W s -
     udw wY (W-CRE (AIs*wY) AGM) (s-d):ℕ):ℚ):=by
    exact_mod_cast Lg
   have M8:K3<=
     ((Qc m (s-d):ℚ)*(AXI:ℚ)+
      (q₀:ℚ)*((W/wY:ℕ):ℚ)*
       ((udw wY W s -
        udw wY (W-CRE (AIs*wY) AGM) (s-d):ℕ):ℚ)/(N:ℚ))/
     (((m:ℚ)*(m:ℚ))*δ):=by
    dsimp only[K3]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h1:(q₀:ℚ)*((W/wY:ℕ):ℚ)*(K2:ℚ)/(N:ℚ)<=
      (q₀:ℚ)*((W/wY:ℕ):ℚ)*
       ((udw wY W s -
        udw wY (W-CRE (AIs*wY) AGM) (s-d):ℕ):ℚ)/(N:ℚ):=by
     apply div_le_div_of_nonneg_right _ K9.le
     exact mul_le_mul_of_nonneg_left Lw (by positivity)
    linarith
   push_cast;linarith
 have Ls:=M6K d m s Mg hm (c:=(Mg:ℚ)/(wY:ℚ)) (by
  have hwQ:(wY:ℚ)≠0:=by norm_num[wY]
  rw[div_mul_cancel₀ _ hwQ])
 have LP:(∑ i:Idx,A1f d m s (k i))/(N:ℚ)=
   (∑ i:Idx,((Qc m s-Qc (m-k i) (s-d):ℕ):ℚ))/((N:ℚ)*(m:ℚ)*(m:ℚ)):=by
  unfold A1f
  rw[<-Finset.sum_div,div_div];ring_nf
 have LC:δ<(K2:ℚ)/((N:ℚ)*(m:ℚ)*(m:ℚ)) -
   (∑ i:Idx,((Qc m s-Qc (m-k i) (s-d):ℕ):ℚ))/((N:ℚ)*(m:ℚ)*(m:ℚ)):=by
  rw[<-LP];exact lt_of_lt_of_le A5i (sub_le_sub_right Ls _)
 have h1:((N:ℚ)*(m:ℚ)*(m:ℚ))*δ<
   (K2:ℚ) -∑ i:Idx,((Qc m s-Qc (m-k i) (s-d):ℕ):ℚ):=by
  have:=mul_lt_mul_of_pos_left LC K7
  rw[mul_sub,mul_div_cancel₀ _ K7.ne',mul_div_cancel₀ _ K7.ne'] at this
  exact this
 have L6:(0:ℚ)<((AWW:ℚ)+1):=by positivity
 have h2:(N:ℚ)*(((AWW:ℚ)+1)*((m:ℚ)*(m:ℚ)*δ))<
   ((AWW:ℚ)+1)*((K2:ℚ) -∑ i:Idx,((Qc m s-Qc (m-k i) (s-d):ℕ):ℚ)):=by
  have:=mul_lt_mul_of_pos_left h1 L6
  linarith
 have LL:K3<(AWW:ℚ)+1:=by
  have h1':K3<(Nat.floor K3:ℚ)+1:=Nat.lt_floor_add_one K3
  have h2':((Nat.floor K3+1:ℕ):ℚ)<=(AWW:ℚ):=by exact_mod_cast le_max_right _ _
  push_cast at h2';linarith
 have L7:(Qc m (s-d):ℚ)*(AXI:ℚ)+
   (q₀:ℚ)*((W/wY:ℕ):ℚ)*(K2:ℚ)/(N:ℚ)<=
   ((AWW:ℚ)+1)*((m:ℚ)*(m:ℚ)*δ):=by
  have BSg:(0:ℚ)<(m:ℚ)*(m:ℚ)*δ:=by positivity
  exact (div_le_iff₀ BSg).mp LL.le
 have h3:(N:ℚ)*(Qc m (s-d):ℚ)*(AXI:ℚ)+
   (q₀:ℚ)*(K2:ℚ)*((W/wY:ℕ):ℚ)<=
   (N:ℚ)*(((AWW:ℚ)+1)*((m:ℚ)*(m:ℚ)*δ)):=by
  have:=mul_le_mul_of_nonneg_left L7 K9.le
  rw[mul_add,show (N:ℚ)*((q₀:ℚ)*((W/wY:ℕ):ℚ)*(K2:ℚ)/(N:ℚ))=
   (q₀:ℚ)*(K2:ℚ)*((W/wY:ℕ):ℚ) by field_simp[K9.ne']] at this
  linarith
 have EW2:Fintype.card Idx=N:=BinaryIRSProfile.card_index
 have L9:∀ i:Idx,Qc (m-k i) (s-d)<=Qc m s:=fun i=>
  (u04 (s-d) (Nat.sub_le m (k i))).trans (FW2 m (Nat.sub_le s d))
 have Kj:∀ i:Idx,Qc (m-k i) (s-d)<=Qc m (s-d):=fun i=>
  u04 (s-d) (Nat.sub_le m (k i))
 have LR:(∑ i:Idx,(Qc (m-k i) (s-d):ℚ))<=(N:ℚ)*(Qc m (s-d):ℚ):=by
  calc
   _<=∑ _i:Idx,(Qc m (s-d):ℚ):=Finset.sum_le_sum fun i _=>by exact_mod_cast Kj i
   _=(Fintype.card Idx:ℚ)*(Qc m (s-d):ℚ):=by simp
   _=(N:ℚ)*(Qc m (s-d):ℚ):=by rw[EW2]
 have L5:(∑ i:Idx,((Qc m s-Qc (m-k i) (s-d):ℕ):ℚ))=
   (N:ℚ)*(Qc m s:ℚ) -∑ i:Idx,(Qc (m-k i) (s-d):ℚ):=by
  have Axc:∀ i:Idx,((Qc m s-Qc (m-k i) (s-d):ℕ):ℚ)=
    (Qc m s:ℚ)-(Qc (m-k i) (s-d):ℚ):=fun i=>Nat.cast_sub (L9 i)
  simp_rw[Axc,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,EW2]
 have Ln:((Fintype.card Idx*Qc m s*(AWW+1)+q₀*K2*(W/wY):ℕ):ℚ)<
   ((K2*(AWW+1)+(∑ i:Idx,Qc (m-k i) (s-d))*(AWW -AXI+1):ℕ):ℚ):=by
  rw[EW2]
  push_cast
  rw[Nat.cast_sub Dnv]
  have Lq:(0:ℚ)<=(AXI:ℚ):=Nat.cast_nonneg _
  have M5:=mul_le_mul_of_nonneg_right LR Lq
  rw[L5] at h2
  linarith
 exact ⟨AWW,Dnv,K8,K6,by exact_mod_cast Ln⟩
theorem MuL
  (Kc Kl:Idx->Fld) {d m s Mg AXI q₀ AIs AGM Agy AYm:ℕ}
  (AM9:Cwu d m s AIs AGM Agy AYm q₀=true)
  (B9X:q₀=1\/q₀=2)
  (hd1:1<=d) (hds:d<=s) (hm:0<m)
  (Bu3:0<AGM) (K5:0<Agy) (K4:0<AYm)
  (ARc:d*(wY-1)<=Mg)
  (ByD:(Mg:ℚ)/(wY:ℚ)<=(AIs:ℚ)/(AGM:ℚ))
  (WZ:UK wY Mg d->Polynomial Fld)
  (ADE:Irreducible (AZy (∑ e:UK wY Mg d,cC (WZ e)*ucS e.1)))
  (Bhf:(∑ e:UK wY Mg d,cC (WZ e)*ucS e.1).natDegree=d)
  (ByB:AAE wY (∑ e:UK wY Mg d,cC (WZ e)*ucS e.1)=Mg)
  (CC3:wYZ q₀ (∑ e:UK wY Mg d,cC (WZ e)*ucS e.1)<=AXI)
  (k:Idx->ℕ)
  (Bxx:∀ i:Idx,
   let Fi:=∑ e:UK wY Mg d,YS (WZ e)*udF (C (BinaryIRSProfile.domain i)) (Tg Kc Kl q₀ i) e.1
   AHM Fi (k i)/\(k i<m ->∃ p q,p+q=k i/\AVm Fi p q≠0))
  (A5i:(Agy:ℚ)/(AYm:ℚ)<
   BF0 d m s ((Mg:ℚ)/(wY:ℚ))-(∑ i:Idx,A1f d m s (k i))/(N:ℚ))
  (S:Finset Fld) (P:Fld->Polynomial Fld) (Az:Fld->Finset Idx)
  (hP:∀ z∈S,(P z).natDegree<=wY)
  (A1m:∀ z∈S,ABm (ZG (∑ e:UK wY Mg d,cC (WZ e)*ucS e.1) z) (P z)=0)
  (AeP:∀ z∈S,A<=(Az z).card)
  (AV1:∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=Kc i+z^q₀*Kl i)
  (Ar4:∀ z∈S,ufs Kc Kl (Az z))
  (hDZ:AXI<=(u8m d)):
  (S.card:ℚ)<=(EV6 d:ℚ):=by
 let XB:Wa (Polynomial Fld):=∑ e:UK wY Mg d,cC (WZ e)*ucS e.1
 have Bp2:XB≠0:=by
  intro h0;exact ADE.ne_zero (by change AZy XB=0;rw[h0,map_zero])
 let Bj1:Idx->ℕ:=fun i=>min (k i) m
 have Cx1:∀ i,A1f d m s (Bj1 i)=A1f d m s (k i):=by
  intro i;unfold A1f Bj1
  have:m-min (k i) m=m-k i:=by omega
  rw[this]
 have IdL:(Agy:ℚ)/(AYm:ℚ)<
   BF0 d m s ((Mg:ℚ)/(wY:ℚ))-(∑ i:Idx,A1f d m s (Bj1 i))/(N:ℚ):=by
  simpa only [Cx1] using A5i
 obtain ⟨AWW,Dnv,K8,K6,IdM⟩:=
  OJP d m s Mg AXI q₀ AIs AGM Agy AYm hm hds Bu3 K5 K4 ByD Bj1 IdL
 have Lo:∀ i:Idx,(Tg Kc Kl q₀ i).natDegree<=q₀:=by
  intro i;unfold Tg
  refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
  exact natDegree_mul_le.trans (by simp)
 have IdJ:∀ i:Idx,
   let Fi:=∑ e:UK wY Mg d,YS (WZ e)*udF (C (BinaryIRSProfile.domain i)) (Tg Kc Kl q₀ i) e.1
   Bj1 i<=m/\(Bj1 i<m->AHM Fi (Bj1 i)/\∃ p q,p+q=Bj1 i/\AVm Fi p q≠0):=by
  intro i;dsimp only[Bj1]
  refine ⟨Nat.min_le_right _ _,fun hlt=>?_⟩
  have hkm:k i<m:=by omega
  have heq:min (k i) m=k i:=Nat.min_eq_left hkm.le
  rw[heq];exact ⟨(Bxx i).1,(Bxx i).2 hkm⟩
 obtain ⟨G,DIb,_,CyX,hGwdeg,_,hGZ,CDI,D2t,_,_,_,_⟩:=
  Jms BinaryIRSProfile.domain (Tg Kc Kl q₀)
   (by norm_num[wY]) hds Dnv K8 Lo WZ CC3 Bp2 Bhf ByB Bj1 IdJ IdM
 let Φ:Polynomial (Polynomial (Polynomial Fld)):=Polynomial.resultant XB G d s
 have Iuq:Φ≠0:=GAb XB G d s ADE Bhf hd1 CyX DIb CDI
 have GWW:Mg<=CRE (AIs*wY) AGM:=M61 Bu3 ByD
 have LI:ucT.Weighted.Vi Φ wY<=
   d*(2*A*m-1)+s*(Mg-d*(wY-1)):=
  uu4 XB G wY Mg (2*A*m-1) d s (le_of_eq ByB) hGwdeg ARc
 have EeA:ucT.Weighted.Vi Φ wY<=
   d*(2*A*m-1)+s*(CRE (AIs*wY) AGM-d*(wY-1)):=
  LI.trans (Nat.add_le_add_left (Nat.mul_le_mul_left s (Nat.sub_le_sub_right GWW _)) _)
 have hB:Φ.natDegree<=
   (d*(2*A*m-1)+s*(CRE (AIs*wY) AGM-d*(wY-1)))/wY:=
  (ICn Φ wY (by norm_num[wY])).trans (Nat.div_le_div_right EeA)
 have hH:∀ j a,((Φ.coeff j).coeff a).natDegree<=d*AWW+s*AXI:=
  G2B XB G d s AXI AWW (unG CC3) hGZ
 have Asl:∀ z∈S,triEval Φ z (P z)=0:=by
  intro z hz
  have hGz:ABm (ZG G z) (P z)=0:=by
   refine D2t A (by norm_num[A];omega) z (P z) (hP z hz) (Az z) (AeP z hz) (fun i hi=>?_) (A1m z hz)
   rw[(AV1 z hz i).mp hi]
   simp[Tg];ring
  exact uxP XB G d s (le_of_eq Bhf) CyX (by omega) z (P z) (A1m z hz) hGz
 have Hru:(AXI:ℚ)<=((u8m d:ℕ):ℚ):=by exact_mod_cast hDZ
 have ht:(AWW:ℚ)<=(Fj8 d m s AIs AGM Agy AYm q₀:ℚ):=by
  refine K6.trans ?_
  unfold Fj8 HRZ
  simp only [Sd3,u8M]
  rw[Nat.cast_max]
  apply max_le_max
  .push_cast
   exact add_le_add Hru le_rfl
  .refine (add_le_add ?_ (le_rfl:(1:ℚ)<=1)).trans (Rkr _ _ _ _ _ _ _ _ hm K5 K4)
   apply div_le_div_of_nonneg_right _ (by positivity)
   exact add_le_add (mul_le_mul_of_nonneg_left Hru (Nat.cast_nonneg _)) le_rfl
 have Lx:AWW<=Fj8 d m s AIs AGM Agy AYm q₀:=by exact_mod_cast ht
 have hHZ:∀ j a,((Φ.coeff j).coeff a).natDegree<=
   d*Fj8 d m s AIs AGM Agy AYm q₀+s*(u8m d):=by
  intro j a
  exact (hH j a).trans (Nat.add_le_add (Nat.mul_le_mul_left d Lx) (Nat.mul_le_mul_left s hDZ))
 have hq:1<=q₀:=by rcases B9X with rfl | rfl<;>decide
 exact (urM.un4 Kc Kl q₀ hq Φ _ _ Iuq hB hHZ S P Az
  hP Asl AeP (fun z hz i hi=>(AV1 z hz i).mp hi) Ar4).trans (Mvi AM9).1
