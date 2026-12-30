import ProximityPrize.SubmissionBinaryLower.FastF73
import ProximityPrize.SubmissionBinaryLower.DropHasse72
import ProximityPrize.SubmissionBinaryLower.PoleBonus72
import ProximityPrize.SubmissionBinaryLower.Charge32Extra71
import ProximityPrize.SubmissionBinaryLower.FlatJoint71
import ProximityPrize.SubmissionBinaryLower.Special53
import ProximityPrize.SubmissionBinaryLower.PEMoveP48
import ProximityPrize.SubmissionBinaryLower.WallLaw67
import ProximityPrize.SubmissionBinaryLower.PointF1665
import ProximityPrize.SubmissionBinaryLower.Extra53
local notation "OC" a:arg => (by clear * - a;omega)
local notation "OD" a:arg b:arg => (by clear * - a b;omega)
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.ube.MY
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000
variable {db dt back δ R z K U y low b v a:ℚ}
theorem SN5 (h:upH .f 16 db dt back δ R z K U y low b v a)
    (db0:0<=db) (dt0:0<=dt) (δ0:0<=δ):
    G2W R z K U y low b v:=by
 obtain ⟨j,c,x,S,LN,MO,all⟩:=h
 have row:=all ⟨600496274,300248277,-281846351,100000200,132931248,-232930848,-48721459,0,31234555,160425736,0,42104884,-89588448,16708008,9382748,0,1735250⟩ ⟨by decide,by decide,by decide,R9S⟩
 norm_num[Ka.total,Ka.offset] at row
 simp only[CXC] at MO
 unfold G2W
 linarith only[db0,dt0,δ0,LN.Kw,LN.cc,LN.xx,MO,row]
theorem SN6 (h:upH .p 16 db dt back δ R z K U y low b v a)
    (db0:0<=db) (dt0:0<=dt) (δ0:0<=δ):
    u7e R z K U y low b v a:=by
 obtain ⟨j,c,x,S,LN,MO,all⟩:=h
 have row:=all ⟨560588055,280249196,-263977135,100000200,118268338,-218267938,-71822490,5514864,17966444,160792812,0,23222914,-57733685,15812170,5450237,3166738,4405429⟩ ⟨by decide,by decide,by decide,R9W⟩
 norm_num[Ka.total,Ka.offset] at row
 simp only[CXC] at MO
 unfold u7e
 linarith only[db0,dt0,δ0,LN.Kw,LN.cc,LN.xx,MO,row]
end ProximityPrize.SubmissionBinaryLower.ube.MY
end
section
namespace ProximityPrize.SubmissionBinaryLower.ube
section
open Polynomial ubl ubY ucB ubQ
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
section GlobalBridge
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
local notation "SL48" => Finset.subset_union_left
local notation "SR48" => Finset.subset_union_right
private lemma nzK (f:K[X]) (h:f≠0):KT f≠0:=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h
variable {D:Mt} {s:Ra D} {p q r:K[X]} {R T:E}
variable {A:Ym s p q R T}
variable {B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q}
attribute [local irreducible] uhB ujD LY
theorem MsG
  (data:A.AFC B r) (MG Qw tP:K[X]) (tn:tP≠0) (cn:MG≠0) (pn:Qw≠0) (AT3:um0 data MG Qw tP) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p ^ 2=(D.gj 2*D.gj 0).derivative)
  (q2:q ^ 2=(D.gj 2*D.gj 1).derivative) (r2:r ^ 2=(D.gj 1*D.gj 0).derivative)
  (Tn:T≠0) (norm:(D.f1.map KT).eval (iV s)/KT (D.gj 2)=
   (KT LY) ^ 3*R ^ 4+(KT LY) ^ 4*T ^ 4)
  (width:D.Mg+1-5*wY+2*(D.n0+D.n1)<531403)
  (Kw:∀ i,D.k i<=3)
  (ADn:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (j:ℕ) (level:4<=j) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (lB:A.WT B=J ^ (2 ^ j)) (Zm:B.den=e ^ (2 ^ j))
  (AeR root:EL) (BFC:AeR ^ 4=ext (A.BAv B)*ext data.S*ext (A.AHp B))
  (BG0:upA A B j e AeR=root ^ (2 ^ (j-4)))
  (hdr:Ou root≠0)
  (hRn:Axb (J.map jK) (e.map jK) (ratModel root).num (ratModel root).denom≠0)
  (t:MY.BXH) (range:t.bound ((2^j:ℕ):ℤ))
  (EOa:t≠.sp)
  (FHy:t=.C9e ->((2^j:ℕ):ℤ)=512\/1024<=((2^j:ℕ):ℤ))
  (K4:FifthJet.ABt.CRY (J.map jK) (e.map jK) root)
  (K3:¬ FifthJet.ABt.uADh (J.map jK) (e.map jK) root):
  let AEy:ℚ:=Mb R
  let lU:ℚ:=(B.den.natDegree:ℤ)
  let AE7:ℚ:=Mb (udG p q r)
  let mY:ℚ:=((ACN (C A.eta) B.num B.den).natDegree:ℤ)
  let AEq:ℚ:=(Mb A.P:ℚ)+(Mb B.next:ℚ)+mY
  let AHD:ℚ:=((D.n0+D.n1:ℕ):ℤ)
  let AJi:ℚ:=(D.n1:ℤ)
  let ADw:ℚ:=(D.n3:ℤ)
  (((2^j:ℕ):ℤ)=128 ->
   MY.uiR .f 128 (MG.natDegree:ℚ) (Qw.natDegree:ℚ) (ujD D MG Qw:ℚ) (tP.natDegree:ℚ) AEy lU AE7 AEq mY AHD AJi ADw (((D.gj 2).natDegree:ℚ)-((uby.Px (D.gj 2)).natDegree:ℚ)) (ukG tP) (ucl.uqW A B))/\
  (((2^j:ℕ):ℤ)≠128 ->
  MY.uiR .f 16 (MG.natDegree:ℚ) (Qw.natDegree:ℚ) (ujD D MG Qw:ℚ) (tP.natDegree:ℚ) AEy lU AE7 AEq mY AHD AJi ADw (((D.gj 2).natDegree:ℚ)-((uby.Px (D.gj 2)).natDegree:ℚ)) (ukG tP) (ucl.uqW A B) \/
  MY.G1I (MG.natDegree:ℚ) (Qw.natDegree:ℚ) (ujD D MG Qw:ℚ) (tP.natDegree:ℚ) AEy lU AE7 AEq mY AHD AJi ADw (((D.gj 2).natDegree:ℚ)-((uby.Px (D.gj 2)).natDegree:ℚ)) (ukG tP) (ucl.uqW A B)):=by
 let H:ℤ:=((2 ^ j:ℕ):ℤ)
 let JL:=J.map jK
 let eL:=e.map jK
 let P:=(ratModel root).num
 let Q:=(ratModel root).denom
 let Awz:=Axb JL eL P Q
 let log:=Ou root/root
 have hjK:Function.Injective jK:=(algebraMap K L).injective
 have BUG:JL≠0:=(Polynomial.map_ne_zero_iff hjK).mpr Jn
 have lift (w:E) (wn:w≠0):ext w≠0:=(_root_.map_ne_zero ext).mpr wn
 have rn:root≠0:=fun hz=>hdr (by
  rw[hz,<-map_zero (algebraMap L[X] EL),ufU,derivative_zero,map_zero])
 have hr1:root+1≠0:=fun hz=>hdr (by
  have h1:root=1:=(eq_neg_of_add_eq_zero_left hz).trans (CharTwo.neg_eq _)
  rw[h1,<-map_one (algebraMap L[X] EL),ufU,derivative_one,map_zero])
 obtain ⟨hPn,hQn,hcopPQ,hord_root,hlog_rel,_,rootPlus⟩:=utr root rn
 obtain ⟨hWn,hord_log⟩:=hlog_rel hdr
 let gV:=ext (KT (A.WT B))
 let rV:=ext R
 let kV:=ext A.AY2
 let dV:=ext (A.AZE B)
 let yV:=ext (A.AHp B)
 let zV:=ext (KT B.den)
 have AiW:0<H:=by unfold H;positivity
 have EzY:eL≠0:=(Polynomial.map_ne_zero_iff hjK).mpr en
 have dfL:(JL*eL).derivative≠0:=by
  unfold JL eL
  rw[<-Polynomial.map_mul,derivative_map]
  exact (Polynomial.map_ne_zero_iff hjK).mpr df
 have copL (x:L) (hx:(JL.rootMultiplicity x:ℤ)=1):(eL.rootMultiplicity x:ℤ)=0:=by
  obtain ⟨kind,AGx⟩:=ujT D Kw x
  obtain ⟨m,pr⟩:=data.point_rows p0 bn qn p2 q2 r2 Tn norm width Kw ADn x AGx
  have hg:(data.pointNumbers x m).Np=H*(JL.rootMultiplicity x:ℤ):=by
   change ord x (ext (KT (A.WT B)))=_
   rw[lB,map_pow,map_pow,Vj x (lift _ (nzK _ Jn)),ucj]
  have he:(data.pointNumbers x m).kU=H*(eL.rootMultiplicity x:ℤ):=by
   change ord x (ext (KT B.den))=_
   rw[Zm,map_pow,map_pow,Vj x (lift _ (nzK _ en)),ucj]
  rw[hx,mul_one] at hg
  have nz:(data.pointNumbers x m).Np≠0:=by rw[hg];exact AiW.ne'
  have h0:(data.pointNumbers x m).kU=0:=by
   exact pr.A3N.resolve_left nz
  rw[h0] at he
  exact (mul_eq_zero.mp he.symm).resolve_left AiW.ne'
 have Eds:(B.den.natDegree:ℤ)=H*(eL.natDegree:ℤ):=by
  unfold eL H
  rw[Zm,natDegree_pow,natDegree_map_eq_of_injective hjK,Nat.cast_mul]
 have Dn4:2*2^j+4*B.den.natDegree<=(ACN (C A.eta) B.num B.den).natDegree:=by
  have hj:=A.EOb B bn width j J e lB Zm
  obtain ⟨low,high,ld,_,split⟩:=EOd j hj
  have deg:=A.u0d B j J e lB Zm low high ld split
  rw[deg]
  exact le_max_left _ _
 have Dta:4*B.den.natDegree<=(ACN (C A.eta) B.num B.den).natDegree:=
  (Nat.le_add_left _ _).trans Dn4
 let Y41:=((ACN (C A.eta) B.num B.den).natDegree:ℤ)-4*(B.den.natDegree:ℤ)
 have Hm9:0<=Y41:=by clear * - Dta Y41;unfold Y41;omega
 have capsL (i:ℕ):
   4*H*((eL*hasseDeriv i JL+JL*hasseDeriv i eL).natDegree:ℤ)<=
   8*(B.den.natDegree:ℤ)+Y41:=by
  change 4*H*((AFK i (J.map jK) (e.map jK)).natDegree:ℤ)<=_
  rw[Dmb,natDegree_map_eq_of_injective hjK]
  have h:=Int.ofNat_le.mpr (M41 A B j J e lB Zm i Dta)
  simp only[Nat.cast_add,Nat.cast_mul] at h
  unfold H Y41
  norm_num only [Nat.cast_ofNat] at h
  linarith only[h]
 have tight72 (i:ℕ):
   4*H*((eL*hasseDeriv i JL+JL*hasseDeriv i eL).natDegree:ℤ)<=
   8*(B.den.natDegree:ℤ)+(Y41-2*H):=by
  change 4*H*((AFK i (J.map jK) (e.map jK)).natDegree:ℤ)<=_
  rw[Dmb,natDegree_map_eq_of_injective hjK]
  have h:=Int.ofNat_le.mpr (M42 A B j J e lB Zm i Dn4)
  simp only[Nat.cast_add,Nat.cast_mul] at h
  unfold H Y41
  norm_num only [Nat.cast_ofNat] at h
  linarith only[h]
 have FHv:eL.natDegree<=JL.natDegree:=by
  unfold eL JL
  rw[natDegree_map_eq_of_injective hjK,natDegree_map_eq_of_injective hjK]
  have dg:=(A.uln B bn width).2
  rw[lB,Zm,natDegree_pow,natDegree_pow] at dg
  apply Nat.le_of_mul_le_mul_left _ (by positivity:0<2 ^ j)
  clear * - dg
  omega
 obtain ⟨mode,oI,jetNZ,jetCap0,jetLocal,_,sel,W,Wn,AW3,atW,R2,R2nz,cap20,at2⟩:=
  FifthJet.ABt.uCZt JL eL BUG EzY dfL copL root rn hr1 hdr H (B.den.natDegree:ℤ)
   Y41 AiW Eds Hm9 capsL FHv
 obtain ⟨Wg,Wgn,Bkh,atG⟩:=
  (FifthJet.ABt.uCZv JL eL BUG EzY dfL copL root rn hr1 H (B.den.natDegree:ℤ)
   (Y41-2*H) AiW Eds (by unfold Y41 H;clear * - Dn4;omega) tight72 FHv K4 K3)
 have DP0:H*Mb oI<=FifthJet.CyG mode (B.den.natDegree:ℤ)
   ((ACN (C A.eta) B.num B.den).natDegree:ℤ):=by
  refine jetCap0.trans ?_
  clear * - mode Y41
  unfold Y41
  cases mode<;>simp only[FifthJet.CyG]<;>omega
 have ELx:4*H*Mb R2<=3*(8*(B.den.natDegree:ℤ)+
   ((ACN (C A.eta) B.num B.den).natDegree:ℤ)):=by
  refine cap20.trans ?_
  clear * - Y41
  unfold Y41
  omega
 let dp:=ext (KT Qw)
 let dc:=ext (KT MG)
 let ds:=ext (KT tP)
 let ADK:=KT (D.gj 2)
 let ON:Finset L:=((((((AAa dp ∪ (AAa (ext ADK) ∪ ((D.gj 2).map jK).roots.toFinset)) ∪ AAa dc) ∪ AAa ds) ∪ (AAa Wg ∪ AAa R2)) ∪ ((AAa W ∪ AAa zV) ∪ (AAa gV ∪ AAa rV))) ∪ (((AAa kV ∪ AAa dV) ∪ (AAa yV ∪ AAa log)) ∪ ((AAa Awz ∪ AAa root) ∪ (uil D ∪ (AAa oI ∪ ui8 D)))))
 have Ccp:AAa ds ⊆ ON:=((((SR48).trans SL48).trans SL48).trans SL48)
 have hdS:Mb ds=(tP.natDegree:ℤ):=by
  unfold ds
  rw[uec _ _ (nzK _ tn),AAJ]
 have CHB:AAa dp ⊆ ON:=(((((SL48).trans SL48).trans SL48).trans SL48).trans SL48).trans SL48
 have hdP:Mb dp=(Qw.natDegree:ℤ):=by
  unfold dp
  rw[uec _ _ (nzK _ pn),AAJ]
 have CHA:AAa dc ⊆ ON:=(((((((SR48).trans SL48)).trans SL48)).trans SL48)).trans SL48
 have hdC:Mb dc=(MG.natDegree:ℤ):=by
  unfold dc
  rw[uec _ _ (nzK _ cn),AAJ]
 have DaX:AAa Wg ⊆ ON:=((((((SL48).trans SR48)).trans SL48)).trans SL48)
 have LXU:AAa R2 ⊆ ON:=((((((SR48).trans SR48)).trans SL48)).trans SL48)
 have Dny:AAa W ⊆ ON:=((((((SL48).trans SL48)).trans SR48)).trans SL48)
 have Brm:AAa zV ⊆ ON:=((((((SR48).trans SL48)).trans SR48)).trans SL48)
 have BYw:AAa gV ⊆ ON:=((((((SL48).trans SR48)).trans SR48)).trans SL48)
 have Bfc:AAa rV ⊆ ON:=((((((SR48).trans SR48)).trans SR48)).trans SL48)
 have Bfb:AAa kV ⊆ ON:=((((((SL48).trans SL48)).trans SL48)).trans SR48)
 have Bfa:AAa dV ⊆ ON:=((((((SR48).trans SL48)).trans SL48)).trans SR48)
 have Bfd:AAa yV ⊆ ON:=((((((SL48).trans SR48)).trans SL48)).trans SR48)
 have B4z:AAa log ⊆ ON:=((((((SR48).trans SR48)).trans SL48)).trans SR48)
 have FH0:AAa Awz ⊆ ON:=((((((SL48).trans SL48)).trans SR48)).trans SR48)
 have EGm:AAa root ⊆ ON:=((((((SR48).trans SL48)).trans SR48)).trans SR48)
 have DaY:uil D ⊆ ON:=((((((SL48).trans SR48)).trans SR48)).trans SR48)
 have EW5:AAa oI ⊆ ON:=((((((((SL48).trans SR48)).trans SR48)).trans SR48)).trans SR48)
 have GVB:ui8 D ⊆ ON:=((((((((SR48).trans SR48)).trans SR48)).trans SR48)).trans SR48)
 have sa:AAa (ext ADK) ⊆ ON:=by intro x hx;simp only[ON,Finset.mem_union,hx,true_or,or_true]
 let odd (x:L):=ord x (ext ADK)%2
 have Ar7:(∑ x∈ON,odd x)=((uby.Px (D.gj 2)).natDegree:ℤ):=by
  have h:=unq jK (D.gj 2) D.ucc ON (by intro x hx;simp only[ON,Finset.mem_union,hx,true_or,or_true])
  rw[h,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only[odd,ADK]
  rw[ucj];omega
 have Ay7:(∑ x∈ON,ord x (ext ADK))=((D.gj 2).natDegree:ℤ):=by
  rw[yA (ext ADK) ON sa,uec jK ADK (nzK _ D.ucc)]
  exact AAJ _
 have BXJ:∀ x∈ON,
   ((∀(p':ℤ) (d':MY.Ka),MY.ubJ p' H ->MY.TE .f p' d' ->
    0<=d'.val (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp-ord x ds)
     (ord x yV) (ord x gV-ord x rV+ord x dc-ord x ds) (ord x (ext ADK)-odd x-d'.offset*ord x dp) (ord x gV) (uf0 j J x)
     (uem D x) (udQ D x) (oM D x) (uhB D MG Qw x:ℤ)
     (2*ord x ds) (ord x zV) (H*ord x log) (H*(ord x Awz-|ord x root|)) (H*ord x Wg)
     (if 0<ord x gV then ord x yV else 0))/\
   (∀(p':ℤ) (d':MY.Ka) (u73:ℤ),MY.ubJ p' H ->0<=d'.n ->0<=d'.p ->0<=d'.l ->MY.Aub .f p' d' u73 ->
    0<=d'.val (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp-ord x ds)
     (ord x yV) (ord x gV-ord x rV+ord x dc-ord x ds) (ord x (ext ADK)-odd x-d'.offset*ord x dp) (ord x gV) (uf0 j J x)
     (uem D x) (udQ D x) (oM D x) (uhB D MG Qw x:ℤ)
     (2*ord x ds) (ord x zV) (H*ord x log) (H*(ord x Awz-|ord x root|)) (H*ord x Wg)
     (if 0<ord x gV then ord x yV else 0)+u73*ucl.upo A B x)/\
   (∀(p':ℤ) (d':MY.Ka),MY.ubJ p' H ->MY.u9U .f p' d' ->
    0<=d'.val (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp-ord x ds)
     (ord x yV) (ord x gV-ord x rV+ord x dc-ord x ds) (ord x (ext ADK)-odd x-d'.offset*ord x dp) (ord x gV) (uf0 j J x)
     (uem D x) (udQ D x) (oM D x) ((uhB D MG Qw x:ℤ)+25*max (2*ord x ds-2) 0)
     (2*ord x ds) (ord x zV) (H*ord x log) (H*(ord x Awz-|ord x root|)) (H*ord x Wg)
     (if 0<ord x gV then ord x yV else 0)))/\
   (∀ (t':ℤ) (P':MY.Weight) (Q':ℤ),0<=Q' ->MY.ufo t' H ->(t'= -512 ->(B.den.natDegree:ℤ)=0) ->
    P'.V=0 ->MY.GT6 t' MY.ubM P' Q' ->0<=P'.A/\0<=P'.B/\P'.C+4*Q'<=P'.B ->
   0<=P'.score (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp) (ord x gV-ord x rV+ord x dc)
    (ord x gV) (ord x yV) (uf0 j J x) (H*ord x log)
    (H*(ord x Awz - |ord x root|)) (H*ord x oI) (ord x zV) (udQ D x)
    (oM D x) (uem D x) (if 0<ord x gV then ord x yV else 0) (H*ord x Wg)+Q'*(uhB D MG Qw x:ℤ)):=by
  intro x _
  obtain ⟨kind,AGx⟩:=ujT D Kw x
  obtain ⟨m,pr⟩:=data.point_rows p0 bn qn p2 q2 r2 Tn norm width Kw ADn x AGx
  obtain ⟨_,hδ_eq,hv_eq⟩:=AGx.site_values
  rw[hδ_eq,hv_eq]
  have BbE:=uk9 j J Jn x
  have Brx:=uk9 j e en x
  dsimp only at BbE Brx
  rw[<-lB] at BbE
  rw[<-Zm] at Brx
  have AQT:H∣(data.pointNumbers x m).Np:=
   Int.dvd_iff_emod_eq_zero.mpr BbE.2.1
  have Ab2:H∣(data.pointNumbers x m).kU:=
   Int.dvd_iff_emod_eq_zero.mpr Brx.2.1
  have BLB:uf0 j J x=
    (data.pointNumbers x m).Np-H*((data.pointNumbers x m).Np/H % 2):=by
   change uf0 j J x=
    ord x (ext (KT (A.WT B)))-H*(ord x (ext (KT (A.WT B)))/H % 2)
   have Da4:((2 ^ j:ℕ):ℤ)∣ord x (ext (KT (A.WT B))):=AQT
   dsimp only[H]
   rw[BbE.2.2.1,mul_sub,Int.mul_ediv_cancel' Da4]
  have BYz:=u1K data j level e en Zm AeR root BFC BG0 rn x m pr
  have DzP:=IBt x hPn hQn hcopPQ hWn
  have CMI: -H<=H*ord x log:=by
   rw[hord_log x,hord_root x]
   have h1:=DzP.1;nlinarith only[h1,AiW]
  have CMH:ord x root % 2=0 ->0<=H*ord x log:=by
   intro hev
   rw[hord_log x,hord_root x]
   have h2:=DzP.2 (by rwa [<-hord_root x]);nlinarith only[h2,AiW]
  have CMh: -2<=ord x Awz - |ord x root|:=by
   rw[hord_root x];exact G2j x BUG hPn hQn hcopPQ hRn
  have BBr:(data.pointNumbers x m).Np=H*(JL.rootMultiplicity x:ℤ):=by
   change ord x (ext (KT (A.WT B)))=_
   rw[lB,map_pow,map_pow,Vj x (lift _ (nzK _ Jn)),ucj]
  have CL9:(data.pointNumbers x m).Np=0 ->4∣ord x root ->
    0<=ord x Awz - |ord x root|:=by
   intro hG0 h4b
   have hJ0:JL.rootMultiplicity x=0:=by
    rw[hG0] at BBr
    have:(JL.rootMultiplicity x:ℤ)=0:=by nlinarith only[BBr,AiW]
    clear * - this
    omega
   rw[hord_root x] at h4b ⊢
   exact (u0Q x BUG hPn hQn hcopPQ hRn h4b).2 hJ0
  have Cim:(data.pointNumbers x m).Np=0 ->ord x root= -1 ->
    -1<=ord x Awz - |ord x root|:=by
   intro hG0 hb
   have hJ0:JL.rootMultiplicity x=0:=by
    rw[hG0] at BBr
    have:(JL.rootMultiplicity x:ℤ)=0:=by nlinarith only[BBr,AiW]
    clear * - this
    omega
   rw[hord_root x] at hb ⊢
   exact IBs x BUG hPn hQn hcopPQ hRn hJ0 hb
  have COj:4∣ord x root -> -1<=ord x Awz - |ord x root|:=by
   intro h4b
   rw[hord_root x] at h4b ⊢
   exact (u0Q x BUG hPn hQn hcopPQ hRn h4b).1
  have CRS:(data.pointNumbers x m).Np=H ->0<ord x root ->
    ord x root % 4=1 ->0<=ord x Awz - |ord x root|:=by
   intro hGH hbpos hbmod1
   have hJ1:JL.rootMultiplicity x=1:=by
    rw[hGH] at BBr
    have:(JL.rootMultiplicity x:ℤ)=1:=by nlinarith only[BBr,AiW]
    clear * - this
    omega
   rw[hord_root x] at hbpos hbmod1 ⊢
   exact G2k x BUG hPn hQn hcopPQ hRn hJ1 hbpos hbmod1
  have DgL:FifthJet.Local mode ((data.pointNumbers x m).Np/H)
    (ord x root) (ord x (root+1)) ((H*ord x log)/H) (ord x oI):=by
   rw[BBr,Int.mul_ediv_cancel_left _ AiW.ne',Int.mul_ediv_cancel_left _ AiW.ne']
   exact (jetLocal x).1
  have FLa:0<(data.pointNumbers x m).kU ->0<=ord x oI:=by
   intro hx
   apply (jetLocal x).2
   have he:(data.pointNumbers x m).kU=H*(eL.rootMultiplicity x:ℤ):=by
    change ord x (ext (KT B.den))=_
    rw[Zm,map_pow,map_pow,Vj x (lift _ (nzK _ en)),ucj]
   by_contra ht
   have ht':(eL.rootMultiplicity x:ℤ)=0:=OC ht
   rw[ht',mul_zero] at he
   exact hx.ne' he
  have C1J:FifthJet.ABt.utW ((data.pointNumbers x m).Np/H)
    ((data.pointNumbers x m).kU/H) (ord x root) (ord x (root+1)) (ord x Wg):=by
   have he:(data.pointNumbers x m).kU=H*(eL.rootMultiplicity x:ℤ):=by
    change ord x (ext (KT B.den))=_
    rw[Zm,map_pow,map_pow,Vj x (lift _ (nzK _ en)),ucj]
   rw[BBr,he,Int.mul_ediv_cancel_left _ AiW.ne',Int.mul_ediv_cancel_left _ AiW.ne']
   exact atG x
  have DgP:min 0 (ord x root)<=ord x (root+1):=by
   rw[min_comm]
   have hv:=(FifthJet.finite x).add rn one_ne_zero hr1
   rw[FifthJet.ABt.CG5] at hv
   exact hv
  have Cfx:FifthJet.ABt.upE sel ((data.pointNumbers x m).Np/H)
    (ord x root) (ord x (root+1)) (ord x W):=by
   rw[BBr,Int.mul_ediv_cancel_left _ AiW.ne']
   exact (atW x).1
  have Cch:sel=.WV ->(data.pointNumbers x m).Np/H=0 ->
    0<(data.pointNumbers x m).kU ->min 0 (ord x root)<=ord x W:=by
   rw[BBr,Int.mul_ediv_cancel_left _ AiW.ne']
   intro hsel hz0 DFj
   refine (atW x).2 hsel hz0 ?_
   have he:(data.pointNumbers x m).kU=H*(eL.rootMultiplicity x:ℤ):=by
    change ord x (ext (KT B.den))=_
    rw[Zm,map_pow,map_pow,Vj x (lift _ (nzK _ en)),ucj]
   by_contra ht
   have ht':(eL.rootMultiplicity x:ℤ)=0:=OC ht
   rw[ht',mul_zero] at he
   exact DFj.ne' he
  have tloc (hm:mode≠.z) (hk:sel=.skip):
    FifthJet.ABt.D1k ((data.pointNumbers x m).Np/H)
     (ord x root) (ord x (root+1)) (ord x R2):=by
   rw[BBr,Int.mul_ediv_cancel_left _ AiW.ne']
   exact at2 hm hk x
  have DEQ:0<(data.pointNumbers x m).Np ->
    0<(data.pointNumbers x m).leading+2*(data.pointNumbers x m).Np -
     ((data.pointNumbers x m).Np-(data.pointNumbers x m).W4) -
     (2*(data.pointNumbers x m).Xq+(data.pointNumbers x m).RE) ->
    0<(data.pointNumbers x m).Np+(data.pointNumbers x m).AOs -
     (data.pointNumbers x m).ABa ->
    ord x root=0/\∃ ν:ℤ,0<ν/\
     4*min ((data.pointNumbers x m).leading+2*(data.pointNumbers x m).Np -
       ((data.pointNumbers x m).Np-(data.pointNumbers x m).W4) -
       (2*(data.pointNumbers x m).Xq+(data.pointNumbers x m).RE))
      ((data.pointNumbers x m).Np+(data.pointNumbers x m).AOs -
       (data.pointNumbers x m).ABa)<=H*ν/\
     H*(ν-ν % 2)<=H*ord x log/\ν-2<=ord x Awz - |ord x root| /\
     (4<=ν ->3<=ord x Awz - |ord x root|)/\
     FifthJet.Local mode ((data.pointNumbers x m).Np/H) (ord x root)
      ν ((H*ord x log)/H) (ord x oI)/\
     FifthJet.ABt.upE sel ((data.pointNumbers x m).Np/H) (ord x root) ν (ord x W)/\
     FifthJet.ABt.utW ((data.pointNumbers x m).Np/H)
       ((data.pointNumbers x m).kU/H) (ord x root) ν (ord x Wg)/\
     (mode≠.z ->sel=.skip ->FifthJet.ABt.D1k ((data.pointNumbers x m).Np/H)
       (ord x root) ν (ord x R2)):=by
   intro CyY hLF hLS
   have hz0:(data.pointNumbers x m).kU=0:=by
    exact pr.A3N.resolve_left CyY.ne'
   obtain ⟨hb0,hνpos,hHν⟩:=
    IDe data j level e en Zm AeR root BFC BG0 rn hr1 x m hz0 hLF hLS
   have D1L:0<(P+Q).rootMultiplicity x:=hνpos
   refine ⟨hb0,((P+Q).rootMultiplicity x:ℤ),by exact_mod_cast D1L,hHν,?_,?_,?_,?_⟩
   .rw[hord_log x,hb0,abs_zero,sub_zero]
    have UA:=IBu x hWn
    nlinarith only[UA,AiW]
   .rw[hb0,abs_zero,sub_zero]
    have C1M:(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)=0:=by
     rw[<-hord_root x];exact hb0
    exact (u2H x BUG hPn hQn hcopPQ hRn C1M).1 (Nat.succ_le_of_lt D1L)
   .intro hν4
    rw[hb0,abs_zero,sub_zero]
    have C1M:(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)=0:=by
     rw[<-hord_root x];exact hb0
    exact (u2H x BUG hPn hQn hcopPQ hRn C1M).2 (by exact_mod_cast hν4)
   .rw[rootPlus hr1 x hb0] at DgL Cfx C1J
    refine ⟨DgL,Cfx,C1J,?_⟩
    intro hm hk
    have h:=tloc hm hk
    rw[rootPlus hr1 x hb0] at h
    exact h
  have A8T:0<(data.pointNumbers x m).Np ->
    0<(data.pointNumbers x m).leading+2*(data.pointNumbers x m).Np -
     ((data.pointNumbers x m).Np-(data.pointNumbers x m).W4) -
     (2*(data.pointNumbers x m).Xq+(data.pointNumbers x m).RE) ->
    0<(data.pointNumbers x m).Np+(data.pointNumbers x m).AOs -
     (data.pointNumbers x m).ABa ->
    ord x root=0/\∃ ν:ℤ,0<ν/\
     4*min ((data.pointNumbers x m).leading+2*(data.pointNumbers x m).Np -
       ((data.pointNumbers x m).Np-(data.pointNumbers x m).W4) -
       (2*(data.pointNumbers x m).Xq+(data.pointNumbers x m).RE))
      ((data.pointNumbers x m).Np+(data.pointNumbers x m).AOs -
       (data.pointNumbers x m).ABa)<=H*ν/\
     H*(ν-ν % 2)<=H*ord x log/\ν-2<=ord x Awz - |ord x root| /\
     (4<=ν ->3<=ord x Awz - |ord x root|)/\
     FifthJet.Local mode ((data.pointNumbers x m).Np/H) (ord x root)
      ν ((H*ord x log)/H) (ord x oI)/\
     FifthJet.ABt.upE sel ((data.pointNumbers x m).Np/H) (ord x root) ν (ord x W):=by
   intro a b c
   obtain ⟨w,z,wt,jt,yt,xt,uv,ww,jj,_⟩:=DEQ a b c
   exact ⟨w,z,wt,jt,yt,xt,uv,ww,jj⟩
  have one:=Jp2 (D:=D) x
  have BtH:0<=uem D x:=by unfold uem;split<;>decide
  have hs:=data.S_order_lower A B p0 bn qn p2 q2 r2 Tn norm Kw ADn x
  rw[hδ_eq] at one
  rw[hδ_eq,hv_eq] at hs
  have zd:t=.sp ->(data.pointNumbers x m).kU=0:=
   fun h=>(EOa h).elim
  constructor
  .constructor
   .intro p' d' OA eligible
    have valid:=eligible.2.2.2
    have ne:(.f:MY.ALz)≠.even:=by decide
    rw[ite_eq_right ne] at valid
    have direct:=data.uso p0 bn qn p2 q2 r2 Tn norm width Kw ADn x AGx MG Qw pr
    have AOE:=data.utH p2 q2 r2 MG Qw x AGx pr bn qn direct
    obtain ⟨hH,YF,_,_⟩:=BhO j level
    have value:=(AT3 x m kind AGx pr).utj (m:=.f) (S:=ord x Wg) pr
     BtH one (fun eq=>up1 (eq ▸ AGx)) hs (Int.natCast_nonneg _) AOE
     hH YF AQT Ab2 BLB BYz CMI CMH CMh CL9 COj CRS
     (MY.IA9 C1J DgP) (fun _=>Cim) (fun _=>ucl.uy8 data x m pr)
     (by
      intro h1 h2 h3
      obtain ⟨w,z,wt,jt,yt,xt,uv,_,_,AP9,_⟩:=DEQ h1 h2 h3
      exact ⟨w,z,wt,jt,yt,xt,uv,AP9⟩)
     OA valid
    unfold MY.Ka.AGx at value
    exact value
   .constructor
    .intro p' d' u73 OA hn73 hp73 hl73 valid
     have direct:=data.uso p0 bn qn p2 q2 r2 Tn norm width Kw ADn x AGx MG Qw pr
     have AOE:=data.utH p2 q2 r2 MG Qw x AGx pr bn qn direct
     obtain ⟨hH,YF,_,_⟩:=BhO j level
     have value:=(AT3 x m kind AGx pr).uA33 (m:=.f) (S:=ord x Wg) pr
      BtH one (fun eq=>up1 (eq ▸ AGx)) hs (Int.natCast_nonneg _) AOE
      hH YF AQT Ab2 BLB BYz CMI CMH CMh CL9 COj CRS
      (MY.IA9 C1J DgP) (fun _=>Cim) (fun _=>ucl.uy8 data x m pr)
      (by
       intro h1 h2 h3
       obtain ⟨w,z,wt,jt,yt,xt,uv,_,_,AP9,_⟩:=DEQ h1 h2 h3
       exact ⟨w,z,wt,jt,yt,xt,uv,AP9⟩)
      (by rw[ucj];omega) (by rw[ucj];omega)
      (by rw[ucj];omega) OA valid
     unfold MY.Ka.AGx at value
     unfold ucl.upo
     rw[hδ_eq,hv_eq]
     exact value
    .intro p' d' OA eligible
     have valid:=eligible.2.2.2
     have direct:=data.uso p0 bn qn p2 q2 r2 Tn norm width Kw ADn x AGx MG Qw pr
     have AOE:=data.utH p2 q2 r2 MG Qw x AGx pr bn qn direct
     obtain ⟨hH,YF,_,_⟩:=BhO j level
     have value:=(AT3 x m kind AGx pr).uA30 (m:=.f) (S:=ord x Wg) pr
      BtH one (fun eq=>up1 (eq ▸ AGx)) hs (Int.natCast_nonneg _) AOE
      hH YF AQT Ab2 BLB BYz CMI CMH CMh CL9 COj CRS
      (MY.IA9 C1J DgP) (fun _=>Cim) (fun _=>ucl.uy8 data x m pr)
      (by
       intro h1 h2 h3
       obtain ⟨w,z,wt,jt,yt,xt,uv,_,_,AP9,_⟩:=DEQ h1 h2 h3
       exact ⟨w,z,wt,jt,yt,xt,uv,AP9⟩)
      OA valid
     unfold MY.Ka.AGx at value
     exact value
  intro t' P' Q' qp rg sp vz val plus
  have zv:t'= -512 ->(data.pointNumbers x m).kU=0:=by
   intro h
   exact G2R x B.den (by exact_mod_cast sp h)
  refine (AT3 x m kind AGx pr).yL.uBTw pr j level (ord x root) (H*ord x log)
   (ord x Awz - |ord x root|) (uf0 j J x) t' (uem D x)
   (ord x oI) (ord x Wg) P' vz Q' qp val plus (fun eq=>up1 (eq ▸ AGx)) rg BtH one hs zv (ucl.uy8 data x m pr) AQT Ab2 BLB BYz CMI CMH
   CMh CL9 COj CRS (MY.IA9 C1J DgP) ?_ (uhB D MG Qw x:ℤ) (Int.natCast_nonneg _) (data.u7y p2 q2 r2 MG Qw x AGx pr)
   (data.uAV5 p2 q2 r2 MG Qw x AGx pr bn (AT3 x m kind AGx pr).yL)
  intro h1 h2 h3
  obtain ⟨w,z,wt,jt,yt,xt,uv,_,_,AP9,_⟩:=DEQ h1 h2 h3
  exact ⟨w,z,wt,jt,yt,xt,uv,AP9⟩
 have CG3:=urE D ON GVB
 have BmS:=uo9 D Kw ON DaY
 have CiY:=umP D ON
 have Cxz:=u09 A B j J e Jn en df lB Zm ON
 have FHs:=G3K A B j J e Jn lB Zm root rn hRn ON FH0 EGm
 have FFg:Mb log<= -1:=utG rn hdr
 have DaC:H*Mb log<= -H:=by nlinarith only[FFg,AiW]
 obtain ⟨hdG,hdK,hdY,hdR,hdD⟩:=utx data bn qn q2 width
 have Dmc:
   4*(H*(∑ x∈ON,ord x Awz -∑ x∈ON, |ord x root|))<=
    8*(B.den.natDegree:ℤ)+((ACN (C A.eta) B.num B.den).natDegree:ℤ):=by
  rw[<-Finset.sum_sub_distrib]
  simpa only [mul_assoc] using FHs
 have hdZ:Mb zV=(B.den.natDegree:ℤ):=by
  unfold zV
  rw[uec _ _ (nzK _ B.ASI),AAJ]
 have FlS:
   H*Mb root=4*((B.den.natDegree:ℤ)+Mb kV -
    (2*Mb dV+Mb yV)+(Mb gV-Mb rV)):=by
  have hx:∀ x∈ON,H*ord x root=4*(ord x zV+ord x kV -
    (2*ord x dV+ord x yV)+(ord x gV-ord x rV)):=by
   intro x _
   obtain ⟨kind,site⟩:=ujT D Kw x
   obtain ⟨m,pr⟩:=data.point_rows p0 bn qn p2 q2 r2 Tn norm width Kw ADn x site
   exact u1K data j level e en Zm AeR root BFC BG0 rn x m pr
  have eq:=Finset.sum_congr (rfl:ON=ON) hx
  simpa only [Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum,
   yA root ON EGm,yA zV ON Brm,hdZ,
   yA kV ON Bfb,yA dV ON Bfa,
   yA gV ON BYw,yA yV ON Bfd,
   yA rV ON Bfc] using eq
 have H88:H*(JL.natDegree:ℤ)=524288+(B.den.natDegree:ℤ):=by
  have dg:=(A.uln B bn width).2
  rw[lB,natDegree_pow] at dg
  unfold H JL
  rw[natDegree_map_eq_of_injective hjK]
  exact_mod_cast dg
 let U:ℤ:=Mb A.P+Mb B.next+((ACN (C A.eta) B.num B.den).natDegree:ℤ)
 rw[mul_assoc] at Bkh
 have K2:=Bkh
 replace Bkh:4*(H*Mb Wg)<=24*(8*(B.den.natDegree:ℤ)+Y41)+
    8*max 0 (8*(B.den.natDegree:ℤ)+2*Mb (udG p q r)-4*U-4*Mb R):=by
  clear * - Bkh AiW
  omega
 have CXM:2^j*J.natDegree=524288+B.den.natDegree:=by
  have d:=(A.uln B bn width).2
  rw[lB,natDegree_pow] at d
  exact d
 have Ikq:=ucG.GXt A B j J e Jn en lB Zm CXM ON
 have FKk:4*(B.den.natDegree:ℤ)+2*H<=((ACN (C A.eta) B.num B.den).natDegree:ℤ):=by
  unfold H
  rw[add_comm]
  exact_mod_cast Dn4
 obtain ⟨mn,dz,dy,dc'⟩:=IDs A B bn width j J e lB Zm ON
 have Aa9:=ucG.usJ A B j J e Jn en lB Zm CXM ON
 have FDh:=ucG.IAq
   (fun f h y=>ucG.uADG.IBZ (algebraMap BF64 _) f h y)
   A B j J e Jn en df lB Zm CXM ON
 have Cjc:(∑x∈ON,(uhB D MG Qw x:ℤ))<=(ujD D MG Qw:ℤ):=by
  exact_mod_cast usT D MG Qw ON
 have GlS:(∑x∈ON,(uhB D MG Qw x:ℤ))+25*(∑x∈ON,max (2*ord x ds-2) 0)<=
    (ujD D MG Qw:ℤ)+(ukG tP:ℤ):=by
  exact add_le_add Cjc (by rw[Finset.mul_sum];exact Jqg tP tn ON)
 have BF5:=MY.Msw (sp:=ucl.uqW A B) GlS (m:=.f) (db:=(MG.natDegree:ℤ)) (dt:=(Qw.natDegree:ℤ))
  (δ:=(tP.natDegree:ℤ)) (R:=Mb R) (U:=U) (b:=(D.n1:ℤ)) (v:=(D.n3:ℤ))
  (a:=(((D.gj 2).natDegree:ℤ)-((uby.Px (D.gj 2)).natDegree:ℤ))) (S:=H*Mb Wg) Aa9 FDh (by positivity) mn Cxz Dmc dz dy dc'
  (dvd_mul_right _ _) hdK CiY Cjc DaC (by
  simp only[MY.CXC]
  have cast:=(Int.cast_le (R:=ℚ)).mpr Bkh
  unfold Y41 at cast
  push_cast at cast ⊢
  exact cast) (by
   intro _
   unfold Y41 at K2
   clear * - K2
   omega) (by
   intro p' d' OA eligible
   have total:=Finset.sum_nonneg (s:=ON) (fun x hx=>(BXJ x hx).1.1 p' d' OA eligible)
   simp only[MY.Ka.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,
    yA zV ON Brm,yA gV ON BYw,yA rV ON Bfc,
    yA kV ON Bfb,yA dV ON Bfa,yA yV ON Bfd,
    yA log ON B4z,yA Wg ON DaX,yA dc ON CHA,
    hdC,yA dp ON CHB,hdP,yA ds ON Ccp,hdS,CG3,BmS,hdZ,
    Ar7,Ay7] at total
   rw[hdG,hdY,hdR,hdD] at total
   exact total) (by
   intro p' d' u73 OA hn73 hp73 hl73 valid
   have total:=Finset.sum_nonneg (s:=ON) (fun x hx=>(BXJ x hx).1.2.1 p' d' u73 OA hn73 hp73 hl73 valid)
   simp only[MY.Ka.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,
    yA zV ON Brm,yA gV ON BYw,yA rV ON Bfc,
    yA kV ON Bfb,yA dV ON Bfa,yA yV ON Bfd,
    yA log ON B4z,yA Wg ON DaX,yA dc ON CHA,
    hdC,yA dp ON CHB,hdP,yA ds ON Ccp,hdS,CG3,BmS,hdZ,
    Ar7,Ay7,ucl.GAl A B ON BYw] at total
   rw[hdG,hdY,hdR,hdD] at total
   exact total) (by
   intro p' d' OA eligible
   have total:=Finset.sum_nonneg (s:=ON) (fun x hx=>(BXJ x hx).1.2.2 p' d' OA eligible)
   simp only[MY.Ka.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,
    yA zV ON Brm,yA gV ON BYw,yA rV ON Bfc,
    yA kV ON Bfb,yA dV ON Bfa,yA yV ON Bfd,
    yA log ON B4z,yA Wg ON DaX,yA dc ON CHA,
    hdC,yA dp ON CHB,hdP,yA ds ON Ccp,hdS,CG3,BmS,hdZ,
    Ar7,Ay7] at total
   rw[hdG,hdY,hdR,hdD] at total
   exact total)
 dsimp only
 constructor
 .intro e128
  have heq:min H 2048=128:=by change H=128 at e128;omega
  rw[heq] at BF5
  unfold U at BF5
  push_cast at BF5 ⊢
  exact BF5
 intro avoid128
 change H≠128 at avoid128
 have RA:=MY.RiZ t H (Mb R) (B.den.natDegree:ℤ)
   (Mb (udG p q r)) U ((ACN (C A.eta) B.num B.den).natDegree:ℤ)
   ((D.n0+D.n1:ℕ):ℤ) (D.n1:ℤ) (D.n3:ℤ) _ _ _ _ _ _ _ _ (MG.natDegree:ℤ) (Qw.natDegree:ℤ) (ujD D MG Qw:ℤ) (by positivity) (by positivity) hdK Cxz DaC Dmc CiY
   Bkh range FKk
   (fun t' P' Q' qp rg sp vz val plus=>by
    have CdW:=Finset.sum_le_sum (fun x hx=>(BXJ x hx).2 t' P' Q' qp rg sp vz val plus)
    simp only[MY.Weight.score,Finset.sum_const_zero,Finset.sum_sub_distrib,
     Finset.sum_add_distrib,<-Finset.mul_sum,
     yA zV ON Brm,yA gV ON BYw,yA rV ON Bfc,
     yA kV ON Bfb,yA dV ON Bfa,yA yV ON Bfd,
     yA oI ON EW5,yA log ON B4z,yA Wg ON DaX,
     yA dc ON CHA,hdC,yA dp ON CHB,hdP,CG3,BmS,hdZ] at CdW
    rw[hdG,hdY,hdR,hdD] at CdW
    have Cjc:(∑x∈ON,(uhB D MG Qw x:ℤ))<=(ujD D MG Qw:ℤ):=by
     exact_mod_cast usT D MG Qw ON
    exact CdW.trans (add_le_add_right (mul_le_mul_of_nonneg_left Cjc qp) _))
   (fun hh=>by
    have heq:min H 2048=16:=by omega
    have w:=BF5
    rw[heq] at w
    exact MY.SN5 w.plainB.plain (by positivity) (by positivity) (by positivity))
 rcases RA with src|lo
 .left
  have heq:min H 2048=16:=by omega
  have w:=BF5
  rw[heq] at w
  unfold U at w
  push_cast at w ⊢
  exact w
 right
 have levels:=(MY.IAz j H rfl lo).1
 right
 refine ⟨.f,min H 2048,by decide,levels,(fun _=>by omega),(fun h=>by cases h),?_⟩
 unfold U at BF5
 push_cast at BF5 ⊢
 exact ⟨BF5.plainB.plain,fun _=>BF5⟩
end GlobalBridge
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
open MY
open ubl ubY ucB ubQ
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
private theorem Cce {kind:ZR} {n:lI}
  (pr:AIk kind n) (hx:kind.threeCredit=1):
  n.RE=(if 0<n.Np then 1 else 0):=by
 apply pr.BO2
 cases kind<;>simp[ZR.threeCredit,ZR.isNode] at hx ⊢
private theorem upl {H G c:ℤ} (hH:16<=H) (hd:H∣G)
  (hc:c=G-H*((G/H)%2)) (hg:4*H<=G):4*H<=c:=by
 obtain ⟨m,rfl⟩:=hd
 rw[Int.mul_ediv_cancel_left m (by omega:H≠0)] at hc
 have hp:4<=m:=by by_contra! h;nlinarith only[h,hg,hH]
 have mm:4<=m-m%2:=by omega
 nlinarith only[mm,hH,hc]
private theorem upj {H b t:ℤ} (hH:16<=H) (ht:H*b=4*t)
  (le:4*t<=15*H):4*t<=14*H\/4*t=15*H:=by
 by_cases hb:b<=14
 .left;nlinarith only[hb,hH,ht]
 right
 nlinarith only[le,ht,hH,hb]
private theorem uzl {kind:ZR} {n:lI}
  (pr:AIk kind n) (hg:n.Np=0) (he:n.RE=1):
  n.Np-n.W4<2*n.Xq+n.RE:=by
 obtain ⟨wf,hr,src,hw,_,_⟩:=ul6 pr hg
 have ha:=pr.BmB
 have hc:=pr.A1b
 have hv:=pr.tX
 have hD:=pr.AmH
 have hF:=pr.Zd
 have hE:=pr.umD
 have hi:kind.lowAllowance=0:=by
  have hh:kind.lowAllowance=0\/kind.lowAllowance=1:=by cases kind<;>decide
  rcases hh with h|h
  .exact h
  exact (by have:=src h;omega)
 have hc1:=pr.BJv
 have hl:=pr.XC
 have shift:=pr.CLx
 have hm:=pr.B84
 have low:=pr.Avg
 have en:=pr.Bxn
 unfold lI.AXk lI.ATJ at hm
 omega
namespace MY
def IDK:Spec:=⟨-6,1,0,-2,-3,-4,1,6,-6,-6,-6,-3,-2,0,0,-6,-2,false,6,2⟩
def u1i:Spec:=⟨-6,0,-6,-4,-4,-2,0,15,-6,-6,-6,0,3,-2,-6,-6,-4,false,7,2⟩
def u8t (k:FifthJet.ABt):Spec:=
 match k with
 | .WV=>IDK
 | .aux=>u1i
 | .skip=>C6M
variable {m b ν y z:ℤ}
private theorem IDJ (h:FifthJet.ABt.uny .WV m b ν y)
  (Qw:m=0 ->0<z ->min 0 b<=y):Info IDK m b ν y z:=by
 have x:=FnY h.1 Qw
 exact ⟨x.floor,x.mult,x.plain,x.Qw,x.left,x.right,x.n1,
  fun a b=>(h.2.2.1 rfl a b).1,x.n4,x.m0,x.m1,x.m2,fun a=>(h.2.1 rfl a).2,x.m4,x.m5,
  fun a b=>⟨(h.2.1 rfl a).1 b,rfl⟩,x.m7,x.pos,x.mn,fun a b=>(h.2.2.1 rfl a b).2⟩
private theorem H9s (h:FifthJet.ABt.uny .aux m b ν y):
  Info u1i m b ν y z:=by
 have x:=HWl (z:=z) h.1
 exact ⟨x.floor,x.mult,x.plain,x.Qw,x.left,x.right,x.n1,x.n2,x.n4,
  x.m0,x.m1,x.m2,x.m3,x.m4,x.m5,x.m6,x.m7,x.pos,x.mn,h.2.2.2 rfl⟩
structure GT5 (t:ℤ) (d:Spec) (P:Weight) (Q:ℤ):Prop where
 zero:∀ {K r w e v i a H c L xT yT b z:ℤ},AtH K r w e v i a H 0 c L xT ->
  ufo t H ->0<=b ->b<=i ->4*v-3*i+b<=2*K-w ->(i=1 ->e=0) ->0<=z ->(t= -512 ->z=0) ->
  H%16=0 ->w<=r+i ->(e=1 ->w<r) ->(w<0 -> -w<=K) ->(v=1 ->e=0/\2<=r/\w<=0/\(w<0 ->1-w<=K)) ->
  Zero d H (K-r+w) z L xT yT ->∀ρ:ℤ,0<=ρ ->(8*K-4*w-34-31*i<=ρ/\(P.C+20*Q<=P.B ->0<8*K-4*w-34-31*i ->5*(8*K-4*w-34-31*i)-40*r+66<=3*ρ)) ->0<=P.localPrice K r w 0 e c L xT yT z v i b 0+Q*ρ
 X4:∀ {K r w G e v i a H c L xT yT b z:ℤ},AtH K r w e v i a H G c L xT ->
  ufo t H ->0<=b ->b<=i ->4*v-3*i+b<=2*K-w ->(i=1 ->e=1) ->(v=1 ->e=1) ->0<=z ->16∣H ->H<=G ->w<=r ->
  (2*G-i<=r\/2*G+a<=w+r) ->
  (4*(K-r+w)<=H\/(4*(K-r+w)=2*H/\0<=L)\/3*H<=4*(K-r+w)) ->
  d.low*H+d.penalty*min 0 (4*(K-r+w))<=yT ->
  0<=P.localPrice K r w G e c L xT yT z v i b e
 Wu:∀ {K r w G e v i a H c L xT yT b z:ℤ},AtH K r w e v i a H G c L xT ->
  ufo t H ->0<=b ->b<=i ->4*v-3*i+b<=2*K-w ->(i=1 ->e=1) ->0<=z ->
  (G=H\/(G=2*H/\c=G)\/(3*H<=G/\2*G<=3*c)) ->
  K=r-w ->3*w<=2*r+3*i-4*v ->(16∣H/\(v=1 ->2<=r/\e=1)) ->0<=L -> -H<=xT ->
  BHH d G H a r w i L xT yT ->0<=P.localPrice K r w G e c L xT yT z v i b e
 main:∀ {K r w G e v i a H c L xT yT b z:ℤ},AtH K r w e v i a H G c L xT ->
  ufo t H ->0<=b ->b<=i ->4*v-3*i+b<=2*K-w ->(i=1 ->e=1) ->(v=1 ->e=1) ->0<=z ->
  (G=H\/(G=2*H/\c=G)\/(G=3*H/\2*G<=3*c)\/(4*H<=G/\4*H<=c/\G-H<=c)) ->
  r<w ->w=2*G+a-r ->w<=2*r+i-4*v ->5*w<=4*G+4*r-2*e+5*i+2 ->
  (2*H<=G ->d.ADd*H<=yT) ->
  (G=2*H ->4*(K-r+w)<=9*H\/(4*(K-r+w)=10*H/\0<=L)\/11*H<=4*(K-r+w)) ->
  (G=3*H ->(4*(K-r+w)<=15*H/\(4*(K-r+w)<=14*H\/4*(K-r+w)=15*H))\/(4*(K-r+w)=16*H/\0<=L/\ -H<=xT)\/17*H<=4*(K-r+w)) ->
  (G=H ->Main d H (K-r+w) L xT yT) ->
  ∀ρ:ℤ,0<=ρ ->8*K-4*w-34-31*i<=ρ ->0<=P.localPrice K r w G e c L xT yT z v i b e+Q*ρ
theorem Ihs.fee50 {t:ℤ} {d:Spec} {P:Weight} (v:Ihs t d P):GT5 t d P 0:=by
 refine ⟨?_,v.X4,v.Wu,?_⟩
 .intro K r w e v0 i a H c L xT yT b z q rg b0 bi so src hz hsp mo hw O1 hn h3 cost ρ _ _
  simpa using v.zero q rg b0 bi so src hz hsp mo hw O1 hn h3 cost
 .intro K r w G e v0 i a H c L xT yT b z q rg b0 bi so src sv hz c0 r0 w0 u0 y0 y2 y3 y4 y5 ρ _ _
  simpa using v.main q rg b0 bi so src sv hz c0 r0 w0 u0 y0 y2 y3 y4 y5
end MY
theorem MY.uBTs {kind:ZR} {n:lI}
  (pr:AIk kind n)
  (j:ℕ) (hj:4<=j)
  (b Λ h c:ℤ) (t:ℤ) (bc:ℤ) (branch:FifthJet.Branch) (V:ℤ)
  (k:FifthJet.ABt) (S:ℤ) (P:Weight) (BLD:P.V=0) (Q:ℤ) (qp:0<=Q) (val:GT5 t (u8t k) P Q)
  (range:ufo t ((2^j:ℕ):ℤ)) (bc0:0<=bc) (bci:bc<=kind.lowAllowance)
  (so:4*kind.threeCredit-3*kind.lowAllowance+bc<=n.Akp)
  (hsp:t= -512 ->n.kU=0):
  let H:ℤ:=((2 ^ j:ℕ):ℤ)
  let r:=2*n.Xq+n.RE
  let w:=n.Np-n.W4
  let δ:=kind.lowAllowance
  let v:=kind.threeCredit
  let G:=n.Np
  let K:=n.tE
  let e:=n.RE
  H∣G ->H∣n.kU ->
  c=G-H*((G/H) % 2) ->
  H*b=4*(n.kU+K-r+w) ->
  -H<=Λ ->(b % 2=0 ->0<=Λ) ->
  -2<=h ->(G=0 ->4∣b ->0<=h) ->(4∣b -> -1<=h) ->
  (G=H ->0<b ->b % 4=1 ->0<=h) ->
  (G=0 ->b= -1 -> -1<=h) ->
  FifthJet.Local branch (G/H) b 0 (Λ/H) V ->
  (0<n.kU ->0<=V) ->
  FifthJet.ABt.uny k (G/H) b 0 S ->
  (k=.WV ->G/H=0 ->0<n.kU ->min 0 b<=S) ->
  (0<G ->0<n.leading+2*G-w-r ->0<G+n.AOs-n.ABa ->
   b=0/\∃ ν:ℤ,0<ν/\
    4*min (n.leading+2*G-w-r) (G+n.AOs-n.ABa)<=H*ν/\
    H*(ν-ν % 2)<=Λ/\ν-2<=h/\(4<=ν ->3<=h)/\
    FifthJet.Local branch (G/H) b ν (Λ/H) V/\FifthJet.ABt.uny k (G/H) b ν S) ->
  ∀ρ:ℤ,0<=ρ ->(8*K-4*w-34-31*δ<=ρ/\(P.C+20*Q<=P.B ->0<8*K-4*w-34-31*δ ->5*(8*K-4*w-34-31*δ)-40*r+66<=3*ρ)) ->
  0<=P.score K r w G e c Λ (H*h) (H*V) n.kU v δ bc (if 0<G then e else 0) (H*S)+Q*ρ:=by
 intro H r w δ v G K e AQT Ab2 hc hb hL hL0 hh Tj SX mZ hp yL Qw AP9 AA0 A8T ρ qn qh
 let spec:=u8t k
 let τ:=S
 have eq:P.score K r w G e c Λ (H*h) (H*V) n.kU v δ bc
   (if 0<G then e else 0) (H*S)=P.localPrice K r w G e c Λ (H*h) (H*τ)
   n.kU v δ bc (if 0<G then e else 0):=by
  unfold Weight.score Weight.localPrice τ
  rw[BLD]
  ring
 rw[eq]
 have step (ν:ℤ) (_:FifthJet.Local branch (G/H) b ν (Λ/H) V)
   (w0:FifthJet.ABt.uny k (G/H) b ν S):Info spec (G/H) b ν τ n.kU:=by
  unfold spec τ
  cases k with
  | WV=>exact IDJ w0 (AA0 rfl)
  | aux=>exact H9s w0
  | skip=>exact Dm9 w0.1
 have lp:=step 0 yL AP9
 obtain ⟨hH,YF,_,_⟩:=BhO j hj
 obtain ⟨hc0,hGcase,hG2⟩:=unj H G c hH pr.Awx AQT hc
 obtain ⟨hr,_,hK,hs,BQq,he1,hi,hv,hv1,src⟩:=uod pr
 have he:e=0\/e=1:=pr.A7M
 have hi':0<=δ:=OC hi
 have hz:0<=n.kU:=pr.BFv
 have hX: -2*H<=H*h:=by nlinarith only[hH,hh]
 have hr0:0<=r:=by
  by_cases h:n.Np=0
  .exact (ul6 pr h).2.1
  have hgp:0<n.Np:=by have:=pr.Awx; clear * - this h; omega
  by_cases hd:n.Np<=n.ABa
  .have:=(unb pr hgp hd).2.1
   clear * - this hgp hi; omega
  exact (ukb pr hgp (lt_of_not_ge hd)).2.2.1
 have hv':v+δ<=1:=by
  by_cases h:v=1
  .have:=(hv1 h).1; clear * - this h; omega
  clear * - h hv hi; omega
 have q:AtH K r w e v δ n.leading H G c Λ (H*h):=
  ⟨hH,hc0,hL,hX,OC he,hi',OD hv hv',hr0,pr.BL8,hK,hs,
   fun h=>⟨(hv1 h).2.1,(hv1 h).2.2.1,(hv1 h).2.2.2.1⟩,
   fun h=>by
    rcases he with h'|h'
    .rw[h'];exact hr0
    rw[h'];exact he1 h h',
   by unfold r e; clear * - hj; omega⟩
 have so':4*v-3*δ+bc<=2*K-w:=by
  unfold v δ K w
  linarith only[so,pr.BTx,pr.det_eq]
 rcases hGcase with h0|hg
 .obtain ⟨_,_,src0,hw,hn,hv3⟩:=ul6 pr h0
  rw[h0] at q lp ⊢
  rw[ite_eq_right (lt_irrefl (0:ℤ))]
  have zz:=DnE (K-r+w) hH hz Ab2
   (by linarith only[hb]) hL0 (Tj h0) (hp h0) lp
  have BbF:H%16=0:=Int.emod_eq_zero_of_dvd YF
  have Cmm:v=1 ->e=0:=by
   intro hx
   have hY:=Cce pr hx
   change n.Np=0 at h0
   rw[h0] at hY
   simpa [e] using hY
  exact val.zero q range bc0 bci so' src0 hz hsp BbF hw (uzl pr h0) hn (fun h=>⟨Cmm h,hv3 h⟩) zz ρ qn qh
 have gp:0<G:=OD hH hg
 have zz:n.kU=0:=by rcases pr.A3N with h|h<;>clear * - h gp<;>omega
 have hgh:H<=G:=OD hH hg
 have hm:=upk hH AQT hc hgh
 rw[ite_eq_left gp]
 have he':=src gp
 have Bzx:v=1 ->e=1:=by
  intro hx
  have hY:=Cce pr hx
  change 0<n.Np at gp
  rw[ite_eq_left gp] at hY
  exact hY
 have X4:w<=r ->(2*G-δ<=r\/2*G+n.leading<=w+r) ->
   0<=P.localPrice K r w G e c Λ (H*h) (H*τ) n.kU v δ bc e:=by
  intro hw ca
  have py:=uqu (K:=K) (r:=r) (w:=w) hH (by linarith only[hb,zz]) hL0
  exact val.X4 q range bc0 bci so' he' Bzx hz YF hgh hw ca py
   (EHN hH (by linarith only[hb,zz]) lp)
 by_cases hcG:n.Np<=n.ABa
 .obtain ⟨_,h2g,hw⟩:=unb pr gp hcG
  exact add_nonneg (X4 hw (Or.inl h2g)) (mul_nonneg qp qn)
 obtain ⟨_,hθ,_,hLs,hv3⟩:=ukb pr gp (lt_of_not_ge hcG)
 by_cases hLf:0<n.leading+2*G-w-r
 .obtain ⟨hb0,ν,hν,hMin,hΛ,hx,hx4,one,two⟩:=A8T gp hLf hLs
  have hkw:K=r-w:=by rw[hb0,zz] at hb;linarith only[hb]
  have h3w:3*w<=2*r+3*δ-4*v:=by
   rcases hv with h|h
   .by_cases hgt:2*w>r+2*δ
    .linarith only[BQq hgt,hθ,hkw,h]
    linarith only[hgt,hkw,hK,hi',h]
   have:=(hv1 h).2.2.1
   linarith only[this,h,hkw,hi']
  have CZP:4*(n.leading+2*G-w-r)<=H*ν\/4*G-2*(r+δ)<=H*ν:=by
   have:=pr.AmB
   have:=pr.uiX
   rcases min_cases (n.leading+2*G-w-r) (G+n.AOs-n.ABa) with h|h
   .rw[h.1] at hMin
    exact Or.inl hMin
   rw[h.1] at hMin
   right
   linarith only[pr.uiX,pr.AmB,hr,hMin]
  have hhL:0<=Λ:=hL0 (by rw[hb0];decide)
  have hhX: -H<=H*h:=by nlinarith only[hH,SX (by rw[hb0];exact dvd_zero 4)]
  have haG:G=H\/(G=2*H/\c=G)\/(3*H<=G/\2*G<=3*c):=by
   rcases hm with hs'|hs'|hs'|hs'
   .exact .inl hs'
   .exact .inr (.inl hs')
   .exact .inr (.inr ⟨le_of_eq hs'.1.symm,hs'.2⟩)
   .exact .inr (.inr ⟨OD hs' hH,OD hs' hH⟩)
  have nw:=CG4 hH AQT hg (step ν one two) hb0 hν CZP hΛ hx hx4
  have Cmm:v=1 ->e=1:=by
   intro hx
   have hY:=Cce pr hx
   change 0<n.Np at gp
   rw[ite_eq_left gp] at hY
   exact hY
  exact add_nonneg (val.Wu q range bc0 bci so' he' hz haG hkw h3w ⟨YF,fun h=>⟨hv3 h,Cmm h⟩⟩ hhL hhX nw) (mul_nonneg qp qn)
 by_cases hw:w<=r
 .exact add_nonneg (X4 hw (Or.inr (OC hLf))) (mul_nonneg qp qn)
 obtain ⟨_,_,_,_,ATR⟩:=uwK pr (OD hH hgh) (lt_of_not_ge hw)
 rcases ATR with ⟨hwr,_,h2r,_,h5,_⟩|KG
 .have ht:H*b=4*(K-r+w):=by linarith only[zz,hb]
  have hw':r<w:=lt_of_not_ge hw
  have ht0:0<=K-r+w:=by clear * - hw' hK hi; omega
  have tm:=uve hH ht hL0 SX
  have m2:2*H<=G ->spec.ADd*H<=H*τ:=by
   intro mg
   have mt:2<=G/H:=(Int.le_ediv_iff_mul_le (by clear * - hH; omega:0< H)).mpr mg
   have bt:0<=b:=by by_contra! h';nlinarith only[ht,ht0,h',hH]
   nlinarith only[lp.mult mt bt,hH]
  have ch:G-H<=c:=by
   have m0:(G/H)%2<=1:=OC hH
   nlinarith only[hc,hH,m0]
  have hm':G=H\/(G=2*H/\c=G)\/(G=3*H/\2*G<=3*c)\/(4*H<=G/\4*H<=c/\G-H<=c):=by
   rcases hm with hs'|hs'|hs'|hs'
   .exact .inl hs'
   .exact .inr (.inl hs')
   .exact .inr (.inr (.inl hs'))
   .exact .inr (.inr (.inr ⟨hs'.1,upl hH AQT hc hs'.1,ch⟩))
  exact val.main q range bc0 bci so' he' Bzx hz hm' hw' hwr h2r h5 m2 (fun _=>tm.1)
   (fun _=>tm.2.imp (fun le=>⟨le,upj hH ht le⟩) id)
   (fun hq=>Cp0 hH ht ht0 hL0 SX (mZ hq) lp hq) ρ qn qh.1
 exact False.elim (hLf KG.2.2.2.2.2.1)
