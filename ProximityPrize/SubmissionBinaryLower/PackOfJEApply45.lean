import ProximityPrize.SubmissionBinaryLower.FastF73
import ProximityPrize.SubmissionBinaryLower.PoleBonus72
import ProximityPrize.SubmissionBinaryLower.Special53
import ProximityPrize.SubmissionBinaryLower.PEMoveP48
import ProximityPrize.SubmissionBinaryLower.PointF1665
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000
variable {db dt back δ R z K U y low b v a:ℚ}
theorem uCSK (h:upH .f 16 db dt back δ R z K U y low b v a)
  (db0:0<=db) (dt0:0<=dt) (δ0:0<=δ):
  uAF4 R z K U y low b v:=by
 obtain⟨j,c,x,S,band,fee,all⟩:=h
 have row:=all ⟨600496274,300248277,-281846351,100000200,132931248,-232930848,-48721459,0,31234555,160425736,0,42104884,-89588448,16708008,9382748,0,1735250⟩ ⟨by decide,by decide,by decide,uC7R⟩
 norm_num[Line53.total,Line53.offset] at row
 simp only[Fee53] at fee
 unfold uAF4
 linarith only[db0,dt0,δ0,band.cap,band.cc,band.xx,fee,row]
theorem uCSL (h:upH .p 16 db dt back δ R z K U y low b v a)
  (db0:0<=db) (dt0:0<=dt) (δ0:0<=δ):
  u7e R z K U y low b v a:=by
 obtain⟨j,c,x,S,band,fee,all⟩:=h
 have row:=all ⟨560588055,280249196,-263977135,100000200,118268338,-218267938,-71822490,5514864,17966444,160792812,0,23222914,-57733685,15812170,5450237,3166738,4405429⟩ ⟨by decide,by decide,by decide,uC7V⟩
 norm_num[Line53.total,Line53.offset] at row
 simp only[Fee53] at fee
 unfold u7e
 linarith only[db0,dt0,δ0,band.cap,band.cc,band.xx,fee,row]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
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
private lemma nzK (f:K[X]) (h:f≠0):planeMap f≠0 :=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
attribute [local irreducible] uhB ujD Ndom
theorem heavy79_sum (D:ubN) (cut pole t:K[X]) (tn:t≠0) (s:Finset L) (h:ui8 D⊆s):
 (∑ x∈s,ubf.bonus79 (uem D x) (uhB D cut pole x) (2*ord x (ext (planeMap t))))=(heavy79 D cut pole t:ℤ):=by
 unfold ubf.bonus79
 rw[<-Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
 let f:I ↪ L:=⟨fun i=>jK (BinaryIRSProfile.domain i),(jK).injective.comp BinaryIRSProfile.domain.injective⟩
 have root (i:I):2*ord (f i) (ext (planeMap t))=0↔t.eval (BinaryIRSProfile.domain i)≠0:=by
  rw[ucj]
  have r:=(rootMultiplicity_pos ((Polynomial.map_ne_zero_iff (jK).injective).mpr tn) (x:=f i))
  change 0<(t.map jK).rootMultiplicity (f i)↔(t.map jK).eval (jK (BinaryIRSProfile.domain i))=0 at r
  rw[eval_map_algebraMap,aeval_algebraMap_apply_eq_algebraMap_eval,map_eq_zero_iff _ (jK).injective] at r
  change _ ↔ ¬ t.eval (BinaryIRSProfile.domain i)=0
  rw[<-r]
  omega
 have ok (x:L):0<uem D x↔x∈ui8 D:=by unfold uem;split<;>simp_all only [lt_self_iff_false,Int.zero_lt_one,not_false_eq_true]
 unfold heavy79
 rw[<-Finset.card_map (f:=f)]
 congr 2
 ext x
 simp only[Finset.mem_filter,ok,Finset.mem_map,Finset.mem_univ,true_and,Nat.cast_pos]
 constructor
 .rintro⟨_,hx,pp,oo⟩
  change x∈(Finset.univ.filter fun i:I=>D.k i=1).map f at hx
  obtain⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
  exact⟨i,⟨(Finset.mem_filter.mp hi).2,(root i).mp oo,pp⟩,rfl⟩
 .rintro⟨i,⟨hk,ht,hp⟩,rfl⟩
  have hx:f i∈ui8 D:=Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,hk⟩,rfl⟩
  exact⟨h hx,hx,hp,(root i).mpr ht⟩
theorem uA9v
  (data:A.TerminalData B r) (cut pole T₀:K[X]) (tn:T₀≠0) (cn:cut≠0) (pn:pole≠0) (moved:um0 data cut pole T₀) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Tn:T≠0) (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<535573)
  (cap:∀ i,D.k i<=3)
  (primitive:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (j:ℕ) (level:4<=j) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
  (C₄ root:EL) (cPow:C₄^4=ext (A.terminalV B)*ext data.S*ext (A.terminalY B))
  (ratioPow:upA A B j e C₄=root^(2^(j-4)))
  (hdr:rationalDerivative root≠0)
  (hRn:hasseR (J.map jK) (e.map jK) (ratModel root).num (ratModel root).denom≠0)
  (t:ubf.Window) (range:t.bound ((2^j:ℕ):ℤ))
  (tnsp:t≠.sp)
  (hrange:t=.h512->((2^j:ℕ):ℤ)=512\/1024<=((2^j:ℕ):ℤ))
  (first45:FifthJet.Trial.Zero45 (J.map jK) (e.map jK) root)
  (second45:¬ FifthJet.Trial.uADh (J.map jK) (e.map jK) root) :
  let degR:ℚ:=spatialDegree R
  let zDen:ℚ:=(B.den.natDegree:ℤ)
  let degK:ℚ:=spatialDegree (udG p q r)
  let degY:ℚ:=((alphaY (C A.eta) B.num B.den).natDegree:ℤ)
  let degU:ℚ:=(spatialDegree A.P:ℚ)+(spatialDegree B.next:ℚ)+degY
  let nLow:ℚ:=((D.n0+D.n1:ℕ):ℤ)
  let nOne:ℚ:=(D.n1:ℤ)
  let nThree:ℚ:=(D.n3:ℤ)
  (((2^j:ℕ):ℤ)=128 ->
   ubf.uiR .f 128 (cut.natDegree:ℚ) (pole.natDegree:ℚ) (ujD D cut pole:ℚ) (T₀.natDegree:ℚ) degR zDen degK degU degY nLow nOne nThree (((D.gj 2).natDegree:ℚ)-((uby.denominator (D.gj 2)).natDegree:ℚ)) (ukG T₀) (ucl.uqW A B) (heavy79 D cut pole T₀)) /\
  (((2^j:ℕ):ℤ)≠128 ->
  ubf.uiR .f 16 (cut.natDegree:ℚ) (pole.natDegree:ℚ) (ujD D cut pole:ℚ) (T₀.natDegree:ℚ) degR zDen degK degU degY nLow nOne nThree (((D.gj 2).natDegree:ℚ)-((uby.denominator (D.gj 2)).natDegree:ℚ)) (ukG T₀) (ucl.uqW A B) (heavy79 D cut pole T₀) \/
  ubf.uADF (cut.natDegree:ℚ) (pole.natDegree:ℚ) (ujD D cut pole:ℚ) (T₀.natDegree:ℚ) degR zDen degK degU degY nLow nOne nThree (((D.gj 2).natDegree:ℚ)-((uby.denominator (D.gj 2)).natDegree:ℚ)) (ukG T₀) (ucl.uqW A B) (heavy79 D cut pole T₀)):=by
 let H:ℤ:=((2^j:ℕ):ℤ)
 let JL:=J.map jK
 let eL:=e.map jK
 let P:=(ratModel root).num
 let Q:=(ratModel root).denom
 let Rexpr:=hasseR JL eL P Q
 let log:=rationalDerivative root/root
 have hjK:Function.Injective jK:=(algebraMap K L).injective
 have hJnL:JL≠0:=(Polynomial.map_ne_zero_iff hjK).mpr Jn
 have lift (w:E) (wn:w≠0):ext w≠0:=(_root_.map_ne_zero ext).mpr wn
 have rn:root≠0:=fun hz=>hdr (by
  rw[hz,<- map_zero (algebraMap L[X] EL),ufU,derivative_zero,map_zero])
 have hr1:root+1≠0:=fun hz=>hdr (by
  have h1:root=1:=(eq_neg_of_add_eq_zero_left hz).trans (CharTwo.neg_eq _)
  rw[h1,<- map_one (algebraMap L[X] EL),ufU,derivative_one,map_zero])
 obtain⟨hPn,hQn,hcopPQ,hord_root,hlog_rel,_,rootPlus⟩:=utr root rn
 obtain⟨hWn,hord_log⟩:=hlog_rel hdr
 let gV:=ext (planeMap (A.secondG B))
 let rV:=ext R
 let kV:=ext A.terminalK
 let dV:=ext (A.terminalD B)
 let yV:=ext (A.terminalY B)
 let zV:=ext (planeMap B.den)
 have hHpos:0<H:=by unfold H;positivity
 have henL:eL≠0:=(Polynomial.map_ne_zero_iff hjK).mpr en
 have dfL:(JL*eL).derivative≠0:=by
  unfold JL eL
  rw[<- Polynomial.map_mul,derivative_map]
  exact(Polynomial.map_ne_zero_iff hjK).mpr df
 have copL (x:L) (hx:(JL.rootMultiplicity x:ℤ)=1):(eL.rootMultiplicity x:ℤ)=0:=by
  obtain⟨kind,atSite⟩:=ujT D cap x
  obtain⟨m,pr⟩:=data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite
  have hg:(data.pointNumbers x m).secondNumerator=H*(JL.rootMultiplicity x:ℤ):=by
   change ord x (ext (planeMap (A.secondG B)))=_
   rw[gPow,map_pow,map_pow,ord_pow x (lift _ (nzK _ Jn)),ucj]
  have he:(data.pointNumbers x m).secondDenominator=H*(eL.rootMultiplicity x:ℤ):=by
   change ord x (ext (planeMap B.den))=_
   rw[dPow,map_pow,map_pow,ord_pow x (lift _ (nzK _ en)),ucj]
  rw[hx,mul_one] at hg
  have nz:(data.pointNumbers x m).secondNumerator≠0:=by rw[hg];exact hHpos.ne'
  have h0:(data.pointNumbers x m).secondDenominator=0:=by
   exact pr.coprime_second.resolve_left nz
  rw[h0] at he
  exact(mul_eq_zero.mp he.symm).resolve_left hHpos.ne'
 have denL:(B.den.natDegree:ℤ)=H*(eL.natDegree:ℤ):=by
  unfold eL H
  rw[dPow,natDegree_pow,natDegree_map_eq_of_injective hjK,Nat.cast_mul]
 have minY43:2*2^j+4*B.den.natDegree<=(alphaY (C A.eta) B.num B.den).natDegree:=by
  have hj:=A.uAA8 B bn width j J e gPow dPow
  obtain⟨low,high,ld,_,split⟩:=uABM j hj
  have deg:=A.u0d B j J e gPow dPow low high ld split
  rw[deg]
  exact le_max_left _ _
 have minY:4*B.den.natDegree<=(alphaY (C A.eta) B.num B.den).natDegree :=
  (Nat.le_add_left _ _).trans minY43
 let Y41:=((alphaY (C A.eta) B.num B.den).natDegree:ℤ)-4*(B.den.natDegree:ℤ)
 have Y41n:0<=Y41:=by clear*-minY Y41;unfold Y41;omega
 have capsL (i:ℕ) :
   4*H*((eL*hasseDeriv i JL+JL*hasseDeriv i eL).natDegree:ℤ) <=
   8*(B.den.natDegree:ℤ)+Y41:=by
  change 4*H*((hasseD i (J.map jK) (e.map jK)).natDegree:ℤ)<=_
  rw[hasseD_map,natDegree_map_eq_of_injective hjK]
  have h:=Int.ofNat_le.mpr (uBFi A B j J e gPow dPow i minY)
  simp only[Nat.cast_add,Nat.cast_mul] at h
  unfold H Y41
  norm_num only [Nat.cast_ofNat] at h
  linarith only[h]
 have tight72 (i:ℕ) :
   4*H*((eL*hasseDeriv i JL+JL*hasseDeriv i eL).natDegree:ℤ) <=
   8*(B.den.natDegree:ℤ)+(Y41-2*H):=by
  change 4*H*((hasseD i (J.map jK) (e.map jK)).natDegree:ℤ)<=_
  rw[hasseD_map,natDegree_map_eq_of_injective hjK]
  have h:=Int.ofNat_le.mpr (uBFj A B j J e gPow dPow i minY43)
  simp only[Nat.cast_add,Nat.cast_mul] at h
  unfold H Y41
  norm_num only [Nat.cast_ofNat] at h
  linarith only[h]
 have hdeg39:eL.natDegree<=JL.natDegree:=by
  unfold eL JL
  rw[natDegree_map_eq_of_injective hjK,natDegree_map_eq_of_injective hjK]
  have dg:=(A.uln B bn width).2
  rw[gPow,dPow,natDegree_pow,natDegree_pow] at dg
  apply Nat.le_of_mul_le_mul_left _ (by positivity:0<2^j)
  clear*-dg
  omega
 obtain⟨mode,jet,jetNZ,jetCap0,jetLocal,_,sel,W,Wn,capW,atW,R2,R2nz,cap20,at2⟩ :=
  FifthJet.Trial.uCZt JL eL hJnL henL dfL copL root rn hr1 hdr H (B.den.natDegree:ℤ)
   Y41 hHpos denL Y41n capsL hdeg39
 obtain⟨Wg,Wgn,capG,atG⟩ :=
  (FifthJet.Trial.uCZv JL eL hJnL henL dfL copL root rn hr1 H (B.den.natDegree:ℤ)
   (Y41-2*H) hHpos denL (by unfold Y41 H;clear*-minY43;omega) tight72 hdeg39 first45 second45)
 have jetCap:H*spatialDegree jet<=FifthJet.Price mode (B.den.natDegree:ℤ)
   ((alphaY (C A.eta) B.num B.den).natDegree:ℤ):=by
  refine jetCap0.trans ?_
  clear*-mode Y41
  unfold Y41
  cases mode<;>simp only[FifthJet.Price]<;>omega
 have cap2:4*H*spatialDegree R2<=3*(8*(B.den.natDegree:ℤ)+
   ((alphaY (C A.eta) B.num B.den).natDegree:ℤ)):=by
  refine cap20.trans ?_
  clear*-Y41
  unfold Y41
  omega
 let dp:=ext (planeMap pole)
 let dc:=ext (planeMap cut)
 let ds:=ext (planeMap T₀)
 let lead:=planeMap (D.gj 2)
 let sites:Finset L:=((((((terminalSupport dp∪(terminalSupport (ext lead)∪((D.gj 2).map jK).roots.toFinset))∪terminalSupport dc)∪terminalSupport ds)∪(terminalSupport Wg∪terminalSupport R2))∪((terminalSupport W∪terminalSupport zV)∪(terminalSupport gV∪terminalSupport rV)))∪(((terminalSupport kV∪terminalSupport dV)∪(terminalSupport yV∪terminalSupport log))∪((terminalSupport Rexpr∪terminalSupport root)∪(uil D∪(terminalSupport jet∪ui8 D)))))
 have hsub_ds:terminalSupport ds⊆sites:=((((SR48).trans SL48).trans SL48).trans SL48)
 have hdS:spatialDegree ds=(T₀.natDegree:ℤ):=by
  unfold ds
  rw[uec _ _ (nzK _ tn),spatialDegree_algebraMap]
 have hsub_dp:terminalSupport dp⊆sites:=(((((SL48).trans SL48).trans SL48).trans SL48).trans SL48).trans SL48
 have hdP:spatialDegree dp=(pole.natDegree:ℤ):=by
  unfold dp
  rw[uec _ _ (nzK _ pn),spatialDegree_algebraMap]
 have hsub_dc:terminalSupport dc⊆sites:=(((((((SR48).trans SL48)).trans SL48)).trans SL48)).trans SL48
 have hdC:spatialDegree dc=(cut.natDegree:ℤ):=by
  unfold dc
  rw[uec _ _ (nzK _ cn),spatialDegree_algebraMap]
 have hsub_Wg:terminalSupport Wg⊆sites:=((((((SL48).trans SR48)).trans SL48)).trans SL48)
 have hsub_2:terminalSupport R2⊆sites:=((((((SR48).trans SR48)).trans SL48)).trans SL48)
 have hsub_W:terminalSupport W⊆sites:=((((((SL48).trans SL48)).trans SR48)).trans SL48)
 have hsub_z:terminalSupport zV⊆sites:=((((((SR48).trans SL48)).trans SR48)).trans SL48)
 have hsub_g:terminalSupport gV⊆sites:=((((((SL48).trans SR48)).trans SR48)).trans SL48)
 have hsub_r:terminalSupport rV⊆sites:=((((((SR48).trans SR48)).trans SR48)).trans SL48)
 have hsub_k:terminalSupport kV⊆sites:=((((((SL48).trans SL48)).trans SL48)).trans SR48)
 have hsub_d:terminalSupport dV⊆sites:=((((((SR48).trans SL48)).trans SL48)).trans SR48)
 have hsub_y:terminalSupport yV⊆sites:=((((((SL48).trans SR48)).trans SL48)).trans SR48)
 have hsub_log:terminalSupport log⊆sites:=((((((SR48).trans SR48)).trans SL48)).trans SR48)
 have hsub_R:terminalSupport Rexpr⊆sites:=((((((SL48).trans SL48)).trans SR48)).trans SR48)
 have hsub_root:terminalSupport root⊆sites:=((((((SR48).trans SL48)).trans SR48)).trans SR48)
 have hsub_th:uil D⊆sites:=((((((SL48).trans SR48)).trans SR48)).trans SR48)
 have hsub_jet:terminalSupport jet⊆sites:=((((((((SL48).trans SR48)).trans SR48)).trans SR48)).trans SR48)
 have hsub_one:ui8 D⊆sites:=((((((((SR48).trans SR48)).trans SR48)).trans SR48)).trans SR48)
 have sa:terminalSupport (ext lead)⊆sites:=by intro x hx;simp only[sites,Finset.mem_union,hx,true_or,or_true]
 let odd (x:L):=ord x (ext lead)%2
 have osum:(∑ x∈sites,odd x)=((uby.denominator (D.gj 2)).natDegree:ℤ):=by
  have h:=unq jK (D.gj 2) D.ucc sites (by intro x hx;simp only[sites,Finset.mem_union,hx,true_or,or_true])
  rw[h,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only[odd,lead]
  rw[ucj];omega
 have asum:(∑ x∈sites,ord x (ext lead))=((D.gj 2).natDegree:ℤ):=by
  rw[ucW (ext lead) sites sa,uec jK lead (nzK _ D.ucc)]
  exact spatialDegree_algebraMap _
 have hpoint:∀ x∈sites,
   (((∀(p':ℤ) (d':ubf.Line53),ubf.ubJ p' H->ubf.ub6 .f p' d' ->
    0<=d'.val (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp-ord x ds)
     (ord x yV) (ord x gV-ord x rV+ord x dc-ord x ds) (ord x (ext lead)-odd x-d'.offset*ord x dp) (ord x gV) (uf0 j J x)
     (uem D x) (udQ D x) (ucY D x) (uhB D cut pole x:ℤ)
     (2*ord x ds) (ord x zV) (H*ord x log) (H*(ord x Rexpr-|ord x root|)) (H*ord x Wg)
     (if 0<ord x gV then ord x yV else 0)) /\
    (∀(p':ℤ) (d':ubf.Line53) (c79:ℤ),ubf.ubJ p' H->ubf.ub79 .f p' d' c79 ->
    0<=d'.val (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp-ord x ds)
     (ord x yV) (ord x gV-ord x rV+ord x dc-ord x ds) (ord x (ext lead)-odd x-d'.offset*ord x dp) (ord x gV) (uf0 j J x)
     (uem D x) (udQ D x) (ucY D x) (uhB D cut pole x:ℤ)
     (2*ord x ds) (ord x zV) (H*ord x log) (H*(ord x Rexpr-|ord x root|)) (H*ord x Wg)
     (if 0<ord x gV then ord x yV else 0)+c79*ubf.bonus79 (uem D x) (uhB D cut pole x) (2*ord x ds))) /\
   (∀(p':ℤ) (d':ubf.Line53) (u73:ℤ),ubf.ubJ p' H->0<=d'.n->0<=d'.p->0<=d'.l->ubf.RulesSp73 .f p' d' u73 ->
    0<=d'.val (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp-ord x ds)
     (ord x yV) (ord x gV-ord x rV+ord x dc-ord x ds) (ord x (ext lead)-odd x-d'.offset*ord x dp) (ord x gV) (uf0 j J x)
     (uem D x) (udQ D x) (ucY D x) (uhB D cut pole x:ℤ)
     (2*ord x ds) (ord x zV) (H*ord x log) (H*(ord x Rexpr-|ord x root|)) (H*ord x Wg)
     (if 0<ord x gV then ord x yV else 0)+u73*ucl.upo A B x) /\
   (∀(p':ℤ) (d':ubf.Line53),ubf.ubJ p' H->ubf.u9U .f p' d' ->
    0<=d'.val (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp-ord x ds)
     (ord x yV) (ord x gV-ord x rV+ord x dc-ord x ds) (ord x (ext lead)-odd x-d'.offset*ord x dp) (ord x gV) (uf0 j J x)
     (uem D x) (udQ D x) (ucY D x) ((uhB D cut pole x:ℤ)+25*max (2*ord x ds-2) 0)
     (2*ord x ds) (ord x zV) (H*ord x log) (H*(ord x Rexpr-|ord x root|)) (H*ord x Wg)
     (if 0<ord x gV then ord x yV else 0))) /\
   (∀ (t':ℤ) (P':ubf.Weight) (Q':ℤ),0<=Q'->ubf.ufo t' H->(t'= -512->(B.den.natDegree:ℤ)=0) ->
    P'.V=0->ubf.ValidP50 t' ubf.ubM P' Q'->0<=P'.A/\0<=P'.B/\P'.C+4*Q'<=P'.B ->
   0<=P'.score (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp) (ord x gV-ord x rV+ord x dc)
    (ord x gV) (ord x yV) (uf0 j J x) (H*ord x log)
    (H*(ord x Rexpr - |ord x root|)) (H*ord x jet) (ord x zV) (udQ D x)
    (ucY D x) (uem D x) (if 0< ord x gV then ord x yV else 0) (H*ord x Wg)+Q'*(uhB D cut pole x:ℤ)):=by
  intro x _
  obtain⟨kind,atSite⟩:=ujT D cap x
  obtain⟨m,pr⟩:=data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite
  obtain⟨_,hδ_eq,hv_eq⟩:=atSite.site_values
  rw[hδ_eq,hv_eq]
  have hpowG:=uk9 j J Jn x
  have hpowE:=uk9 j e en x
  dsimp only at hpowG hpowE
  rw[<- gPow] at hpowG
  rw[<- dPow] at hpowE
  have hGdiv:H∣(data.pointNumbers x m).secondNumerator :=
   Int.dvd_iff_emod_eq_zero.mpr hpowG.2.1
  have hzdiv:H∣(data.pointNumbers x m).secondDenominator :=
   Int.dvd_iff_emod_eq_zero.mpr hpowE.2.1
  have hc_eq:uf0 j J x =
    (data.pointNumbers x m).secondNumerator-H*((data.pointNumbers x m).secondNumerator/H % 2):=by
   change uf0 j J x =
    ord x (ext (planeMap (A.secondG B)))-H*(ord x (ext (planeMap (A.secondG B)))/H % 2)
   have hGdiv':((2^j:ℕ):ℤ)∣ord x (ext (planeMap (A.secondG B))):=hGdiv
   dsimp only[H]
   rw[hpowG.2.2.1,mul_sub,Int.mul_ediv_cancel' hGdiv']
  have hb_eq:=u1K data j level e en dPow C₄ root cPow ratioPow rn x m pr
  have hlog_bounds:=uAUJ x hPn hQn hcopPQ hWn
  have hΛ_lo:-H<=H*ord x log:=by
   rw[hord_log x,hord_root x]
   have h1:=hlog_bounds.1;nlinarith only[h1,hHpos]
  have hΛ_ev:ord x root % 2=0->0<=H*ord x log:=by
   intro hev
   rw[hord_log x,hord_root x]
   have h2:=hlog_bounds.2 (by rwa [<- hord_root x]);nlinarith only[h2,hHpos]
  have hh_lo:-2<=ord x Rexpr - |ord x root|:=by
   rw[hord_root x];exact uAFp x hJnL hPn hQn hcopPQ hRn
  have hJmult:(data.pointNumbers x m).secondNumerator=H*(JL.rootMultiplicity x:ℤ):=by
   change ord x (ext (planeMap (A.secondG B)))=_
   rw[gPow,map_pow,map_pow,ord_pow x (lift _ (nzK _ Jn)),ucj]
  have hh_unit:(data.pointNumbers x m).secondNumerator=0->4∣ord x root ->
    0<=ord x Rexpr - |ord x root|:=by
   intro hG0 h4b
   have hJ0:JL.rootMultiplicity x=0:=by
    rw[hG0] at hJmult
    have:(JL.rootMultiplicity x:ℤ)=0:=by nlinarith only[hJmult,hHpos]
    clear*-this
    omega
   rw[hord_root x] at h4b ⊢
   exact(u0Q x hJnL hPn hQn hcopPQ hRn h4b).2 hJ0
  have hh_pole:(data.pointNumbers x m).secondNumerator=0->ord x root=-1 ->
    -1<=ord x Rexpr - |ord x root|:=by
   intro hG0 hb
   have hJ0:JL.rootMultiplicity x=0:=by
    rw[hG0] at hJmult
    have:(JL.rootMultiplicity x:ℤ)=0:=by nlinarith only[hJmult,hHpos]
    clear*-this
    omega
   rw[hord_root x] at hb ⊢
   exact uAUI x hJnL hPn hQn hcopPQ hRn hJ0 hb
  have hh_4:4∣ord x root -> -1<=ord x Rexpr - |ord x root|:=by
   intro h4b
   rw[hord_root x] at h4b ⊢
   exact(u0Q x hJnL hPn hQn hcopPQ hRn h4b).1
  have hh_mod1:(data.pointNumbers x m).secondNumerator=H->0<ord x root ->
    ord x root % 4=1->0<=ord x Rexpr - |ord x root|:=by
   intro hGH hbpos hbmod1
   have hJ1:JL.rootMultiplicity x=1:=by
    rw[hGH] at hJmult
    have:(JL.rootMultiplicity x:ℤ)=1:=by nlinarith only[hJmult,hHpos]
    clear*-this
    omega
   rw[hord_root x] at hbpos hbmod1 ⊢
   exact uAFq x hJnL hPn hQn hcopPQ hRn hJ1 hbpos hbmod1
  have jloc:FifthJet.Local mode ((data.pointNumbers x m).secondNumerator/H)
    (ord x root) (ord x (root+1)) ((H*ord x log)/H) (ord x jet):=by
   rw[hJmult,Int.mul_ediv_cancel_left _ hHpos.ne',Int.mul_ediv_cancel_left _ hHpos.ne']
   exact(jetLocal x).1
  have poleJ:0<(data.pointNumbers x m).secondDenominator->0<=ord x jet:=by
   intro hx
   apply(jetLocal x).2
   have he:(data.pointNumbers x m).secondDenominator=H*(eL.rootMultiplicity x:ℤ):=by
    change ord x (ext (planeMap B.den))=_
    rw[dPow,map_pow,map_pow,ord_pow x (lift _ (nzK _ en)),ucj]
   by_contra ht
   have ht':(eL.rootMultiplicity x:ℤ)=0:=by clear*-ht;omega
   rw[ht',mul_zero] at he
   exact hx.ne' he
  have gloc:FifthJet.Trial.utW ((data.pointNumbers x m).secondNumerator/H)
    ((data.pointNumbers x m).secondDenominator/H) (ord x root) (ord x (root+1)) (ord x Wg):=by
   have he:(data.pointNumbers x m).secondDenominator=H*(eL.rootMultiplicity x:ℤ):=by
    change ord x (ext (planeMap B.den))=_
    rw[dPow,map_pow,map_pow,ord_pow x (lift _ (nzK _ en)),ucj]
   rw[hJmult,he,Int.mul_ediv_cancel_left _ hHpos.ne',Int.mul_ediv_cancel_left _ hHpos.ne']
   exact atG x
  have lowg:min 0 (ord x root)<=ord x (root+1):=by
   rw[min_comm]
   have hv:=(FifthJet.finite x).add rn one_ne_zero hr1
   rw[FifthJet.Trial.one_zero] at hv
   exact hv
  have wloc:FifthJet.Trial.upE sel ((data.pointNumbers x m).secondNumerator/H)
    (ord x root) (ord x (root+1)) (ord x W):=by
   rw[hJmult,Int.mul_ediv_cancel_left _ hHpos.ne']
   exact(atW x).1
  have strongPole:sel=.psi->(data.pointNumbers x m).secondNumerator/H=0 ->
    0<(data.pointNumbers x m).secondDenominator->min 0 (ord x root)<=ord x W:=by
   rw[hJmult,Int.mul_ediv_cancel_left _ hHpos.ne']
   intro hsel hz0 hpole
   refine(atW x).2 hsel hz0 ?_
   have he:(data.pointNumbers x m).secondDenominator=H*(eL.rootMultiplicity x:ℤ):=by
    change ord x (ext (planeMap B.den))=_
    rw[dPow,map_pow,map_pow,ord_pow x (lift _ (nzK _ en)),ucj]
   by_contra ht
   have ht':(eL.rootMultiplicity x:ℤ)=0:=by clear*-ht;omega
   rw[ht',mul_zero] at he
   exact hpole.ne' he
  have tloc (hm:mode≠.z) (hk:sel=.skip) :
    FifthJet.Trial.Skip41 ((data.pointNumbers x m).secondNumerator/H)
     (ord x root) (ord x (root+1)) (ord x R2):=by
   rw[hJmult,Int.mul_ediv_cancel_left _ hHpos.ne']
   exact at2 hm hk x
  have hnearAll:0<(data.pointNumbers x m).secondNumerator ->
    0<(data.pointNumbers x m).leading+2*(data.pointNumbers x m).secondNumerator -
     ((data.pointNumbers x m).secondNumerator-(data.pointNumbers x m).firstDirection) -
     (2*(data.pointNumbers x m).terminalDenominator+(data.pointNumbers x m).finalSource) ->
    0<(data.pointNumbers x m).secondNumerator+(data.pointNumbers x m).firstDenominator -
     (data.pointNumbers x m).crossPolynomial ->
    ord x root=0/\∃ ν:ℤ,0<ν /\
     4*min ((data.pointNumbers x m).leading+2*(data.pointNumbers x m).secondNumerator -
       ((data.pointNumbers x m).secondNumerator-(data.pointNumbers x m).firstDirection) -
       (2*(data.pointNumbers x m).terminalDenominator+(data.pointNumbers x m).finalSource))
      ((data.pointNumbers x m).secondNumerator+(data.pointNumbers x m).firstDenominator -
       (data.pointNumbers x m).crossPolynomial)<=H*ν /\
     H*(ν-ν % 2)<=H*ord x log/\ν-2<=ord x Rexpr - |ord x root| /\
     (4<=ν->3<=ord x Rexpr - |ord x root|) /\
     FifthJet.Local mode ((data.pointNumbers x m).secondNumerator/H) (ord x root)
      ν ((H*ord x log)/H) (ord x jet) /\
     FifthJet.Trial.upE sel ((data.pointNumbers x m).secondNumerator/H) (ord x root) ν (ord x W) /\
     FifthJet.Trial.utW ((data.pointNumbers x m).secondNumerator/H)
       ((data.pointNumbers x m).secondDenominator/H) (ord x root) ν (ord x Wg) /\
     (mode≠.z->sel=.skip->FifthJet.Trial.Skip41 ((data.pointNumbers x m).secondNumerator/H)
       (ord x root) ν (ord x R2)):=by
   intro hGpos hLF hLS
   have hz0:(data.pointNumbers x m).secondDenominator=0:=by
    exact pr.coprime_second.resolve_left hGpos.ne'
   obtain⟨hb0,hνpos,hHν⟩ :=
    uAX3 data j level e en dPow C₄ root cPow ratioPow rn hr1 x m hz0 hLF hLS
   have hνpos':0<(P+Q).rootMultiplicity x:=hνpos
   refine⟨hb0,((P+Q).rootMultiplicity x:ℤ),by exact_mod_cast hνpos',hHν, ?_, ?_, ?_, ?_⟩
   ·rw[hord_log x,hb0,abs_zero,sub_zero]
    have hne:=uAUK x hWn
    nlinarith only[hne,hHpos]
   ·rw[hb0,abs_zero,sub_zero]
    have hb0':(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)=0:=by
     rw[<- hord_root x];exact hb0
    exact(u2H x hJnL hPn hQn hcopPQ hRn hb0').1 (Nat.succ_le_of_lt hνpos')
   ·intro hν4
    rw[hb0,abs_zero,sub_zero]
    have hb0':(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)=0:=by
     rw[<- hord_root x];exact hb0
    exact(u2H x hJnL hPn hQn hcopPQ hRn hb0').2 (by exact_mod_cast hν4)
   ·rw[rootPlus hr1 x hb0] at jloc wloc gloc
    refine⟨jloc,wloc,gloc,?_⟩
    intro hm hk
    have h:=tloc hm hk
    rw[rootPlus hr1 x hb0] at h
    exact h
  have hnear:0<(data.pointNumbers x m).secondNumerator ->
    0<(data.pointNumbers x m).leading+2*(data.pointNumbers x m).secondNumerator -
     ((data.pointNumbers x m).secondNumerator-(data.pointNumbers x m).firstDirection) -
     (2*(data.pointNumbers x m).terminalDenominator+(data.pointNumbers x m).finalSource) ->
    0<(data.pointNumbers x m).secondNumerator+(data.pointNumbers x m).firstDenominator -
     (data.pointNumbers x m).crossPolynomial ->
    ord x root=0/\∃ ν:ℤ,0<ν /\
     4*min ((data.pointNumbers x m).leading+2*(data.pointNumbers x m).secondNumerator -
       ((data.pointNumbers x m).secondNumerator-(data.pointNumbers x m).firstDirection) -
       (2*(data.pointNumbers x m).terminalDenominator+(data.pointNumbers x m).finalSource))
      ((data.pointNumbers x m).secondNumerator+(data.pointNumbers x m).firstDenominator -
       (data.pointNumbers x m).crossPolynomial)<=H*ν /\
     H*(ν-ν % 2)<=H*ord x log/\ν-2<=ord x Rexpr - |ord x root| /\
     (4<=ν->3<=ord x Rexpr - |ord x root|) /\
     FifthJet.Local mode ((data.pointNumbers x m).secondNumerator/H) (ord x root)
      ν ((H*ord x log)/H) (ord x jet) /\
     FifthJet.Trial.upE sel ((data.pointNumbers x m).secondNumerator/H) (ord x root) ν (ord x W):=by
   intro a b c
   obtain⟨w,z,wt,jt,yt,xt,uv,ww,jj,_⟩:=hnearAll a b c
   exact⟨w,z,wt,jt,yt,xt,uv,ww,jj⟩
  have one:=uAjF (D:=D) x
  have one0:0<=uem D x:=by unfold uem;split<;>decide
  have hs:=data.S_order_lower A B p0 bn qn p2 q2 r2 Tn norm cap primitive x
  rw[hδ_eq] at one
  rw[hδ_eq,hv_eq] at hs
  have zd:t=.sp->(data.pointNumbers x m).secondDenominator=0 :=
   fun h=>(tnsp h).elim
  constructor
  ·constructor
   ·constructor
    ·intro p' d' lev eligible
     have valid:=eligible.2.2.2
     have ne:(.f:ubf.Mode53)≠.even:=by decide
     rw[ite_eq_right ne] at valid
     have direct:=data.uso p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite cut pole pr
     have ticket:=data.utH p2 q2 r2 cut pole x atSite pr bn qn direct
     obtain⟨hH,h16,_,_⟩:=H_properties j level
     have value:=(moved x m kind atSite pr).utj (m:=.f) (S:=ord x Wg) pr
      one0 one (fun eq=>up1 (eq ▸ atSite)) hs (Int.natCast_nonneg _) ticket
      hH h16 hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev hh_lo hh_unit hh_4 hh_mod1
      (ubf.uASo gloc lowg) (fun _=>hh_pole) (fun _=>ucl.uy8 data x m pr)
      (by
       intro h1 h2 h3
       obtain⟨w,z,wt,jt,yt,xt,uv,_,_,fresh,_⟩:=hnearAll h1 h2 h3
       exact⟨w,z,wt,jt,yt,xt,uv,fresh⟩)
      lev valid
     unfold ubf.Line53.atSite at value
     exact value
    .intro p' d' c79 lev eligible
     have valid:=eligible.2.2.2.2
     have direct:=data.uso p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite cut pole pr
     have ticket:=data.utH p2 q2 r2 cut pole x atSite pr bn qn direct
     obtain⟨hH,h16,_,_⟩:=H_properties j level
     have value:=(moved x m kind atSite pr).site79 (m:=.f) (S:=ord x Wg) pr
      one0 one (fun eq=>up1 (eq ▸ atSite)) hs (Int.natCast_nonneg _) ticket
      hH h16 hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev hh_lo hh_unit hh_4 hh_mod1
      (ubf.uASo gloc lowg) (fun _=>hh_pole) (fun _=>ucl.uy8 data x m pr)
      (by
       intro h1 h2 h3
       obtain⟨w,z,wt,jt,yt,xt,uv,_,_,fresh,_⟩:=hnearAll h1 h2 h3
       exact⟨w,z,wt,jt,yt,xt,uv,fresh⟩)
      lev valid
     unfold ubf.Line53.atSite at value
     exact value
   ·constructor
    ·intro p' d' u73 lev hn73 hp73 hl73 valid
     have direct:=data.uso p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite cut pole pr
     have ticket:=data.utH p2 q2 r2 cut pole x atSite pr bn qn direct
     obtain⟨hH,h16,_,_⟩:=H_properties j level
     have value:=(moved x m kind atSite pr).uA33 (m:=.f) (S:=ord x Wg) pr
      one0 one (fun eq=>up1 (eq ▸ atSite)) hs (Int.natCast_nonneg _) ticket
      hH h16 hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev hh_lo hh_unit hh_4 hh_mod1
      (ubf.uASo gloc lowg) (fun _=>hh_pole) (fun _=>ucl.uy8 data x m pr)
      (by
       intro h1 h2 h3
       obtain⟨w,z,wt,jt,yt,xt,uv,_,_,fresh,_⟩:=hnearAll h1 h2 h3
       exact⟨w,z,wt,jt,yt,xt,uv,fresh⟩)
      (by rw[ucj];omega) (by rw[ucj];omega)
      (by rw[ucj];omega) lev valid
     unfold ubf.Line53.atSite at value
     unfold ucl.upo
     rw[hδ_eq,hv_eq]
     exact value
    ·intro p' d' lev eligible
     have valid:=eligible.2.2.2
     have direct:=data.uso p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite cut pole pr
     have ticket:=data.utH p2 q2 r2 cut pole x atSite pr bn qn direct
     obtain⟨hH,h16,_,_⟩:=H_properties j level
     have value:=(moved x m kind atSite pr).uA30 (m:=.f) (S:=ord x Wg) pr
      one0 one (fun eq=>up1 (eq ▸ atSite)) hs (Int.natCast_nonneg _) ticket
      hH h16 hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev hh_lo hh_unit hh_4 hh_mod1
      (ubf.uASo gloc lowg) (fun _=>hh_pole) (fun _=>ucl.uy8 data x m pr)
      (by
       intro h1 h2 h3
       obtain⟨w,z,wt,jt,yt,xt,uv,_,_,fresh,_⟩:=hnearAll h1 h2 h3
       exact⟨w,z,wt,jt,yt,xt,uv,fresh⟩)
      lev valid
     unfold ubf.Line53.atSite at value
     exact value
  intro t' P' Q' qp rg sp vz val plus
  have zv:t'= -512->(data.pointNumbers x m).secondDenominator=0:=by
   intro h
   exact uAEx x B.den (by exact_mod_cast sp h)
  refine(moved x m kind atSite pr).old.uBTw pr j level (ord x root) (H*ord x log)
   (ord x Rexpr - |ord x root|) (uf0 j J x) t' (uem D x)
   (ord x jet) (ord x Wg) P' vz Q' qp val plus (fun eq=>up1 (eq ▸ atSite)) rg one0 one hs zv (ucl.uy8 data x m pr) hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev
   hh_lo hh_unit hh_4 hh_mod1 (ubf.uASo gloc lowg) ?_ (uhB D cut pole x:ℤ) (Int.natCast_nonneg _) (data.u7y p2 q2 r2 cut pole x atSite pr)
   (data.uAV5 p2 q2 r2 cut pole x atSite pr bn (moved x m kind atSite pr).old)
  intro h1 h2 h3
  obtain⟨w,z,wt,jt,yt,xt,uv,_,_,fresh,_⟩:=hnearAll h1 h2 h3
  exact⟨w,z,wt,jt,yt,xt,uv,fresh⟩
 have hone_sum:=urE D sites hsub_one
 have hth_sum:=uo9 D cap sites hsub_th
 have hlow_sum:=umP D sites
 have hc_cap:=u09 A B j J e Jn en df gPow dPow sites
 have hR_cap:=uAGf A B j J e Jn gPow dPow root rn hRn sites hsub_R hsub_root
 have hlog_deg:spatialDegree log <=-1:=utG rn hdr
 have hlog_le0:H*spatialDegree log <=-H:=by nlinarith only[hlog_deg,hHpos]
 obtain⟨hdG,hdK,hdY,hdR,hdD⟩:=utx data bn qn q2 width
 have hsum_R_mul :
   4*(H*(∑ x∈sites,ord x Rexpr - ∑ x∈sites, |ord x root|)) <=
    8*(B.den.natDegree:ℤ)+((alphaY (C A.eta) B.num B.den).natDegree:ℤ):=by
  rw[<- Finset.sum_sub_distrib]
  simpa only [mul_assoc] using hR_cap
 have hdZ:spatialDegree zV=(B.den.natDegree:ℤ):=by
  unfold zV
  rw[uec _ _ (nzK _ B.den_ne),spatialDegree_algebraMap]
 have hroot_sum :
   H*spatialDegree root=4*((B.den.natDegree:ℤ)+spatialDegree kV -
    (2*spatialDegree dV+spatialDegree yV)+(spatialDegree gV-spatialDegree rV)):=by
  have hx:∀ x∈sites,H*ord x root=4*(ord x zV+ord x kV -
    (2*ord x dV+ord x yV)+(ord x gV-ord x rV)):=by
   intro x _
   obtain⟨kind,site⟩:=ujT D cap x
   obtain⟨m,pr⟩:=data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x site
   exact u1K data j level e en dPow C₄ root cPow ratioPow rn x m pr
  have eq:=Finset.sum_congr (rfl:sites=sites) hx
  simpa only [Finset.sum_add_distrib,Finset.sum_sub_distrib,<- Finset.mul_sum,
   ucW root sites hsub_root,ucW zV sites hsub_z,hdZ,
   ucW kV sites hsub_k,ucW dV sites hsub_d,
   ucW gV sites hsub_g,ucW yV sites hsub_y,
   ucW rV sites hsub_r] using eq
 have numL:H*(JL.natDegree:ℤ)=524288+(B.den.natDegree:ℤ):=by
  have dg:=(A.uln B bn width).2
  rw[gPow,natDegree_pow] at dg
  unfold H JL
  rw[natDegree_map_eq_of_injective hjK]
  exact_mod_cast dg
 let U:ℤ:=spatialDegree A.P+spatialDegree B.next+((alphaY (C A.eta) B.num B.den).natDegree:ℤ)
 rw[mul_assoc] at capG
 have capF72:=capG
 replace capG:4*(H*spatialDegree Wg)<=24*(8*(B.den.natDegree:ℤ)+Y41)+
    8*max 0 (8*(B.den.natDegree:ℤ)+2*spatialDegree (udG p q r)-4*U-4*spatialDegree R):=by
  clear*-capG hHpos
  omega
 have num43:2^j*J.natDegree=524288+B.den.natDegree:=by
  have d:=(A.uln B bn width).2
  rw[gPow,natDegree_pow] at d
  exact d
 have caps44:=ucG.caps46 A B j J e Jn en gPow dPow num43 sites
 have min43:4*(B.den.natDegree:ℤ)+2*H<=((alphaY (C A.eta) B.num B.den).natDegree:ℤ):=by
  unfold H
  rw[add_comm]
  exact_mod_cast minY43
 obtain⟨mn,dz,dy,dc'⟩:=uAXL A B bn width j J e gPow dPow sites
 have caps:=ucG.usJ A B j J e Jn en gPow dPow num43 sites
 have extraFlat71:=ucG.uASU
   (fun f h y=>ucG.uADG.uATX (algebraMap BF64 _) f h y)
   A B j J e Jn en df gPow dPow num43 sites
 have rec49:(∑x∈sites,(uhB D cut pole x:ℤ))<=(ujD D cut pole:ℤ):=by
  exact_mod_cast usT D cut pole sites
 have bsum:(∑x∈sites,(uhB D cut pole x:ℤ))+25*(∑x∈sites,max (2*ord x ds-2) 0)<=
    (ujD D cut pole:ℤ)+(ukG T₀:ℤ):=by
  exact add_le_add rec49 (by rw[Finset.mul_sum];exact uAkK T₀ tn sites)
 have claim:=ubf.uAo2 (sp:=ucl.uqW A B) (heavy:=(heavy79 D cut pole T₀:ℤ)) bsum (m:=.f) (db:=(cut.natDegree:ℤ)) (dt:=(pole.natDegree:ℤ))
  (δ:=(T₀.natDegree:ℤ)) (R:=spatialDegree R) (U:=U) (b:=(D.n1:ℤ)) (v:=(D.n3:ℤ))
  (a:=(((D.gj 2).natDegree:ℤ)-((uby.denominator (D.gj 2)).natDegree:ℤ))) (S:=H*spatialDegree Wg) caps extraFlat71 (by positivity) mn hc_cap hsum_R_mul dz dy dc'
  (dvd_mul_right _ _) hdK hlow_sum rec49 hlog_le0 (by
  simp only[ubf.Fee53]
  have cast:=(Int.cast_le (R:=ℚ)).mpr capG
  unfold Y41 at cast
  push_cast at cast ⊢
  exact cast) (by intro _ hf;cases hf) (by intro _ hf;cases hf) (by intro _ hf;cases hf) (by intro _ hf;cases hf) (by intro _ hf;cases hf) (by
   intro _
   unfold Y41 at capF72
   clear*-capF72
   omega) (by
   intro p' d' lev eligible
   have total:=Finset.sum_nonneg (s:=sites) (fun x hx=>(hpoint x hx).1.1.1 p' d' lev eligible)
   simp only[ubf.Line53.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,
    ucW zV sites hsub_z,ucW gV sites hsub_g,ucW rV sites hsub_r,
    ucW kV sites hsub_k,ucW dV sites hsub_d,ucW yV sites hsub_y,
    ucW log sites hsub_log,ucW Wg sites hsub_Wg,ucW dc sites hsub_dc,
    hdC,ucW dp sites hsub_dp,hdP,ucW ds sites hsub_ds,hdS,hone_sum,hth_sum,hdZ,
    osum,asum] at total
   rw[hdG,hdY,hdR,hdD] at total
   exact total) (by
   intro p' d' c79 lev eligible
   have total:=Finset.sum_nonneg (s:=sites) (fun x hx=>(hpoint x hx).1.1.2 p' d' c79 lev eligible)
   simp only[ubf.Line53.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,
    ucW zV sites hsub_z,ucW gV sites hsub_g,ucW rV sites hsub_r,
    ucW kV sites hsub_k,ucW dV sites hsub_d,ucW yV sites hsub_y,
    ucW log sites hsub_log,ucW Wg sites hsub_Wg,ucW dc sites hsub_dc,
    hdC,ucW dp sites hsub_dp,hdP,ucW ds sites hsub_ds,hdS,hone_sum,hth_sum,hdZ,
    osum,asum] at total
   rw[heavy79_sum D cut pole T₀ tn sites hsub_one] at total
   rw[hdG,hdY,hdR,hdD] at total
   exact total) (by
   intro p' d' u73 lev hn73 hp73 hl73 valid
   have total:=Finset.sum_nonneg (s:=sites) (fun x hx=>(hpoint x hx).1.2.1 p' d' u73 lev hn73 hp73 hl73 valid)
   simp only[ubf.Line53.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,
    ucW zV sites hsub_z,ucW gV sites hsub_g,ucW rV sites hsub_r,
    ucW kV sites hsub_k,ucW dV sites hsub_d,ucW yV sites hsub_y,
    ucW log sites hsub_log,ucW Wg sites hsub_Wg,ucW dc sites hsub_dc,
    hdC,ucW dp sites hsub_dp,hdP,ucW ds sites hsub_ds,hdS,hone_sum,hth_sum,hdZ,
    osum,asum,ucl.uACI A B sites hsub_g] at total
   rw[hdG,hdY,hdR,hdD] at total
   exact total) (by
   intro p' d' lev eligible
   have total:=Finset.sum_nonneg (s:=sites) (fun x hx=>(hpoint x hx).1.2.2 p' d' lev eligible)
   simp only[ubf.Line53.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,
    ucW zV sites hsub_z,ucW gV sites hsub_g,ucW rV sites hsub_r,
    ucW kV sites hsub_k,ucW dV sites hsub_d,ucW yV sites hsub_y,
    ucW log sites hsub_log,ucW Wg sites hsub_Wg,ucW dc sites hsub_dc,
    hdC,ucW dp sites hsub_dp,hdP,ucW ds sites hsub_ds,hdS,hone_sum,hth_sum,hdZ,
    osum,asum] at total
   rw[hdG,hdY,hdR,hdD] at total
   exact total)
 dsimp only
 constructor
 ·intro e128
  have heq:min H 2048=128:=by change H=128 at e128;omega
  rw[heq] at claim
  unfold U at claim
  push_cast at claim ⊢
  exact claim
 intro avoid128
 change H≠128 at avoid128
 have paid:=ubf.uBU7 t H (spatialDegree R) (B.den.natDegree:ℤ)
   (spatialDegree (udG p q r)) U ((alphaY (C A.eta) B.num B.den).natDegree:ℤ)
   ((D.n0+D.n1:ℕ):ℤ) (D.n1:ℤ) (D.n3:ℤ) _ _ _ _ _ _ _ _ (cut.natDegree:ℤ) (pole.natDegree:ℤ) (ujD D cut pole:ℤ) (by positivity) (by positivity) hdK hc_cap hlog_le0 hsum_R_mul hlow_sum
   capG range min43
   (fun t' P' Q' qp rg sp vz val plus=>by
    have sum43:=Finset.sum_le_sum (fun x hx=>(hpoint x hx).2 t' P' Q' qp rg sp vz val plus)
    simp only[ubf.Weight.score,Finset.sum_const_zero,Finset.sum_sub_distrib,
     Finset.sum_add_distrib,<- Finset.mul_sum,
     ucW zV sites hsub_z,ucW gV sites hsub_g,ucW rV sites hsub_r,
     ucW kV sites hsub_k,ucW dV sites hsub_d,ucW yV sites hsub_y,
     ucW jet sites hsub_jet,ucW log sites hsub_log,ucW Wg sites hsub_Wg,
     ucW dc sites hsub_dc,hdC,ucW dp sites hsub_dp,hdP,hone_sum,hth_sum,hdZ] at sum43
    rw[hdG,hdY,hdR,hdD] at sum43
    have rec49:(∑x∈sites,(uhB D cut pole x:ℤ))<=(ujD D cut pole:ℤ):=by
     exact_mod_cast usT D cut pole sites
    exact sum43.trans (add_le_add_right (mul_le_mul_of_nonneg_left rec49 qp) _))
   (fun hh=>by
    have heq:min H 2048=16:=by omega
    have w:=claim
    rw[heq] at w
    exact ubf.uCSK w.plainB.plain (by positivity) (by positivity) (by positivity))
 rcases paid with src|lo
 ·left
  have heq:min H 2048=16:=by omega
  have w:=claim
  rw[heq] at w
  unfold U at w
  push_cast at w ⊢
  exact w
 right
 have levels:=(ubf.uASd j H rfl lo).1
 right
 refine⟨.f,min H 2048,by decide,levels,(fun _=>by omega),(fun h=>by cases h),?_⟩
 unfold U at claim
 push_cast at claim ⊢
 exact⟨claim.plainB.plain,fun _=>claim⟩
end GlobalBridge
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
open ubf
open ubl ubY ucB ubQ
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
private theorem threeSource {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (pr:TerminalPointRows kind n) (hx:kind.threeCredit=1) :
  n.finalSource=(if 0< n.secondNumerator then 1 else 0):=by
 apply pr.originY1
 cases kind<;>simp[TerminalSiteKind.threeCredit,TerminalSiteKind.isNode] at hx ⊢
private theorem upl {H G c:ℤ} (hH:16<=H) (hd:H∣G)
  (hc:c=G-H*((G/H)%2)) (hg:4*H<=G):4*H<=c:=by
 obtain⟨m,rfl⟩:=hd
 rw[Int.mul_ediv_cancel_left m (by omega:H≠0)] at hc
 have hp:4<=m:=by by_contra! h;nlinarith only[h,hg,hH]
 have mm:4<=m-m%2:=by omega
 nlinarith only[mm,hH,hc]
private theorem upj {H b t:ℤ} (hH:16<=H) (ht:H*b=4*t)
  (le:4*t<=15*H):4*t<=14*H\/4*t=15*H:=by
 by_cases hb:b<=14
 ·left;nlinarith only[hb,hH,ht]
 right
 nlinarith only[le,ht,hH,hb]
private theorem uzl {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (pr:TerminalPointRows kind n) (hg:n.secondNumerator=0) (he:n.finalSource=1) :
  n.secondNumerator-n.firstDirection<2*n.terminalDenominator+n.finalSource:=by
 obtain⟨wf,hr,src,hw,_,_⟩:=ul6 pr hg
 have ha:=pr.first_numerator_nonneg
 have hc:=pr.cross_polynomial_nonneg
 have hv:=pr.wronskian
 have hD:=pr.D_eq
 have hF:=pr.second_factor
 have hE:=pr.umD
 have hi:kind.lowAllowance=0:=by
  have hh:kind.lowAllowance=0\/kind.lowAllowance=1:=by cases kind<;>decide
  rcases hh with h|h
  ·exact h
  exact(by have:=src h;omega)
 have hc1:=pr.phi_eq
 have hl:=pr.loss
 have shift:=pr.shift_cap
 have hm:=pr.middle_plane
 have low:=pr.middle_lower
 have en:=pr.effective_pole_nonneg
 unfold TerminalPointNumbers.middlePayment TerminalPointNumbers.halfPole at hm
 omega
namespace ubf
def uAWZ:Spec:=⟨-6,1,0,-2,-3,-4,1,6,-6,-6,-6,-3,-2,0,0,-6,-2,false,6,2⟩
def u1i:Spec:=⟨-6,0,-6,-4,-4,-2,0,15,-6,-6,-6,0,3,-2,-6,-6,-4,false,7,2⟩
def u8t (k:FifthJet.Trial):Spec :=
 match k with
 | .psi=>uAWZ
 | .aux=>u1i
 | .skip=>skipSpec
variable {m b ν y z:ℤ}
private theorem uAWY (h:FifthJet.Trial.uny .psi m b ν y)
  (pole:m=0->0< z->min 0 b<=y):Info uAWZ m b ν y z:=by
 have x:=psiInfo h.1 pole
 exact⟨x.floor,x.mult,x.plain,x.pole,x.left,x.right,x.n1,
  fun a b=>(h.2.2.1 rfl a b).1,x.n4,x.m0,x.m1,x.m2,fun a=>(h.2.1 rfl a).2,x.m4,x.m5,
  fun a b=>⟨(h.2.1 rfl a).1 b,rfl⟩,x.m7,x.pos,x.mn,fun a b=>(h.2.2.1 rfl a b).2⟩
private theorem uAR4 (h:FifthJet.Trial.uny .aux m b ν y) :
  Info u1i m b ν y z:=by
 have x:=auxInfo (z:=z) h.1
 exact⟨x.floor,x.mult,x.plain,x.pole,x.left,x.right,x.n1,x.n2,x.n4,
  x.m0,x.m1,x.m2,x.m3,x.m4,x.m5,x.m6,x.m7,x.pos,x.mn,h.2.2.2 rfl⟩
structure ValidE50 (t:ℤ) (d:Spec) (P:Weight) (Q:ℤ):Prop where
 zero:∀ {K r w e v i a H c L xT yT b z:ℤ},Point6435 K r w e v i a H 0 c L xT ->
  ufo t H->0<=b->b<=i->4*v-3*i+b<=2*K-w->(i=1->e=0)->0<=z->(t= -512->z=0) ->
  H%16=0->w<=r+i->(e=1->w< r)->(w<0 -> -w<=K)->(v=1->e=0/\2<=r/\w<=0/\(w<0->1-w<=K)) ->
  Zero d H (K-r+w) z L xT yT -> ∀ρ:ℤ,0<=ρ->(8*K-4*w-34-31*i<=ρ/\(P.C+20*Q<=P.B->0<8*K-4*w-34-31*i->5*(8*K-4*w-34-31*i)-40*r+66<=3*ρ))->0<=P.localPrice K r w 0 e c L xT yT z v i b 0+Q*ρ
 far:∀ {K r w G e v i a H c L xT yT b z:ℤ},Point6435 K r w e v i a H G c L xT ->
  ufo t H->0<=b->b<=i->4*v-3*i+b<=2*K-w->(i=1->e=1)->(v=1->e=1)->0<=z->16∣H->H<=G->w<=r ->
  (2*G-i<=r\/2*G+a<=w+r) ->
  (4*(K-r+w)<=H\/(4*(K-r+w)=2*H/\0<=L)\/3*H<=4*(K-r+w)) ->
  d.low*H+d.penalty*min 0 (4*(K-r+w))<=yT ->
  0<=P.localPrice K r w G e c L xT yT z v i b e
 near:∀ {K r w G e v i a H c L xT yT b z:ℤ},Point6435 K r w e v i a H G c L xT ->
  ufo t H->0<=b->b<=i->4*v-3*i+b<=2*K-w->(i=1->e=1)->0<=z ->
  (G=H\/(G=2*H/\c=G)\/(3*H<=G/\2*G<=3*c)) ->
  K=r-w->3*w<=2*r+3*i-4*v->(16∣H/\(v=1->2<=r/\e=1))->0<=L -> -H<=xT ->
  Near d G H a r w i L xT yT->0<=P.localPrice K r w G e c L xT yT z v i b e
 main:∀ {K r w G e v i a H c L xT yT b z:ℤ},Point6435 K r w e v i a H G c L xT ->
  ufo t H->0<=b->b<=i->4*v-3*i+b<=2*K-w->(i=1->e=1)->(v=1->e=1)->0<=z ->
  (G=H\/(G=2*H/\c=G)\/(G=3*H/\2*G<=3*c)\/(4*H<=G/\4*H<=c/\G-H<=c)) ->
  r< w->w=2*G+a-r->w<=2*r+i-4*v->5*w<=4*G+4*r-2*e+5*i+2 ->
  (2*H<=G->d.rest*H<=yT) ->
  (G=2*H->4*(K-r+w)<=9*H\/(4*(K-r+w)=10*H/\0<=L)\/11*H<=4*(K-r+w)) ->
  (G=3*H->(4*(K-r+w)<=15*H/\(4*(K-r+w)<=14*H\/4*(K-r+w)=15*H))\/(4*(K-r+w)=16*H/\0<=L/\-H<=xT)\/17*H<=4*(K-r+w)) ->
  (G=H->Main d H (K-r+w) L xT yT) ->
  ∀ρ:ℤ,0<=ρ->8*K-4*w-34-31*i<=ρ->0<=P.localPrice K r w G e c L xT yT z v i b e+Q*ρ
theorem Valid43.fee50 {t:ℤ} {d:Spec} {P:Weight} (v:Valid43 t d P):ValidE50 t d P 0:=by
 refine⟨?_,v.far,v.near,?_⟩
 ·intro K r w e v0 i a H c L xT yT b z q rg b0 bi so src hz hsp mo hw gap hn h3 cost ρ _ _
  simpa using v.zero q rg b0 bi so src hz hsp mo hw gap hn h3 cost
 ·intro K r w G e v0 i a H c L xT yT b z q rg b0 bi so src sv hz c0 r0 w0 u0 y0 y2 y3 y4 y5 ρ _ _
  simpa using v.main q rg b0 bi so src sv hz c0 r0 w0 u0 y0 y2 y3 y4 y5
end ubf
theorem ubf.uBTs {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (pr:TerminalPointRows kind n)
  (j:ℕ) (hj:4<=j)
  (b Λ h c:ℤ) (t:ℤ) (bc:ℤ) (branch:FifthJet.Branch) (V:ℤ)
  (k:FifthJet.Trial) (S:ℤ) (P:Weight) (pzero:P.V=0) (Q:ℤ) (qp:0<=Q) (val:ValidE50 t (u8t k) P Q)
  (range:ufo t ((2^j:ℕ):ℤ)) (bc0:0<=bc) (bci:bc<=kind.lowAllowance)
  (so:4*kind.threeCredit-3*kind.lowAllowance+bc<=n.resultantDirection)
  (hsp:t= -512->n.secondDenominator=0) :
  let H:ℤ:=((2^j:ℕ):ℤ)
  let r:=2*n.terminalDenominator+n.finalSource
  let w:=n.secondNumerator-n.firstDirection
  let δ:=kind.lowAllowance
  let v:=kind.threeCredit
  let G:=n.secondNumerator
  let K:=n.determinantRoot
  let e:=n.finalSource
  H∣G->H∣n.secondDenominator ->
  c=G-H*((G/H) % 2) ->
  H*b=4*(n.secondDenominator+K-r+w) ->
  -H<=Λ->(b % 2=0->0<=Λ) ->
  -2<=h->(G=0->4∣b->0<=h)->(4∣b -> -1<=h) ->
  (G=H->0<b->b % 4=1->0<=h) ->
  (G=0->b=-1 -> -1<=h) ->
  FifthJet.Local branch (G/H) b 0 (Λ/H) V ->
  (0<n.secondDenominator->0<=V) ->
  FifthJet.Trial.uny k (G/H) b 0 S ->
  (k=.psi->G/H=0->0< n.secondDenominator->min 0 b<=S) ->
  (0<G->0<n.leading+2*G-w-r->0<G+n.firstDenominator-n.crossPolynomial ->
   b=0/\∃ ν:ℤ,0<ν /\
    4*min (n.leading+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial)<=H*ν /\
    H*(ν-ν % 2)<=Λ/\ν-2<=h/\(4<=ν->3<=h) /\
    FifthJet.Local branch (G/H) b ν (Λ/H) V/\FifthJet.Trial.uny k (G/H) b ν S) ->
  ∀ρ:ℤ,0<=ρ->(8*K-4*w-34-31*δ<=ρ/\(P.C+20*Q<=P.B->0<8*K-4*w-34-31*δ->5*(8*K-4*w-34-31*δ)-40*r+66<=3*ρ)) ->
  0<=P.score K r w G e c Λ (H*h) (H*V) n.secondDenominator v δ bc (if 0< G then e else 0) (H*S)+Q*ρ:=by
 intro H r w δ v G K e hGdiv hzdiv hc hb hL hL0 hh hh0 hh4 hh1 hp old pole fresh strong hnear ρ qn qh
 let spec:=u8t k
 let τ:=S
 have eq:P.score K r w G e c Λ (H*h) (H*V) n.secondDenominator v δ bc
   (if 0< G then e else 0) (H*S)=P.localPrice K r w G e c Λ (H*h) (H*τ)
   n.secondDenominator v δ bc (if 0< G then e else 0):=by
  unfold Weight.score Weight.localPrice τ
  rw[pzero]
  ring
 rw[eq]
 have step (ν:ℤ) (_:FifthJet.Local branch (G/H) b ν (Λ/H) V)
   (w0:FifthJet.Trial.uny k (G/H) b ν S):Info spec (G/H) b ν τ n.secondDenominator:=by
  unfold spec τ
  cases k with
  | psi=>exact uAWY w0 (strong rfl)
  | aux=>exact uAR4 w0
  | skip=>exact skipInfo w0.1
 have lp:=step 0 old fresh
 obtain⟨hH,h16,_,_⟩:=H_properties j hj
 obtain⟨hc0,hGcase,hG2⟩:=unj H G c hH pr.second_numerator_nonneg hGdiv hc
 obtain⟨hr,_,hK,hs,hshift,he1,hi,hv,hv1,src⟩:=uod pr
 have he:e=0\/e=1:=pr.second_source_simple
 have hi':0<=δ:=by clear*-hi;omega
 have hz:0<=n.secondDenominator:=pr.second_denominator_nonneg
 have hX:-2*H<=H*h:=by nlinarith only[hH,hh]
 have hr0:0<=r:=by
  by_cases h:n.secondNumerator=0
  ·exact(ul6 pr h).2.1
  have hgp:0<n.secondNumerator:=by have:=pr.second_numerator_nonneg;clear*-this h;omega
  by_cases hd:n.secondNumerator<=n.crossPolynomial
  ·have:=(unb pr hgp hd).2.1
   clear*-this hgp hi;omega
  exact(ukb pr hgp (lt_of_not_ge hd)).2.2.1
 have hv':v+δ<=1:=by
  by_cases h:v=1
  ·have:=(hv1 h).1;clear*-this h;omega
  clear*-h hv hi;omega
 have q:Point6435 K r w e v δ n.leading H G c Λ (H*h) :=
  ⟨hH,hc0,hL,hX,by clear*-he;omega,hi',by clear*-hv hv';omega,hr0,pr.leading_nonneg,hK,hs,
   fun h=>⟨(hv1 h).2.1,(hv1 h).2.2.1,(hv1 h).2.2.2.1⟩,
   fun h=>by
    rcases he with h'|h'
    ·rw[h'];exact hr0
    rw[h'];exact he1 h h',
   by unfold r e;clear*-hj;omega⟩
 have so':4*v-3*δ+bc<=2*K-w:=by
  unfold v δ K w
  linarith only[so,pr.S_eq,pr.det_eq]
 rcases hGcase with h0|hg
 ·obtain⟨_,_,src0,hw,hn,hv3⟩:=ul6 pr h0
  rw[h0] at q lp ⊢
  rw[ite_eq_right (lt_irrefl (0:ℤ))]
  have zz:=zeroCost (K-r+w) hH hz hzdiv
   (by linarith only[hb]) hL0 (hh0 h0) (hp h0) lp
  have mod16:H%16=0:=Int.emod_eq_zero_of_dvd h16
  have src3:v=1->e=0:=by
   intro hx
   have hY:=threeSource pr hx
   change n.secondNumerator=0 at h0
   rw[h0] at hY
   simpa [e] using hY
  exact val.zero q range bc0 bci so' src0 hz hsp mod16 hw (uzl pr h0) hn (fun h=>⟨src3 h,hv3 h⟩) zz ρ qn qh
 have gp:0<G:=by clear*-hH hg;omega
 have zz:n.secondDenominator=0:=by rcases pr.coprime_second with h|h<;>clear*-h gp<;>omega
 have hgh:H<=G:=by clear*-hH hg;omega
 have hm:=upk hH hGdiv hc hgh
 rw[ite_eq_left gp]
 have he':=src gp
 have ve44:v=1->e=1:=by
  intro hx
  have hY:=threeSource pr hx
  change 0< n.secondNumerator at gp
  rw[ite_eq_left gp] at hY
  exact hY
 have far:w<=r->(2*G-δ<=r\/2*G+n.leading<=w+r) ->
   0<=P.localPrice K r w G e c Λ (H*h) (H*τ) n.secondDenominator v δ bc e:=by
  intro hw ca
  have py:=uqu (K:=K) (r:=r) (w:=w) hH (by linarith only[hb,zz]) hL0
  exact val.far q range bc0 bci so' he' ve44 hz h16 hgh hw ca py
   (farCost hH (by linarith only[hb,zz]) lp)
 by_cases hcG:n.secondNumerator<=n.crossPolynomial
 ·obtain⟨_,h2g,hw⟩:=unb pr gp hcG
  exact add_nonneg (far hw (Or.inl h2g)) (mul_nonneg qp qn)
 obtain⟨_,hθ,_,hLs,hv3⟩:=ukb pr gp (lt_of_not_ge hcG)
 by_cases hLf:0<n.leading+2*G-w-r
 ·obtain⟨hb0,ν,hν,hMin,hΛ,hx,hx4,one,two⟩:=hnear gp hLf hLs
  have hkw:K=r-w:=by rw[hb0,zz] at hb;linarith only[hb]
  have h3w:3*w<=2*r+3*δ-4*v:=by
   rcases hv with h|h
   ·by_cases hgt:2*w>r+2*δ
    ·linarith only[hshift hgt,hθ,hkw,h]
    linarith only[hgt,hkw,hK,hi',h]
   have:=(hv1 h).2.2.1
   linarith only[this,h,hkw,hi']
  have hwit:4*(n.leading+2*G-w-r)<=H*ν\/4*G-2*(r+δ)<=H*ν:=by
   have:=pr.first_denominator_nonneg
   have:=pr.uiX
   rcases min_cases (n.leading+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial) with h|h
   ·rw[h.1] at hMin
    exact Or.inl hMin
   rw[h.1] at hMin
   right
   linarith only[pr.uiX,pr.first_denominator_nonneg,hr,hMin]
  have hhL:0<=Λ:=hL0 (by rw[hb0];decide)
  have hhX:-H<=H*h:=by nlinarith only[hH,hh4 (by rw[hb0];exact dvd_zero 4)]
  have haG:G=H\/(G=2*H/\c=G)\/(3*H<=G/\2*G<=3*c):=by
   rcases hm with hs'|hs'|hs'|hs'
   ·exact .inl hs'
   ·exact .inr (.inl hs')
   ·exact .inr (.inr ⟨le_of_eq hs'.1.symm,hs'.2⟩)
   ·exact .inr (.inr ⟨by clear*-hs' hH;omega,by clear*-hs' hH;omega⟩)
  have nw:=nearCost hH hGdiv hg (step ν one two) hb0 hν hwit hΛ hx hx4
  have src3:v=1->e=1:=by
   intro hx
   have hY:=threeSource pr hx
   change 0< n.secondNumerator at gp
   rw[ite_eq_left gp] at hY
   exact hY
  exact add_nonneg (val.near q range bc0 bci so' he' hz haG hkw h3w ⟨h16,fun h=>⟨hv3 h,src3 h⟩⟩ hhL hhX nw) (mul_nonneg qp qn)
 by_cases hw:w<=r
 ·exact add_nonneg (far hw (Or.inr (by clear*-hLf;omega))) (mul_nonneg qp qn)
 obtain⟨_,_,_,_,hcase⟩:=uwK pr (by clear*-hH hgh;omega) (lt_of_not_ge hw)
 rcases hcase with ⟨hwr,_,h2r,_,h5,_⟩|bad
 ·have ht:H*b=4*(K-r+w):=by linarith only[zz,hb]
  have hw':r<w:=lt_of_not_ge hw
  have ht0:0<=K-r+w:=by clear*-hw' hK hi;omega
  have tm:=uve hH ht hL0 hh4
  have m2:2*H<=G->spec.rest*H<=H*τ:=by
   intro mg
   have mt:2<=G/H:=(Int.le_ediv_iff_mul_le (by clear*-hH;omega:0< H)).mpr mg
   have bt:0<=b:=by by_contra! h';nlinarith only[ht,ht0,h',hH]
   nlinarith only[lp.mult mt bt,hH]
  have ch:G-H<=c:=by
   have m0:(G/H)%2<=1:=by clear*-hH;omega
   nlinarith only[hc,hH,m0]
  have hm':G=H\/(G=2*H/\c=G)\/(G=3*H/\2*G<=3*c)\/(4*H<=G/\4*H<=c/\G-H<=c):=by
   rcases hm with hs'|hs'|hs'|hs'
   ·exact .inl hs'
   ·exact .inr (.inl hs')
   ·exact .inr (.inr (.inl hs'))
   ·exact .inr (.inr (.inr ⟨hs'.1,upl hH hGdiv hc hs'.1,ch⟩))
  exact val.main q range bc0 bci so' he' ve44 hz hm' hw' hwr h2r h5 m2 (fun _=>tm.1)
   (fun _=>tm.2.imp (fun le=>⟨le,upj hH ht le⟩) id)
   (fun hq=>mainCost hH ht ht0 hL0 hh4 (hh1 hq) lp hq) ρ qn qh.1
 exact False.elim (hLf bad.2.2.2.2.2.1)
