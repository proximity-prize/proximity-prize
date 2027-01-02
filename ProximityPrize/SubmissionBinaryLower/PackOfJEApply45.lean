import ProximityPrize.SubmissionBinaryLower.FastF73
import ProximityPrize.SubmissionBinaryLower.PoleBonus72
import ProximityPrize.SubmissionBinaryLower.Special53
import ProximityPrize.SubmissionBinaryLower.PEMoveP48
import ProximityPrize.SubmissionBinaryLower.PointF1665
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.jZ.jY
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000
variable {db dt back δ R z K U y low b v a:ℚ}
theorem lZ5 (h:upH .f 16 db dt back δ R z K U y low b v a)
  (db0:0<=db) (dt0:0<=dt) (δ0:0<=δ):
  dib R z K U y low b v:=by
 obtain⟨j,c,x,S,band,kO,all⟩:=h
 have row:=all ⟨600496274,300248277,-281846351,100000200,132931248,-232930848,-48721459,0,31234555,160425736,0,42104884,-89588448,16708008,9382748,0,1735250⟩ ⟨by decide,by decide,by decide,lJ3⟩
 norm_num[jA.total,jA.offset] at row
 simp only[aNE] at kO
 unfold dib
 linarith only[db0,dt0,δ0,band.cap,band.cc,band.xx,kO,row]
theorem lZ6 (h:upH .p 16 db dt back δ R z K U y low b v a)
  (db0:0<=db) (dt0:0<=dt) (δ0:0<=δ):
  u7e R z K U y low b v a:=by
 obtain⟨j,c,x,S,band,kO,all⟩:=h
 have row:=all ⟨560588055,280249196,-263977135,100000200,118268338,-218267938,-71822490,5514864,17966444,160792812,0,23222914,-57733685,15812170,5450237,3166738,4405429⟩ ⟨by decide,by decide,by decide,lJ5⟩
 norm_num[jA.total,jA.offset] at row
 simp only[aNE] at kO
 unfold u7e
 linarith only[db0,dt0,δ0,band.cap,band.cc,band.xx,kO,row]
end ProximityPrize.SubmissionBinaryLower.jZ.jY
end
section
namespace ProximityPrize.SubmissionBinaryLower.jZ
section
open Polynomial ubl lY Fl ubQ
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
private lemma nzK (f:K[X]) (h:f≠0):ji f≠0 :=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h
variable {D:kA} {s:pX D} {p q r:K[X]} {R T:E}
variable {A:CQ s p q R T}
variable {B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q}
attribute [local irreducible] uhB ujD jF
theorem eor (D:kA) (jS OY t:K[X]) (tn:t≠0) (s:Finset L) (h:ui8 D⊆s):
 (∑ x∈s,jY.a87 (TN D x) (uhB D jS OY x) (2*ord x (ext (ji t))))=(aWX D jS OY t:ℤ):=by
 unfold jY.a87
 rw[<-Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
 let f:I ↪ L:=⟨fun i=>jK (BinaryIRSProfile.domain i),(jK).injective.comp BinaryIRSProfile.domain.injective⟩
 have root (i:I):2*ord (f i) (ext (ji t))=0↔t.eval (BinaryIRSProfile.domain i)≠0:=by
  rw[LD]
  have r:=(rootMultiplicity_pos ((Polynomial.map_ne_zero_iff (jK).injective).mpr tn) (x:=f i))
  change 0<(t.map jK).rootMultiplicity (f i)↔(t.map jK).eval (jK (BinaryIRSProfile.domain i))=0 at r
  rw[eval_map_algebraMap,aeval_algebraMap_apply_eq_algebraMap_eval,map_eq_zero_iff _ (jK).injective] at r
  change _ ↔ ¬ t.eval (BinaryIRSProfile.domain i)=0
  rw[<-r]
  omega
 have ok (x:L):0<TN D x↔x∈ui8 D:=by unfold TN;split<;>simp_all only [lt_self_iff_false,Int.zero_lt_one,not_false_eq_true]
 unfold aWX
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
theorem hCf
  (data:A.OR B r) (jS OY T₀:K[X]) (tn:T₀≠0) (cn:jS≠0) (pn:OY≠0) (as4:um0 data jS OY T₀) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Tn:T≠0) (norm:(D.f1.map ji).eval (Ec s)/ji (D.gj 2) =
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<537681)
  (cap:∀ i,D.k i<=3)
  (aij:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (j:ℕ) (level:4<=j) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gPow:A.tA B=J^(2^j)) (dPow:B.den=e^(2^j))
  (C₄ root:EL) (cPow:C₄^4=ext (A.apl B)*ext data.S*ext (A.Rq B))
  (ratioPow:upA A B j e C₄=root^(2^(j-4)))
  (hdr:rationalDerivative root≠0)
  (hRn:ajD (J.map jK) (e.map jK) (ratModel root).num (ratModel root).denom≠0)
  (t:jY.asN) (range:t.bound ((2^j:ℕ):ℤ))
  (tnsp:t≠.sp)
  (hrange:t=.h512->((2^j:ℕ):ℤ)=512\/1024<=((2^j:ℕ):ℤ))
  (first45:Gj.KO.aS9 (J.map jK) (e.map jK) root)
  (second45:¬ Gj.KO.dhr (J.map jK) (e.map jK) root) :
  let degR:ℚ:=jO R
  let zDen:ℚ:=(B.den.natDegree:ℤ)
  let degK:ℚ:=jO (PE p q r)
  let Qk:ℚ:=((Kr (C A.eta) B.num B.den).natDegree:ℤ)
  let degU:ℚ:=(jO A.P:ℚ)+(jO B.next:ℚ)+Qk
  let nLow:ℚ:=((D.n0+D.n1:ℕ):ℤ)
  let nOne:ℚ:=(D.n1:ℤ)
  let nThree:ℚ:=(D.n3:ℤ)
  (((2^j:ℕ):ℤ)=128 ->
   jY.uiR .f 128 (jS.natDegree:ℚ) (OY.natDegree:ℚ) (ujD D jS OY:ℚ) (T₀.natDegree:ℚ) degR zDen degK degU Qk nLow nOne nThree (((D.gj 2).natDegree:ℚ)-((sY.denominator (D.gj 2)).natDegree:ℚ)) (ukG T₀) (ucl.uqW A B) (aWX D jS OY T₀)) /\
  (((2^j:ℕ):ℤ)≠128 ->
  jY.uiR .f 16 (jS.natDegree:ℚ) (OY.natDegree:ℚ) (ujD D jS OY:ℚ) (T₀.natDegree:ℚ) degR zDen degK degU Qk nLow nOne nThree (((D.gj 2).natDegree:ℚ)-((sY.denominator (D.gj 2)).natDegree:ℚ)) (ukG T₀) (ucl.uqW A B) (aWX D jS OY T₀) \/
  jY.dg8 (jS.natDegree:ℚ) (OY.natDegree:ℚ) (ujD D jS OY:ℚ) (T₀.natDegree:ℚ) degR zDen degK degU Qk nLow nOne nThree (((D.gj 2).natDegree:ℚ)-((sY.denominator (D.gj 2)).natDegree:ℚ)) (ukG T₀) (ucl.uqW A B) (aWX D jS OY T₀)):=by
 let H:ℤ:=((2^j:ℕ):ℤ)
 let JL:=J.map jK
 let eL:=e.map jK
 let P:=(ratModel root).num
 let Q:=(ratModel root).denom
 let Rexpr:=ajD JL eL P Q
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
 let gV:=ext (ji (A.tA B))
 let rV:=ext R
 let kV:=ext A.adO
 let dV:=ext (A.aeo B)
 let yV:=ext (A.Rq B)
 let zV:=ext (ji B.den)
 have hHpos:0<H:=by unfold H;positivity
 have henL:eL≠0:=(Polynomial.map_ne_zero_iff hjK).mpr en
 have dfL:(JL*eL).derivative≠0:=by
  unfold JL eL
  rw[<- Polynomial.map_mul,derivative_map]
  exact(Polynomial.map_ne_zero_iff hjK).mpr df
 have copL (x:L) (hx:(JL.rootMultiplicity x:ℤ)=1):(eL.rootMultiplicity x:ℤ)=0:=by
  obtain⟨kind,Sp⟩:=ujT D cap x
  obtain⟨m,pr⟩:=data.alx p0 bn qn p2 q2 r2 Tn norm width cap aij x Sp
  have hg:(data.Em x m).secondNumerator=H*(JL.rootMultiplicity x:ℤ):=by
   change ord x (ext (ji (A.tA B)))=_
   rw[gPow,map_pow,map_pow,tI x (lift _ (nzK _ Jn)),LD]
  have he:(data.Em x m).secondDenominator=H*(eL.rootMultiplicity x:ℤ):=by
   change ord x (ext (ji B.den))=_
   rw[dPow,map_pow,map_pow,tI x (lift _ (nzK _ en)),LD]
  rw[hx,mul_one] at hg
  have nz:(data.Em x m).secondNumerator≠0:=by rw[hg];exact hHpos.ne'
  have h0:(data.Em x m).secondDenominator=0:=by
   exact pr.coprime_second.resolve_left nz
  rw[h0] at he
  exact(mul_eq_zero.mp he.symm).resolve_left hHpos.ne'
 have denL:(B.den.natDegree:ℤ)=H*(eL.natDegree:ℤ):=by
  unfold eL H
  rw[dPow,natDegree_pow,natDegree_map_eq_of_injective hjK,Nat.cast_mul]
 have minY43:2*2^j+4*B.den.natDegree<=(Kr (C A.eta) B.num B.den).natDegree:=by
  have hj:=A.co3 B bn width j J e gPow dPow
  obtain⟨low,high,ld,_,split⟩:=cpa j hj
  have deg:=A.u0d B j J e gPow dPow low high ld split
  rw[deg]
  exact le_max_left _ _
 have minY:4*B.den.natDegree<=(Kr (C A.eta) B.num B.den).natDegree :=
  (Nat.le_add_left _ _).trans minY43
 let Y41:=((Kr (C A.eta) B.num B.den).natDegree:ℤ)-4*(B.den.natDegree:ℤ)
 have Y41n:0<=Y41:=by clear*-minY Y41;unfold Y41;omega
 have capsL (i:ℕ) :
   4*H*((eL*hasseDeriv i JL+JL*hasseDeriv i eL).natDegree:ℤ) <=
   8*(B.den.natDegree:ℤ)+Y41:=by
  change 4*H*((Ny i (J.map jK) (e.map jK)).natDegree:ℤ)<=_
  rw[bcN,natDegree_map_eq_of_injective hjK]
  have h:=Int.ofNat_le.mpr (hR7 A B j J e gPow dPow i minY)
  simp only[Nat.cast_add,Nat.cast_mul] at h
  unfold H Y41
  norm_num only [Nat.cast_ofNat] at h
  linarith only[h]
 have tight72 (i:ℕ) :
   4*H*((eL*hasseDeriv i JL+JL*hasseDeriv i eL).natDegree:ℤ) <=
   8*(B.den.natDegree:ℤ)+(Y41-2*H):=by
  change 4*H*((Ny i (J.map jK) (e.map jK)).natDegree:ℤ)<=_
  rw[bcN,natDegree_map_eq_of_injective hjK]
  have h:=Int.ofNat_le.mpr (hR8 A B j J e gPow dPow i minY43)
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
 obtain⟨mode,LS,jetNZ,jetCap0,jetLocal,_,sel,W,Wn,ad6,atW,R2,R2nz,cap20,at2⟩ :=
  Gj.KO.l5n JL eL hJnL henL dfL copL root rn hr1 hdr H (B.den.natDegree:ℤ)
   Y41 hHpos denL Y41n capsL hdeg39
 obtain⟨d86,dn86,yn86,cost86,top86,floor86⟩:=jY.lower86 (fun i=>4*H*((eL*hasseDeriv i JL+JL*hasseDeriv i eL).natDegree:ℤ))
    ((Kr (C A.eta) B.num B.den).natDegree:ℤ) (B.den.natDegree:ℤ) (2*H)
    (by clear*-hHpos;omega) (by unfold H;clear*-minY43;omega)
    (fun i=>by simpa only[add_sub_assoc,Y41] using tight72 i)
 obtain⟨Wg,Wgn,capG,atG⟩ :=
  (Gj.KO.l5p JL eL hJnL henL dfL copL root rn hr1 H (B.den.natDegree:ℤ)
   (Y41-d86) hHpos denL yn86 cost86 hdeg39 first45 second45)
 have jetCap:H*jO LS<=Gj.a6f mode (B.den.natDegree:ℤ)
   ((Kr (C A.eta) B.num B.den).natDegree:ℤ):=by
  refine jetCap0.trans ?_
  clear*-mode Y41
  unfold Y41
  cases mode<;>simp only[Gj.a6f]<;>omega
 have c5T:4*H*jO R2<=3*(8*(B.den.natDegree:ℤ)+
   ((Kr (C A.eta) B.num B.den).natDegree:ℤ)):=by
  refine cap20.trans ?_
  clear*-Y41
  unfold Y41
  omega
 let dp:=ext (ji OY)
 let dc:=ext (ji jS)
 let ds:=ext (ji T₀)
 let alW:=ji (D.gj 2)
 let GA:Finset L:=((((((HQ dp∪(HQ (ext alW)∪((D.gj 2).map jK).roots.toFinset))∪HQ dc)∪HQ ds)∪(HQ Wg∪HQ R2))∪((HQ W∪HQ zV)∪(HQ gV∪HQ rV)))∪(((HQ kV∪HQ dV)∪(HQ yV∪HQ log))∪((HQ Rexpr∪HQ root)∪(uil D∪(HQ LS∪ui8 D)))))
 have hsub_ds:HQ ds⊆GA:=((((SR48).trans SL48).trans SL48).trans SL48)
 have hdS:jO ds=(T₀.natDegree:ℤ):=by
  unfold ds
  rw[uec _ _ (nzK _ tn),spatialDegree_algebraMap]
 have hsub_dp:HQ dp⊆GA:=(((((SL48).trans SL48).trans SL48).trans SL48).trans SL48).trans SL48
 have hdP:jO dp=(OY.natDegree:ℤ):=by
  unfold dp
  rw[uec _ _ (nzK _ pn),spatialDegree_algebraMap]
 have hsub_dc:HQ dc⊆GA:=(((((((SR48).trans SL48)).trans SL48)).trans SL48)).trans SL48
 have hdC:jO dc=(jS.natDegree:ℤ):=by
  unfold dc
  rw[uec _ _ (nzK _ cn),spatialDegree_algebraMap]
 have hsub_Wg:HQ Wg⊆GA:=((((((SL48).trans SR48)).trans SL48)).trans SL48)
 have hsub_2:HQ R2⊆GA:=((((((SR48).trans SR48)).trans SL48)).trans SL48)
 have hsub_W:HQ W⊆GA:=((((((SL48).trans SL48)).trans SR48)).trans SL48)
 have hsub_z:HQ zV⊆GA:=((((((SR48).trans SL48)).trans SR48)).trans SL48)
 have hsub_g:HQ gV⊆GA:=((((((SL48).trans SR48)).trans SR48)).trans SL48)
 have hsub_r:HQ rV⊆GA:=((((((SR48).trans SR48)).trans SR48)).trans SL48)
 have hsub_k:HQ kV⊆GA:=((((((SL48).trans SL48)).trans SL48)).trans SR48)
 have hsub_d:HQ dV⊆GA:=((((((SR48).trans SL48)).trans SL48)).trans SR48)
 have hsub_y:HQ yV⊆GA:=((((((SL48).trans SR48)).trans SL48)).trans SR48)
 have hsub_log:HQ log⊆GA:=((((((SR48).trans SR48)).trans SL48)).trans SR48)
 have hsub_R:HQ Rexpr⊆GA:=((((((SL48).trans SL48)).trans SR48)).trans SR48)
 have hsub_root:HQ root⊆GA:=((((((SR48).trans SL48)).trans SR48)).trans SR48)
 have hsub_th:uil D⊆GA:=((((((SL48).trans SR48)).trans SR48)).trans SR48)
 have hsub_jet:HQ LS⊆GA:=((((((((SL48).trans SR48)).trans SR48)).trans SR48)).trans SR48)
 have hsub_one:ui8 D⊆GA:=((((((((SR48).trans SR48)).trans SR48)).trans SR48)).trans SR48)
 have sa:HQ (ext alW)⊆GA:=by intro x hx;simp only[GA,Finset.mem_union,hx,true_or,or_true]
 let odd (x:L):=ord x (ext alW)%2
 have osum:(∑ x∈GA,odd x)=((sY.denominator (D.gj 2)).natDegree:ℤ):=by
  have h:=unq jK (D.gj 2) D.GV GA (by intro x hx;simp only[GA,Finset.mem_union,hx,true_or,or_true])
  rw[h,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only[odd,alW]
  rw[LD];omega
 have asum:(∑ x∈GA,ord x (ext alW))=((D.gj 2).natDegree:ℤ):=by
  rw[Fh (ext alW) GA sa,uec jK alW (nzK _ D.GV)]
  exact spatialDegree_algebraMap _
 have hpoint:∀ x∈GA,
   (((∀(p':ℤ) (d':jY.jA),jY.ubJ p' H->jY.oU .f p' d' ->
    0<=d'.val (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp-ord x ds)
     (ord x yV) (ord x gV-ord x rV+ord x dc-ord x ds) (ord x (ext alW)-odd x-d'.offset*ord x dp) (ord x gV) (uf0 j J x)
     (TN D x) (PA D x) (Fb D x) (uhB D jS OY x:ℤ)
     (2*ord x ds) (ord x zV) (H*ord x log) (H*(ord x Rexpr-|ord x root|)) (H*ord x Wg)
     (if 0<ord x gV then ord x yV else 0)) /\
    (∀(p':ℤ) (d':jY.jA) (c79:ℤ),jY.ubJ p' H->jY.aSr .f p' d' c79 ->
    0<=d'.val (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp-ord x ds)
     (ord x yV) (ord x gV-ord x rV+ord x dc-ord x ds) (ord x (ext alW)-odd x-d'.offset*ord x dp) (ord x gV) (uf0 j J x)
     (TN D x) (PA D x) (Fb D x) (uhB D jS OY x:ℤ)
     (2*ord x ds) (ord x zV) (H*ord x log) (H*(ord x Rexpr-|ord x root|)) (H*ord x Wg)
     (if 0<ord x gV then ord x yV else 0)+c79*jY.a87 (TN D x) (uhB D jS OY x) (2*ord x ds))) /\
   (∀(p':ℤ) (d':jY.jA) (u73:ℤ),jY.ubJ p' H->0<=d'.n->0<=d'.p->0<=d'.l->jY.adu .f p' d' u73 ->
    0<=d'.val (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp-ord x ds)
     (ord x yV) (ord x gV-ord x rV+ord x dc-ord x ds) (ord x (ext alW)-odd x-d'.offset*ord x dp) (ord x gV) (uf0 j J x)
     (TN D x) (PA D x) (Fb D x) (uhB D jS OY x:ℤ)
     (2*ord x ds) (ord x zV) (H*ord x log) (H*(ord x Rexpr-|ord x root|)) (H*ord x Wg)
     (if 0<ord x gV then ord x yV else 0)+u73*ucl.upo A B x) /\
   (∀(p':ℤ) (d':jY.jA),jY.ubJ p' H->jY.u9U .f p' d' ->
    0<=d'.val (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp-ord x ds)
     (ord x yV) (ord x gV-ord x rV+ord x dc-ord x ds) (ord x (ext alW)-odd x-d'.offset*ord x dp) (ord x gV) (uf0 j J x)
     (TN D x) (PA D x) (Fb D x) ((uhB D jS OY x:ℤ)+25*max (2*ord x ds-2) 0)
     (2*ord x ds) (ord x zV) (H*ord x log) (H*(ord x Rexpr-|ord x root|)) (H*ord x Wg)
     (if 0<ord x gV then ord x yV else 0))) /\
   (∀ (t':ℤ) (P':jY.Weight) (Q':ℤ),0<=Q'->jY.ufo t' H->(t'= -512->(B.den.natDegree:ℤ)=0) ->
    P'.V=0->jY.cRc t' jY.ubM P' Q'->0<=P'.A/\0<=P'.B/\P'.C+4*Q'<=P'.B ->
   0<=P'.score (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp) (ord x gV-ord x rV+ord x dc)
    (ord x gV) (ord x yV) (uf0 j J x) (H*ord x log)
    (H*(ord x Rexpr - |ord x root|)) (H*ord x LS) (ord x zV) (PA D x)
    (Fb D x) (TN D x) (if 0< ord x gV then ord x yV else 0) (H*ord x Wg)+Q'*(uhB D jS OY x:ℤ)):=by
  intro x _
  obtain⟨kind,Sp⟩:=ujT D cap x
  obtain⟨m,pr⟩:=data.alx p0 bn qn p2 q2 r2 Tn norm width cap aij x Sp
  obtain⟨_,hδ_eq,hv_eq⟩:=Sp.aiF
  rw[hδ_eq,hv_eq]
  have hpowG:=uk9 j J Jn x
  have hpowE:=uk9 j e en x
  dsimp only at hpowG hpowE
  rw[<- gPow] at hpowG
  rw[<- dPow] at hpowE
  have hGdiv:H∣(data.Em x m).secondNumerator :=
   Int.dvd_iff_emod_eq_zero.mpr hpowG.2.1
  have hzdiv:H∣(data.Em x m).secondDenominator :=
   Int.dvd_iff_emod_eq_zero.mpr hpowE.2.1
  have hc_eq:uf0 j J x =
    (data.Em x m).secondNumerator-H*((data.Em x m).secondNumerator/H % 2):=by
   change uf0 j J x =
    ord x (ext (ji (A.tA B)))-H*(ord x (ext (ji (A.tA B)))/H % 2)
   have hGdiv':((2^j:ℕ):ℤ)∣ord x (ext (ji (A.tA B))):=hGdiv
   dsimp only[H]
   rw[hpowG.2.2.1,mul_sub,Int.mul_ediv_cancel' hGdiv']
  have hb_eq:=u1K data j level e en dPow C₄ root cPow ratioPow rn x m pr
  have hlog_bounds:=efw x hPn hQn hcopPQ hWn
  have hΛ_lo:-H<=H*ord x log:=by
   rw[hord_log x,hord_root x]
   have h1:=hlog_bounds.1;nlinarith only[h1,hHpos]
  have hΛ_ev:ord x root % 2=0->0<=H*ord x log:=by
   intro hev
   rw[hord_log x,hord_root x]
   have h2:=hlog_bounds.2 (by rwa [<- hord_root x]);nlinarith only[h2,hHpos]
  have hh_lo:-2<=ord x Rexpr - |ord x root|:=by
   rw[hord_root x];exact diH x hJnL hPn hQn hcopPQ hRn
  have hJmult:(data.Em x m).secondNumerator=H*(JL.rootMultiplicity x:ℤ):=by
   change ord x (ext (ji (A.tA B)))=_
   rw[gPow,map_pow,map_pow,tI x (lift _ (nzK _ Jn)),LD]
  have hh_unit:(data.Em x m).secondNumerator=0->4∣ord x root ->
    0<=ord x Rexpr - |ord x root|:=by
   intro hG0 h4b
   have hJ0:JL.rootMultiplicity x=0:=by
    rw[hG0] at hJmult
    have:(JL.rootMultiplicity x:ℤ)=0:=by nlinarith only[hJmult,hHpos]
    clear*-this
    omega
   rw[hord_root x] at h4b ⊢
   exact(u0Q x hJnL hPn hQn hcopPQ hRn h4b).2 hJ0
  have hh_pole:(data.Em x m).secondNumerator=0->ord x root=-1 ->
    -1<=ord x Rexpr - |ord x root|:=by
   intro hG0 hb
   have hJ0:JL.rootMultiplicity x=0:=by
    rw[hG0] at hJmult
    have:(JL.rootMultiplicity x:ℤ)=0:=by nlinarith only[hJmult,hHpos]
    clear*-this
    omega
   rw[hord_root x] at hb ⊢
   exact efu x hJnL hPn hQn hcopPQ hRn hJ0 hb
  have hh_4:4∣ord x root -> -1<=ord x Rexpr - |ord x root|:=by
   intro h4b
   rw[hord_root x] at h4b ⊢
   exact(u0Q x hJnL hPn hQn hcopPQ hRn h4b).1
  have hh_mod1:(data.Em x m).secondNumerator=H->0<ord x root ->
    ord x root % 4=1->0<=ord x Rexpr - |ord x root|:=by
   intro hGH hbpos hbmod1
   have hJ1:JL.rootMultiplicity x=1:=by
    rw[hGH] at hJmult
    have:(JL.rootMultiplicity x:ℤ)=1:=by nlinarith only[hJmult,hHpos]
    clear*-this
    omega
   rw[hord_root x] at hbpos hbmod1 ⊢
   exact diI x hJnL hPn hQn hcopPQ hRn hJ1 hbpos hbmod1
  have jloc:Gj.Local mode ((data.Em x m).secondNumerator/H)
    (ord x root) (ord x (root+1)) ((H*ord x log)/H) (ord x LS):=by
   rw[hJmult,Int.mul_ediv_cancel_left _ hHpos.ne',Int.mul_ediv_cancel_left _ hHpos.ne']
   exact(jetLocal x).1
  have poleJ:0<(data.Em x m).secondDenominator->0<=ord x LS:=by
   intro hx
   apply(jetLocal x).2
   have he:(data.Em x m).secondDenominator=H*(eL.rootMultiplicity x:ℤ):=by
    change ord x (ext (ji B.den))=_
    rw[dPow,map_pow,map_pow,tI x (lift _ (nzK _ en)),LD]
   by_contra ht
   have ht':(eL.rootMultiplicity x:ℤ)=0:=by clear*-ht;omega
   rw[ht',mul_zero] at he
   exact hx.ne' he
  have gloc:Gj.KO.utW ((data.Em x m).secondNumerator/H)
    ((data.Em x m).secondDenominator/H) (ord x root) (ord x (root+1)) (ord x Wg):=by
   have he:(data.Em x m).secondDenominator=H*(eL.rootMultiplicity x:ℤ):=by
    change ord x (ext (ji B.den))=_
    rw[dPow,map_pow,map_pow,tI x (lift _ (nzK _ en)),LD]
   rw[hJmult,he,Int.mul_ediv_cancel_left _ hHpos.ne',Int.mul_ediv_cancel_left _ hHpos.ne']
   exact atG x
  have lowg:min 0 (ord x root)<=ord x (root+1):=by
   rw[min_comm]
   have hv:=(Gj.finite x).add rn one_ne_zero hr1
   rw[Gj.KO.aO1] at hv
   exact hv
  have wloc:Gj.KO.upE sel ((data.Em x m).secondNumerator/H)
    (ord x root) (ord x (root+1)) (ord x W):=by
   rw[hJmult,Int.mul_ediv_cancel_left _ hHpos.ne']
   exact(atW x).1
  have strongPole:sel=.psi->(data.Em x m).secondNumerator/H=0 ->
    0<(data.Em x m).secondDenominator->min 0 (ord x root)<=ord x W:=by
   rw[hJmult,Int.mul_ediv_cancel_left _ hHpos.ne']
   intro hsel hz0 hpole
   refine(atW x).2 hsel hz0 ?_
   have he:(data.Em x m).secondDenominator=H*(eL.rootMultiplicity x:ℤ):=by
    change ord x (ext (ji B.den))=_
    rw[dPow,map_pow,map_pow,tI x (lift _ (nzK _ en)),LD]
   by_contra ht
   have ht':(eL.rootMultiplicity x:ℤ)=0:=by clear*-ht;omega
   rw[ht',mul_zero] at he
   exact hpole.ne' he
  have tloc (hm:mode≠.z) (hk:sel=.skip) :
    Gj.KO.bAo ((data.Em x m).secondNumerator/H)
     (ord x root) (ord x (root+1)) (ord x R2):=by
   rw[hJmult,Int.mul_ediv_cancel_left _ hHpos.ne']
   exact at2 hm hk x
  have hnearAll:0<(data.Em x m).secondNumerator ->
    0<(data.Em x m).leading+2*(data.Em x m).secondNumerator -
     ((data.Em x m).secondNumerator-(data.Em x m).firstDirection) -
     (2*(data.Em x m).terminalDenominator+(data.Em x m).finalSource) ->
    0<(data.Em x m).secondNumerator+(data.Em x m).firstDenominator -
     (data.Em x m).crossPolynomial ->
    ord x root=0/\∃ ν:ℤ,0<ν /\
     4*min ((data.Em x m).leading+2*(data.Em x m).secondNumerator -
       ((data.Em x m).secondNumerator-(data.Em x m).firstDirection) -
       (2*(data.Em x m).terminalDenominator+(data.Em x m).finalSource))
      ((data.Em x m).secondNumerator+(data.Em x m).firstDenominator -
       (data.Em x m).crossPolynomial)<=H*ν /\
     H*(ν-ν % 2)<=H*ord x log/\ν-2<=ord x Rexpr - |ord x root| /\
     (4<=ν->3<=ord x Rexpr - |ord x root|) /\
     Gj.Local mode ((data.Em x m).secondNumerator/H) (ord x root)
      ν ((H*ord x log)/H) (ord x LS) /\
     Gj.KO.upE sel ((data.Em x m).secondNumerator/H) (ord x root) ν (ord x W) /\
     Gj.KO.utW ((data.Em x m).secondNumerator/H)
       ((data.Em x m).secondDenominator/H) (ord x root) ν (ord x Wg) /\
     (mode≠.z->sel=.skip->Gj.KO.bAo ((data.Em x m).secondNumerator/H)
       (ord x root) ν (ord x R2)):=by
   intro hGpos hLF hLS
   have hz0:(data.Em x m).secondDenominator=0:=by
    exact pr.coprime_second.resolve_left hGpos.ne'
   obtain⟨hb0,hνpos,hHν⟩ :=
    ehJ data j level e en dPow C₄ root cPow ratioPow rn hr1 x m hz0 hLF hLS
   have hνpos':0<(P+Q).rootMultiplicity x:=hνpos
   refine⟨hb0,((P+Q).rootMultiplicity x:ℤ),by exact_mod_cast hνpos',hHν, ?_, ?_, ?_, ?_⟩
   ·rw[hord_log x,hb0,abs_zero,sub_zero]
    have hne:=efy x hWn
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
  have hnear:0<(data.Em x m).secondNumerator ->
    0<(data.Em x m).leading+2*(data.Em x m).secondNumerator -
     ((data.Em x m).secondNumerator-(data.Em x m).firstDirection) -
     (2*(data.Em x m).terminalDenominator+(data.Em x m).finalSource) ->
    0<(data.Em x m).secondNumerator+(data.Em x m).firstDenominator -
     (data.Em x m).crossPolynomial ->
    ord x root=0/\∃ ν:ℤ,0<ν /\
     4*min ((data.Em x m).leading+2*(data.Em x m).secondNumerator -
       ((data.Em x m).secondNumerator-(data.Em x m).firstDirection) -
       (2*(data.Em x m).terminalDenominator+(data.Em x m).finalSource))
      ((data.Em x m).secondNumerator+(data.Em x m).firstDenominator -
       (data.Em x m).crossPolynomial)<=H*ν /\
     H*(ν-ν % 2)<=H*ord x log/\ν-2<=ord x Rexpr - |ord x root| /\
     (4<=ν->3<=ord x Rexpr - |ord x root|) /\
     Gj.Local mode ((data.Em x m).secondNumerator/H) (ord x root)
      ν ((H*ord x log)/H) (ord x LS) /\
     Gj.KO.upE sel ((data.Em x m).secondNumerator/H) (ord x root) ν (ord x W):=by
   intro a b c
   obtain⟨w,z,wt,jt,yt,xt,uv,ww,jj,_⟩:=hnearAll a b c
   exact⟨w,z,wt,jt,yt,xt,uv,ww,jj⟩
  have one:=fui (D:=D) x
  have one0:0<=TN D x:=by unfold TN;split<;>decide
  have hs:=data.bYq A B p0 bn qn p2 q2 r2 Tn norm cap aij x
  rw[hδ_eq] at one
  rw[hδ_eq,hv_eq] at hs
  have zd:t=.sp->(data.Em x m).secondDenominator=0 :=
   fun h=>(tnsp h).elim
  constructor
  ·constructor
   ·constructor
    ·intro p' d' lev eligible
     have valid:=eligible.2.2.2
     have ne:(.f:jY.TU)≠.even:=by decide
     rw[ite_eq_right ne] at valid
     have direct:=data.uso p0 bn qn p2 q2 r2 Tn norm width cap aij x Sp jS OY pr
     have ticket:=data.utH p2 q2 r2 jS OY x Sp pr bn qn direct
     obtain⟨hH,Cl,_,_⟩:=ayb j level
     have value:=(as4 x m kind Sp pr).utj (m:=.f) (S:=ord x Wg) pr
      one0 one (fun eq=>up1 (eq ▸ Sp)) hs (Int.natCast_nonneg _) ticket
      hH Cl hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev hh_lo hh_unit hh_4 hh_mod1
      (jY.drQ gloc lowg) (fun _=>hh_pole) (fun _=>ucl.uy8 data x m pr)
      (by
       intro h1 h2 h3
       obtain⟨w,z,wt,jt,yt,xt,uv,_,_,fresh,_⟩:=hnearAll h1 h2 h3
       exact⟨w,z,wt,jt,yt,xt,uv,fresh⟩)
      lev valid
     unfold jY.jA.Sp at value
     exact value
    .intro p' d' c79 lev eligible
     have valid:=eligible.2.2.2.2
     have direct:=data.uso p0 bn qn p2 q2 r2 Tn norm width cap aij x Sp jS OY pr
     have ticket:=data.utH p2 q2 r2 jS OY x Sp pr bn qn direct
     obtain⟨hH,Cl,_,_⟩:=ayb j level
     have value:=(as4 x m kind Sp pr).eC6 (m:=.f) (S:=ord x Wg) pr
      one0 one (fun eq=>up1 (eq ▸ Sp)) hs (Int.natCast_nonneg _) ticket
      hH Cl hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev hh_lo hh_unit hh_4 hh_mod1
      (jY.drQ gloc lowg) (fun _=>hh_pole) (fun _=>ucl.uy8 data x m pr)
      (by
       intro h1 h2 h3
       obtain⟨w,z,wt,jt,yt,xt,uv,_,_,fresh,_⟩:=hnearAll h1 h2 h3
       exact⟨w,z,wt,jt,yt,xt,uv,fresh⟩)
      lev valid
     unfold jY.jA.Sp at value
     exact value
   ·constructor
    ·intro p' d' u73 lev hn73 hp73 hl73 valid
     have direct:=data.uso p0 bn qn p2 q2 r2 Tn norm width cap aij x Sp jS OY pr
     have ticket:=data.utH p2 q2 r2 jS OY x Sp pr bn qn direct
     obtain⟨hH,Cl,_,_⟩:=ayb j level
     have value:=(as4 x m kind Sp pr).hzC (m:=.f) (S:=ord x Wg) pr
      one0 one (fun eq=>up1 (eq ▸ Sp)) hs (Int.natCast_nonneg _) ticket
      hH Cl hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev hh_lo hh_unit hh_4 hh_mod1
      (jY.drQ gloc lowg) (fun _=>hh_pole) (fun _=>ucl.uy8 data x m pr)
      (by
       intro h1 h2 h3
       obtain⟨w,z,wt,jt,yt,xt,uv,_,_,fresh,_⟩:=hnearAll h1 h2 h3
       exact⟨w,z,wt,jt,yt,xt,uv,fresh⟩)
      (by rw[LD];omega) (by rw[LD];omega)
      (by rw[LD];omega) lev valid
     unfold jY.jA.Sp at value
     unfold ucl.upo
     rw[hδ_eq,hv_eq]
     exact value
    ·intro p' d' lev eligible
     have valid:=eligible.2.2.2
     have direct:=data.uso p0 bn qn p2 q2 r2 Tn norm width cap aij x Sp jS OY pr
     have ticket:=data.utH p2 q2 r2 jS OY x Sp pr bn qn direct
     obtain⟨hH,Cl,_,_⟩:=ayb j level
     have value:=(as4 x m kind Sp pr).hzy (m:=.f) (S:=ord x Wg) pr
      one0 one (fun eq=>up1 (eq ▸ Sp)) hs (Int.natCast_nonneg _) ticket
      hH Cl hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev hh_lo hh_unit hh_4 hh_mod1
      (jY.drQ gloc lowg) (fun _=>hh_pole) (fun _=>ucl.uy8 data x m pr)
      (by
       intro h1 h2 h3
       obtain⟨w,z,wt,jt,yt,xt,uv,_,_,fresh,_⟩:=hnearAll h1 h2 h3
       exact⟨w,z,wt,jt,yt,xt,uv,fresh⟩)
      lev valid
     unfold jY.jA.Sp at value
     exact value
  intro t' P' Q' qp rg sp vz val plus
  have zv:t'= -512->(data.Em x m).secondDenominator=0:=by
   intro h
   exact dh6 x B.den (by exact_mod_cast sp h)
  refine(as4 x m kind Sp pr).QZ.lhS pr j level (ord x root) (H*ord x log)
   (ord x Rexpr - |ord x root|) (uf0 j J x) t' (TN D x)
   (ord x LS) (ord x Wg) P' vz Q' qp val plus (fun eq=>up1 (eq ▸ Sp)) rg one0 one hs zv (ucl.uy8 data x m pr) hGdiv hzdiv hc_eq hb_eq hΛ_lo hΛ_ev
   hh_lo hh_unit hh_4 hh_mod1 (jY.drQ gloc lowg) ?_ (uhB D jS OY x:ℤ) (Int.natCast_nonneg _) (data.u7y p2 q2 r2 jS OY x Sp pr)
   (data.egz p2 q2 r2 jS OY x Sp pr bn (as4 x m kind Sp pr).QZ)
  intro h1 h2 h3
  obtain⟨w,z,wt,jt,yt,xt,uv,_,_,fresh,_⟩:=hnearAll h1 h2 h3
  exact⟨w,z,wt,jt,yt,xt,uv,fresh⟩
 have hone_sum:=urE D GA hsub_one
 have hth_sum:=uo9 D cap GA hsub_th
 have hlow_sum:=umP D GA
 have hc_cap:=u09 A B j J e Jn en df gPow dPow GA
 have hR_cap:=di9 A B j J e Jn gPow dPow root rn hRn GA hsub_R hsub_root
 have hlog_deg:jO log <=-1:=utG rn hdr
 have hlog_le0:H*jO log <=-H:=by nlinarith only[hlog_deg,hHpos]
 obtain⟨hdG,hdK,hdY,hdR,hdD⟩:=utx data bn qn q2 width
 have hsum_R_mul :
   4*(H*(∑ x∈GA,ord x Rexpr - ∑ x∈GA, |ord x root|)) <=
    8*(B.den.natDegree:ℤ)+((Kr (C A.eta) B.num B.den).natDegree:ℤ):=by
  rw[<- Finset.sum_sub_distrib]
  simpa only [mul_assoc] using hR_cap
 have hdZ:jO zV=(B.den.natDegree:ℤ):=by
  unfold zV
  rw[uec _ _ (nzK _ B.abU),spatialDegree_algebraMap]
 have hroot_sum :
   H*jO root=4*((B.den.natDegree:ℤ)+jO kV -
    (2*jO dV+jO yV)+(jO gV-jO rV)):=by
  have hx:∀ x∈GA,H*ord x root=4*(ord x zV+ord x kV -
    (2*ord x dV+ord x yV)+(ord x gV-ord x rV)):=by
   intro x _
   obtain⟨kind,site⟩:=ujT D cap x
   obtain⟨m,pr⟩:=data.alx p0 bn qn p2 q2 r2 Tn norm width cap aij x site
   exact u1K data j level e en dPow C₄ root cPow ratioPow rn x m pr
  have eq:=Finset.sum_congr (rfl:GA=GA) hx
  simpa only [Finset.sum_add_distrib,Finset.sum_sub_distrib,<- Finset.mul_sum,
   Fh root GA hsub_root,Fh zV GA hsub_z,hdZ,
   Fh kV GA hsub_k,Fh dV GA hsub_d,
   Fh gV GA hsub_g,Fh yV GA hsub_y,
   Fh rV GA hsub_r] using eq
 have numL:H*(JL.natDegree:ℤ)=524288+(B.den.natDegree:ℤ):=by
  have dg:=(A.uln B bn width).2
  rw[gPow,natDegree_pow] at dg
  unfold H JL
  rw[natDegree_map_eq_of_injective hjK]
  exact_mod_cast dg
 let U:ℤ:=jO A.P+jO B.next+((Kr (C A.eta) B.num B.den).natDegree:ℤ)
 rw[mul_assoc] at capG
 have capF72:=capG
 replace capG:4*(H*jO Wg)<=24*(8*(B.den.natDegree:ℤ)+Y41)+
    8*max 0 (8*(B.den.natDegree:ℤ)+2*jO (PE p q r)-4*U-4*jO R):=by
  clear*-capG hHpos floor86
  omega
 have num43:2^j*J.natDegree=524288+B.den.natDegree:=by
  have d:=(A.uln B bn width).2
  rw[gPow,natDegree_pow] at d
  exact d
 have caps44:=DE.cU9 A B j J e Jn en gPow dPow num43 GA
 have min43:4*(B.den.natDegree:ℤ)+2*H<=((Kr (C A.eta) B.num B.den).natDegree:ℤ):=by
  unfold H
  rw[add_comm]
  exact_mod_cast minY43
 obtain⟨mn,dz,dy,dc'⟩:=ehZ A B bn width j J e gPow dPow GA
 have aKA:=DE.usJ A B j J e Jn en gPow dPow num43 GA
 have extraFlat71:=DE.eea
   (fun f h y=>DE.ece.eeO (algebraMap BF64 _) f h y)
   A B j J e Jn en df gPow dPow num43 GA
 have rec49:(∑x∈GA,(uhB D jS OY x:ℤ))<=(ujD D jS OY:ℤ):=by
  exact_mod_cast usT D jS OY GA
 have bsum:(∑x∈GA,(uhB D jS OY x:ℤ))+25*(∑x∈GA,max (2*ord x ds-2) 0)<=
    (ujD D jS OY:ℤ)+(ukG T₀:ℤ):=by
  exact add_le_add rec49 (by rw[Finset.mul_sum];exact fuJ T₀ tn GA)
 have claim:=jY.hDU (sp:=ucl.uqW A B) (heavy:=(aWX D jS OY T₀:ℤ)) bsum (m:=.f) (db:=(jS.natDegree:ℤ)) (dt:=(OY.natDegree:ℤ))
  (δ:=(T₀.natDegree:ℤ)) (R:=jO R) (U:=U) (b:=(D.n1:ℤ)) (v:=(D.n3:ℤ))
  (a:=(((D.gj 2).natDegree:ℤ)-((sY.denominator (D.gj 2)).natDegree:ℤ))) (S:=H*jO Wg) aKA extraFlat71 (by positivity) mn hc_cap hsum_R_mul dz dy dc'
  (dvd_mul_right _ _) hdK hlow_sum rec49 hlog_le0 (by
  simp only[jY.aNE]
  have cast:=(Int.cast_le (R:=ℚ)).mpr capG
  unfold Y41 at cast
  push_cast at cast ⊢
  exact cast) (by intro _ hf;cases hf) (by intro _ hf;cases hf) (by intro _ hf;cases hf) (by intro _ hf;cases hf) (by intro _ hf;cases hf) (by
   intro _
   unfold Y41 at capF72
   clear*-capF72 floor86
   omega) (by
   have h:=DE.izs A B j J e Jn en df gPow dPow num43 GA
   dsimp only at h
   unfold jY.dAZ
   push_cast at h ⊢
   exact h) (by
   intro n _
   have jS:=DE.umB.flg A B j J e Jn en gPow dPow num43 GA d86 top86
   exact jY.save86 (fun h=>(jS h).1) capF72 n) (by
   intro p' d' lev eligible
   have total:=Finset.sum_nonneg (s:=GA) (fun x hx=>(hpoint x hx).1.1.1 p' d' lev eligible)
   simp only[jY.jA.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,
    Fh zV GA hsub_z,Fh gV GA hsub_g,Fh rV GA hsub_r,
    Fh kV GA hsub_k,Fh dV GA hsub_d,Fh yV GA hsub_y,
    Fh log GA hsub_log,Fh Wg GA hsub_Wg,Fh dc GA hsub_dc,
    hdC,Fh dp GA hsub_dp,hdP,Fh ds GA hsub_ds,hdS,hone_sum,hth_sum,hdZ,
    osum,asum] at total
   rw[hdG,hdY,hdR,hdD] at total
   exact total) (by
   intro p' d' c79 lev eligible
   have total:=Finset.sum_nonneg (s:=GA) (fun x hx=>(hpoint x hx).1.1.2 p' d' c79 lev eligible)
   simp only[jY.jA.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,
    Fh zV GA hsub_z,Fh gV GA hsub_g,Fh rV GA hsub_r,
    Fh kV GA hsub_k,Fh dV GA hsub_d,Fh yV GA hsub_y,
    Fh log GA hsub_log,Fh Wg GA hsub_Wg,Fh dc GA hsub_dc,
    hdC,Fh dp GA hsub_dp,hdP,Fh ds GA hsub_ds,hdS,hone_sum,hth_sum,hdZ,
    osum,asum] at total
   rw[eor D jS OY T₀ tn GA hsub_one] at total
   rw[hdG,hdY,hdR,hdD] at total
   exact total) (by
   intro p' d' u73 lev hn73 hp73 hl73 valid
   have total:=Finset.sum_nonneg (s:=GA) (fun x hx=>(hpoint x hx).1.2.1 p' d' u73 lev hn73 hp73 hl73 valid)
   simp only[jY.jA.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,
    Fh zV GA hsub_z,Fh gV GA hsub_g,Fh rV GA hsub_r,
    Fh kV GA hsub_k,Fh dV GA hsub_d,Fh yV GA hsub_y,
    Fh log GA hsub_log,Fh Wg GA hsub_Wg,Fh dc GA hsub_dc,
    hdC,Fh dp GA hsub_dp,hdP,Fh ds GA hsub_ds,hdS,hone_sum,hth_sum,hdZ,
    osum,asum,ucl.cMj A B GA hsub_g] at total
   rw[hdG,hdY,hdR,hdD] at total
   exact total) (by
   intro p' d' lev eligible
   have total:=Finset.sum_nonneg (s:=GA) (fun x hx=>(hpoint x hx).1.2.2 p' d' lev eligible)
   simp only[jY.jA.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,
    Fh zV GA hsub_z,Fh gV GA hsub_g,Fh rV GA hsub_r,
    Fh kV GA hsub_k,Fh dV GA hsub_d,Fh yV GA hsub_y,
    Fh log GA hsub_log,Fh Wg GA hsub_Wg,Fh dc GA hsub_dc,
    hdC,Fh dp GA hsub_dp,hdP,Fh ds GA hsub_ds,hdS,hone_sum,hth_sum,hdZ,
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
 have paid:=jY.lh2 t H (jO R) (B.den.natDegree:ℤ)
   (jO (PE p q r)) U ((Kr (C A.eta) B.num B.den).natDegree:ℤ)
   ((D.n0+D.n1:ℕ):ℤ) (D.n1:ℤ) (D.n3:ℤ) _ _ _ _ _ _ _ _ (jS.natDegree:ℤ) (OY.natDegree:ℤ) (ujD D jS OY:ℤ) (by positivity) (by positivity) hdK hc_cap hlog_le0 hsum_R_mul hlow_sum
   capG range min43
   (fun t' P' Q' qp rg sp vz val plus=>by
    have sum43:=Finset.sum_le_sum (fun x hx=>(hpoint x hx).2 t' P' Q' qp rg sp vz val plus)
    simp only[jY.Weight.score,Finset.sum_const_zero,Finset.sum_sub_distrib,
     Finset.sum_add_distrib,<- Finset.mul_sum,
     Fh zV GA hsub_z,Fh gV GA hsub_g,Fh rV GA hsub_r,
     Fh kV GA hsub_k,Fh dV GA hsub_d,Fh yV GA hsub_y,
     Fh LS GA hsub_jet,Fh log GA hsub_log,Fh Wg GA hsub_Wg,
     Fh dc GA hsub_dc,hdC,Fh dp GA hsub_dp,hdP,hone_sum,hth_sum,hdZ] at sum43
    rw[hdG,hdY,hdR,hdD] at sum43
    have rec49:(∑x∈GA,(uhB D jS OY x:ℤ))<=(ujD D jS OY:ℤ):=by
     exact_mod_cast usT D jS OY GA
    exact sum43.trans (add_le_add_right (mul_le_mul_of_nonneg_left rec49 qp) _))
   (fun hh=>by
    have heq:min H 2048=16:=by omega
    have w:=claim
    rw[heq] at w
    exact jY.lZ5 w.dHw.plain (by positivity) (by positivity) (by positivity))
 rcases paid with src|lo
 ·left
  have heq:min H 2048=16:=by omega
  have w:=claim
  rw[heq] at w
  unfold U at w
  push_cast at w ⊢
  exact w
 right
 have levels:=(jY.eei j H rfl lo).1
 right
 refine⟨.f,min H 2048,by decide,levels,(fun _=>by omega),(fun h=>by cases h),?_⟩
 unfold U at claim
 push_cast at claim ⊢
 exact⟨claim.dHw.plain,fun _=>claim⟩
end GlobalBridge
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
open jY
open ubl lY Fl ubQ
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
private theorem aYY {kind:oY} {n:TerminalPointNumbers}
  (pr:aaH kind n) (hx:kind.RO=1) :
  n.finalSource=(if 0< n.secondNumerator then 1 else 0):=by
 apply pr.originY1
 cases kind<;>simp[oY.RO,oY.isNode] at hx ⊢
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
private theorem uzl {kind:oY} {n:TerminalPointNumbers}
  (pr:aaH kind n) (hg:n.secondNumerator=0) (he:n.finalSource=1) :
  n.secondNumerator-n.firstDirection<2*n.terminalDenominator+n.finalSource:=by
 obtain⟨wf,hr,src,hw,_,_⟩:=ul6 pr hg
 have ha:=pr.first_numerator_nonneg
 have hc:=pr.cross_polynomial_nonneg
 have hv:=pr.wronskian
 have hD:=pr.D_eq
 have hF:=pr.second_factor
 have hE:=pr.umD
 have hi:kind.qW=0:=by
  have hh:kind.qW=0\/kind.qW=1:=by cases kind<;>decide
  rcases hh with h|h
  ·exact h
  exact(by have:=src h;omega)
 have hc1:=pr.amv
 have hl:=pr.Di
 have shift:=pr.aJQ
 have hm:=pr.middle_plane
 have low:=pr.middle_lower
 have en:=pr.effective_pole_nonneg
 unfold TerminalPointNumbers.HG TerminalPointNumbers.GP at hm
 omega
namespace jY
def ehq:Spec:=⟨-6,1,0,-2,-3,-4,1,6,-6,-6,-6,-3,-2,0,0,-6,-2,false,6,2⟩
def u1i:Spec:=⟨-6,0,-6,-4,-4,-2,0,15,-6,-6,-6,0,3,-2,-6,-6,-4,false,7,2⟩
def u8t (k:Gj.KO):Spec :=
 match k with
 | .psi=>ehq
 | .aux=>u1i
 | .skip=>a80
variable {m b ν y z:ℤ}
private theorem fzR (h:Gj.KO.uny .psi m b ν y)
  (OY:m=0->0< z->min 0 b<=y):Info ehq m b ν y z:=by
 have x:=cvO h.1 OY
 exact⟨x.floor,x.mult,x.plain,x.OY,x.left,x.right,x.n1,
  fun a b=>(h.2.2.1 rfl a b).1,x.n4,x.m0,x.m1,x.m2,fun a=>(h.2.1 rfl a).2,x.m4,x.m5,
  fun a b=>⟨(h.2.1 rfl a).1 b,rfl⟩,x.m7,x.pos,x.mn,fun a b=>(h.2.2.1 rfl a b).2⟩
private theorem fzO (h:Gj.KO.uny .aux m b ν y) :
  Info u1i m b ν y z:=by
 have x:=dCR (z:=z) h.1
 exact⟨x.floor,x.mult,x.plain,x.OY,x.left,x.right,x.n1,x.n2,x.n4,
  x.m0,x.m1,x.m2,x.m3,x.m4,x.m5,x.m6,x.m7,x.pos,x.mn,h.2.2.2 rfl⟩
structure cRb (t:ℤ) (d:Spec) (P:Weight) (Q:ℤ):Prop where
 zero:∀ {K r w e v i a H c L xT yT b z:ℤ},ahX K r w e v i a H 0 c L xT ->
  ufo t H->0<=b->b<=i->4*v-3*i+b<=2*K-w->(i=1->e=0)->0<=z->(t= -512->z=0) ->
  H%16=0->w<=r+i->(e=1->w< r)->(w<0 -> -w<=K)->(v=1->e=0/\2<=r/\w<=0/\(w<0->1-w<=K)) ->
  Zero d H (K-r+w) z L xT yT -> ∀ρ:ℤ,0<=ρ->(8*K-4*w-34-31*i<=ρ/\(P.C+20*Q<=P.B->0<8*K-4*w-34-31*i->5*(8*K-4*w-34-31*i)-40*r+66<=3*ρ))->0<=P.afy K r w 0 e c L xT yT z v i b 0+Q*ρ
 HZ:∀ {K r w G e v i a H c L xT yT b z:ℤ},ahX K r w e v i a H G c L xT ->
  ufo t H->0<=b->b<=i->4*v-3*i+b<=2*K-w->(i=1->e=1)->(v=1->e=1)->0<=z->16∣H->H<=G->w<=r ->
  (2*G-i<=r\/2*G+a<=w+r) ->
  (4*(K-r+w)<=H\/(4*(K-r+w)=2*H/\0<=L)\/3*H<=4*(K-r+w)) ->
  d.low*H+d.penalty*min 0 (4*(K-r+w))<=yT ->
  0<=P.afy K r w G e c L xT yT z v i b e
 KI:∀ {K r w G e v i a H c L xT yT b z:ℤ},ahX K r w e v i a H G c L xT ->
  ufo t H->0<=b->b<=i->4*v-3*i+b<=2*K-w->(i=1->e=1)->0<=z ->
  (G=H\/(G=2*H/\c=G)\/(3*H<=G/\2*G<=3*c)) ->
  K=r-w->3*w<=2*r+3*i-4*v->(16∣H/\(v=1->2<=r/\e=1))->0<=L -> -H<=xT ->
  aqf d G H a r w i L xT yT->0<=P.afy K r w G e c L xT yT z v i b e
 main:∀ {K r w G e v i a H c L xT yT b z:ℤ},ahX K r w e v i a H G c L xT ->
  ufo t H->0<=b->b<=i->4*v-3*i+b<=2*K-w->(i=1->e=1)->(v=1->e=1)->0<=z ->
  (G=H\/(G=2*H/\c=G)\/(G=3*H/\2*G<=3*c)\/(4*H<=G/\4*H<=c/\G-H<=c)) ->
  r< w->w=2*G+a-r->w<=2*r+i-4*v->5*w<=4*G+4*r-2*e+5*i+2 ->
  (2*H<=G->d.Tj*H<=yT) ->
  (G=2*H->4*(K-r+w)<=9*H\/(4*(K-r+w)=10*H/\0<=L)\/11*H<=4*(K-r+w)) ->
  (G=3*H->(4*(K-r+w)<=15*H/\(4*(K-r+w)<=14*H\/4*(K-r+w)=15*H))\/(4*(K-r+w)=16*H/\0<=L/\-H<=xT)\/17*H<=4*(K-r+w)) ->
  (G=H->ase d H (K-r+w) L xT yT) ->
  ∀ρ:ℤ,0<=ρ->8*K-4*w-34-31*i<=ρ->0<=P.afy K r w G e c L xT yT z v i b e+Q*ρ
theorem exM.cAj {t:ℤ} {d:Spec} {P:Weight} (v:exM t d P):cRb t d P 0:=by
 refine⟨?_,v.HZ,v.KI,?_⟩
 ·intro K r w e v0 i a H c L xT yT b z q rg b0 bi so src hz hsp mo hw gap hn h3 cost ρ _ _
  simpa using v.zero q rg b0 bi so src hz hsp mo hw gap hn h3 cost
 ·intro K r w G e v0 i a H c L xT yT b z q rg b0 bi so src sv hz c0 r0 w0 u0 y0 y2 y3 y4 y5 ρ _ _
  simpa using v.main q rg b0 bi so src sv hz c0 r0 w0 u0 y0 y2 y3 y4 y5
end jY
theorem jY.lhO {kind:oY} {n:TerminalPointNumbers}
  (pr:aaH kind n)
  (j:ℕ) (hj:4<=j)
  (b Λ h c:ℤ) (t:ℤ) (bc:ℤ) (branch:Gj.Branch) (V:ℤ)
  (k:Gj.KO) (S:ℤ) (P:Weight) (pzero:P.V=0) (Q:ℤ) (qp:0<=Q) (val:cRb t (u8t k) P Q)
  (range:ufo t ((2^j:ℕ):ℤ)) (bc0:0<=bc) (bci:bc<=kind.qW)
  (so:4*kind.RO-3*kind.qW+bc<=n.resultantDirection)
  (hsp:t= -512->n.secondDenominator=0) :
  let H:ℤ:=((2^j:ℕ):ℤ)
  let r:=2*n.terminalDenominator+n.finalSource
  let w:=n.secondNumerator-n.firstDirection
  let δ:=kind.qW
  let v:=kind.RO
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
  Gj.Local branch (G/H) b 0 (Λ/H) V ->
  (0<n.secondDenominator->0<=V) ->
  Gj.KO.uny k (G/H) b 0 S ->
  (k=.psi->G/H=0->0< n.secondDenominator->min 0 b<=S) ->
  (0<G->0<n.leading+2*G-w-r->0<G+n.firstDenominator-n.crossPolynomial ->
   b=0/\∃ ν:ℤ,0<ν /\
    4*min (n.leading+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial)<=H*ν /\
    H*(ν-ν % 2)<=Λ/\ν-2<=h/\(4<=ν->3<=h) /\
    Gj.Local branch (G/H) b ν (Λ/H) V/\Gj.KO.uny k (G/H) b ν S) ->
  ∀ρ:ℤ,0<=ρ->(8*K-4*w-34-31*δ<=ρ/\(P.C+20*Q<=P.B->0<8*K-4*w-34-31*δ->5*(8*K-4*w-34-31*δ)-40*r+66<=3*ρ)) ->
  0<=P.score K r w G e c Λ (H*h) (H*V) n.secondDenominator v δ bc (if 0< G then e else 0) (H*S)+Q*ρ:=by
 intro H r w δ v G K e hGdiv hzdiv hc hb hL hL0 hh hh0 hh4 hh1 hp QZ OY fresh avK hnear ρ qn qh
 let spec:=u8t k
 let τ:=S
 have eq:P.score K r w G e c Λ (H*h) (H*V) n.secondDenominator v δ bc
   (if 0< G then e else 0) (H*S)=P.afy K r w G e c Λ (H*h) (H*τ)
   n.secondDenominator v δ bc (if 0< G then e else 0):=by
  unfold Weight.score Weight.afy τ
  rw[pzero]
  ring
 rw[eq]
 have step (ν:ℤ) (_:Gj.Local branch (G/H) b ν (Λ/H) V)
   (w0:Gj.KO.uny k (G/H) b ν S):Info spec (G/H) b ν τ n.secondDenominator:=by
  unfold spec τ
  cases k with
  | psi=>exact fzR w0 (avK rfl)
  | aux=>exact fzO w0
  | skip=>exact cNH w0.1
 have lp:=step 0 QZ fresh
 obtain⟨hH,Cl,_,_⟩:=ayb j hj
 obtain⟨hc0,hGcase,hG2⟩:=unj H G c hH pr.second_numerator_nonneg hGdiv hc
 obtain⟨hr,_,hK,hs,aCN,he1,hi,hv,hv1,src⟩:=uod pr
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
 have q:ahX K r w e v δ n.leading H G c Λ (H*h) :=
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
  have zz:=bsS (K-r+w) hH hz hzdiv
   (by linarith only[hb]) hL0 (hh0 h0) (hp h0) lp
  have mod16:H%16=0:=Int.emod_eq_zero_of_dvd Cl
  have src3:v=1->e=0:=by
   intro hx
   have hY:=aYY pr hx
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
  have hY:=aYY pr hx
  change 0< n.secondNumerator at gp
  rw[ite_eq_left gp] at hY
  exact hY
 have HZ:w<=r->(2*G-δ<=r\/2*G+n.leading<=w+r) ->
   0<=P.afy K r w G e c Λ (H*h) (H*τ) n.secondDenominator v δ bc e:=by
  intro hw ca
  have py:=uqu (K:=K) (r:=r) (w:=w) hH (by linarith only[hb,zz]) hL0
  exact val.HZ q range bc0 bci so' he' ve44 hz Cl hgh hw ca py
   (bG8 hH (by linarith only[hb,zz]) lp)
 by_cases hcG:n.secondNumerator<=n.crossPolynomial
 ·obtain⟨_,h2g,hw⟩:=unb pr gp hcG
  exact add_nonneg (HZ hw (Or.inl h2g)) (mul_nonneg qp qn)
 obtain⟨_,hθ,_,hLs,hv3⟩:=ukb pr gp (lt_of_not_ge hcG)
 by_cases hLf:0<n.leading+2*G-w-r
 ·obtain⟨hb0,ν,hν,hMin,hΛ,hx,hx4,one,two⟩:=hnear gp hLf hLs
  have hkw:K=r-w:=by rw[hb0,zz] at hb;linarith only[hb]
  have h3w:3*w<=2*r+3*δ-4*v:=by
   rcases hv with h|h
   ·by_cases hgt:2*w>r+2*δ
    ·linarith only[aCN hgt,hθ,hkw,h]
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
  have nw:=aNd hH hGdiv hg (step ν one two) hb0 hν hwit hΛ hx hx4
  have src3:v=1->e=1:=by
   intro hx
   have hY:=aYY pr hx
   change 0< n.secondNumerator at gp
   rw[ite_eq_left gp] at hY
   exact hY
  exact add_nonneg (val.KI q range bc0 bci so' he' hz haG hkw h3w ⟨Cl,fun h=>⟨hv3 h,src3 h⟩⟩ hhL hhX nw) (mul_nonneg qp qn)
 by_cases hw:w<=r
 ·exact add_nonneg (HZ hw (Or.inr (by clear*-hLf;omega))) (mul_nonneg qp qn)
 obtain⟨_,_,_,_,hcase⟩:=uwK pr (by clear*-hH hgh;omega) (lt_of_not_ge hw)
 rcases hcase with ⟨hwr,_,h2r,_,h5,_⟩|jR
 ·have ht:H*b=4*(K-r+w):=by linarith only[zz,hb]
  have hw':r<w:=lt_of_not_ge hw
  have ht0:0<=K-r+w:=by clear*-hw' hK hi;omega
  have tm:=uve hH ht hL0 hh4
  have m2:2*H<=G->spec.Tj*H<=H*τ:=by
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
   (fun hq=>a2j hH ht ht0 hL0 hh4 (hh1 hq) lp hq) ρ qn qh.1
 exact False.elim (hLf jR.2.2.2.2.2.1)
