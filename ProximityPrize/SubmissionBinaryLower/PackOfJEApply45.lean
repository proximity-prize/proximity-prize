import ProximityPrize.SubmissionBinaryLower.FastF73
import ProximityPrize.SubmissionBinaryLower.DropHasse72
import ProximityPrize.SubmissionBinaryLower.PoleBonus72
import ProximityPrize.SubmissionBinaryLower.Charge32Extra71
import ProximityPrize.SubmissionBinaryLower.FlatJoint71
import ProximityPrize.SubmissionBinaryLower.HeightBill65
import ProximityPrize.SubmissionBinaryLower.Special53
import ProximityPrize.SubmissionBinaryLower.PEMoveP48
import ProximityPrize.SubmissionBinaryLower.WallLaw67
set_option Elab.async false
set_option linter.all false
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
private lemma nzK (f:K[X]) (h:f≠0):planeMap f≠0:=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
attribute [local irreducible] uhB ujD Ndom
theorem K1C
  (data:A.TerminalData B r) (cut pole T₀:K[X]) (tn:T₀≠0) (cn:cut≠0) (pn:pole≠0) (moved:um0 data cut pole T₀) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p ^ 2=(D.gj 2*D.gj 0).derivative)
  (q2:q ^ 2=(D.gj 2*D.gj 1).derivative) (r2:r ^ 2=(D.gj 1*D.gj 0).derivative)
  (Tn:T≠0) (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2) =
   (planeMap Ndom) ^ 3*R ^ 4+(planeMap Ndom) ^ 4*T ^ 4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<525067)
  (cap:∀ i,D.k i<=3)
  (primitive:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0\/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (j:ℕ) (level:4<=j) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gPow:A.secondG B=J ^ (2 ^ j)) (dPow:B.den=e ^ (2 ^ j))
  (C₄ root:EL) (cPow:C₄ ^ 4=ext (A.terminalV B)*ext data.S*ext (A.terminalY B))
  (ratioPow:upA A B j e C₄=root ^ (2 ^ (j-4)))
  (cv:xmE root≠0)
  (bf:YRr (J.map jK) (e.map jK) (ratModel root).num (ratModel root).denom≠0)
  (t:ubf.Window) (range:t.bound ((2^j:ℕ):ℤ))
  (tnsp:t≠.sp)
  (hrange:t=.h512->((2^j:ℕ):ℤ)=512\/1024<=((2^j:ℕ):ℤ))
  (cy:FifthJet.Trial.Zero45 (J.map jK) (e.map jK) root)
  (c9:¬ FifthJet.Trial.uADh (J.map jK) (e.map jK) root) :
  let degR:ℚ:=xdc R
  let zDen:ℚ:=(B.den.natDegree:ℤ)
  let degK:ℚ:=xdc (udG p q r)
  let degY:ℚ:=((k3t (C A.eta) B.num B.den).natDegree:ℤ)
  let degU:ℚ:=(xdc A.P:ℚ)+(xdc B.next:ℚ)+degY
  let nLow:ℚ:=((D.n0+D.n1:ℕ):ℤ)
  let nOne:ℚ:=(D.n1:ℤ)
  let nThree:ℚ:=(D.n3:ℤ)
  (((2^j:ℕ):ℤ)=128 →
   ubf.uiR .f 128 (cut.natDegree:ℚ) (pole.natDegree:ℚ) (ujD D cut pole:ℚ) (T₀.natDegree:ℚ) degR zDen degK degU degY nLow nOne nThree (((D.gj 2).natDegree:ℚ)-((uby.denominator (D.gj 2)).natDegree:ℚ)) (ukG T₀) (ucl.uqW A B))/\
  (((2^j:ℕ):ℤ)≠128 →
  ubf.uiR .f 16 (cut.natDegree:ℚ) (pole.natDegree:ℚ) (ujD D cut pole:ℚ) (T₀.natDegree:ℚ) degR zDen degK degU degY nLow nOne nThree (((D.gj 2).natDegree:ℚ)-((uby.denominator (D.gj 2)).natDegree:ℚ)) (ukG T₀) (ucl.uqW A B)\/
  ubf.K4u (cut.natDegree:ℚ) (pole.natDegree:ℚ) (ujD D cut pole:ℚ) (T₀.natDegree:ℚ) degR zDen degK degU degY nLow nOne nThree (((D.gj 2).natDegree:ℚ)-((uby.denominator (D.gj 2)).natDegree:ℚ)) (ukG T₀) (ucl.uqW A B)):=by
 let H:ℤ:=((2 ^ j:ℕ):ℤ)
 let JL:=J.map jK
 let eL:=e.map jK
 let P:=(ratModel root).num
 let Q:=(ratModel root).denom
 let Rexpr:=YRr JL eL P Q
 let log:=xmE root/root
 have a_:Function.Injective jK:=(algebraMap K L).injective
 have aC:JL≠0:=(Polynomial.map_ne_zero_iff a_).mpr Jn
 have lift (w:E) (wn:w≠0):ext w≠0:=(_root_.map_ne_zero ext).mpr wn
 have rn:root≠0:=fun hz => cv (by
  rw[hz,← map_zero (algebraMap L[X] EL),ufU,derivative_zero,map_zero])
 have bZ:root+1≠0:=fun hz => cv (by
  have h1:root=1:=(eq_neg_of_add_eq_zero_left hz).trans (CharTwo.neg_eq _)
  rw[h1,← map_one (algebraMap L[X] EL),ufU,derivative_one,map_zero])
 obtain ⟨bl,bj,aj,a9,cm,_,rootPlus⟩:=utr root rn
 obtain ⟨dD,aN⟩:=cm cv
 let gV:=ext (planeMap (A.secondG B))
 let rV:=ext R
 let kV:=ext A.terminalK
 let dV:=ext (A.terminalD B)
 let yV:=ext (A.terminalY B)
 let zV:=ext (planeMap B.den)
 have ab:0<H:=by unfold H;positivity
 have cW:eL≠0:=(Polynomial.map_ne_zero_iff a_).mpr en
 have dfL:(JL*eL).derivative≠0:=by
  unfold JL eL
  rw[← Polynomial.map_mul,derivative_map]
  exact (Polynomial.map_ne_zero_iff a_).mpr df
 have copL (x:L) (hx:(JL.rootMultiplicity x:ℤ)=1):(eL.rootMultiplicity x:ℤ)=0:=by
  obtain ⟨kind,atSite⟩:=ujT D cap x
  obtain ⟨m,pr⟩:=data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite
  have hg:(data.pointNumbers x m).secondNumerator=H*(JL.rootMultiplicity x:ℤ):=by
   change ord x (ext (planeMap (A.secondG B)))=_
   rw[gPow,map_pow,map_pow,ord_pow x (lift _ (nzK _ Jn)),ucj]
  have he:(data.pointNumbers x m).secondDenominator=H*(eL.rootMultiplicity x:ℤ):=by
   change ord x (ext (planeMap B.den))=_
   rw[dPow,map_pow,map_pow,ord_pow x (lift _ (nzK _ en)),ucj]
  rw[hx,mul_one] at hg
  have nz:(data.pointNumbers x m).secondNumerator≠0:=by rw[hg];exact ab.ne'
  have h0:(data.pointNumbers x m).secondDenominator=0:=by
   exact pr.coprime_second.resolve_left nz
  rw[h0] at he
  exact (mul_eq_zero.mp he.symm).resolve_left ab.ne'
 have denL:(B.den.natDegree:ℤ)=H*(eL.natDegree:ℤ):=by
  unfold eL H
  rw[dPow,natDegree_pow,natDegree_map_eq_of_injective a_,Nat.cast_mul]
 have aQ:2*2^j+4*B.den.natDegree<=(k3t (C A.eta) B.num B.den).natDegree:=by
  have hj:=A.uAA8 B bn width j J e gPow dPow
  obtain ⟨low,high,ld,_,split⟩:=kz2 j hj
  have deg:=A.u0d B j J e gPow dPow low high ld split
  rw[deg]
  exact le_max_left _ _
 have minY:4*B.den.natDegree<=(k3t (C A.eta) B.num B.den).natDegree:=
  (Nat.le_add_left _ _).trans aQ
 let al:=((k3t (C A.eta) B.num B.den).natDegree:ℤ)-4*(B.den.natDegree:ℤ)
 have dH:0<=al:=by clear * - minY al;unfold al;omega
 have capsL (i:ℕ) :
   4*H*((eL*hasseDeriv i JL+JL*hasseDeriv i eL).natDegree:ℤ)<=
   8*(B.den.natDegree:ℤ)+al:=by
  change 4*H*((hasseD i (J.map jK) (e.map jK)).natDegree:ℤ)<=_
  rw[YRv,natDegree_map_eq_of_injective a_]
  have h:=Int.ofNat_le.mpr (K0m A B j J e gPow dPow i minY)
  simp only[Nat.cast_add,Nat.cast_mul] at h
  unfold H al
  norm_num only [Nat.cast_ofNat] at h
  linarith only[h]
 have tight72 (i:ℕ) :
   4*H*((eL*hasseDeriv i JL+JL*hasseDeriv i eL).natDegree:ℤ)<=
   8*(B.den.natDegree:ℤ)+(al-2*H):=by
  change 4*H*((hasseD i (J.map jK) (e.map jK)).natDegree:ℤ)<=_
  rw[YRv,natDegree_map_eq_of_injective a_]
  have h:=Int.ofNat_le.mpr (Kcv A B j J e gPow dPow i aQ)
  simp only[Nat.cast_add,Nat.cast_mul] at h
  unfold H al
  norm_num only [Nat.cast_ofNat] at h
  linarith only[h]
 have bA:eL.natDegree<=JL.natDegree:=by
  unfold eL JL
  rw[natDegree_map_eq_of_injective a_,natDegree_map_eq_of_injective a_]
  have dg:=(A.uln B bn width).2
  rw[gPow,dPow,natDegree_pow,natDegree_pow] at dg
  apply Nat.le_of_mul_le_mul_left _ (by positivity:0<2 ^ j)
  clear * - dg
  omega
 obtain ⟨mode,jet,jetNZ,cs,jetLocal,_,sel,W,Wn,capW,atW,R2,R2nz,dj,dN⟩:=
  FifthJet.Trial.uCZt JL eL aC cW dfL copL root rn bZ cv H (B.den.natDegree:ℤ)
   al ab denL dH capsL bA
 obtain ⟨Wg,Wgn,capG,atG⟩:=
  (FifthJet.Trial.uCZv JL eL aC cW dfL copL root rn bZ H (B.den.natDegree:ℤ)
   (al-2*H) ab denL (by unfold al H;clear * - aQ;omega) tight72 bA cy c9)
 have jetCap:H*xdc jet<=FifthJet.kp6 mode (B.den.natDegree:ℤ)
   ((k3t (C A.eta) B.num B.den).natDegree:ℤ):=by
  refine cs.trans ?_
  clear * - mode al
  unfold al
  cases mode<;>simp only[FifthJet.kp6]<;>omega
 have cap2:4*H*xdc R2<=3*(8*(B.den.natDegree:ℤ)+
   ((k3t (C A.eta) B.num B.den).natDegree:ℤ)):=by
  refine dj.trans ?_
  clear * - al
  unfold al
  omega
 let dp:=ext (planeMap pole)
 let dc:=ext (planeMap cut)
 let ds:=ext (planeMap T₀)
 let lead:=planeMap (D.gj 2)
 let sites:Finset L:=((((((YKJ dp ∪ (YKJ (ext lead) ∪ ((D.gj 2).map jK).roots.toFinset)) ∪ YKJ dc) ∪ YKJ ds) ∪ (YKJ Wg ∪ YKJ R2)) ∪ ((YKJ W ∪ YKJ zV) ∪ (YKJ gV ∪ YKJ rV))) ∪ (((YKJ kV ∪ YKJ dV) ∪ (YKJ yV ∪ YKJ log)) ∪ ((YKJ Rexpr ∪ YKJ root) ∪ (uil D ∪ (YKJ jet ∪ ui8 D)))))
 have aT:YKJ ds ⊆ sites:=((((SR48).trans SL48).trans SL48).trans SL48)
 have dk:xdc ds=(T₀.natDegree:ℤ):=by
  unfold ds
  rw[uec _ _ (nzK _ tn),spatialDegree_algebraMap]
 have aK:YKJ dp ⊆ sites:=(((((SL48).trans SL48).trans SL48).trans SL48).trans SL48).trans SL48
 have cT:xdc dp=(pole.natDegree:ℤ):=by
  unfold dp
  rw[uec _ _ (nzK _ pn),spatialDegree_algebraMap]
 have aM:YKJ dc ⊆ sites:=(((((((SR48).trans SL48)).trans SL48)).trans SL48)).trans SL48
 have cU:xdc dc=(cut.natDegree:ℤ):=by
  unfold dc
  rw[uec _ _ (nzK _ cn),spatialDegree_algebraMap]
 have aH:YKJ Wg ⊆ sites:=((((((SL48).trans SR48)).trans SL48)).trans SL48)
 have hsub_2:YKJ R2 ⊆ sites:=((((((SR48).trans SR48)).trans SL48)).trans SL48)
 have hsub_W:YKJ W ⊆ sites:=((((((SL48).trans SL48)).trans SR48)).trans SL48)
 have aL:YKJ zV ⊆ sites:=((((((SR48).trans SL48)).trans SR48)).trans SL48)
 have ap:YKJ gV ⊆ sites:=((((((SL48).trans SR48)).trans SR48)).trans SL48)
 have aD:YKJ rV ⊆ sites:=((((((SR48).trans SR48)).trans SR48)).trans SL48)
 have av:YKJ kV ⊆ sites:=((((((SL48).trans SL48)).trans SL48)).trans SR48)
 have aF:YKJ dV ⊆ sites:=((((((SR48).trans SL48)).trans SL48)).trans SR48)
 have aw:YKJ yV ⊆ sites:=((((((SL48).trans SR48)).trans SL48)).trans SR48)
 have ao:YKJ log ⊆ sites:=((((((SR48).trans SR48)).trans SL48)).trans SR48)
 have cO:YKJ Rexpr ⊆ sites:=((((((SL48).trans SL48)).trans SR48)).trans SR48)
 have aS:YKJ root ⊆ sites:=((((((SR48).trans SL48)).trans SR48)).trans SR48)
 have cq:uil D ⊆ sites:=((((((SL48).trans SR48)).trans SR48)).trans SR48)
 have ci:YKJ jet ⊆ sites:=((((((((SL48).trans SR48)).trans SR48)).trans SR48)).trans SR48)
 have cg:ui8 D ⊆ sites:=((((((((SR48).trans SR48)).trans SR48)).trans SR48)).trans SR48)
 have sa:YKJ (ext lead) ⊆ sites:=by intro x hx;simp[sites,hx]
 let odd (x:L):=ord x (ext lead)%2
 have osum:(∑ x∈sites,odd x)=((uby.denominator (D.gj 2)).natDegree:ℤ):=by
  have h:=unq jK (D.gj 2) D.ucc sites (by intro x hx;simp[sites,hx])
  rw[h,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only[odd,lead]
  rw[ucj];omega
 have asum:(∑ x∈sites,ord x (ext lead))=((D.gj 2).natDegree:ℤ):=by
  rw[ucW (ext lead) sites sa,uec jK lead (nzK _ D.ucc)]
  exact spatialDegree_algebraMap _
 have aR:∀ x∈sites,
   ((∀(p':ℤ) (d':ubf.Line53),ubf.ubJ p' H->ubf.ub6 .f p' d' →
    0<=d'.val (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp-ord x ds)
     (ord x yV) (ord x gV-ord x rV+ord x dc-ord x ds) (ord x (ext lead)-odd x-d'.offset*ord x dp) (ord x gV) (uf0 j J x)
     (uem D x) (udQ D x) (ucY D x) (uhB D cut pole x:ℤ)
     (2*ord x ds) (ord x zV) (H*ord x log) (H*(ord x Rexpr-|ord x root|)) (H*ord x Wg)
     (if 0<ord x gV then ord x yV else 0))/\
   (∀(p':ℤ) (d':ubf.Line53) (cB:ℤ),ubf.ubJ p' H->0<=d'.n->0<=d'.p->0<=d'.l->ubf.RulesSp73 .f p' d' cB →
    0<=d'.val (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp-ord x ds)
     (ord x yV) (ord x gV-ord x rV+ord x dc-ord x ds) (ord x (ext lead)-odd x-d'.offset*ord x dp) (ord x gV) (uf0 j J x)
     (uem D x) (udQ D x) (ucY D x) (uhB D cut pole x:ℤ)
     (2*ord x ds) (ord x zV) (H*ord x log) (H*(ord x Rexpr-|ord x root|)) (H*ord x Wg)
     (if 0<ord x gV then ord x yV else 0)+cB*ucl.upo A B x)/\
   (∀(p':ℤ) (d':ubf.Line53),ubf.ubJ p' H->ubf.u9U .f p' d' →
    0<=d'.val (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp-ord x ds)
     (ord x yV) (ord x gV-ord x rV+ord x dc-ord x ds) (ord x (ext lead)-odd x-d'.offset*ord x dp) (ord x gV) (uf0 j J x)
     (uem D x) (udQ D x) (ucY D x) ((uhB D cut pole x:ℤ)+25*max (2*ord x ds-2) 0)
     (2*ord x ds) (ord x zV) (H*ord x log) (H*(ord x Rexpr-|ord x root|)) (H*ord x Wg)
     (if 0<ord x gV then ord x yV else 0)))/\
   (∀ (t':ℤ) (P':ubf.Weight) (Q':ℤ),0<=Q'->ubf.ufo t' H->(t'= -512->(B.den.natDegree:ℤ)=0) →
    P'.V=0->ubf.ValidP50 t' ubf.ubM P' Q'->0<=P'.A/\0<=P'.B/\P'.C+4*Q'<=P'.B →
   0<=P'.score (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp) (ord x gV-ord x rV+ord x dc)
    (ord x gV) (ord x yV) (uf0 j J x) (H*ord x log)
    (H*(ord x Rexpr - |ord x root|)) (H*ord x jet) (ord x zV) (udQ D x)
    (ucY D x) (uem D x) (if 0< ord x gV then ord x yV else 0) (H*ord x Wg)+Q'*(uhB D cut pole x:ℤ)):=by
  intro x _
  obtain ⟨kind,atSite⟩:=ujT D cap x
  obtain ⟨m,pr⟩:=data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite
  obtain ⟨_,hδ_eq,bq⟩:=atSite.site_values
  rw[hδ_eq,bq]
  have aZ:=uk9 j J Jn x
  have bu:=uk9 j e en x
  dsimp only at aZ bu
  rw[← gPow] at aZ
  rw[← dPow] at bu
  have aq:H∣(data.pointNumbers x m).secondNumerator:=
   Int.dvd_iff_emod_eq_zero.mpr aZ.2.1
  have be:H∣(data.pointNumbers x m).secondDenominator:=
   Int.dvd_iff_emod_eq_zero.mpr bu.2.1
  have ba:uf0 j J x =
    (data.pointNumbers x m).secondNumerator-H*((data.pointNumbers x m).secondNumerator/H % 2):=by
   change uf0 j J x =
    ord x (ext (planeMap (A.secondG B)))-H*(ord x (ext (planeMap (A.secondG B)))/H % 2)
   have aq':((2 ^ j:ℕ):ℤ)∣ord x (ext (planeMap (A.secondG B))):=aq
   dsimp only[H]
   rw[aZ.2.2.1,mul_sub,Int.mul_ediv_cancel' aq']
  have b7:=u1K data j level e en dPow C₄ root cPow ratioPow rn x m pr
  have aG:=YRI x bl bj aj dD
  have hΛ_lo : -H<=H*ord x log:=by
   rw[aN x,a9 x]
   have h1:=aG.1;nlinarith only[h1,ab]
  have hΛ_ev:ord x root % 2=0->0<=H*ord x log:=by
   intro hev
   rw[aN x,a9 x]
   have h2:=aG.2 (by rwa [← a9 x]);nlinarith only[h2,ab]
  have aX : -2<=ord x Rexpr - |ord x root|:=by
   rw[a9 x];exact YRD x aC bl bj aj bf
  have ai:(data.pointNumbers x m).secondNumerator=H*(JL.rootMultiplicity x:ℤ):=by
   change ord x (ext (planeMap (A.secondG B)))=_
   rw[gPow,map_pow,map_pow,ord_pow x (lift _ (nzK _ Jn)),ucj]
  have aB:(data.pointNumbers x m).secondNumerator=0->4∣ord x root →
    0<=ord x Rexpr - |ord x root|:=by
   intro hG0 h4b
   have dC:JL.rootMultiplicity x=0:=by
    rw[hG0] at ai
    have:(JL.rootMultiplicity x:ℤ)=0:=by nlinarith only[ai,ab]
    clear * - this
    omega
   rw[a9 x] at h4b ⊢
   exact (u0Q x aC bl bj aj bf h4b).2 dC
  have aU:(data.pointNumbers x m).secondNumerator=0->ord x root = -1 →
    -1<=ord x Rexpr - |ord x root|:=by
   intro hG0 hb
   have dC:JL.rootMultiplicity x=0:=by
    rw[hG0] at ai
    have:(JL.rootMultiplicity x:ℤ)=0:=by nlinarith only[ai,ab]
    clear * - this
    omega
   rw[a9 x] at hb ⊢
   exact K0j x aC bl bj aj bf dC hb
  have bN:4∣ord x root-> -1<=ord x Rexpr - |ord x root|:=by
   intro h4b
   rw[a9 x] at h4b ⊢
   exact (u0Q x aC bl bj aj bf h4b).1
  have aJ:(data.pointNumbers x m).secondNumerator=H->0<ord x root →
    ord x root % 4=1->0<=ord x Rexpr - |ord x root|:=by
   intro hGH hbpos hbmod1
   have dM:JL.rootMultiplicity x=1:=by
    rw[hGH] at ai
    have:(JL.rootMultiplicity x:ℤ)=1:=by nlinarith only[ai,ab]
    clear * - this
    omega
   rw[a9 x] at hbpos hbmod1 ⊢
   exact YRE x aC bl bj aj bf dM hbpos hbmod1
  have jloc:FifthJet.Local mode ((data.pointNumbers x m).secondNumerator/H)
    (ord x root) (ord x (root+1)) ((H*ord x log)/H) (ord x jet):=by
   rw[ai,Int.mul_ediv_cancel_left _ ab.ne',Int.mul_ediv_cancel_left _ ab.ne']
   exact (jetLocal x).1
  have poleJ:0<(data.pointNumbers x m).secondDenominator->0<=ord x jet:=by
   intro hx
   apply (jetLocal x).2
   have he:(data.pointNumbers x m).secondDenominator=H*(eL.rootMultiplicity x:ℤ):=by
    change ord x (ext (planeMap B.den))=_
    rw[dPow,map_pow,map_pow,ord_pow x (lift _ (nzK _ en)),ucj]
   by_contra ht
   have ht':(eL.rootMultiplicity x:ℤ)=0:=by clear * - ht;omega
   rw[ht',mul_zero] at he
   exact hx.ne' he
  have gloc:FifthJet.Trial.utW ((data.pointNumbers x m).secondNumerator/H)
    ((data.pointNumbers x m).secondDenominator/H) (ord x root) (ord x (root+1)) (ord x Wg):=by
   have he:(data.pointNumbers x m).secondDenominator=H*(eL.rootMultiplicity x:ℤ):=by
    change ord x (ext (planeMap B.den))=_
    rw[dPow,map_pow,map_pow,ord_pow x (lift _ (nzK _ en)),ucj]
   rw[ai,he,Int.mul_ediv_cancel_left _ ab.ne',Int.mul_ediv_cancel_left _ ab.ne']
   exact atG x
  have lowg:min 0 (ord x root)<=ord x (root+1):=by
   rw[min_comm]
   have hv:=(FifthJet.finite x).add rn one_ne_zero bZ
   rw[FifthJet.Trial.one_zero] at hv
   exact hv
  have wloc:FifthJet.Trial.upE sel ((data.pointNumbers x m).secondNumerator/H)
    (ord x root) (ord x (root+1)) (ord x W):=by
   rw[ai,Int.mul_ediv_cancel_left _ ab.ne']
   exact (atW x).1
  have strongPole:sel=.psi->(data.pointNumbers x m).secondNumerator/H=0 →
    0<(data.pointNumbers x m).secondDenominator->min 0 (ord x root)<=ord x W:=by
   rw[ai,Int.mul_ediv_cancel_left _ ab.ne']
   intro hsel di hpole
   refine (atW x).2 hsel di ?_
   have he:(data.pointNumbers x m).secondDenominator=H*(eL.rootMultiplicity x:ℤ):=by
    change ord x (ext (planeMap B.den))=_
    rw[dPow,map_pow,map_pow,ord_pow x (lift _ (nzK _ en)),ucj]
   by_contra ht
   have ht':(eL.rootMultiplicity x:ℤ)=0:=by clear * - ht;omega
   rw[ht',mul_zero] at he
   exact hpole.ne' he
  have tloc (hm:mode≠.z) (hk:sel=.skip) :
    FifthJet.Trial.k4x ((data.pointNumbers x m).secondNumerator/H)
     (ord x root) (ord x (root+1)) (ord x R2):=by
   rw[ai,Int.mul_ediv_cancel_left _ ab.ne']
   exact dN hm hk x
  have ak:0<(data.pointNumbers x m).secondNumerator →
    0<(data.pointNumbers x m).leading+2*(data.pointNumbers x m).secondNumerator -
     ((data.pointNumbers x m).secondNumerator-(data.pointNumbers x m).firstDirection) -
     (2*(data.pointNumbers x m).terminalDenominator+(data.pointNumbers x m).finalSource) →
    0<(data.pointNumbers x m).secondNumerator+(data.pointNumbers x m).firstDenominator -
     (data.pointNumbers x m).crossPolynomial →
    ord x root=0/\∃ ν:ℤ,0<ν /\
     4*min ((data.pointNumbers x m).leading+2*(data.pointNumbers x m).secondNumerator -
       ((data.pointNumbers x m).secondNumerator-(data.pointNumbers x m).firstDirection) -
       (2*(data.pointNumbers x m).terminalDenominator+(data.pointNumbers x m).finalSource))
      ((data.pointNumbers x m).secondNumerator+(data.pointNumbers x m).firstDenominator -
       (data.pointNumbers x m).crossPolynomial)<=H*ν /\
     H*(ν-ν % 2)<=H*ord x log/\ν-2<=ord x Rexpr - |ord x root| /\
     (4<=ν ->3<=ord x Rexpr - |ord x root|)/\
     FifthJet.Local mode ((data.pointNumbers x m).secondNumerator/H) (ord x root)
      ν ((H*ord x log)/H) (ord x jet)/\
     FifthJet.Trial.upE sel ((data.pointNumbers x m).secondNumerator/H) (ord x root) ν (ord x W)/\
     FifthJet.Trial.utW ((data.pointNumbers x m).secondNumerator/H)
       ((data.pointNumbers x m).secondDenominator/H) (ord x root) ν (ord x Wg)/\
     (mode≠.z->sel=.skip->FifthJet.Trial.k4x ((data.pointNumbers x m).secondNumerator/H)
       (ord x root) ν (ord x R2)):=by
   intro hGpos hLF hLS
   have di:(data.pointNumbers x m).secondDenominator=0:=by
    exact pr.coprime_second.resolve_left hGpos.ne'
   obtain ⟨aP,hνpos,hHν⟩:=
    YRL data j level e en dPow C₄ root cPow ratioPow rn bZ x m di hLF hLS
   have hνpos':0<(P+Q).rootMultiplicity x:=hνpos
   refine ⟨aP,((P+Q).rootMultiplicity x:ℤ),by exact_mod_cast hνpos',hHν,?_,?_,?_,?_⟩
   ·rw[aN x,aP,abs_zero,sub_zero]
    have dQ:=YRJ x dD
    nlinarith only[dQ,ab]
   ·rw[aP,abs_zero,sub_zero]
    have aP':(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)=0:=by
     rw[← a9 x];exact aP
    exact (u2H x aC bl bj aj bf aP').1 (Nat.succ_le_of_lt hνpos')
   ·intro hν4
    rw[aP,abs_zero,sub_zero]
    have aP':(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)=0:=by
     rw[← a9 x];exact aP
    exact (u2H x aC bl bj aj bf aP').2 (by exact_mod_cast hν4)
   ·rw[rootPlus bZ x aP] at jloc wloc gloc
    refine ⟨jloc,wloc,gloc,?_⟩
    intro hm hk
    have h:=tloc hm hk
    rw[rootPlus bZ x aP] at h
    exact h
  have hnear:0<(data.pointNumbers x m).secondNumerator →
    0<(data.pointNumbers x m).leading+2*(data.pointNumbers x m).secondNumerator -
     ((data.pointNumbers x m).secondNumerator-(data.pointNumbers x m).firstDirection) -
     (2*(data.pointNumbers x m).terminalDenominator+(data.pointNumbers x m).finalSource) →
    0<(data.pointNumbers x m).secondNumerator+(data.pointNumbers x m).firstDenominator -
     (data.pointNumbers x m).crossPolynomial →
    ord x root=0/\∃ ν:ℤ,0<ν /\
     4*min ((data.pointNumbers x m).leading+2*(data.pointNumbers x m).secondNumerator -
       ((data.pointNumbers x m).secondNumerator-(data.pointNumbers x m).firstDirection) -
       (2*(data.pointNumbers x m).terminalDenominator+(data.pointNumbers x m).finalSource))
      ((data.pointNumbers x m).secondNumerator+(data.pointNumbers x m).firstDenominator -
       (data.pointNumbers x m).crossPolynomial)<=H*ν /\
     H*(ν-ν % 2)<=H*ord x log/\ν-2<=ord x Rexpr - |ord x root| /\
     (4<=ν ->3<=ord x Rexpr - |ord x root|)/\
     FifthJet.Local mode ((data.pointNumbers x m).secondNumerator/H) (ord x root)
      ν ((H*ord x log)/H) (ord x jet)/\
     FifthJet.Trial.upE sel ((data.pointNumbers x m).secondNumerator/H) (ord x root) ν (ord x W):=by
   intro a b c
   obtain ⟨w,z,wt,jt,yt,xt,uv,ww,jj,_⟩:=ak a b c
   exact ⟨w,z,wt,jt,yt,xt,uv,ww,jj⟩
  have one:=kz8 (D:=D) x
  have bD:0<=uem D x:=by unfold uem;split<;>decide
  have hs:=data.S_order_lower A B p0 bn qn p2 q2 r2 Tn norm cap primitive x
  rw[hδ_eq] at one
  rw[hδ_eq,bq] at hs
  have zd:t=.sp->(data.pointNumbers x m).secondDenominator=0:=
   fun h => (tnsp h).elim
  constructor
  ·constructor
   ·intro p' d' lev eligible
    have valid:=eligible.2.2.2
    have ne:(.f:ubf.Mode53)≠.even:=by decide
    rw[ite_eq_right ne] at valid
    have direct:=data.uso p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite cut pole pr
    have ticket:=data.utH p2 q2 r2 cut pole x atSite pr bn qn direct
    obtain ⟨hH,h16,_,_⟩:=YRf j level
    have value:=(moved x m kind atSite pr).utj (m:=.f) (S:=ord x Wg) pr
     bD one (fun eq => up1 (eq ▸ atSite)) hs (Int.natCast_nonneg _) ticket
     hH h16 aq be ba b7 hΛ_lo hΛ_ev aX aB bN aJ
     (ubf.kZe gloc lowg) (fun _ => aU) (fun _ => ucl.uy8 data x m pr)
     (by
      intro h1 h2 h3
      obtain ⟨w,z,wt,jt,yt,xt,uv,_,_,fresh,_⟩:=ak h1 h2 h3
      exact ⟨w,z,wt,jt,yt,xt,uv,fresh⟩)
     lev valid
    unfold ubf.Line53.atSite at value
    exact value
   ·constructor
    ·intro p' d' cB lev hn73 hp73 hl73 valid
     have direct:=data.uso p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite cut pole pr
     have ticket:=data.utH p2 q2 r2 cut pole x atSite pr bn qn direct
     obtain ⟨hH,h16,_,_⟩:=YRf j level
     have value:=(moved x m kind atSite pr).uA33 (m:=.f) (S:=ord x Wg) pr
      bD one (fun eq => up1 (eq ▸ atSite)) hs (Int.natCast_nonneg _) ticket
      hH h16 aq be ba b7 hΛ_lo hΛ_ev aX aB bN aJ
      (ubf.kZe gloc lowg) (fun _ => aU) (fun _ => ucl.uy8 data x m pr)
      (by
       intro h1 h2 h3
       obtain ⟨w,z,wt,jt,yt,xt,uv,_,_,fresh,_⟩:=ak h1 h2 h3
       exact ⟨w,z,wt,jt,yt,xt,uv,fresh⟩)
      (by rw[ucj];omega) (by rw[ucj];omega)
      (by rw[ucj];omega) lev valid
     unfold ubf.Line53.atSite at value
     unfold ucl.upo
     rw[hδ_eq,bq]
     exact value
    ·intro p' d' lev eligible
     have valid:=eligible.2.2.2
     have direct:=data.uso p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite cut pole pr
     have ticket:=data.utH p2 q2 r2 cut pole x atSite pr bn qn direct
     obtain ⟨hH,h16,_,_⟩:=YRf j level
     have value:=(moved x m kind atSite pr).uA30 (m:=.f) (S:=ord x Wg) pr
      bD one (fun eq => up1 (eq ▸ atSite)) hs (Int.natCast_nonneg _) ticket
      hH h16 aq be ba b7 hΛ_lo hΛ_ev aX aB bN aJ
      (ubf.kZe gloc lowg) (fun _ => aU) (fun _ => ucl.uy8 data x m pr)
      (by
       intro h1 h2 h3
       obtain ⟨w,z,wt,jt,yt,xt,uv,_,_,fresh,_⟩:=ak h1 h2 h3
       exact ⟨w,z,wt,jt,yt,xt,uv,fresh⟩)
      lev valid
     unfold ubf.Line53.atSite at value
     exact value
  intro t' P' Q' qp rg sp vz val plus
  have zv:t'= -512->(data.pointNumbers x m).secondDenominator=0:=by
   intro h
   exact kz5 x B.den (by exact_mod_cast sp h)
  refine (moved x m kind atSite pr).old.uBTw pr j level (ord x root) (H*ord x log)
   (ord x Rexpr - |ord x root|) (uf0 j J x) t' (uem D x)
   (ord x jet) (ord x Wg) P' vz Q' qp val plus (fun eq => up1 (eq ▸ atSite)) rg bD one hs zv (ucl.uy8 data x m pr) aq be ba b7 hΛ_lo hΛ_ev
   aX aB bN aJ (ubf.kZe gloc lowg) ?_ (uhB D cut pole x:ℤ) (Int.natCast_nonneg _) (data.u7y p2 q2 r2 cut pole x atSite pr)
   (data.uAV5 p2 q2 r2 cut pole x atSite pr bn (moved x m kind atSite pr).old)
  intro h1 h2 h3
  obtain ⟨w,z,wt,jt,yt,xt,uv,_,_,fresh,_⟩:=ak h1 h2 h3
  exact ⟨w,z,wt,jt,yt,xt,uv,fresh⟩
 have am:=urE D sites cg
 have aI:=uo9 D cap sites cq
 have aV:=umP D sites
 have bH:=u09 A B j J e Jn en df gPow dPow sites
 have cP:=YRy A B j J e Jn gPow dPow root rn bf sites cO aS
 have cj:xdc log<= -1:=utG rn cv
 have aW:H*xdc log<= -H:=by nlinarith only[cj,ab]
 obtain ⟨cH,dF,cQ,cF,cN⟩:=utx data bn qn q2 width
 have aO :
   4*(H*(∑ x∈sites,ord x Rexpr - ∑ x∈sites,|ord x root|))<=
    8*(B.den.natDegree:ℤ)+((k3t (C A.eta) B.num B.den).natDegree:ℤ):=by
  rw[← Finset.sum_sub_distrib]
  simpa only [mul_assoc] using cP
 have cx:xdc zV=(B.den.natDegree:ℤ):=by
  unfold zV
  rw[uec _ _ (nzK _ B.den_ne),spatialDegree_algebraMap]
 have hroot_sum :
   H*xdc root=4*((B.den.natDegree:ℤ)+xdc kV -
    (2*xdc dV+xdc yV)+(xdc gV-xdc rV)):=by
  have hx:∀ x∈sites,H*ord x root=4*(ord x zV+ord x kV -
    (2*ord x dV+ord x yV)+(ord x gV-ord x rV)):=by
   intro x _
   obtain ⟨kind,site⟩:=ujT D cap x
   obtain ⟨m,pr⟩:=data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x site
   exact u1K data j level e en dPow C₄ root cPow ratioPow rn x m pr
  have eq:=Finset.sum_congr (rfl:sites=sites) hx
  simpa only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
   ucW root sites aS,ucW zV sites aL,cx,
   ucW kV sites av,ucW dV sites aF,
   ucW gV sites ap,ucW yV sites aw,
   ucW rV sites aD] using eq
 have numL:H*(JL.natDegree:ℤ)=524288+(B.den.natDegree:ℤ):=by
  have dg:=(A.uln B bn width).2
  rw[gPow,natDegree_pow] at dg
  unfold H JL
  rw[natDegree_map_eq_of_injective a_]
  exact_mod_cast dg
 let U:ℤ:=xdc A.P+xdc B.next+((k3t (C A.eta) B.num B.den).natDegree:ℤ)
 rw[mul_assoc] at capG
 have bx:=capG
 replace capG:4*(H*xdc Wg)<=24*(8*(B.den.natDegree:ℤ)+al)+
    8*max 0 (8*(B.den.natDegree:ℤ)+2*xdc (udG p q r)-4*U-4*xdc R):=by
  clear * - capG ab
  omega
 have bm:2^j*J.natDegree=524288+B.den.natDegree:=by
  have d:=(A.uln B bn width).2
  rw[gPow,natDegree_pow] at d
  exact d
 have caps44:=ucG.kz1 A B j J e Jn en gPow dPow bm sites
 have dB:4*(B.den.natDegree:ℤ)+2*H<=((k3t (C A.eta) B.num B.den).natDegree:ℤ):=by
  unfold H
  rw[add_comm]
  exact_mod_cast aQ
 obtain ⟨mn,dz,dy,dc'⟩:=klN A B bn width j J e gPow dPow sites
 have caps:=ucG.usJ A B j J e Jn en gPow dPow bm sites
 have b9:=ucG.Ka4
   (fun f h y=>ucG.uADG.Ka9 (algebraMap BF64 _) f h y)
   A B j J e Jn en df gPow dPow bm sites
 have aY:(∑x∈sites,(uhB D cut pole x:ℤ))<=(ujD D cut pole:ℤ):=by
  exact_mod_cast usT D cut pole sites
 have bsum:(∑x∈sites,(uhB D cut pole x:ℤ))+25*(∑x∈sites,max (2*ord x ds-2) 0)<=
    (ujD D cut pole:ℤ)+(ukG T₀:ℤ):=by
  exact add_le_add aY (by rw[Finset.mul_sum];exact K6t T₀ tn sites)
 have claim:=ubf.K4w (sp:=ucl.uqW A B) bsum (m:=.f) (db:=(cut.natDegree:ℤ)) (dt:=(pole.natDegree:ℤ))
  (δ:=(T₀.natDegree:ℤ)) (R:=xdc R) (U:=U) (b:=(D.n1:ℤ)) (v:=(D.n3:ℤ))
  (a:=(((D.gj 2).natDegree:ℤ)-((uby.denominator (D.gj 2)).natDegree:ℤ))) (S:=H*xdc Wg) caps b9 (by positivity) mn bH aO dz dy dc'
  (dvd_mul_right _ _) dF aV aY aW (by
  simp only[ubf.klB]
  have cast:=(Int.cast_le (R:=ℚ)).mpr capG
  unfold al at cast
  push_cast at cast ⊢
  exact cast) (by
   intro _
   unfold al at bx
   clear * - bx
   omega) (by
   intro p' d' lev eligible
   have total:=Finset.sum_nonneg (s:=sites) (fun x hx=>(aR x hx).1.1 p' d' lev eligible)
   simp only[ubf.Line53.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    ucW zV sites aL,ucW gV sites ap,ucW rV sites aD,
    ucW kV sites av,ucW dV sites aF,ucW yV sites aw,
    ucW log sites ao,ucW Wg sites aH,ucW dc sites aM,
    cU,ucW dp sites aK,cT,ucW ds sites aT,dk,am,aI,cx,
    osum,asum] at total
   rw[cH,cQ,cF,cN] at total
   exact total) (by
   intro p' d' cB lev hn73 hp73 hl73 valid
   have total:=Finset.sum_nonneg (s:=sites) (fun x hx=>(aR x hx).1.2.1 p' d' cB lev hn73 hp73 hl73 valid)
   simp only[ubf.Line53.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    ucW zV sites aL,ucW gV sites ap,ucW rV sites aD,
    ucW kV sites av,ucW dV sites aF,ucW yV sites aw,
    ucW log sites ao,ucW Wg sites aH,ucW dc sites aM,
    cU,ucW dp sites aK,cT,ucW ds sites aT,dk,am,aI,cx,
    osum,asum,ucl.VSE A B sites ap] at total
   rw[cH,cQ,cF,cN] at total
   exact total) (by
   intro p' d' lev eligible
   have total:=Finset.sum_nonneg (s:=sites) (fun x hx=>(aR x hx).1.2.2 p' d' lev eligible)
   simp only[ubf.Line53.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    ucW zV sites aL,ucW gV sites ap,ucW rV sites aD,
    ucW kV sites av,ucW dV sites aF,ucW yV sites aw,
    ucW log sites ao,ucW Wg sites aH,ucW dc sites aM,
    cU,ucW dp sites aK,cT,ucW ds sites aT,dk,am,aI,cx,
    osum,asum] at total
   rw[cH,cQ,cF,cN] at total
   exact total)
 dsimp only
 constructor
 ·intro e128
  have cw:min H 2048=128:=by change H=128 at e128;omega
  rw[cw] at claim
  unfold U at claim
  push_cast at claim ⊢
  exact claim
 intro avoid128
 change H≠128 at avoid128
 have paid:=ubf.K5A t H (xdc R) (B.den.natDegree:ℤ)
   (xdc (udG p q r)) U ((k3t (C A.eta) B.num B.den).natDegree:ℤ)
   ((D.n0+D.n1:ℕ):ℤ) (D.n1:ℤ) (D.n3:ℤ) _ _ _ _ _ _ _ _ (cut.natDegree:ℤ) (pole.natDegree:ℤ) (ujD D cut pole:ℤ) (by positivity) (by positivity) dF bH aW aO aV
   capG range dB
   (fun t' P' Q' qp rg sp vz val plus => by
    have bo:=Finset.sum_le_sum (fun x hx => (aR x hx).2 t' P' Q' qp rg sp vz val plus)
    simp only[ubf.Weight.score,Finset.sum_const_zero,Finset.sum_sub_distrib,
     Finset.sum_add_distrib,← Finset.mul_sum,
     ucW zV sites aL,ucW gV sites ap,ucW rV sites aD,
     ucW kV sites av,ucW dV sites aF,ucW yV sites aw,
     ucW jet sites ci,ucW log sites ao,ucW Wg sites aH,
     ucW dc sites aM,cU,ucW dp sites aK,cT,am,aI,cx] at bo
    rw[cH,cQ,cF,cN] at bo
    have aY:(∑x∈sites,(uhB D cut pole x:ℤ))<=(ujD D cut pole:ℤ):=by
     exact_mod_cast usT D cut pole sites
    exact bo.trans (add_le_add_right (mul_le_mul_of_nonneg_left aY qp) _))
   (fun hh=>by
    have cw:min H 2048=16:=by omega
    have w:=claim
    rw[cw] at w
    exact ubf.Kba w.plainB.plain (by positivity) (by positivity) (by positivity))
 rcases paid with src|lo
 ·left
  have cw:min H 2048=16:=by omega
  have w:=claim
  rw[cw] at w
  unfold U at w
  push_cast at w ⊢
  exact w
 right
 have levels:=(ubf.klM j H rfl lo).1
 right
 refine ⟨.f,min H 2048,by decide,levels,(fun _=>by omega),(fun h=>by cases h),?_⟩
 unfold U at claim
 push_cast at claim ⊢
 exact ⟨claim.plainB.plain,fun _ => claim⟩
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
 obtain ⟨m,rfl⟩:=hd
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
 obtain ⟨wf,hr,src,hw,_,_⟩:=ul6 pr hg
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
  exact (by have:=src h;omega)
 have hc1:=pr.phi_eq
 have hl:=pr.loss
 have shift:=pr.shift_cap
 have hm:=pr.middle_plane
 have low:=pr.middle_lower
 have en:=pr.effective_pole_nonneg
 unfold TerminalPointNumbers.middlePayment TerminalPointNumbers.halfPole at hm
 omega
namespace ubf
def K0Z:Spec:=⟨-6,1,0,-2,-3,-4,1,6,-6,-6,-6,-3,-2,0,0,-6,-2,false,6,2⟩
def u1i:Spec:=⟨-6,0,-6,-4,-4,-2,0,15,-6,-6,-6,0,3,-2,-6,-6,-4,false,7,2⟩
def u8t (k:FifthJet.Trial):Spec:=
 match k with
 | .psi => K0Z
 | .aux => u1i
 | .skip => skipSpec
variable {m b ν y z:ℤ}
private theorem a7 (h:FifthJet.Trial.uny .psi m b ν y)
  (pole:m=0->0< z->min 0 b<=y):Info K0Z m b ν y z:=by
 have x:=k4z h.1 pole
 exact ⟨x.floor,x.mult,x.plain,x.pole,x.left,x.right,x.n1,
  fun a b => (h.2.2.1 rfl a b).1,x.n4,x.m0,x.m1,x.m2,fun a => (h.2.1 rfl a).2,x.m4,x.m5,
  fun a b => ⟨(h.2.1 rfl a).1 b,rfl⟩,x.m7,x.pos,x.mn,fun a b => (h.2.2.1 rfl a b).2⟩
private theorem a8 (h:FifthJet.Trial.uny .aux m b ν y) :
  Info u1i m b ν y z:=by
 have x:=k4B (z:=z) h.1
 exact ⟨x.floor,x.mult,x.plain,x.pole,x.left,x.right,x.n1,x.n2,x.n4,
  x.m0,x.m1,x.m2,x.m3,x.m4,x.m5,x.m6,x.m7,x.pos,x.mn,h.2.2.2 rfl⟩
structure ValidE50 (t:ℤ) (d:Spec) (P:Weight) (Q:ℤ):Prop where
 zero:∀ {K r w e v i a H c L xT yT b z:ℤ},Point6435 K r w e v i a H 0 c L xT →
  ufo t H->0<=b->b<=i->4*v-3*i+b<=2*K-w->(i=1->e=0)->0<=z->(t= -512->z=0) →
  H%16=0->w<=r+i->(e=1->w< r)->(w<0-> -w<=K)->(v=1->e=0/\2<=r/\w<=0/\(w<0->1-w<=K)) →
  Zero d H (K-r+w) z L xT yT-> ∀ρ:ℤ,0<=ρ ->(8*K-4*w-34-31*i<=ρ/\(P.C+20*Q<=P.B->0<8*K-4*w-34-31*i->5*(8*K-4*w-34-31*i)-40*r+66<=3*ρ))->0<=P.localPrice K r w 0 e c L xT yT z v i b 0+Q*ρ
 far:∀ {K r w G e v i a H c L xT yT b z:ℤ},Point6435 K r w e v i a H G c L xT →
  ufo t H->0<=b->b<=i->4*v-3*i+b<=2*K-w->(i=1->e=1)->(v=1->e=1)->0<=z->16∣H->H<=G->w<=r →
  (2*G-i<=r\/2*G+a<=w+r) →
  (4*(K-r+w)<=H\/(4*(K-r+w)=2*H/\0<=L)\/3*H<=4*(K-r+w)) →
  d.low*H+d.penalty*min 0 (4*(K-r+w))<=yT →
  0<=P.localPrice K r w G e c L xT yT z v i b e
 near:∀ {K r w G e v i a H c L xT yT b z:ℤ},Point6435 K r w e v i a H G c L xT →
  ufo t H->0<=b->b<=i->4*v-3*i+b<=2*K-w->(i=1->e=1)->0<=z →
  (G=H\/(G=2*H/\c=G)\/(3*H<=G/\2*G<=3*c)) →
  K=r-w->3*w<=2*r+3*i-4*v->(16∣H/\(v=1->2<=r/\e=1))->0<=L-> -H<=xT →
  Near d G H a r w i L xT yT->0<=P.localPrice K r w G e c L xT yT z v i b e
 main:∀ {K r w G e v i a H c L xT yT b z:ℤ},Point6435 K r w e v i a H G c L xT →
  ufo t H->0<=b->b<=i->4*v-3*i+b<=2*K-w->(i=1->e=1)->(v=1->e=1)->0<=z →
  (G=H\/(G=2*H/\c=G)\/(G=3*H/\2*G<=3*c)\/(4*H<=G/\4*H<=c/\G-H<=c)) →
  r< w->w=2*G+a-r->w<=2*r+i-4*v->5*w<=4*G+4*r-2*e+5*i+2 →
  (2*H<=G->d.rest*H<=yT) →
  (G=2*H->4*(K-r+w)<=9*H\/(4*(K-r+w)=10*H/\0<=L)\/11*H<=4*(K-r+w)) →
  (G=3*H->(4*(K-r+w)<=15*H/\(4*(K-r+w)<=14*H\/4*(K-r+w)=15*H))\/(4*(K-r+w)=16*H/\0<=L/\ -H<=xT)\/17*H<=4*(K-r+w)) →
  (G=H->Main d H (K-r+w) L xT yT) →
  ∀ρ:ℤ,0<=ρ ->8*K-4*w-34-31*i<=ρ ->0<=P.localPrice K r w G e c L xT yT z v i b e+Q*ρ
theorem Valid43.fee50 {t:ℤ} {d:Spec} {P:Weight} (v:Valid43 t d P):ValidE50 t d P 0:=by
 refine ⟨?_,v.far,v.near,?_⟩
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
  (range:ufo t ((2^j:ℕ):ℤ)) (al:0<=bc) (bci:bc<=kind.lowAllowance)
  (so:4*kind.threeCredit-3*kind.lowAllowance+bc<=n.resultantDirection)
  (aJ:t= -512->n.secondDenominator=0) :
  let H:ℤ:=((2 ^ j:ℕ):ℤ)
  let r:=2*n.terminalDenominator+n.finalSource
  let w:=n.secondNumerator-n.firstDirection
  let δ:=kind.lowAllowance
  let v:=kind.threeCredit
  let G:=n.secondNumerator
  let K:=n.determinantRoot
  let e:=n.finalSource
  H∣G->H∣n.secondDenominator →
  c=G-H*((G/H) % 2) →
  H*b=4*(n.secondDenominator+K-r+w) →
  -H<=Λ ->(b % 2=0->0<=Λ) →
  -2<=h->(G=0->4∣b->0<=h)->(4∣b-> -1<=h) →
  (G=H->0<b->b % 4=1->0<=h) →
  (G=0->b = -1-> -1<=h) →
  FifthJet.Local branch (G/H) b 0 (Λ/H) V →
  (0<n.secondDenominator->0<=V) →
  FifthJet.Trial.uny k (G/H) b 0 S →
  (k=.psi->G/H=0->0< n.secondDenominator->min 0 b<=S) →
  (0<G->0<n.leading+2*G-w-r->0<G+n.firstDenominator-n.crossPolynomial →
   b=0/\∃ ν:ℤ,0<ν /\
    4*min (n.leading+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial)<=H*ν /\
    H*(ν-ν % 2)<=Λ/\ν-2<=h/\(4<=ν ->3<=h)/\
    FifthJet.Local branch (G/H) b ν (Λ/H) V/\FifthJet.Trial.uny k (G/H) b ν S) →
  ∀ρ:ℤ,0<=ρ ->(8*K-4*w-34-31*δ<=ρ/\(P.C+20*Q<=P.B->0<8*K-4*w-34-31*δ ->5*(8*K-4*w-34-31*δ)-40*r+66<=3*ρ)) →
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
  | psi => exact a7 w0 (strong rfl)
  | aux => exact a8 w0
  | skip => exact k4t w0.1
 have lp:=step 0 old fresh
 obtain ⟨hH,h16,_,_⟩:=YRf j hj
 obtain ⟨aL,ai,hG2⟩:=unj H G c hH pr.second_numerator_nonneg hGdiv hc
 obtain ⟨hr,_,hK,hs,hshift,aI,hi,hv,hv1,src⟩:=uod pr
 have he:e=0\/e=1:=pr.second_source_simple
 have hi':0<=δ:=by clear * - hi;omega
 have hz:0<=n.secondDenominator:=pr.second_denominator_nonneg
 have hX : -2*H<=H*h:=by nlinarith only[hH,hh]
 have aD:0<=r:=by
  by_cases h:n.secondNumerator=0
  ·exact (ul6 pr h).2.1
  have ap:0<n.secondNumerator:=by have:=pr.second_numerator_nonneg;clear * - this h;omega
  by_cases hd:n.secondNumerator<=n.crossPolynomial
  ·have:=(unb pr ap hd).2.1
   clear * - this ap hi;omega
  exact (ukb pr ap (lt_of_not_ge hd)).2.2.1
 have hv':v+δ<=1:=by
  by_cases h:v=1
  ·have:=(hv1 h).1;clear * - this h;omega
  clear * - h hv hi;omega
 have q:Point6435 K r w e v δ n.leading H G c Λ (H*h):=
  ⟨hH,aL,hL,hX,by clear * - he;omega,hi',by clear * - hv hv';omega,aD,pr.leading_nonneg,hK,hs,
   fun h => ⟨(hv1 h).2.1,(hv1 h).2.2.1,(hv1 h).2.2.2.1⟩,
   fun h => by
    rcases he with h'|h'
    ·rw[h'];exact aD
    rw[h'];exact aI h h',
   by unfold r e;clear * - hj;omega⟩
 have so':4*v-3*δ+bc<=2*K-w:=by
  unfold v δ K w
  linarith only[so,pr.S_eq,pr.det_eq]
 rcases ai with h0|hg
 ·obtain ⟨_,_,aF,hw,hn,aw⟩:=ul6 pr h0
  rw[h0] at q lp ⊢
  rw[ite_eq_right (lt_irrefl (0:ℤ))]
  have zz:=k4u (K-r+w) hH hz hzdiv
   (by linarith only[hb]) hL0 (hh0 h0) (hp h0) lp
  have ao:H%16=0:=Int.emod_eq_zero_of_dvd h16
  have ab:v=1->e=0:=by
   intro hx
   have hY:=threeSource pr hx
   change n.secondNumerator=0 at h0
   rw[h0] at hY
   simpa [e] using hY
  exact val.zero q range al bci so' aF hz aJ ao hw (uzl pr h0) hn (fun h => ⟨ab h,aw h⟩) zz ρ qn qh
 have gp:0<G:=by clear * - hH hg;omega
 have zz:n.secondDenominator=0:=by rcases pr.coprime_second with h|h<;>clear * - h gp<;>omega
 have aq:H<=G:=by clear * - hH hg;omega
 have hm:=upk hH hGdiv hc aq
 rw[ite_eq_left gp]
 have he':=src gp
 have am:v=1->e=1:=by
  intro hx
  have hY:=threeSource pr hx
  change 0< n.secondNumerator at gp
  rw[ite_eq_left gp] at hY
  exact hY
 have far:w<=r->(2*G-δ<=r\/2*G+n.leading<=w+r) →
   0<=P.localPrice K r w G e c Λ (H*h) (H*τ) n.secondDenominator v δ bc e:=by
  intro hw ca
  have py:=uqu (K:=K) (r:=r) (w:=w) hH (by linarith only[hb,zz]) hL0
  exact val.far q range al bci so' he' am hz h16 aq hw ca py
   (k4w hH (by linarith only[hb,zz]) lp)
 by_cases hcG:n.secondNumerator<=n.crossPolynomial
 ·obtain ⟨_,aO,hw⟩:=unb pr gp hcG
  exact add_nonneg (far hw (Or.inl aO)) (mul_nonneg qp qn)
 obtain ⟨_,hθ,_,aN,aw⟩:=ukb pr gp (lt_of_not_ge hcG)
 by_cases hLf:0<n.leading+2*G-w-r
 ·obtain ⟨ak,ν,hν,a9,hΛ,hx,aM,one,two⟩:=hnear gp hLf aN
  have aj:K=r-w:=by rw[ak,zz] at hb;linarith only[hb]
  have aP:3*w<=2*r+3*δ-4*v:=by
   rcases hv with h|h
   ·by_cases hgt:2*w>r+2*δ
    ·linarith only[hshift hgt,hθ,aj,h]
    linarith only[hgt,aj,hK,hi',h]
   have:=(hv1 h).2.2.1
   linarith only[this,h,aj,hi']
  have aC:4*(n.leading+2*G-w-r)<=H*ν\/4*G-2*(r+δ)<=H*ν:=by
   have:=pr.first_denominator_nonneg
   have:=pr.uiX
   rcases min_cases (n.leading+2*G-w-r) (G+n.firstDenominator-n.crossPolynomial) with h|h
   ·rw[h.1] at a9
    exact Or.inl a9
   rw[h.1] at a9
   right
   linarith only[pr.uiX,pr.first_denominator_nonneg,hr,a9]
  have aG:0<=Λ:=hL0 (by rw[ak];decide)
  have aH : -H<=H*h:=by nlinarith only[hH,hh4 (by rw[ak];exact dvd_zero 4)]
  have aK:G=H\/(G=2*H/\c=G)\/(3*H<=G/\2*G<=3*c):=by
   rcases hm with hs'|hs'|hs'|hs'
   ·exact .inl hs'
   ·exact .inr (.inl hs')
   ·exact .inr (.inr ⟨le_of_eq hs'.1.symm,hs'.2⟩)
   ·exact .inr (.inr ⟨by clear * - hs' hH;omega,by clear * - hs' hH;omega⟩)
  have nw:=k4p hH hGdiv hg (step ν one two) ak hν aC hΛ hx aM
  have ab:v=1->e=1:=by
   intro hx
   have hY:=threeSource pr hx
   change 0< n.secondNumerator at gp
   rw[ite_eq_left gp] at hY
   exact hY
  exact add_nonneg (val.near q range al bci so' he' hz aK aj aP ⟨h16,fun h => ⟨aw h,ab h⟩⟩ aG aH nw) (mul_nonneg qp qn)
 by_cases hw:w<=r
 ·exact add_nonneg (far hw (Or.inr (by clear * - hLf;omega))) (mul_nonneg qp qn)
 obtain ⟨_,_,_,_,av⟩:=uwK pr (by clear * - hH aq;omega) (lt_of_not_ge hw)
 rcases av with ⟨hwr,_,h2r,_,h5,_⟩|bad
 ·have ht:H*b=4*(K-r+w):=by linarith only[zz,hb]
  have hw':r<w:=lt_of_not_ge hw
  have aB:0<=K-r+w:=by clear * - hw' hK hi;omega
  have tm:=uve hH ht hL0 hh4
  have m2:2*H<=G->spec.rest*H<=H*τ:=by
   intro mg
   have mt:2<=G/H:=(Int.le_ediv_iff_mul_le (by clear * - hH;omega:0< H)).mpr mg
   have bt:0<=b:=by by_contra! h';nlinarith only[ht,aB,h',hH]
   nlinarith only[lp.mult mt bt,hH]
  have ch:G-H<=c:=by
   have m0:(G/H)%2<=1:=by clear * - hH;omega
   nlinarith only[hc,hH,m0]
  have hm':G=H\/(G=2*H/\c=G)\/(G=3*H/\2*G<=3*c)\/(4*H<=G/\4*H<=c/\G-H<=c):=by
   rcases hm with hs'|hs'|hs'|hs'
   ·exact .inl hs'
   ·exact .inr (.inl hs')
   ·exact .inr (.inr (.inl hs'))
   ·exact .inr (.inr (.inr ⟨hs'.1,upl hH hGdiv hc hs'.1,ch⟩))
  exact val.main q range al bci so' he' am hz hm' hw' hwr h2r h5 m2 (fun _ => tm.1)
   (fun _ => tm.2.imp (fun le => ⟨le,upj hH ht le⟩) id)
   (fun hq => k4q hH ht aB hL0 hh4 (hh1 hq) lp hq) ρ qn qh.1
 exact False.elim (hLf bad.2.2.2.2.2.1)
