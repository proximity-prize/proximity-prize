import ProximityPrize.SubmissionBinaryLower.ExpenseGoal69
import ProximityPrize.SubmissionBinaryLower.Bare69
import ProximityPrize.SubmissionBinaryLower.Bypass69
import ProximityPrize.SubmissionBinaryLower.GroupOfAlphaWallGlobal6434
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalLossE6410
import ProximityPrize.SubmissionBinaryLower.TJoin60
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.u50
open Polynomial ubl ubY ucB ubQ
open ufC ube
open ProximityPrize.SubmissionBinaryLower.BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 4000
def u9y (AEy lU AE7 AEq mY AHD ADw:ℚ):Prop:=
 40*524288-40*AEy+28*lU<=
  12*AE7+50*AEq-15*mY+72*AHD-120*ADw
theorem SO0 {kind:ZR} {n:lI}
  (pr:AIk kind n)
  (j:ℕ) (hj:4<=j)
  (b c:ℤ):
  let H:ℤ:=((2^j:ℕ):ℤ)
  let r:=2*n.Xq+n.RE
  let w:=n.Np-n.W4
  let δ:=kind.lowAllowance
  let v:=kind.threeCredit
  let G:=n.Np
  let K:=n.tE
  let e:=n.RE
  H∣G->H∣n.kU ->
  c=G-H*((G/H) % 2) ->
  H*b=4*(n.kU+K-r+w) ->
  b % 2=0 ->
  60*v-36*δ<=12*K+25*r-20*w-9*e+6*c:=by
 intro H r w δ v G K e AQT Ab2 hc BYz hb_ev
 obtain ⟨hH16,hH16d,hH3,_⟩:=BhO j hj
 obtain ⟨hc0,hG_cases,hG_2H⟩:=unj H G c hH16 pr.Awx AQT hc
 obtain ⟨DQW,HsC,Etr,BQq,Ep8,he1,B1X,CTn,hv1,FlR⟩:=uod pr
 have DSy:e=0\/e=1:=pr.A7M
 have GYT:0<=e:=by rcases DSy with h' | h'<;>linarith only[h']
 have CRc:e<=1:=by rcases DSy with h' | h'<;>linarith only[h']
 have ha0:0<=n.leading:=pr.BL8
 have Iie:0<=δ:=by rcases B1X with h' | h'<;>linarith only[h']
 have K9:δ<=1:=by rcases B1X with h' | h'<;>linarith only[h']
 have Iue: -δ<=r:=by
  have ho:=pr.uiX;have hC:=pr.A1b
  linarith only[DQW,ho,hC]
 rcases hG_cases with hG0 | hG_pos_cases
 ·
  obtain ⟨ho0,hr0,FnN,Cyb,_,Gch⟩:=ul6 pr hG0
  rcases CTn with hv0 | hv1'
  .rcases B1X with Ap5 | Bds
   .rcases DSy with he0 | Bp3
    .linarith only[hc0,BQq,Cyb,hr0,hv0,Ap5,he0]
    .have hr1:=he1 Ap5 Bp3
     have FR0:1<=n.AI5:=by
      have:=pr.tX;have:=pr.BmB
      have:=pr.Zd;omega
     by_cases h2w:2*w>r
     .have hsg:=Ep8 (by linarith only[h2w,Ap5])
      linarith only[hc0,hsg,Cyb,hr1,FR0,hv0,Ap5,Bp3]
     .linarith only[hc0,BQq,h2w,hr1,hv0,Ap5,Bp3]
   .have he0:=FnN Bds
    linarith only[hc0,BQq,Cyb,hr0,hv0,Bds,he0]
  .obtain ⟨Ap5,_,h2Kw,_,_⟩:=hv1 hv1'
   obtain ⟨hr2,hwle0,_⟩:=Gch hv1'
   linarith only[hc0,h2Kw,hr2,hwle0,hv1',Ap5,CRc]
 ·
  have CyY:0<G:=by rcases hG_pos_cases with h' | h'<;>linarith only[h',hH16]
  have hz0:n.kU=0:=by rcases pr.A3N with h' | h'<;>omega
  by_cases hwr:w<=r
  ·
   rcases CTn with hv0 | hv1'
   .rcases B1X with Ap5 | Bds
    .rcases DSy with he0 | Bp3
     .linarith only[hc0,BQq,hwr,Iue,hv0,Ap5,he0]
     .have hr1:=he1 Ap5 Bp3
      have FR0:1<=n.AI5:=by
       have:=pr.tX;have:=pr.BmB
       have:=pr.uiX;have:=pr.Zd;omega
      by_cases h2w:2*w>r
      .have hsg:=Ep8 (by linarith only[h2w,Ap5])
       linarith only[hc0,hsg,hwr,hr1,FR0,hv0,Ap5,Bp3]
      .linarith only[hc0,BQq,h2w,hr1,hv0,Ap5,Bp3]
    .linarith only[hc0,BQq,hwr,Iue,hv0,Bds,CRc]
   .obtain ⟨Ap5,_,h2Kw,_,_⟩:=hv1 hv1'
    have hr2:2<=r:=by
     by_cases hC:n.ABa<G
     .exact (ukb pr CyY hC).2.2.2.2 hv1'
     .push Not at hC
      have F1v:=(unb pr CyY hC).2.1
      rcases hG_pos_cases with h' | h'<;>linarith only[F1v,h',hH16,Ap5]
    have K6:2<=b\/b<=0:=by omega
    rcases K6 with hb2 | hb0
    .have L9:2*H<=H*b:=by nlinarith only[hb2,hH16]
     have L6:8<=K-r+w:=by linarith only[L9,BYz,hz0,hH16]
     linarith only[hc0,L6,hwr,hr2,hv1',Ap5,CRc]
    .have L8:H*b<=0:=by nlinarith only[hb0,hH16]
     have L5:K-r+w<=0:=by linarith only[L8,BYz,hz0]
     linarith only[hc0,L5,h2Kw,hr2,hv1',Ap5,CRc]
  ·
   push Not at hwr
   have Pjj:16<=G:=by rcases hG_pos_cases with h' | h'<;>linarith only[h',hH16]
   obtain ⟨hC,huC,EeK,hr0,hmain_or_corner⟩:=uwK pr (by omega) hwr
   rcases hmain_or_corner with ⟨Bmj,CRx,EI5,h2K,h5w,FnD⟩ |
     ⟨Bds,hv0,FKZ,FJ9,FHx,_,_⟩
   .rcases hG_pos_cases with hGH | hG2H
    .have Iex:b<=4\/6<=b:=by omega
     rcases Iex with hb4 | hb6
     .have Frz:4*K=H*b+8*r-8*H-4*n.leading:=by
       linarith only[BYz,hz0,Bmj,hGH]
      have F1k:H*b<=4*H:=by nlinarith only[hb4,hH16]
      have Fry:8*H+6*n.leading-6*δ<=10*r:=by
       linarith only[Frz,h2K,Bmj,hGH,F1k]
      rcases CTn with hv0 | hv1'
      .linarith only[hGH,hH16,hc0,Bmj,h2K,Fry,ha0,hv0,Iie,K9,CRc]
      .have ⟨Ap5,ha1,h2Kw,_,_⟩:=hv1 hv1'
       linarith only[hGH,hH16,hc0,Bmj,h2Kw,Fry,ha1,hv1',Ap5,CRc]
     .have I7y:6*H+4*r-4*w<=4*K:=by
       have I70:6*H<=H*b:=by nlinarith only[hb6,hH16]
       linarith only[I70,BYz,hz0]
      let t:=3*r-2*H
      have Et4:n.leading-δ+4*v<=t:=by
       dsimp only[t];linarith only[EI5,Bmj,hGH]
      have h5a:5*n.leading<=3*t-2*e+5*δ+2:=by
       dsimp only[t];linarith only[h5w,Bmj,hGH]
      have O1v:t % 3≠0:=M51 r H hH3
      have K2:23*t-32*n.leading-9*e<=12*K+25*r-20*w-9*e:=by
       dsimp only[t];linarith only[I7y,Bmj,hGH]
      rcases CTn with hv0 | hv1'
      .rcases B1X with Ap5 | Bds
       .by_cases ht4:4<=t
        .linarith only[hc0,K2,h5a,ht4,hv0,Ap5,GYT,CRc]
        .have I8a:t=1\/t=2:=by omega
         rcases I8a with ht1 | ht2
         .rcases DSy with he0 | Bp3
          .have Hr8:r % 2=0:=by dsimp only[r];omega
           have MDt:H % 2=0:=by obtain ⟨q,hq⟩:=hH16d;omega
           have:(3*r-2*H) % 2=0:=by omega
           have:t % 2=0:=this
           omega
          .have EMt:n.leading=0:=by omega
           linarith only[hc0,K2,ht1,EMt,hv0,Ap5,Bp3]
         .have K5:n.leading<=1:=by omega
          linarith only[hc0,K2,ht2,K5,hv0,Ap5,CRc]
       .have Bp3:=FlR CyY Bds
        by_cases ht2:2<=t
        .linarith only[hc0,K2,h5a,ht2,hv0,Bds,Bp3]
        .have K8:t= -1\/t=1:=by omega
         rcases K8 with htm1 | ht1
         .have EMt:n.leading=0:=by omega
          linarith only[hc0,K2,htm1,EMt,hv0,Bds,Bp3]
         .have K5:n.leading<=1:=by omega
          linarith only[hc0,K2,ht1,K5,hv0,Bds,Bp3]
      .have ⟨Ap5,ha1,_,_,_⟩:=hv1 hv1'
       linarith only[hc0,K2,Et4,ha1,hv1',Ap5,CRc]
    .have ⟨hc23,_⟩:=hG_2H hG2H
     rcases CTn with hv0 | hv1'
     .linarith only[hG2H,hH16,hc23,Bmj,ha0,h2K,EI5,h5w,hv0,Iie,GYT,CRc]
     .have ⟨Ap5,_,h2Kw,_,_⟩:=hv1 hv1'
      linarith only[hG2H,hH16,hc23,Bmj,ha0,h2Kw,EI5,h5w,hv1',Ap5,GYT,CRc]
   ·
    have Bp3:=FlR CyY Bds
    have hr1:r=1:=by dsimp only[r] at hr0 FHx ⊢;omega
    linarith only[hc0,Bds,hv0,FKZ,FJ9,hr1,Bp3]
section GlobalBridgeCuts
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
private lemma L7 (f:K[X]) (h:f≠0):KT f≠0:=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h
variable {D:Mt} {s:Ra D} {p q r:K[X]} {R T:E}
variable {A:Ym s p q R T}
variable {B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q}
theorem MsF
  (data:A.AFC B r) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Tn:T≠0) (norm:(D.f1.map KT).eval (iV s)/KT (D.gj 2)=
   (KT LY)^3*R^4+(KT LY)^4*T^4)
  (width:D.Mg+1-5*wY+2*(D.n0+D.n1)<531403)
  (Kw:∀ i,D.k i<=3)
  (ADn:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (j:ℕ) (level:4<=j) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (lB:A.WT B=J^(2^j)) (Zm:B.den=e^(2^j))
  (AeR root:EL) (BFC:AeR^4=ext (A.BAv B)*ext data.S*ext (A.AHp B))
  (BG0:upA A B j e AeR=root^(2^(j-4)))
  (Gpw:Ou root=0):
  let AEy:ℚ:=Mb R
  let lU:ℚ:=(B.den.natDegree:ℤ)
  let AE7:ℚ:=Mb (udG p q r)
  let mY:ℚ:=((ACN (C A.eta) B.num B.den).natDegree:ℤ)
  let AEq:ℚ:=(Mb A.P:ℚ)+(Mb B.next:ℚ)+mY
  let AHD:ℚ:=((D.n0+D.n1:ℕ):ℤ)
  let ADw:ℚ:=(D.n3:ℤ)
  u9y AEy lU AE7 AEq mY AHD ADw:=by
 let H:ℤ:=((2^j:ℕ):ℤ)
 have lift (w:E) (wn:w≠0):ext w≠0:=(_root_.map_ne_zero ext).mpr wn
 have Dn:=lift _ data.ASI
 have Vn:=lift _ data.terminalV_ne
 have Sn:=lift _ data.S_ne
 have Yn:=lift _ (A.ulL B)
 have zn:(ext (KT e))^(2^(j-2))≠0:=pow_ne_zero _ (lift _ (L7 _ en))
 have cn:AeR≠0:=fun z=>mul_ne_zero (mul_ne_zero Vn Sn) Yn
  (by rw[<-BFC,z,zero_pow (by decide)])
 have FIC:upA A B j e AeR≠0:=div_ne_zero (mul_ne_zero zn (mul_ne_zero Dn Vn)) cn
 have rn:root≠0:=fun hz=>FIC (by rw[BG0,hz,zero_pow (by positivity)])
 have IbB:∀ x:L,ord x root % 2=0:=
  (utr root rn).2.2.2.2.2.1 Gpw
 let gV:=ext (KT (A.WT B))
 let rV:=ext R
 let kV:=ext A.AY2
 let dV:=ext (A.AZE B)
 let yV:=ext (A.AHp B)
 let ON:Finset L:=
  ((AAa gV ∪ AAa rV) ∪ (AAa kV ∪ AAa dV)) ∪
  (AAa yV ∪ uil D)
 have BYw:AAa gV ⊆ ON:=by intro x hx;simp only[ON,Finset.mem_union,hx,true_or,or_true]
 have Bfc:AAa rV ⊆ ON:=by intro x hx;simp only[ON,Finset.mem_union,hx,true_or,or_true]
 have Bfb:AAa kV ⊆ ON:=by intro x hx;simp only[ON,Finset.mem_union,hx,true_or,or_true]
 have Bfa:AAa dV ⊆ ON:=by intro x hx;simp only[ON,Finset.mem_union,hx,true_or,or_true]
 have Bfd:AAa yV ⊆ ON:=by intro x hx;simp only[ON,Finset.mem_union,hx,true_or,or_true]
 have DaY:uil D ⊆ ON:=by intro x hx;simp only[ON,Finset.mem_union,hx,true_or,or_true]
 have BXJ:∀ x∈ON,
   60*udQ D x-36*oM D x<=
    12*ord x kV+25*(2*ord x dV+ord x yV) -
    20*(ord x gV-ord x rV)-9*ord x yV+
    6*uf0 j J x:=by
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
   have Da4:((2^j:ℕ):ℤ)∣ord x (ext (KT (A.WT B))):=AQT
   dsimp only[H]
   rw[BbE.2.2.1,mul_sub,Int.mul_ediv_cancel' Da4]
  have BYz:=u1K data j level e en Zm AeR root BFC BG0 rn x m pr
  exact SO0 pr j level (ord x root) (uf0 j J x)
   AQT Ab2 BLB BYz (IbB x)
 have ACa:=Finset.sum_le_sum BXJ
 simp only[Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,
  yA gV ON BYw,yA rV ON Bfc,
  yA kV ON Bfb,yA dV ON Bfa,
  yA yV ON Bfd] at ACa
 have BmS:=uo9 D Kw ON DaY
 have CiY:=umP D ON
 have Cxz:=u09 A B j J e Jn en df lB Zm ON
 obtain ⟨hdG,hdK,hdY,hdR,hdD⟩:=utx data bn qn q2 width
 have FRe:
   40*524288-40*Mb R+28*(B.den.natDegree:ℤ)<=
    12*Mb (udG p q r)+
    50*(Mb A.P+Mb B.next+((ACN (C A.eta) B.num B.den).natDegree:ℤ)) -
    15*((ACN (C A.eta) B.num B.den).natDegree:ℤ)+
    72*((D.n0+D.n1:ℕ):ℤ)-120*(D.n3:ℤ):=by
  rw[BmS,hdG,hdY,hdR] at ACa
  linarith only[ACa,CiY,Cxz,hdK,hdD]
 have hQ:=Int.cast_le (R:=ℚ).mpr FRe
 push_cast at hQ
 unfold u9y
 push_cast
 linarith only[hQ]
theorem STE
  (data:A.AFC B r) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Tn:T≠0) (norm:(D.f1.map KT).eval (iV s)/KT (D.gj 2)=
   (KT LY)^3*R^4+(KT LY)^4*T^4)
  (width:D.Mg+1-5*wY+2*(D.n0+D.n1)<531403)
  (Kw:∀ i,D.k i<=3)
  (ADn:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (j:ℕ) (level:4<=j) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (lB:A.WT B=J^(2^j)) (Zm:B.den=e^(2^j))
  (AeR root:EL) (BFC:AeR^4=ext (A.BAv B)*ext data.S*ext (A.AHp B))
  (BG0:upA A B j e AeR=root^(2^(j-4))):
  let AEy:ℚ:=Mb R
  let lU:ℚ:=(B.den.natDegree:ℤ)
  let AE7:ℚ:=Mb (udG p q r)
  let mY:ℚ:=((ACN (C A.eta) B.num B.den).natDegree:ℤ)
  let AEq:ℚ:=(Mb A.P:ℚ)+(Mb B.next:ℚ)+mY
  let AHD:ℚ:=((D.n0+D.n1:ℕ):ℤ)
  let ADw:ℚ:=(D.n3:ℤ)
  u9w AEy lU AE7 AEq mY AHD ADw \/
  (Ou root≠0/\ Axb (J.map jK) (e.map jK)
   (ratModel root).num (ratModel root).denom=0) \/
  (u9x AEy lU AE7 AEq mY AHD ADw ((D.n1:ℤ):ℚ)/\
   u9y AEy lU AE7 AEq mY AHD ADw/\
   G1T AEy lU AE7 AEq mY AHD ADw/\Ou root=0):=by
 by_cases hdr:Ou root=0
 .exact Or.inr (Or.inr ⟨
   MsD data p0 bn qn p2 q2 r2 Tn norm
    width Kw ADn j level J e Jn en df lB Zm AeR root BFC BG0 hdr,
   MsF data p0 bn qn p2 q2 r2 Tn norm
    width Kw ADn j level J e Jn en df lB Zm AeR root BFC BG0 hdr,
   Jpp data p0 bn qn p2 q2 r2 Tn norm
    width Kw ADn j level J e Jn en df lB Zm AeR root BFC BG0,hdr⟩)
 .by_cases hR:Axb (J.map jK) (e.map jK) (ratModel root).num (ratModel root).denom=0
  .exact Or.inr (Or.inl ⟨hdr,hR⟩)
  .exact Or.inl (MsE data p0 bn qn p2 q2 r2 Tn norm
    width Kw ADn j level J e Jn en df lB Zm AeR root BFC BG0 hdr hR)
end GlobalBridgeCuts
def IAC (x:ℕ->ℚ):Prop:=
 u9w (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 6)
def MtH (x:ℕ->ℚ):Prop:=
 G1T (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 6)
def Jil (x:ℕ->ℚ):Prop:=
 u9x (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 6) (x 5)
def Jim (x:ℕ->ℚ):Prop:=
 u9y (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 6)
end ProximityPrize.SubmissionBinaryLower.u50
namespace ProximityPrize.SubmissionBinaryLower.ucl
open Polynomial ubl ubY ucB ubQ
section
open ufC ube
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1500000
set_option maxRecDepth 5500
attribute [local irreducible] LY
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
private theorem LR {D:Mt} {z:L} {k:ZR}
  (AGx:BYj D z k):
  k.u4o=GAu D z:=by
 have t:=AGx.site_values.2.2
 unfold GAu
 rw[t]
 cases AGx with
 | Apr n=>
  simp only[Jt9 _ _ n]
  decide
 | high j jj eq _=>
  simp only[DKP _ _ _ jj,eq,show (2:ℕ)≠0 by decide,show (2:ℕ)≠1 by decide,ite_false]
  decide
 | exception j jj ex=>
  simp only[DKP _ _ _ jj,ex.1,show (2:ℕ)≠0 by decide,show (2:ℕ)≠1 by decide,ite_false]
  decide
 | three j jj eq=>
  simp only[DKP _ _ _ jj,eq,show (3:ℕ)≠0 by decide,show (3:ℕ)≠1 by decide,ite_false]
  decide
 | one j jj eq=>
  simp only[DKP _ _ _ jj,eq,show (1:ℕ)≠0 by decide,ite_true,ite_false]
  decide
 | zero j jj eq=>
  simp only[DKP _ _ _ jj,eq,show (0:ℕ)≠1 by decide,ite_true,ite_false]
  decide
variable {D:Mt} {s:Ra D} {p q r:K[X]} {R T:E}
variable {A:Ym s p q R T}
variable {B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q}
private theorem LC:
  4*(B.den.natDegree:ℚ)+(Mb (A.AHp B):ℚ)=
   SV A B r 15+2*SV A B r 18-4*SV A B r 19:=by
 rw[uqq (A:=A) (B:=B) (r:=r)]
 have src:=umx (A:=A) (B:=B) (r:=r)
 have h:(Mb (A.AHp B):ℚ)=LV (SV A B r):=by
  rw[Ym.AHp,AAJ]
  exact_mod_cast src
 rw[h,LV]
 ring
private theorem LP (A:Ym s p q R T)
  (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q)
  (j:ℕ) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (lB:A.WT B=J^(2^j)) (Zm:B.den=e^(2^j)) (AB9:Finset L):
  4*(∑ x∈AB9,uf0 j J x)<=
   4*(B.den.natDegree:ℤ)+Mb (A.AHp B):=by
 rw[Ym.AHp,AAJ]
 exact u09 A B j J e Jn en df lB Zm AB9
private theorem LI
  (data:A.AFC B r) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Tn:T≠0) (norm:(D.f1.map KT).eval (iV s)/KT (D.gj 2)=
   (KT LY)^3*R^4+(KT LY)^4*T^4)
  (width:D.Mg+1-5*wY+2*(D.n0+D.n1)<531403)
  (Kw:∀ i,D.k i<=3)
  (ADn:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (j:ℕ) (level:4<=j) (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (lB:A.WT B=J^(2^j)) (Zm:B.den=e^(2^j))
  (AeR root:G) (BFC:AeR^4=ext (A.BAv B)*ext data.S*ext (A.AHp B))
  (BG0:upA A B j e AeR=root^(2^(j-4))) (x:L):
  let μ:=ord x (ext (KT J))
  11*(ord x (ext (KT (A.WT B)))-ord x (ext R))<=
   3*ord x (ext (udG p q r))+
   30*ord x (ext (A.AZE B))+6*ord x (ext (A.AHp B))+
   3*((2^j:ℕ):ℤ)*(μ-μ%2)+GAu D x:=by
 let ratio:=upA A B j e AeR
 let d:=ext (A.AZE B)
 let v:=ext (A.BAv B)
 let S:=ext data.S
 let y:=ext (A.AHp B)
 let zd:=ext (KT B.den)
 let z:=(ext (KT e))^(2^(j-2))
 have nz₀ (f:E) (h:f≠0):ext f≠0:=(_root_.map_ne_zero ext).mpr h
 have dn:=nz₀ _ data.ASI
 have vn:=nz₀ _ data.terminalV_ne
 have sn:=nz₀ _ data.S_ne
 have yn:=nz₀ _ (A.ulL B)
 have zn:z≠0:=pow_ne_zero _ (nz₀ _ (AXR en))
 have cn:AeR≠0:=fun z=>mul_ne_zero (mul_ne_zero vn sn) yn
  (by rw[<-BFC,z,zero_pow (by decide)])
 have FIC:ratio≠0:=div_ne_zero (mul_ne_zero zn (mul_ne_zero dn vn)) cn
 have rn:root≠0:=fun e=>FIC (by unfold ratio;rw[BG0,e,zero_pow (by positivity)])
 have pow:(2:ℕ)^(j-2)*4=2^j:=by
  rw[<-show (2:ℕ)^2=4 by decide,<-pow_add,Nat.sub_add_cancel ((by decide:2<=4).trans level)]
 have zEq:z^4=zd:=by unfold z zd;rw[<-pow_mul,pow,Zm,map_pow,map_pow]
 have BSt:=M6O x d v S y zd z AeR dn vn sn yn zn cn zEq BFC
 have Kj:ord x ratio=((2^(j-4):ℕ):ℤ)*ord x root:=by
  unfold ratio
  rw[BG0,Vj x rn]
 have O1:=S2R j level (ord x ratio) (ord x root) Kj
 obtain ⟨kind,AGx⟩:=ujT D Kw x
 obtain ⟨m,pr⟩:=data.point_rows p0 bn qn p2 q2 r2 Tn norm width Kw ADn x AGx
 dsimp only
 rw[<-LR AGx]
 have K3:=uk9 j J Jn x
 dsimp only at K3
 rw[<-lB] at K3
 have hH:(16:ℤ)<=((2^j:ℕ):ℤ):=by
  have base:16<=(2^j:ℕ):=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) level
  exact_mod_cast base
 have h:=pr.uCV3 (ord x ratio) ((2^j:ℕ):ℤ) (uf0 j J x)
  hH BSt K3.2.2.2.1 K3.2.2.2.2.1 K3.2.2.2.2.2.1
  K3.2.2.2.2.2.2 O1
 have charge:3*uf0 j J x=3*((2^j:ℕ):ℤ)*
   (ord x (ext (KT J))-ord x (ext (KT J))%2):=by
  unfold uf0
  rw[ucj]
  ring
 rwa [charge] at h
theorem STC
  (data:A.AFC B r) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Tn:T≠0) (norm:(D.f1.map KT).eval (iV s)/KT (D.gj 2)=
   (KT LY)^3*R^4+(KT LY)^4*T^4)
  (width:D.Mg+1-5*wY+2*(D.n0+D.n1)<531403)
  (Kw:∀ i,D.k i<=3)
  (ADn:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (j:ℕ) (level:4<=j) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (lB:A.WT B=J^(2^j)) (Zm:B.den=e^(2^j))
  (AeR root:G) (BFC:AeR^4=ext (A.BAv B)*ext data.S*ext (A.AHp B))
  (BG0:upA A B j e AeR=root^(2^(j-4))):
  let x:=SV A B r
  44*(524288-x 14)+16*x 18-22*x 19<=
   12*x 10+60*x 17+27*x 15+4*(-13*x 6+28*x 5+30*x 4):=by
 let g:=KT (A.WT B)
 let kd:=udG p q r
 let v:=A.AZE B
 let y:=A.AHp B
 let AB9:=AAa (ext g) ∪ (AAa (ext R) ∪ (AAa (ext kd) ∪
  (AAa (ext v) ∪ (AAa (ext y) ∪
  (uil D ∪ (uwH (fun i=>D.k i=1) ∪ uwH (fun i=>D.k i=0)))))))
 have hg:AAa (ext g) ⊆ AB9:=Finset.subset_union_left
 have hr:AAa (ext R) ⊆ AB9:=Finset.subset_union_left.trans Finset.subset_union_right
 have hk:AAa (ext kd) ⊆ AB9:=Finset.subset_union_left.trans
  (Finset.subset_union_right.trans Finset.subset_union_right)
 have hv:AAa (ext v) ⊆ AB9:=Finset.subset_union_left.trans
  (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_right))
 have hy:AAa (ext y) ⊆ AB9:=Finset.subset_union_left.trans
  (Finset.subset_union_right.trans (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_right)))
 have K4:uil D ∪ (uwH (fun i=>D.k i=1) ∪
   uwH (fun i=>D.k i=0)) ⊆ AB9:=
  Finset.subset_union_right.trans (Finset.subset_union_right.trans (Finset.subset_union_right.trans
   (Finset.subset_union_right.trans Finset.subset_union_right)))
 have ht:=Finset.subset_union_left.trans K4
 have ho:=Finset.subset_union_left.trans (Finset.subset_union_right.trans K4)
 have hz:=Finset.subset_union_right.trans (Finset.subset_union_right.trans K4)
 have K7:=LP A B j J e Jn en df lB Zm AB9
 have marker:=S1a D Kw AB9 ht ho hz
 have hpt (x:L) (_:x∈AB9):
   11*(ord x (ext g)-ord x (ext R))<=
    3*ord x (ext kd)+30*ord x (ext v)+6*ord x (ext y)+
    3*uf0 j J x+GAu D x:=by
  have h:=LI data p0 bn qn p2 q2 r2 Tn norm width Kw ADn
   j level J e Jn en lB Zm AeR root BFC BG0 x
  have hc:3*uf0 j J x=3*((2^j:ℕ):ℤ)*
    (ord x (ext (KT J))-ord x (ext (KT J)) % 2):=by
   unfold uf0;rw[ucj];ring
  linarith only[h,hc]
 have ACa:=Finset.sum_le_sum hpt
 simp only[Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum,
  yA (ext g) AB9 hg,yA (ext R) AB9 hr,
  yA (ext kd) AB9 hk,yA (ext v) AB9 hv,
  yA (ext y) AB9 hy,marker] at ACa
 have gn:g≠0:=AXR data.Ba0
 have Rn:R≠0:=data.EKO.symm ▸ mul_ne_zero (AXR data.Ba0) data.BDp
 rw[uec _ _ gn,uec _ _ Rn,uec _ _ data.CHH,
  uec _ _ data.ASI,uec _ _ (A.ulL B)] at ACa
 have bnd:44*(Mb g-Mb R)<=
   12*Mb kd+120*Mb v+24*Mb y+
   3*(4*(B.den.natDegree:ℤ)+Mb y)+
   4*(-13*(D.n3:ℤ)+28*(D.n1:ℤ)+30*(D.n0:ℤ)):=by
  linarith only[ACa,K7]
 have hb:=Int.cast_le (R:=ℚ).mpr bnd
 push_cast at hb
 have coords:=MsC data bn qn p0 q2 r2 width
 have hG:=coords.Omz
 have V:=coords.Omy
 have YD:=coords.Om0
 have M:=LC (A:=A) (B:=B) (r:=r)
 dsimp only
 change (Mb g:ℚ)=_ at hG
 change (Mb v:ℚ)=_ at V
 change (Mb y:ℚ)=_ at YD
 have hR:SV A B r 14=(Mb R:ℚ):=rfl
 have hK:SV A B r 10=(Mb kd:ℚ):=rfl
 have Sf:SV A B r 4=(D.n0:ℚ):=rfl
 have TI:SV A B r 5=(D.n1:ℚ):=rfl
 have hn3:SV A B r 6=(D.n3:ℚ):=rfl
 linarith only[hb,hG,V,YD,M,hR,hK,Sf,TI,hn3]
end
section
open ube u50 BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] LY
set_option maxHeartbeats 1400000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:Mt} {s:Ra D} {p q r:K[X]} {R T:E}
variable {A:Ym s p q R T}
variable {B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q}
section
open ufC
private theorem LL (data:A.AFC B r) (input:AaX A r)
  (j:ℕ) (j4:4<=j) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (lB:A.WT B=J^(2^j)) (Zm:B.den=e^(2^j))
  (f:EL) (hf:rho data=f^(2^(j-2))):
  let x:=SV A B r
  url x \/T60.uoJ A B r:=by
 have native:=input
 obtain ⟨AeR,cp,rp⟩:=M4U data j j4 e Zm f hf
 obtain ⟨p0,bn,qn,p2,q2,r2,Tn,norm,width,Kw,ADn⟩:=input
 have hw:=STE data p0 bn qn p2 q2 r2 Tn norm width
  Kw ADn j j4 J e Jn en df lB Zm AeR f cp rp
 let x:=SV A B r
 dsimp only at hw
 push_cast at hw
 rw[uqq (A:=A) (B:=B) (r:=r),
  umx (A:=A) (B:=B) (r:=r),
  u5t (A:=A) (B:=B) (r:=r)] at hw
 change IAC x\/(Ou f≠0/\ Axb (J.map (algebraMap K L)) (e.map (algebraMap K L)) (ratModel f).num (ratModel f).denom=0)\/(Jil x/\Jim x/\MtH x/\Ou f=0) at hw
 have qeq:Nc x-524288=(x 18-x 19)/2:=by unfold Nc;ring
 change url x\/T60.uoJ A B r
 rcases hw with hI | hII | ⟨_,_,mass,_⟩
 .left
  unfold IAC u9w at hI
  obtain ⟨_,cor⟩:=hI
  unfold url Nc QY LV
  linarith only[cor]
 .right
  exact T60.Mxg data native j j4 J e Jn en df lB Zm f hf hII.1 hII.2
 .left
  exact mass
theorem S2N [ProximityPrize.SubmissionBinaryLower.ucl.CLh] (input:AaX A r) (zero:A.Akq B=0) (nb:¬T60.uoJ A B r)
  (Ac6:1000*((D.Mg:ℤ)-5242874)+1300*(2*(D.n0:ℤ)+(D.n1:ℤ))<=318958000+1197*(D.n3:ℤ))
  (Rl:1000*((D.Mg:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ))<=322680000+1145*(D.n3:ℤ))
  (AIb:AMn (SV A B r) ((uby.Px (D.gj 2)).natDegree:ℚ))
  (AiF:uqt (SV A B r) ((uby.Px (D.gj 2)).natDegree:ℚ)):
  C5x (SV A B r)
   ((uby.Px (D.gj 2)).natDegree:ℚ) \/
   url (SV A B r):=by
 obtain ⟨data⟩:=A.u4y B input.p0 input.bn r input.p2 input.q2 input.r2
  input.Tn zero input.norm input.width
 have rows:=u7r data input
 have hz:=G3z (A:=A) (B:=B) (r:=r)
 have D10:let x:=SV A B r
        1000*x 1+1300*(2*x 4+x 5)<=318958000+1197*x 6:=by
  have c:=Int.cast_le (R:=ℚ).mpr Ac6
  simp only[SV]
  push_cast at c ⊢
  exact c
 have Bo9:let x:=SV A B r
        1000*x 1+1317*(x 4+x 5)<=322680000+1145*x 6:=by
  have c:=Int.cast_le (R:=ℚ).mpr Rl
  simp only[SV]
  push_cast at c ⊢
  exact c
 have finish:=CLh.settle rows hz D10 Bo9 AIb AiF
 obtain ⟨j,J,e,_,Jn,en,_,lB,Zm,df⟩:=A.M4y B input.bn input.width
 rcases T60.LFa data input j J e Jn en lB Zm df with AAO | ⟨j4,f,hf⟩
 .exact Or.inl (finish (AAO.resolve_right nb))
 .rcases LL data input j j4 J e Jn en df lB Zm f hf with cor | h
  .exact Or.inr cor
  .exact (nb h).elim
end
section
set_option maxHeartbeats 2000000
theorem Ri4 (input:AaX A r) (zero:A.Akq B=0)
  (Ac6:1000*((D.Mg:ℤ)-5242874)+1300*(2*(D.n0:ℤ)+(D.n1:ℤ))<=318958000+1197*(D.n3:ℤ))
  (Rl:1000*((D.Mg:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ))<=322680000+1145*(D.n3:ℤ))
  (no:¬C5x (SV A B r)
   ((uby.Px (D.gj 2)).natDegree:ℚ)):
  Baz (SV A B r) ((uby.Px (D.gj 2)).natDegree:ℚ):=by
 obtain ⟨data⟩:=A.u4y B input.p0 input.bn r input.p2 input.q2 input.r2
  input.Tn zero input.norm input.width
 have rows:=u7r data input
 have hz:=G3z (A:=A) (B:=B) (r:=r)
 have D10:let x:=SV A B r
        1000*x 1+1300*(2*x 4+x 5)<=318958000+1197*x 6:=by
  have c:=Int.cast_le (R:=ℚ).mpr Ac6
  simp only[SV]
  push_cast at c ⊢
  exact c
 have Bo9:let x:=SV A B r
        1000*x 1+1317*(x 4+x 5)<=322680000+1145*x 6:=by
  have c:=Int.cast_le (R:=ℚ).mpr Rl
  simp only[SV]
  push_cast at c ⊢
  exact c
 exact ⟨rows,hz,D10,Bo9,
  lt_of_not_ge (fun h=>no (Or.inr (Or.inr h))),lt_of_not_ge (fun h=>no (Or.inr (Or.inl h))),
  lt_of_not_ge (fun h=>no (Or.inl h))⟩
theorem Rqy [ProximityPrize.SubmissionBinaryLower.ucl.CLh] (input:AaX A r) (zero:A.Akq B=0) (nb:¬T60.uoJ A B r)
  (Ac6:1000*((D.Mg:ℤ)-5242874)+1300*(2*(D.n0:ℤ)+(D.n1:ℤ))<=318958000+1197*(D.n3:ℤ))
  (Rl:1000*((D.Mg:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ))<=322680000+1145*(D.n3:ℤ))
  (AIb:AMn (SV A B r) ((uby.Px (D.gj 2)).natDegree:ℚ))
  (AiF:uqt (SV A B r) ((uby.Px (D.gj 2)).natDegree:ℚ))
  (no:¬C5x (SV A B r)
   ((uby.Px (D.gj 2)).natDegree:ℚ)):
  EXy (SV A B r) ((uby.Px (D.gj 2)).natDegree:ℚ):=by
 have cor:=(S2N input zero nb Ac6 Rl AIb AiF).resolve_left no
 obtain ⟨data⟩:=A.u4y B input.p0 input.bn r input.p2 input.q2 input.r2
  input.Tn zero input.norm input.width
 have rows:=u7r data input
 have hz:=G3z (A:=A) (B:=B) (r:=r)
 have D10:let x:=SV A B r
        1000*x 1+1300*(2*x 4+x 5)<=318958000+1197*x 6:=by
  have c:=Int.cast_le (R:=ℚ).mpr Ac6
  simp only[SV]
  push_cast at c ⊢
  exact c
 have Bo9:let x:=SV A B r
        1000*x 1+1317*(x 4+x 5)<=322680000+1145*x 6:=by
  have c:=Int.cast_le (R:=ℚ).mpr Rl
  simp only[SV]
  push_cast at c ⊢
  exact c
 exact ⟨rows,hz,D10,Bo9,cor,
  lt_of_not_ge (fun h=>no (Or.inr (Or.inr h))),lt_of_not_ge (fun h=>no (Or.inr (Or.inl h))),
  lt_of_not_ge (fun h=>no (Or.inl h))⟩
