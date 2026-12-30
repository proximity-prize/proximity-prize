import ProximityPrize.SubmissionBinaryLower.WallMass12869
import ProximityPrize.SubmissionBinaryLower.TLongCaps68
import ProximityPrize.SubmissionBinaryLower.WallLaw67
import ProximityPrize.SubmissionBinaryLower.WallMass12868
set_option Elab.async false
set_option linter.all false
section
set_option maxHeartbeats 3500000
namespace ProximityPrize.SubmissionBinaryLower.ube
variable {K r w e v i a H G L c:ℤ}
theorem IaR.first (q:IaR K r w e v i a H G)
  (h0:G=0 ->w<=r+i/\(i=1 ->e=0))
  (EZs:0<G ->r<w ->(w<=2*r+i-4*v/\w-3*i<=2*K) \/
    (i=1/\w=r+1/\K= -1/\r<=1)):
  0<=K+r-2*e-w+2*v+2*i:=by
 rcases q with ⟨hH,ha,hi,hv,he,hr,hp,hK,BQq,hv1,hm,hG⟩
 rcases hG with hz|hn
 .obtain ⟨hw,hie⟩:=h0 hz.symm
  by_cases h1:e=1<;>omega
 .by_cases hw:w<=r
  .by_cases h1:e=1<;>by_cases h2:i=1<;>omega
  .rcases EZs (by omega) (by omega) with ⟨hw1,hw2⟩|KG
   .by_cases h1:e=1<;>by_cases h2:i=1<;>omega
   .omega
end ProximityPrize.SubmissionBinaryLower.ube
end
section
namespace ProximityPrize.SubmissionBinaryLower.ube
open Polynomial ubl ubY ucB ubQ
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
section
set_option maxHeartbeats 3500000
private lemma K2 {kind:ZR} {n:lI}
  (pr:AIk kind n) (H b:ℤ) (hH:16<=H) (hdiv:16∣H)
  (hg:H∣n.Np) (hz:H∣n.kU):
  let r:=2*n.Xq+n.RE
  let w:=n.Np-n.W4
  let K:=n.tE
  H*b=4*(n.kU+K-r+w) ->
  IaR K r w n.RE kind.threeCredit kind.lowAllowance n.leading H n.Np:=by
 intro r w K hb
 obtain ⟨DQW,_,hK,BQq,_,_,hi,hv,hv1,_⟩:=uod pr
 have he:=pr.A7M
 have K3:kind.threeCredit+kind.lowAllowance<=1:=by
  rcases hv with h|h
  .omega
  .have:=(hv1 h).1
   omega
 have hn:=pr.Awx
 have hg':0=n.Np\/H<=n.Np:=by
  rcases eq_or_lt_of_le hn with h|h
  .exact Or.inl h
  .exact Or.inr (Int.le_of_dvd h hg)
 have hr:0<=r:=by
  by_cases h:n.Np=0
  .exact (ul6 pr h).2.1
  have hp:0<n.Np:=by omega
  by_cases hc:n.Np<=n.ABa
  .have hh:=(unb pr hp hc).2.1
   omega
  .exact (ukb pr hp (by omega)).2.2.1
 have hm:4∣K-r+w:=by
  obtain ⟨qH,hqH⟩:=hdiv
  obtain ⟨qz,hqz⟩:=hz
  have hh:H*b=4*(H*qz+K-r+w):=by rw[<-hqz];exact hb
  rw[hqH] at hh
  refine ⟨qH*(b-4*qz),?_⟩
  linarith only[hh]
 exact ⟨hH,pr.BL8,by omega,by omega,by omega,hr,by unfold r;omega,hK,BQq,
  fun h=>⟨(hv1 h).2.2.1,(hv1 h).2.1,(hv1 h).2.2.2.1⟩,hm,hg'⟩
theorem SOz {kind:ZR} {n:lI}
  (pr:AIk kind n)
  (j:ℕ) (hj:4<=j) (b:ℤ):
  let H:ℤ:=((2^j:ℕ):ℤ)
  let r:=2*n.Xq+n.RE
  let w:=n.Np-n.W4
  let G:=n.Np
  let K:=n.tE
  H∣G->H∣n.kU ->
  H*b=4*(n.kU+K-r+w) ->
  0<=K+r-2*n.RE-w+2*kind.threeCredit+2*kind.lowAllowance:=by
 intro H r w G K hg hz hb
 obtain ⟨hH,hd,_,_⟩:=BhO j hj
 have q:=K2 pr H b hH hd hg hz hb
 apply q.first
 .intro h
  obtain ⟨_,_,hi,hw,_,_⟩:=ul6 pr h
  exact ⟨hw,hi⟩
 .intro hp hw
  have:=q.hG
  obtain ⟨_,_,_,_,EZs⟩:=uwK pr (by omega) hw
  rcases EZs with h|h
  .exact Or.inl ⟨h.2.2.1,h.2.2.2.1⟩
  .exact Or.inr ⟨h.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩
end
section
set_option maxHeartbeats 800000
set_option maxRecDepth 4000
def G1T (AEy lU AE7 AEq mY AHD ADw:ℚ):Prop:=
 524288+lU+2*mY<=AE7/2+AEq+AEy+2*ADw+2*AHD
def u9w (AEy lU AE7 AEq mY AHD ADw:ℚ):Prop:=
 IAB AEy lU AE7 AEq mY AHD ADw/\
 524288+lU+2*mY<=AE7/2+AEq+AEy+2*ADw+2*AHD
section GlobalBridge
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
private lemma nzK (f:K[X]) (h:f≠0):KT f≠0:=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h
variable {D:Mt} {s:Ra D} {p q r:K[X]} {R T:E}
variable {A:Ym s p q R T}
variable {B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q}
attribute [local irreducible] LY
theorem Jpp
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
  G1T AEy lU AE7 AEq mY AHD ADw:=by
 let H:ℤ:=((2^j:ℕ):ℤ)
 have lift (w:E) (wn:w≠0):ext w≠0:=(_root_.map_ne_zero ext).mpr wn
 have Dn:=lift _ data.ASI
 have Vn:=lift _ data.terminalV_ne
 have Sn:=lift _ data.S_ne
 have Yn:=lift _ (A.ulL B)
 have zn:(ext (KT e))^(2^(j-2))≠0:=pow_ne_zero _ (lift _ (nzK _ en))
 have cn:AeR≠0:=fun z=>mul_ne_zero (mul_ne_zero Vn Sn) Yn
  (by rw[<-BFC,z,zero_pow (by decide)])
 have FIC:upA A B j e AeR≠0:=div_ne_zero (mul_ne_zero zn (mul_ne_zero Dn Vn)) cn
 have rn:root≠0:=fun hz=>FIC (by rw[BG0,hz,zero_pow (by positivity)])
 let gV:=ext (KT (A.WT B))
 let rV:=ext R
 let kV:=ext A.AY2
 let dV:=ext (A.AZE B)
 let yV:=ext (A.AHp B)
 let ON:Finset L:=
  ((AAa gV ∪ AAa rV) ∪ (AAa kV ∪ AAa dV)) ∪
  (AAa yV ∪ uil D)
 have BYw:AAa gV ⊆ ON:=by intro x hx;simp[ON,hx]
 have Bfc:AAa rV ⊆ ON:=by intro x hx;simp[ON,hx]
 have Bfb:AAa kV ⊆ ON:=by intro x hx;simp[ON,hx]
 have Bfa:AAa dV ⊆ ON:=by intro x hx;simp[ON,hx]
 have Bfd:AAa yV ⊆ ON:=by intro x hx;simp[ON,hx]
 have DaY:uil D ⊆ ON:=by intro x hx;simp[ON,hx]
 have BXJ:∀ x∈ON,
   0<=ord x kV+(2*ord x dV+ord x yV)-2*ord x yV -
    (ord x gV-ord x rV)+2*udQ D x+2*oM D x:=by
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
  have BYz:=u1K data j level e en Zm AeR root BFC BG0 rn x m pr
  apply SOz pr j level (ord x root) AQT Ab2 BYz
 have ACa:=Finset.sum_le_sum BXJ
 simp only[Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,
  yA gV ON BYw,yA rV ON Bfc,
  yA kV ON Bfb,yA dV ON Bfa,
  yA yV ON Bfd,Finset.sum_const_zero] at ACa
 have BmS:=uo9 D Kw ON DaY
 have CiY:=umP D ON
 obtain ⟨hdG,hdK,hdY,hdR,hdD⟩:=utx data bn qn q2 width
 have FRe:
   2*(524288+(B.den.natDegree:ℤ)+2*((ACN (C A.eta) B.num B.den).natDegree:ℤ))<=
    Mb (udG p q r)+
    2*(Mb A.P+Mb B.next+((ACN (C A.eta) B.num B.den).natDegree:ℤ))+
    2*Mb R+4*(D.n3:ℤ)+4*((D.n0+D.n1:ℕ):ℤ):=by
  rw[BmS,hdG,hdY,hdR] at ACa
  linarith only[ACa,CiY,hdK,hdD]
 have hQ:=Int.cast_le (R:=ℚ).mpr FRe
 push_cast at hQ
 dsimp only[G1T]
 push_cast
 linarith only[hQ]
theorem MsE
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
  (hdr:Ou root≠0)
  (hRn:Axb (J.map jK) (e.map jK) (ratModel root).num (ratModel root).denom≠0):
  let AEy:ℚ:=Mb R
  let lU:ℚ:=(B.den.natDegree:ℤ)
  let AE7:ℚ:=Mb (udG p q r)
  let mY:ℚ:=((ACN (C A.eta) B.num B.den).natDegree:ℤ)
  let AEq:ℚ:=(Mb A.P:ℚ)+(Mb B.next:ℚ)+mY
  let AHD:ℚ:=((D.n0+D.n1:ℕ):ℤ)
  let ADw:ℚ:=(D.n3:ℤ)
  u9w AEy lU AE7 AEq mY AHD ADw:=by
 let H:ℤ:=((2^j:ℕ):ℤ)
 refine ⟨STF data p0 bn qn p2 q2 r2 Tn norm
  width Kw ADn j level J e Jn en df lB Zm AeR root BFC BG0 hdr hRn,?_⟩
 exact Jpp data p0 bn qn p2 q2 r2 Tn norm
  width Kw ADn j level J e Jn en df lB Zm AeR root BFC BG0
end GlobalBridge
end
end ProximityPrize.SubmissionBinaryLower.ube
