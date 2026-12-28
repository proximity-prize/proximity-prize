import ProximityPrize.SubmissionBinaryLower.GateRows75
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
def u9y (degR zDen degK degU degY nLow nThree:ℚ):Prop:=
 40*524288-40*degR+28*zDen<=
  12*degK+50*degU-15*degY+72*nLow-120*nThree
theorem zq6 {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (pr:TerminalPointRows kind n)
  (j:ℕ) (hj:4<=j)
  (b c:ℤ):
  let H:ℤ:=((2^j:ℕ):ℤ)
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
  b % 2=0 →
  60*v-36*δ<=12*K+25*r-20*w-9*e+6*c:=by
 intro H r w δ v G K e hGdiv hzdiv hc hb_eq hb_ev
 obtain ⟨am,aU,bB,_⟩:=YRf j hj
 obtain ⟨al,aK,ba⟩:=unj H G c am pr.second_numerator_nonneg hGdiv hc
 obtain ⟨aV,hθ0,hK_lo,hshift,av,ao,hδ01,aG,hv1,hGpos_δ1⟩:=uod pr
 have aF:e=0\/e=1:=pr.second_source_simple
 have aC:0<=e:=by rcases aF with h' | h'<;>linarith only[h']
 have ak:e<=1:=by rcases aF with h' | h'<;>linarith only[h']
 have aW:0<=n.leading:=pr.leading_nonneg
 have hδ_ge0:0<=δ:=by rcases hδ01 with h' | h'<;>linarith only[h']
 have hδ_le1:δ<=1:=by rcases hδ01 with h' | h'<;>linarith only[h']
 have aM: -δ<=r:=by
  have ho:=pr.uiX;have hC:=pr.cross_polynomial_nonneg
  linarith only[aV,ho,hC]
 rcases aK with hG0|hG_pos_cases
 ·
  obtain ⟨ho0,aR,hδ1_e0,aI,_,aZ⟩:=ul6 pr hG0
  rcases aG with hv0|hv1'
  ·rcases hδ01 with hδ0|hδ1
   ·rcases aF with aL|ao'
    ·linarith only[al,hshift,aI,aR,hv0,hδ0,aL]
    ·have aH:=ao hδ0 ao'
     have hθ1:1<=n.wronskianOrder:=by
      have:=pr.wronskian;have:=pr.first_numerator_nonneg
      have:=pr.second_factor;omega
     by_cases h2w:2*w>r
     ·have aT:=av (by linarith only[h2w,hδ0])
      linarith only[al,aT,aI,aH,hθ1,hv0,hδ0,ao']
     ·linarith only[al,hshift,h2w,aH,hv0,hδ0,ao']
   ·have aL:=hδ1_e0 hδ1
    linarith only[al,hshift,aI,aR,hv0,hδ1,aL]
  ·obtain ⟨hδ0,_,aw,_,_⟩:=hv1 hv1'
   obtain ⟨aQ,aX,_⟩:=aZ hv1'
   linarith only[al,aw,aQ,aX,hv1',hδ0,ak]
 ·
  have aB:0<G:=by rcases hG_pos_cases with h' | h'<;>linarith only[h',am]
  have aS:n.secondDenominator=0:=by rcases pr.coprime_second with h' | h'<;>omega
  by_cases hwr:w<=r
  ·
   rcases aG with hv0|hv1'
   ·rcases hδ01 with hδ0|hδ1
    ·rcases aF with aL|ao'
     ·linarith only[al,hshift,hwr,aM,hv0,hδ0,aL]
     ·have aH:=ao hδ0 ao'
      have hθ1:1<=n.wronskianOrder:=by
       have:=pr.wronskian;have:=pr.first_numerator_nonneg
       have:=pr.uiX;have:=pr.second_factor;omega
      by_cases h2w:2*w>r
      ·have aT:=av (by linarith only[h2w,hδ0])
       linarith only[al,aT,hwr,aH,hθ1,hv0,hδ0,ao']
      ·linarith only[al,hshift,h2w,aH,hv0,hδ0,ao']
    ·linarith only[al,hshift,hwr,aM,hv0,hδ1,ak]
   ·obtain ⟨hδ0,_,aw,_,_⟩:=hv1 hv1'
    have aQ:2<=r:=by
     by_cases hC:n.crossPolynomial<G
     ·exact (ukb pr aB hC).2.2.2.2 hv1'
     ·push Not at hC
      have bl:=(unb pr aB hC).2.1
      rcases hG_pos_cases with h' | h'<;>linarith only[bl,h',am,hδ0]
    have aD:2<=b\/b<=0:=by omega
    rcases aD with hb2|hb0
    ·have bt:2*H<=H*b:=by nlinarith only[hb2,am]
     have b9:8<=K-r+w:=by linarith only[bt,hb_eq,aS,am]
     linarith only[al,b9,hwr,aQ,hv1',hδ0,ak]
    ·have bu:H*b<=0:=by nlinarith only[hb0,am]
     have be:K-r+w<=0:=by linarith only[bu,hb_eq,aS]
     linarith only[al,be,aw,aQ,hv1',hδ0,ak]
  ·
   push Not at hwr
   have hG16:16<=G:=by rcases hG_pos_cases with h' | h'<;>linarith only[h',am]
   obtain ⟨hC,huC,hθr,aR,aq⟩:=uwK pr (by omega) hwr
   rcases aq with ⟨hw_eq,hm_eq,hw_2r,h2K,h5w,h2K_odd⟩ |
     ⟨hδ1,hv0,hw_r1,hK_m1,hr_le1,_,_⟩
   ·rcases hG_pos_cases with hGH|hG2H
    ·have aJ:b<=4\/6<=b:=by omega
     rcases aJ with hb4|hb6
     ·have aY:4*K=H*b+8*r-8*H-4*n.leading:=by
       linarith only[hb_eq,aS,hw_eq,hGH]
      have bo:H*b<=4*H:=by nlinarith only[hb4,am]
      have aP:8*H+6*n.leading-6*δ<=10*r:=by
       linarith only[aY,h2K,hw_eq,hGH,bo]
      rcases aG with hv0|hv1'
      ·linarith only[hGH,am,al,hw_eq,h2K,aP,aW,hv0,hδ_ge0,hδ_le1,ak]
      ·have ⟨hδ0,ha1,aw,_,_⟩:=hv1 hv1'
       linarith only[hGH,am,al,hw_eq,aw,aP,ha1,hv1',hδ0,ak]
     ·have bj:6*H+4*r-4*w<=4*K:=by
       have bm:6*H<=H*b:=by nlinarith only[hb6,am]
       linarith only[bm,hb_eq,aS]
      let t:=3*r-2*H
      have b7:n.leading-δ+4*v<=t:=by
       dsimp only[t];linarith only[hw_2r,hw_eq,hGH]
      have bq:5*n.leading<=3*t-2*e+5*δ+2:=by
       dsimp only[t];linarith only[h5w,hw_eq,hGH]
      have ht_ne0:t % 3≠0:=YRQ r H bB
      have ap:23*t-32*n.leading-9*e<=12*K+25*r-20*w-9*e:=by
       dsimp only[t];linarith only[bj,hw_eq,hGH]
      rcases aG with hv0|hv1'
      ·rcases hδ01 with hδ0|hδ1
       ·by_cases ht4:4<=t
        ·linarith only[al,ap,bq,ht4,hv0,hδ0,aC,ak]
        ·have bf:t=1\/t=2:=by omega
         rcases bf with ht1|ht2
         ·rcases aF with aL|ao'
          ·have hrev:r % 2=0:=by dsimp only[r];omega
           have hHev:H % 2=0:=by obtain ⟨q,hq⟩:=aU;omega
           have:(3*r-2*H) % 2=0:=by omega
           have:t % 2=0:=this
           omega
          ·have aO:n.leading=0:=by omega
           linarith only[al,ap,ht1,aO,hv0,hδ0,ao']
         ·have aA:n.leading<=1:=by omega
          linarith only[al,ap,ht2,aA,hv0,hδ0,ak]
       ·have ao':=hGpos_δ1 aB hδ1
        by_cases ht2:2<=t
        ·linarith only[al,ap,bq,ht2,hv0,hδ1,ao']
        ·have aN:t = -1\/t=1:=by omega
         rcases aN with htm1|ht1
         ·have aO:n.leading=0:=by omega
          linarith only[al,ap,htm1,aO,hv0,hδ1,ao']
         ·have aA:n.leading<=1:=by omega
          linarith only[al,ap,ht1,aA,hv0,hδ1,ao']
      ·have ⟨hδ0,ha1,_,_,_⟩:=hv1 hv1'
       linarith only[al,ap,b7,ha1,hv1',hδ0,ak]
    ·have ⟨hc23,_⟩:=ba hG2H
     rcases aG with hv0|hv1'
     ·linarith only[hG2H,am,hc23,hw_eq,aW,h2K,hw_2r,h5w,hv0,hδ_ge0,aC,ak]
     ·have ⟨hδ0,_,aw,_,_⟩:=hv1 hv1'
      linarith only[hG2H,am,hc23,hw_eq,aW,aw,hw_2r,h5w,hv1',hδ0,aC,ak]
   ·
    have ao':=hGpos_δ1 aB hδ1
    have aH:r=1:=by dsimp only[r] at aR hr_le1 ⊢;omega
    linarith only[al,hδ1,hv0,hw_r1,hK_m1,aH,ao']
section GlobalBridgeCuts
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
private lemma a7 (f:K[X]) (h:f≠0):planeMap f≠0:=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
theorem kXr
  (data:A.TerminalData B r) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Tn:T≠0) (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<525067)
  (cap: ∀ i,D.k i<=3)
  (primitive: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0\/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (j:ℕ) (level:4<=j) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
  (C₄ root:EL) (cPow:C₄^4=ext (A.terminalV B)*ext data.S*ext (A.terminalY B))
  (ratioPow:upA A B j e C₄=root^(2^(j-4)))
  (aM:xmE root=0):
  let degR:ℚ:=xdc R
  let zDen:ℚ:=(B.den.natDegree:ℤ)
  let degK:ℚ:=xdc (udG p q r)
  let degY:ℚ:=((k3t (C A.eta) B.num B.den).natDegree:ℤ)
  let degU:ℚ:=(xdc A.P:ℚ)+(xdc B.next:ℚ)+degY
  let nLow:ℚ:=((D.n0+D.n1:ℕ):ℤ)
  let nThree:ℚ:=(D.n3:ℤ)
  u9y degR zDen degK degU degY nLow nThree:=by
 let H:ℤ:=((2^j:ℕ):ℤ)
 have lift (w:E) (wn:w≠0):ext w≠0:=(_root_.map_ne_zero ext).mpr wn
 have Dn:=lift _ data.den_ne
 have Vn:=lift _ data.terminalV_ne
 have Sn:=lift _ data.S_ne
 have Yn:=lift _ (A.ulL B)
 have zn:(ext (planeMap e))^(2^(j-2))≠0:=pow_ne_zero _ (lift _ (a7 _ en))
 have cn:C₄≠0:=fun z=> mul_ne_zero (mul_ne_zero Vn Sn) Yn
  (by rw[← cPow,z,zero_pow (by decide)])
 have ratioN:upA A B j e C₄≠0:=div_ne_zero (mul_ne_zero zn (mul_ne_zero Dn Vn)) cn
 have rn:root≠0:=fun hz=> ratioN (by rw[ratioPow,hz,zero_pow (by positivity)])
 have al: ∀ x:L,ord x root % 2=0:=
  (utr root rn).2.2.2.2.2.1 aM
 let gV:=ext (planeMap (A.secondG B))
 let rV:=ext R
 let kV:=ext A.terminalK
 let dV:=ext (A.terminalD B)
 let yV:=ext (A.terminalY B)
 let sites:Finset L:=
  ((YKJ gV ∪ YKJ rV) ∪ (YKJ kV ∪ YKJ dV)) ∪
  (YKJ yV ∪ uil D)
 have aF:YKJ gV ⊆ sites:=by intro x hx;simp[sites,hx]
 have aC:YKJ rV ⊆ sites:=by intro x hx;simp[sites,hx]
 have aA:YKJ kV ⊆ sites:=by intro x hx;simp[sites,hx]
 have aB:YKJ dV ⊆ sites:=by intro x hx;simp[sites,hx]
 have aH:YKJ yV ⊆ sites:=by intro x hx;simp[sites,hx]
 have av:uil D ⊆ sites:=by intro x hx;simp[sites,hx]
 have aD: ∀ x∈sites,
   60*udQ D x-36*ucY D x<=
    12*ord x kV+25*(2*ord x dV+ord x yV) -
    20*(ord x gV-ord x rV)-9*ord x yV +
    6*uf0 j J x:=by
  intro x _
  obtain ⟨kind,atSite⟩:=ujT D cap x
  obtain ⟨m,pr⟩:=data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite
  obtain ⟨_,hδ_eq,aJ⟩:=atSite.site_values
  rw[hδ_eq,aJ]
  have ak:=uk9 j J Jn x
  have ao:=uk9 j e en x
  dsimp only at ak ao
  rw[← gPow] at ak
  rw[← dPow] at ao
  have am:H∣(data.pointNumbers x m).secondNumerator:=
   Int.dvd_iff_emod_eq_zero.mpr ak.2.1
  have aL:H∣(data.pointNumbers x m).secondDenominator:=
   Int.dvd_iff_emod_eq_zero.mpr ao.2.1
  have aK:uf0 j J x =
    (data.pointNumbers x m).secondNumerator-H*((data.pointNumbers x m).secondNumerator/H % 2):=by
   change uf0 j J x =
    ord x (ext (planeMap (A.secondG B)))-H*(ord x (ext (planeMap (A.secondG B)))/H % 2)
   have am':((2^j:ℕ):ℤ)∣ord x (ext (planeMap (A.secondG B))):=am
   dsimp only[H]
   rw[ak.2.2.1,mul_sub,Int.mul_ediv_cancel' am']
  have aI:=u1K data j level e en dPow C₄ root cPow ratioPow rn x m pr
  exact zq6 pr j level (ord x root) (uf0 j J x)
   am aL aK aI (al x)
 have aq:=Finset.sum_le_sum aD
 simp only[Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
  ucW gV sites aF,ucW rV sites aC,
  ucW kV sites aA,ucW dV sites aB,
  ucW yV sites aH] at aq
 have aw:=uo9 D cap sites av
 have ap:=umP D sites
 have aG:=u09 A B j J e Jn en df gPow dPow sites
 obtain ⟨aS,aQ,aR,aP,aO⟩:=utx data bn qn q2 width
 have aN:
   40*524288-40*xdc R+28*(B.den.natDegree:ℤ)<=
    12*xdc (udG p q r) +
    50*(xdc A.P+xdc B.next+((k3t (C A.eta) B.num B.den).natDegree:ℤ)) -
    15*((k3t (C A.eta) B.num B.den).natDegree:ℤ) +
    72*((D.n0+D.n1:ℕ):ℤ)-120*(D.n3:ℤ):=by
  rw[aw,aS,aR,aP] at aq
  linarith only[aq,ap,aG,aQ,aO]
 have hQ:=Int.cast_le (R:=ℚ).mpr aN
 push_cast at hQ
 unfold u9y
 push_cast
 linarith only[hQ]
theorem zq7
  (data:A.TerminalData B r) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Tn:T≠0) (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<525067)
  (cap: ∀ i,D.k i<=3)
  (primitive: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0\/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (j:ℕ) (level:4<=j) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
  (C₄ root:EL) (cPow:C₄^4=ext (A.terminalV B)*ext data.S*ext (A.terminalY B))
  (ratioPow:upA A B j e C₄=root^(2^(j-4))):
  let degR:ℚ:=xdc R
  let zDen:ℚ:=(B.den.natDegree:ℤ)
  let degK:ℚ:=xdc (udG p q r)
  let degY:ℚ:=((k3t (C A.eta) B.num B.den).natDegree:ℤ)
  let degU:ℚ:=(xdc A.P:ℚ)+(xdc B.next:ℚ)+degY
  let nLow:ℚ:=((D.n0+D.n1:ℕ):ℤ)
  let nThree:ℚ:=(D.n3:ℤ)
  u9w degR zDen degK degU degY nLow nThree\/
  (xmE root≠0/\YRr (J.map jK) (e.map jK)
   (ratModel root).num (ratModel root).denom=0)\/
  (u9x degR zDen degK degU degY nLow nThree ((D.n1:ℤ):ℚ)/\
   u9y degR zDen degK degU degY nLow nThree/\
   K1S degR zDen degK degU degY nLow nThree/\xmE root=0):=by
 by_cases hdr:xmE root=0
 ·exact Or.inr (Or.inr ⟨
   VU5 data p0 bn qn p2 q2 r2 Tn norm
    width cap primitive j level J e Jn en df gPow dPow C₄ root cPow ratioPow hdr,
   kXr data p0 bn qn p2 q2 r2 Tn norm
    width cap primitive j level J e Jn en df gPow dPow C₄ root cPow ratioPow hdr,
   K1U data p0 bn qn p2 q2 r2 Tn norm
    width cap primitive j level J e Jn en df gPow dPow C₄ root cPow ratioPow,hdr⟩)
 ·by_cases hR:YRr (J.map jK) (e.map jK) (ratModel root).num (ratModel root).denom=0
  ·exact Or.inr (Or.inl ⟨hdr,hR⟩)
  ·exact Or.inl (K1W data p0 bn qn p2 q2 r2 Tn norm
    width cap primitive j level J e Jn en df gPow dPow C₄ root cPow ratioPow hdr hR)
end GlobalBridgeCuts
def kXn (x:ℕ->ℚ):Prop:=
 u9w (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 6)
def kXs (x:ℕ->ℚ):Prop:=
 K1S (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 6)
def kXo (x:ℕ->ℚ):Prop:=
 u9x (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 6) (x 5)
def kXp (x:ℕ->ℚ):Prop:=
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
attribute [local irreducible] Ndom
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
private theorem a8 {D:ubN} {z:L} {k:TerminalSiteKind}
  (atSite:TerminalSiteAt D z k):
  k.u4o=YRz D z:=by
 have t:=atSite.site_values.2.2
 unfold YRz
 rw[t]
 cases atSite with
 | exterior n=>
  simp only[kGS _ _ n]
  decide
 | high j jj eq _=>
  simp only[kGP _ _ _ jj,eq,show (2:ℕ)≠0 by decide,show (2:ℕ)≠1 by decide,ite_false]
  decide
 | exception j jj ex=>
  simp only[kGP _ _ _ jj,ex.1,show (2:ℕ)≠0 by decide,show (2:ℕ)≠1 by decide,ite_false]
  decide
 | three j jj eq=>
  simp only[kGP _ _ _ jj,eq,show (3:ℕ)≠0 by decide,show (3:ℕ)≠1 by decide,ite_false]
  decide
 | one j jj eq=>
  simp only[kGP _ _ _ jj,eq,show (1:ℕ)≠0 by decide,ite_true,ite_false]
  decide
 | zero j jj eq=>
  simp only[kGP _ _ _ jj,eq,show (0:ℕ)≠1 by decide,ite_true,ite_false]
  decide
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
private theorem a9:
  4*(B.den.natDegree:ℚ)+(xdc (A.terminalY B):ℚ) =
   yR2 A B r 15+2*yR2 A B r 18-4*yR2 A B r 19:=by
 rw[uqq (A:=A) (B:=B) (r:=r)]
 have src:=umx (A:=A) (B:=B) (r:=r)
 have h:(xdc (A.terminalY B):ℚ)=xKB (yR2 A B r):=by
  rw[NativeAlphaData.terminalY,spatialDegree_algebraMap]
  exact_mod_cast src
 rw[h,xKB]
 ring
private theorem ab (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (j:ℕ) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j)) (places:Finset L):
  4*(∑ x∈places,uf0 j J x)<=
   4*(B.den.natDegree:ℤ)+xdc (A.terminalY B):=by
 rw[NativeAlphaData.terminalY,spatialDegree_algebraMap]
 exact u09 A B j J e Jn en df gPow dPow places
private theorem ai
  (data:A.TerminalData B r) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Tn:T≠0) (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<525067)
  (cap: ∀ i,D.k i<=3)
  (primitive: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0\/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (j:ℕ) (level:4<=j) (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
  (C₄ root:G) (cPow:C₄^4=ext (A.terminalV B)*ext data.S*ext (A.terminalY B))
  (ratioPow:upA A B j e C₄=root^(2^(j-4))) (x:L):
  let μ:=ord x (ext (planeMap J))
  11*(ord x (ext (planeMap (A.secondG B)))-ord x (ext R))<=
   3*ord x (ext (udG p q r))+
   30*ord x (ext (A.terminalD B))+6*ord x (ext (A.terminalY B))+
   3*((2^j:ℕ):ℤ)*(μ-μ%2)+YRz D x:=by
 let ratio:=upA A B j e C₄
 let d:=ext (A.terminalD B)
 let v:=ext (A.terminalV B)
 let S:=ext data.S
 let y:=ext (A.terminalY B)
 let zd:=ext (planeMap B.den)
 let z:=(ext (planeMap e))^(2^(j-2))
 have nz₀ (f:E) (h:f≠0):ext f≠0:=(_root_.map_ne_zero ext).mpr h
 have dn:=nz₀ _ data.den_ne
 have vn:=nz₀ _ data.terminalV_ne
 have sn:=nz₀ _ data.S_ne
 have yn:=nz₀ _ (A.ulL B)
 have zn:z≠0:=pow_ne_zero _ (nz₀ _ (plane_ne en))
 have cn:C₄≠0:=fun z=> mul_ne_zero (mul_ne_zero vn sn) yn
  (by rw[←cPow,z,zero_pow (by decide)])
 have ratioN:ratio≠0:=div_ne_zero (mul_ne_zero zn (mul_ne_zero dn vn)) cn
 have rn:root≠0:=fun e=> ratioN (by unfold ratio;rw[ratioPow,e,zero_pow (by positivity)])
 have pow:(2:ℕ)^(j-2)*4=2^j:=by
  rw[←show (2:ℕ)^2=4 by decide,←pow_add,Nat.sub_add_cancel ((by decide:2<=4).trans level)]
 have zEq:z^4=zd:=by unfold z zd;rw[←pow_mul,pow,dPow,map_pow,map_pow]
 have ordR:=Kac x d v S y zd z C₄ dn vn sn yn zn cn zEq cPow
 have ordBase:ord x ratio=((2^(j-4):ℕ):ℤ)*ord x root:=by
  unfold ratio
  rw[ratioPow,ord_pow x rn]
 have gap:=kNb j level (ord x ratio) (ord x root) ordBase
 obtain ⟨kind,atSite⟩:=ujT D cap x
 obtain ⟨m,pr⟩:=data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite
 dsimp only
 rw[←a8 atSite]
 have nativeCharge:=uk9 j J Jn x
 dsimp only at nativeCharge
 rw[←gPow] at nativeCharge
 have hH:(16:ℤ)<=((2^j:ℕ):ℤ):=by
  have base:16<=(2^j:ℕ):=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) level
  exact_mod_cast base
 have h:=pr.uCV3 (ord x ratio) ((2^j:ℕ):ℤ) (uf0 j J x)
  hH ordR nativeCharge.2.2.2.1 nativeCharge.2.2.2.2.1 nativeCharge.2.2.2.2.2.1
  nativeCharge.2.2.2.2.2.2 gap
 have charge:3*uf0 j J x=3*((2^j:ℕ):ℤ)*
   (ord x (ext (planeMap J))-ord x (ext (planeMap J))%2):=by
  unfold uf0
  rw[ucj]
  ring
 rwa [charge] at h
theorem kXt
  (data:A.TerminalData B r) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Tn:T≠0) (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<525067)
  (cap: ∀ i,D.k i<=3)
  (primitive: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0\/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (j:ℕ) (level:4<=j) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
  (C₄ root:G) (cPow:C₄^4=ext (A.terminalV B)*ext data.S*ext (A.terminalY B))
  (ratioPow:upA A B j e C₄=root^(2^(j-4))):
  let x:=yR2 A B r
  44*(524288-x 14)+16*x 18-22*x 19<=
   12*x 10+60*x 17+27*x 15+4*(-13*x 6+28*x 5+30*x 4):=by
 let g:=planeMap (A.secondG B)
 let kd:=udG p q r
 let v:=A.terminalD B
 let y:=A.terminalY B
 let places:=YKJ (ext g) ∪ (YKJ (ext R) ∪ (YKJ (ext kd) ∪
  (YKJ (ext v) ∪ (YKJ (ext y) ∪
  (uil D ∪ (uwH (fun i=> D.k i=1) ∪ uwH (fun i=> D.k i=0)))))))
 have hg:YKJ (ext g) ⊆ places:=Finset.subset_union_left
 have hr:YKJ (ext R) ⊆ places:=Finset.subset_union_left.trans Finset.subset_union_right
 have hk:YKJ (ext kd) ⊆ places:=Finset.subset_union_left.trans
  (Finset.subset_union_right.trans Finset.subset_union_right)
 have hv:YKJ (ext v) ⊆ places:=Finset.subset_union_left.trans
  (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_right))
 have hy:YKJ (ext y) ⊆ places:=Finset.subset_union_left.trans
  (Finset.subset_union_right.trans (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_right)))
 have markSub:uil D ∪ (uwH (fun i=> D.k i=1) ∪
   uwH (fun i=> D.k i=0)) ⊆ places:=
  Finset.subset_union_right.trans (Finset.subset_union_right.trans (Finset.subset_union_right.trans
   (Finset.subset_union_right.trans Finset.subset_union_right)))
 have ht:=Finset.subset_union_left.trans markSub
 have ho:=Finset.subset_union_left.trans (Finset.subset_union_right.trans markSub)
 have hz:=Finset.subset_union_right.trans (Finset.subset_union_right.trans markSub)
 have rootMass:=ab A B j J e Jn en df gPow dPow places
 have marker:=YRR D cap places ht ho hz
 have hpt (x:L) (_:x∈places):
   11*(ord x (ext g)-ord x (ext R))<=
    3*ord x (ext kd)+30*ord x (ext v)+6*ord x (ext y) +
    3*uf0 j J x+YRz D x:=by
  have h:=ai data p0 bn qn p2 q2 r2 Tn norm width cap primitive
   j level J e Jn en gPow dPow C₄ root cPow ratioPow x
  have hc:3*uf0 j J x=3*((2^j:ℕ):ℤ) *
    (ord x (ext (planeMap J))-ord x (ext (planeMap J)) % 2):=by
   unfold uf0;rw[ucj];ring
  linarith only[h,hc]
 have ak:=Finset.sum_le_sum hpt
 simp only[Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
  ucW (ext g) places hg,ucW (ext R) places hr,
  ucW (ext kd) places hk,ucW (ext v) places hv,
  ucW (ext y) places hy,marker] at ak
 have gn:g≠0:=plane_ne data.secondG_ne
 have Rn:R≠0:=data.R_eq.symm ▸ mul_ne_zero (plane_ne data.secondG_ne) data.direction_ne
 rw[uec _ _ gn,uec _ _ Rn,uec _ _ data.det_ne,
  uec _ _ data.den_ne,uec _ _ (A.ulL B)] at ak
 have bnd:44*(xdc g-xdc R)<=
   12*xdc kd+120*xdc v+24*xdc y +
   3*(4*(B.den.natDegree:ℤ)+xdc y) +
   4*(-13*(D.n3:ℤ)+28*(D.n1:ℤ)+30*(D.n0:ℤ)):=by
  linarith only[ak,rootMass]
 have hb:=Int.cast_le (R:=ℚ).mpr bnd
 push_cast at hb
 have coords:=VTA data bn qn p0 q2 r2 width
 have hG:=coords.degree_G
 have V:=coords.degree_D
 have YD:=coords.degree_Y
 have M:=a9 (A:=A) (B:=B) (r:=r)
 dsimp only
 change (xdc g:ℚ)=_ at hG
 change (xdc v:ℚ)=_ at V
 change (xdc y:ℚ)=_ at YD
 have hR:yR2 A B r 14=(xdc R:ℚ):=rfl
 have hK:yR2 A B r 10=(xdc kd:ℚ):=rfl
 have am:yR2 A B r 4=(D.n0:ℚ):=rfl
 have ao:yR2 A B r 5=(D.n1:ℚ):=rfl
 have al:yR2 A B r 6=(D.n3:ℚ):=rfl
 linarith only[hb,hG,V,YD,M,hR,hK,am,ao,al]
end
section
open ube u50 BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1400000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
section
open ufC
private theorem aj (data:A.TerminalData B r) (input:NativeInputs A r)
  (j:ℕ) (j4:4<=j) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
  (f:EL) (hf:rho data=f^(2^(j-2))) :
  let x:=yR2 A B r
  url x\/T60.uoJ A B r:=by
 have native:=input
 obtain ⟨C₄,cp,rp⟩:=YKY data j j4 e dPow f hf
 obtain ⟨p0,bn,qn,p2,q2,r2,Tn,norm,width,cap,primitive⟩:=input
 have hw:=zq7 data p0 bn qn p2 q2 r2 Tn norm width
  cap primitive j j4 J e Jn en df gPow dPow C₄ f cp rp
 let x:=yR2 A B r
 dsimp only at hw
 push_cast at hw
 rw[uqq (A:=A) (B:=B) (r:=r),
  umx (A:=A) (B:=B) (r:=r),
  u5t (A:=A) (B:=B) (r:=r)] at hw
 change kXn x\/(xmE f≠0/\YRr (J.map (algebraMap K L)) (e.map (algebraMap K L)) (ratModel f).num (ratModel f).denom=0)\/(kXo x/\kXp x/\kXs x/\xmE f=0) at hw
 have qeq:x_B x-524288=(x 18-x 19)/2:=by unfold x_B;ring
 change url x\/T60.uoJ A B r
 rcases hw with hI|hII|⟨_,_,mass,_⟩
 ·left
  unfold kXn u9w at hI
  obtain ⟨_,cor⟩:=hI
  unfold url x_B x_C xKB
  linarith only[cor]
 ·right
  exact T60.Kcw data native j j4 J e Jn en df gPow dPow f hf hII.1 hII.2
 ·left
  exact mass
theorem zq8 [ProximityPrize.SubmissionBinaryLower.ucl.ExpenseProof69] (input:NativeInputs A r) (zero:A.secondPhi B=0) (nb:¬T60.uoJ A B r)
  (short39:1000*((D.W_F:ℤ)-5242874)+1300*(2*(D.n0:ℤ)+(D.n1:ℤ))<=317102000+1197*(D.n3:ℤ))
  (tight42:1000*((D.W_F:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ))<=320563000+1145*(D.n3:ℤ))
  (ak:StableGuard63 (yR2 A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ))
  (am:kOY (yR2 A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ)) :
  Jao (yR2 A B r)
   ((uby.denominator (D.gj 2)).natDegree:ℚ)\/
   url (yR2 A B r):=by
 obtain ⟨data⟩:=A.u4y B input.p0 input.bn r input.p2 input.q2 input.r2
  input.Tn zero input.norm input.width
 have rows:=u7r data input
 have hz:=VSP (A:=A) (B:=B) (r:=r)
 have ao:let x:=yR2 A B r
        1000*x 1+1300*(2*x 4+x 5)<=317102000+1197*x 6:=by
  have c:=Int.cast_le (R:=ℚ).mpr short39
  simp only[yR2]
  push_cast at c ⊢
  exact c
 have al:let x:=yR2 A B r
        1000*x 1+1317*(x 4+x 5)<=320563000+1145*x 6:=by
  have c:=Int.cast_le (R:=ℚ).mpr tight42
  simp only[yR2]
  push_cast at c ⊢
  exact c
 have finish:=ExpenseProof69.settle rows hz ao al ak am
 obtain ⟨j,J,e,_,Jn,en,_,gPow,dPow,df⟩:=A.uBFf B input.bn input.width
 rcases T60.alternatives data input j J e Jn en gPow dPow df with bill|⟨j4,f,hf⟩
 ·exact Or.inl (finish (bill.resolve_right nb))
 ·rcases aj data input j j4 J e Jn en df gPow dPow f hf with cor|h
  ·exact Or.inr cor
  ·exact (nb h).elim
end
section
set_option maxHeartbeats 2000000
theorem kXu (input:NativeInputs A r) (zero:A.secondPhi B=0)
  (short39:1000*((D.W_F:ℤ)-5242874)+1300*(2*(D.n0:ℤ)+(D.n1:ℤ))<=317102000+1197*(D.n3:ℤ))
  (tight42:1000*((D.W_F:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ))<=320563000+1145*(D.n3:ℤ))
  (no:¬Jao (yR2 A B r)
   ((uby.denominator (D.gj 2)).natDegree:ℚ)) :
  BareCore69 (yR2 A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ):=by
 obtain ⟨data⟩:=A.u4y B input.p0 input.bn r input.p2 input.q2 input.r2
  input.Tn zero input.norm input.width
 have rows:=u7r data input
 have hz:=VSP (A:=A) (B:=B) (r:=r)
 have al:let x:=yR2 A B r
    1000*x 1+1300*(2*x 4+x 5)<=317102000+1197*x 6:=by
  have c:=Int.cast_le (R:=ℚ).mpr short39
  simp only[yR2]
  push_cast at c ⊢
  exact c
 have ak:let x:=yR2 A B r
    1000*x 1+1317*(x 4+x 5)<=320563000+1145*x 6:=by
  have c:=Int.cast_le (R:=ℚ).mpr tight42
  simp only[yR2]
  push_cast at c ⊢
  exact c
 exact ⟨rows,hz,al,ak,
  lt_of_not_ge (fun h=>no (Or.inr (Or.inr h))),lt_of_not_ge (fun h=>no (Or.inr (Or.inl h))),
  lt_of_not_ge (fun h=>no (Or.inl h))⟩
theorem kXv [ProximityPrize.SubmissionBinaryLower.ucl.ExpenseProof69] (input:NativeInputs A r) (zero:A.secondPhi B=0) (nb:¬T60.uoJ A B r)
  (short39:1000*((D.W_F:ℤ)-5242874)+1300*(2*(D.n0:ℤ)+(D.n1:ℤ))<=317102000+1197*(D.n3:ℤ))
  (tight42:1000*((D.W_F:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ))<=320563000+1145*(D.n3:ℤ))
  (ak:StableGuard63 (yR2 A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ))
  (am:kOY (yR2 A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ))
  (no:¬Jao (yR2 A B r)
   ((uby.denominator (D.gj 2)).natDegree:ℚ)) :
  Core48 (yR2 A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ):=by
 have cor:=(zq8 input zero nb short39 tight42 ak am).resolve_left no
 obtain ⟨data⟩:=A.u4y B input.p0 input.bn r input.p2 input.q2 input.r2
  input.Tn zero input.norm input.width
 have rows:=u7r data input
 have hz:=VSP (A:=A) (B:=B) (r:=r)
 have ao:let x:=yR2 A B r
    1000*x 1+1300*(2*x 4+x 5)<=317102000+1197*x 6:=by
  have c:=Int.cast_le (R:=ℚ).mpr short39
  simp only[yR2]
  push_cast at c ⊢
  exact c
 have al:let x:=yR2 A B r
    1000*x 1+1317*(x 4+x 5)<=320563000+1145*x 6:=by
  have c:=Int.cast_le (R:=ℚ).mpr tight42
  simp only[yR2]
  push_cast at c ⊢
  exact c
 exact ⟨rows,hz,ao,al,cor,
  lt_of_not_ge (fun h=>no (Or.inr (Or.inr h))),lt_of_not_ge (fun h=>no (Or.inr (Or.inl h))),
  lt_of_not_ge (fun h=>no (Or.inl h))⟩
