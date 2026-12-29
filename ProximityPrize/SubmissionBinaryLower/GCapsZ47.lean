import ProximityPrize.SubmissionBinaryLower.RatioFit69
import ProximityPrize.SubmissionBinaryLower.ExpenseGoal69
import ProximityPrize.SubmissionBinaryLower.Bare69
import ProximityPrize.SubmissionBinaryLower.TFrame70
import ProximityPrize.SubmissionBinaryLower.GroupOfAlphaWallGlobal6434
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalLossE6410
import ProximityPrize.SubmissionBinaryLower.TJoin60
set_option Elab.async false
set_option linter.all false
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.u50
open Polynomial ubl ubY ucB ubQ
open ufC ube
open ProximityPrize.SubmissionBinaryLower.BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 4000
noncomputable def u9y (degR zDen degK degU degY nLow nThree:ℚ):Prop:=
 40*524288-40*degR+28*zDen<=
  12*degK+50*degU-15*degY+72*nLow-120*nThree
theorem uCTm {kind:TerminalSiteKind} {n:TerminalPointNumbers}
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
 H∣G->H∣n.secondDenominator->
 c=G-H*((G/H) % 2)->
 H*b=4*(n.secondDenominator+K-r+w)->
 b % 2=0->
 60*v-36*δ<=12*K+25*r-20*w-9*e+6*c:=by
 intro H r w δ v G K e hGdiv hzdiv hc hb_eq hb_ev
 obtain ⟨hH16,hH16d,hH3,_⟩:=H_properties j hj
 obtain ⟨hc0,hG_cases,hG_2H⟩:=unj H G c hH16 pr.second_numerator_nonneg hGdiv hc
 obtain ⟨hr_eq,hθ0,hK_lo,hshift,hshift_gt,he1,hδ01,hv01,hv1,hGpos_δ1⟩:=uod pr
 have he01:e=0\/e=1:=pr.second_source_simple
 have he_ge0:0<=e:=by rcases he01 with h' | h'<;>linarith only[h']
 have he_le1:e<=1:=by rcases he01 with h' | h'<;>linarith only[h']
 have ha0:0<=n.leading:=pr.leading_nonneg
 have hδ_ge0:0<=δ:=by rcases hδ01 with h' | h'<;>linarith only[h']
 have hδ_le1:δ<=1:=by rcases hδ01 with h' | h'<;>linarith only[h']
 have hr_lo: -δ<=r:=by
  have ho:=pr.uiX;have hC:=pr.cross_polynomial_nonneg
  linarith only[hr_eq,ho,hC]
 rcases hG_cases with hG0 | hG_pos_cases
 ·
  obtain ⟨ho0,hr0,hδ1_e0,hw_le,_,hv1_A⟩:=ul6 pr hG0
  rcases hv01 with hv0 | hv1'
  ·rcases hδ01 with hδ0 | hδ1
   ·rcases he01 with he0 | he1'
    ·linarith only[hc0,hshift,hw_le,hr0,hv0,hδ0,he0]
    ·have hr1:=he1 hδ0 he1'
     have hθ1:1<=n.wronskianOrder:=by
      have:=pr.wronskian;have:=pr.first_numerator_nonneg
      have:=pr.second_factor;omega
     by_cases h2w:2*w>r
     ·have hsg:=hshift_gt (by linarith only[h2w,hδ0])
      linarith only[hc0,hsg,hw_le,hr1,hθ1,hv0,hδ0,he1']
     ·linarith only[hc0,hshift,h2w,hr1,hv0,hδ0,he1']
   ·have he0:=hδ1_e0 hδ1
    linarith only[hc0,hshift,hw_le,hr0,hv0,hδ1,he0]
  ·obtain ⟨hδ0,_,h2Kw,_,_⟩:=hv1 hv1'
   obtain ⟨hr2,hwle0,_⟩:=hv1_A hv1'
   linarith only[hc0,h2Kw,hr2,hwle0,hv1',hδ0,he_le1]
 ·
  have hGpos:0<G:=by rcases hG_pos_cases with h' | h'<;>linarith only[h',hH16]
  have hz0:n.secondDenominator=0:=by rcases pr.coprime_second with h' | h'<;>omega
  by_cases hwr:w<=r
  ·
   rcases hv01 with hv0 | hv1'
   ·rcases hδ01 with hδ0 | hδ1
    ·rcases he01 with he0 | he1'
     ·linarith only[hc0,hshift,hwr,hr_lo,hv0,hδ0,he0]
     ·have hr1:=he1 hδ0 he1'
      have hθ1:1<=n.wronskianOrder:=by
       have:=pr.wronskian;have:=pr.first_numerator_nonneg
       have:=pr.uiX;have:=pr.second_factor;omega
      by_cases h2w:2*w>r
      ·have hsg:=hshift_gt (by linarith only[h2w,hδ0])
       linarith only[hc0,hsg,hwr,hr1,hθ1,hv0,hδ0,he1']
      ·linarith only[hc0,hshift,h2w,hr1,hv0,hδ0,he1']
    ·linarith only[hc0,hshift,hwr,hr_lo,hv0,hδ1,he_le1]
   ·obtain ⟨hδ0,_,h2Kw,_,_⟩:=hv1 hv1'
    have hr2:2<=r:=by
     by_cases hC:n.crossPolynomial<G
     ·exact (ukb pr hGpos hC).2.2.2.2 hv1'
     ·push Not at hC
      have hr2G:=(unb pr hGpos hC).2.1
      rcases hG_pos_cases with h' | h'<;>linarith only[hr2G,h',hH16,hδ0]
    have hb_ev_split:2<=b\/b<=0:=by omega
    rcases hb_ev_split with hb2 | hb0
    ·have hHb2:2*H<=H*b:=by nlinarith only[hb2,hH16]
     have hKrw8:8<=K-r+w:=by linarith only[hHb2,hb_eq,hz0,hH16]
     linarith only[hc0,hKrw8,hwr,hr2,hv1',hδ0,he_le1]
    ·have hHb0:H*b<=0:=by nlinarith only[hb0,hH16]
     have hKrw0:K-r+w<=0:=by linarith only[hHb0,hb_eq,hz0]
     linarith only[hc0,hKrw0,h2Kw,hr2,hv1',hδ0,he_le1]
  ·
   push Not at hwr
   have hG16:16<=G:=by rcases hG_pos_cases with h' | h'<;>linarith only[h',hH16]
   obtain ⟨hC,huC,hθr,hr0,hmain_or_corner⟩:=uwK pr (by omega) hwr
   rcases hmain_or_corner with ⟨hw_eq,hm_eq,hw_2r,h2K,h5w,h2K_odd⟩ |
    ⟨hδ1,hv0,hw_r1,hK_m1,hr_le1,_,_⟩
   ·rcases hG_pos_cases with hGH | hG2H
    ·have hb_split:b<=4\/6<=b:=by omega
     rcases hb_split with hb4 | hb6
     ·have h4K_b:4*K=H*b+8*r-8*H-4*n.leading:=by
       linarith only[hb_eq,hz0,hw_eq,hGH]
      have hHb4:H*b<=4*H:=by nlinarith only[hb4,hH16]
      have h10r8:8*H+6*n.leading-6*δ<=10*r:=by
       linarith only[h4K_b,h2K,hw_eq,hGH,hHb4]
      rcases hv01 with hv0 | hv1'
      ·linarith only[hGH,hH16,hc0,hw_eq,h2K,h10r8,ha0,hv0,hδ_ge0,hδ_le1,he_le1]
      ·have ⟨hδ0,ha1,h2Kw,_,_⟩:=hv1 hv1'
       linarith only[hGH,hH16,hc0,hw_eq,h2Kw,h10r8,ha1,hv1',hδ0,he_le1]
     ·have h4K6:6*H+4*r-4*w<=4*K:=by
       have hHb6:6*H<=H*b:=by nlinarith only[hb6,hH16]
       linarith only[hHb6,hb_eq,hz0]
      let t:=3*r-2*H
      have ht_lo:n.leading-δ+4*v<=t:=by
       dsimp only[t];linarith only[hw_2r,hw_eq,hGH]
      have h5a:5*n.leading<=3*t-2*e+5*δ+2:=by
       dsimp only[t];linarith only[h5w,hw_eq,hGH]
      have ht_ne0:t % 3≠0:=uBOg r H hH3
      have hLE_t:23*t-32*n.leading-9*e<=12*K+25*r-20*w-9*e:=by
       dsimp only[t];linarith only[h4K6,hw_eq,hGH]
      rcases hv01 with hv0 | hv1'
      ·rcases hδ01 with hδ0 | hδ1
       ·by_cases ht4:4<=t
        ·linarith only[hc0,hLE_t,h5a,ht4,hv0,hδ0,he_ge0,he_le1]
        ·have ht12:t=1\/t=2:=by omega
         rcases ht12 with ht1 | ht2
         ·rcases he01 with he0 | he1'
          ·have hrev:r % 2=0:=by dsimp only[r];omega
           have hHev:H % 2=0:=by obtain ⟨q,hq⟩:=hH16d;omega
           have:(3*r-2*H) % 2=0:=by omega
           have:t % 2=0:=this
           omega
          ·have ha_z:n.leading=0:=by omega
           linarith only[hc0,hLE_t,ht1,ha_z,hv0,hδ0,he1']
         ·have ha_le1:n.leading<=1:=by omega
          linarith only[hc0,hLE_t,ht2,ha_le1,hv0,hδ0,he_le1]
       ·have he1':=hGpos_δ1 hGpos hδ1
        by_cases ht2:2<=t
        ·linarith only[hc0,hLE_t,h5a,ht2,hv0,hδ1,he1']
        ·have ht_m1_1:t=-1\/t=1:=by omega
         rcases ht_m1_1 with htm1 | ht1
         ·have ha_z:n.leading=0:=by omega
          linarith only[hc0,hLE_t,htm1,ha_z,hv0,hδ1,he1']
         ·have ha_le1:n.leading<=1:=by omega
          linarith only[hc0,hLE_t,ht1,ha_le1,hv0,hδ1,he1']
      ·have ⟨hδ0,ha1,_,_,_⟩:=hv1 hv1'
       linarith only[hc0,hLE_t,ht_lo,ha1,hv1',hδ0,he_le1]
    ·have ⟨hc23,_⟩:=hG_2H hG2H
     rcases hv01 with hv0 | hv1'
     ·linarith only[hG2H,hH16,hc23,hw_eq,ha0,h2K,hw_2r,h5w,hv0,hδ_ge0,he_ge0,he_le1]
     ·have ⟨hδ0,_,h2Kw,_,_⟩:=hv1 hv1'
      linarith only[hG2H,hH16,hc23,hw_eq,ha0,h2Kw,hw_2r,h5w,hv1',hδ0,he_ge0,he_le1]
   ·
    have he1':=hGpos_δ1 hGpos hδ1
    have hr1:r=1:=by dsimp only[r] at hr0 hr_le1 ⊢;omega
    linarith only[hc0,hδ1,hv0,hw_r1,hK_m1,hr1,he1']
section GlobalBridgeCuts
local notation "K" =>BinaryIRSProfile.Field
local notation "L" =>AlgebraicClosure K
local notation "I" =>BinaryIRSProfile.Index
local notation "E" =>FractionRing K[X]
local notation "EL" =>FractionRing L[X]
local notation "jK" =>(algebraMap K L)
local notation "ext" =>extend jK
private lemma nzK_c (f:K[X]) (h:f≠0):planeMap f≠0:=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
theorem uA9u
 (data:A.TerminalData B r) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
 (p2:p^2=(D.gj 2*D.gj 0).derivative)
 (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
 (Tn:T≠0) (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
  (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
 (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<529399)
 (cap: ∀ i,D.k i<=3)
 (primitive: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0\/
  D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
 (j:ℕ) (level:4<=j) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
 (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
 (C₄ root:EL) (cPow:C₄^4=ext (A.terminalV B)*ext data.S*ext (A.terminalY B))
 (ratioPow:upA A B j e C₄=root^(2^(j-4)))
 (hdr0:rationalDerivative root=0):
 let degR:ℚ:=spatialDegree R
 let zDen:ℚ:=(B.den.natDegree:ℤ)
 let degK:ℚ:=spatialDegree (udG p q r)
 let degY:ℚ:=((alphaY (C A.eta) B.num B.den).natDegree:ℤ)
 let degU:ℚ:=(spatialDegree A.P:ℚ)+(spatialDegree B.next:ℚ)+degY
 let nLow:ℚ:=((D.n0+D.n1:ℕ):ℤ)
 let nThree:ℚ:=(D.n3:ℤ)
 u9y degR zDen degK degU degY nLow nThree:=by
 let H:ℤ:=((2^j:ℕ):ℤ)
 have lift (w:E) (wn:w≠0):ext w≠0:=(_root_.map_ne_zero ext).mpr wn
 have Dn:=lift _ data.den_ne
 have Vn:=lift _ data.terminalV_ne
 have Sn:=lift _ data.S_ne
 have Yn:=lift _ (A.ulL B)
 have zn:(ext (planeMap e))^(2^(j-2))≠0:=pow_ne_zero _ (lift _ (nzK_c _ en))
 have cn:C₄≠0:=fun z=>mul_ne_zero (mul_ne_zero Vn Sn) Yn
  (by rw[<- cPow,z,zero_pow (by decide)])
 have ratioN:upA A B j e C₄≠0:=div_ne_zero (mul_ne_zero zn (mul_ne_zero Dn Vn)) cn
 have rn:root≠0:=fun hz=>ratioN (by rw[ratioPow,hz,zero_pow (by positivity)])
 have hb_even_all: ∀ x:L,ord x root % 2=0:=
  (utr root rn).2.2.2.2.2.1 hdr0
 let gV:=ext (planeMap (A.secondG B))
 let rV:=ext R
 let kV:=ext A.terminalK
 let dV:=ext (A.terminalD B)
 let yV:=ext (A.terminalY B)
 let sites:Finset L:=
  ((terminalSupport gV ∪ terminalSupport rV) ∪ (terminalSupport kV ∪ terminalSupport dV)) ∪
  (terminalSupport yV ∪ uil D)
 have hsub_g:terminalSupport gV ⊆ sites:=by intro x hx;simp[sites,hx]
 have hsub_r:terminalSupport rV ⊆ sites:=by intro x hx;simp[sites,hx]
 have hsub_k:terminalSupport kV ⊆ sites:=by intro x hx;simp[sites,hx]
 have hsub_d:terminalSupport dV ⊆ sites:=by intro x hx;simp[sites,hx]
 have hsub_y:terminalSupport yV ⊆ sites:=by intro x hx;simp[sites,hx]
 have hsub_th:uil D ⊆ sites:=by intro x hx;simp[sites,hx]
 have hpoint: ∀ x∈sites,
  60*udQ D x-36*ucY D x<=
   12*ord x kV+25*(2*ord x dV+ord x yV) -
   20*(ord x gV-ord x rV)-9*ord x yV +
   6*uf0 j J x:=by
  intro x _
  obtain ⟨kind,atSite⟩:=ujT D cap x
  obtain ⟨m,pr⟩:=data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite
  obtain ⟨_,hδ_eq,hv_eq⟩:=atSite.site_values
  rw[hδ_eq,hv_eq]
  have hpowG:=uk9 j J Jn x
  have hpowE:=uk9 j e en x
  dsimp only at hpowG hpowE
  rw[<- gPow] at hpowG
  rw[<- dPow] at hpowE
  have hGdiv:H∣(data.pointNumbers x m).secondNumerator:=
   Int.dvd_iff_emod_eq_zero.mpr hpowG.2.1
  have hzdiv:H∣(data.pointNumbers x m).secondDenominator:=
   Int.dvd_iff_emod_eq_zero.mpr hpowE.2.1
  have hc_eq:uf0 j J x=
   (data.pointNumbers x m).secondNumerator-H*((data.pointNumbers x m).secondNumerator/H % 2):=by
   change uf0 j J x=
    ord x (ext (planeMap (A.secondG B)))-H*(ord x (ext (planeMap (A.secondG B)))/H % 2)
   have hGdiv':((2^j:ℕ):ℤ)∣ord x (ext (planeMap (A.secondG B))):=hGdiv
   dsimp only[H]
   rw[hpowG.2.2.1,mul_sub,Int.mul_ediv_cancel' hGdiv']
  have hb_eq:=u1K data j level e en dPow C₄ root cPow ratioPow rn x m pr
  exact uCTm pr j level (ord x root) (uf0 j J x)
   hGdiv hzdiv hc_eq hb_eq (hb_even_all x)
 have hsum:=Finset.sum_le_sum hpoint
 simp only[Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,
  ucW gV sites hsub_g,ucW rV sites hsub_r,
  ucW kV sites hsub_k,ucW dV sites hsub_d,
  ucW yV sites hsub_y] at hsum
 have hth_sum:=uo9 D cap sites hsub_th
 have hlow_sum:=umP D sites
 have hc_cap:=u09 A B j J e Jn en df gPow dPow sites
 obtain ⟨hdG,hdK,hdY,hdR,hdD⟩:=utx data bn qn q2 width
 have hInt:
  40*524288-40*spatialDegree R+28*(B.den.natDegree:ℤ)<=
   12*spatialDegree (udG p q r) +
   50*(spatialDegree A.P+spatialDegree B.next+((alphaY (C A.eta) B.num B.den).natDegree:ℤ)) -
   15*((alphaY (C A.eta) B.num B.den).natDegree:ℤ) +
   72*((D.n0+D.n1:ℕ):ℤ)-120*(D.n3:ℤ):=by
  rw[hth_sum,hdG,hdY,hdR] at hsum
  linarith only[hsum,hlow_sum,hc_cap,hdK,hdD]
 have hQ:=Int.cast_le (R:=ℚ).mpr hInt
 push_cast at hQ
 unfold u9y
 push_cast
 linarith only[hQ]
theorem uCas
 (data:A.TerminalData B r) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
 (p2:p^2=(D.gj 2*D.gj 0).derivative)
 (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
 (Tn:T≠0) (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
  (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
 (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<529399)
 (cap: ∀ i,D.k i<=3)
 (primitive: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0\/
  D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
 (j:ℕ) (level:4<=j) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
 (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
 (C₄ root:EL) (cPow:C₄^4=ext (A.terminalV B)*ext data.S*ext (A.terminalY B))
 (ratioPow:upA A B j e C₄=root^(2^(j-4))):
 let degR:ℚ:=spatialDegree R
 let zDen:ℚ:=(B.den.natDegree:ℤ)
 let degK:ℚ:=spatialDegree (udG p q r)
 let degY:ℚ:=((alphaY (C A.eta) B.num B.den).natDegree:ℤ)
 let degU:ℚ:=(spatialDegree A.P:ℚ)+(spatialDegree B.next:ℚ)+degY
 let nLow:ℚ:=((D.n0+D.n1:ℕ):ℤ)
 let nThree:ℚ:=(D.n3:ℤ)
 u9w degR zDen degK degU degY nLow nThree\/
 (rationalDerivative root≠0/\hasseR (J.map jK) (e.map jK)
  (ratModel root).num (ratModel root).denom=0)\/
 (u9x degR zDen degK degU degY nLow nThree ((D.n1:ℤ):ℚ)/\
  u9y degR zDen degK degU degY nLow nThree/\
  VDb degR zDen degK degU degY nLow nThree/\rationalDerivative root=0):=by
 by_cases hdr:rationalDerivative root=0
 ·exact Or.inr (Or.inr ⟨
   uA9s data p0 bn qn p2 q2 r2 Tn norm
    width cap primitive j level J e Jn en df gPow dPow C₄ root cPow ratioPow hdr,
   uA9u data p0 bn qn p2 q2 r2 Tn norm
    width cap primitive j level J e Jn en df gPow dPow C₄ root cPow ratioPow hdr,
   uAiz data p0 bn qn p2 q2 r2 Tn norm
    width cap primitive j level J e Jn en df gPow dPow C₄ root cPow ratioPow,hdr⟩)
 ·by_cases hR:hasseR (J.map jK) (e.map jK) (ratModel root).num (ratModel root).denom=0
  ·exact Or.inr (Or.inl ⟨hdr,hR⟩)
  ·exact Or.inl (uA9t data p0 bn qn p2 q2 r2 Tn norm
    width cap primitive j level J e Jn en df gPow dPow C₄ root cPow ratioPow hdr hR)
end GlobalBridgeCuts
def VQ9 (x:ℕ->ℚ):Prop:=
 u9w (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 6)
def uAox (x:ℕ->ℚ):Prop:=
 VDb (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 6)
def uAZR (x:ℕ->ℚ):Prop:=
 u9x (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 6) (x 5)
def uAZS (x:ℕ->ℚ):Prop:=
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
local notation "K" =>BinaryIRSProfile.Field
local notation "L" =>AlgebraicClosure K
local notation "I" =>BinaryIRSProfile.Index
local notation "E" =>FractionRing K[X]
local notation "G" =>FractionRing L[X]
local notation "ext" =>extend (algebraMap K L)
private theorem uDNw {D:ubN} {z:L} {k:TerminalSiteKind}
 (atSite:TerminalSiteAt D z k):
 k.u4o=uACS D z:=by
 have t:=atSite.site_values.2.2
 unfold uACS
 rw[t]
 cases atSite with
 | exterior n=>
  simp only[uDh8 _ _ n]
  decide
 | high j jj eq _=>
  simp only[uAPw _ _ _ jj,eq,show (2:ℕ)≠0 by decide,show (2:ℕ)≠1 by decide,ite_false]
  decide
 | exception j jj ex=>
  simp only[uAPw _ _ _ jj,ex.1,show (2:ℕ)≠0 by decide,show (2:ℕ)≠1 by decide,ite_false]
  decide
 | three j jj eq=>
  simp only[uAPw _ _ _ jj,eq,show (3:ℕ)≠0 by decide,show (3:ℕ)≠1 by decide,ite_false]
  decide
 | one j jj eq=>
  simp only[uAPw _ _ _ jj,eq,show (1:ℕ)≠0 by decide,ite_true,ite_false]
  decide
 | zero j jj eq=>
  simp only[uAPw _ _ _ jj,eq,show (0:ℕ)≠1 by decide,ite_true,ite_false]
  decide
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
private theorem uCSk:
 4*(B.den.natDegree:ℚ)+(spatialDegree (A.terminalY B):ℚ)=
  terminalCoordinates A B r 15+2*terminalCoordinates A B r 18-4*terminalCoordinates A B r 19:=by
 rw[uqq (A:=A) (B:=B) (r:=r)]
 have src:=umx (A:=A) (B:=B) (r:=r)
 have h:(spatialDegree (A.terminalY B):ℚ)=yDegree (terminalCoordinates A B r):=by
  rw[NativeAlphaData.terminalY,spatialDegree_algebraMap]
  exact_mod_cast src
 rw[h,yDegree]
 ring
private theorem uDIA (A:NativeAlphaData s p q R T)
 (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
 (j:ℕ) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
 (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j)) (places:Finset L):
 4*(∑ x∈places,uf0 j J x)<=
  4*(B.den.natDegree:ℤ)+spatialDegree (A.terminalY B):=by
 rw[NativeAlphaData.terminalY,spatialDegree_algebraMap]
 exact u09 A B j J e Jn en df gPow dPow places
private theorem uCaq
 (data:A.TerminalData B r) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
 (p2:p^2=(D.gj 2*D.gj 0).derivative)
 (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
 (Tn:T≠0) (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
  (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
 (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<529399)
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
  3*((2^j:ℕ):ℤ)*(μ-μ%2)+uACS D x:=by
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
 have cn:C₄≠0:=fun z=>mul_ne_zero (mul_ne_zero vn sn) yn
  (by rw[<-cPow,z,zero_pow (by decide)])
 have ratioN:ratio≠0:=div_ne_zero (mul_ne_zero zn (mul_ne_zero dn vn)) cn
 have rn:root≠0:=fun e=>ratioN (by unfold ratio;rw[ratioPow,e,zero_pow (by positivity)])
 have pow:(2:ℕ)^(j-2)*4=2^j:=by
  rw[<-show (2:ℕ)^2=4 by decide,<-pow_add,Nat.sub_add_cancel ((by decide:2<=4).trans level)]
 have zEq:z^4=zd:=by unfold z zd;rw[<-pow_mul,pow,dPow,map_pow,map_pow]
 have ordR:=uBPB x d v S y zd z C₄ dn vn sn yn zn cn zEq cPow
 have ordBase:ord x ratio=((2^(j-4):ℕ):ℤ)*ord x root:=by
  unfold ratio
  rw[ratioPow,ord_pow x rn]
 have gap:=uDiI j level (ord x ratio) (ord x root) ordBase
 obtain ⟨kind,atSite⟩:=ujT D cap x
 obtain ⟨m,pr⟩:=data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite
 dsimp only
 rw[<-uDNw atSite]
 have nativeCharge:=uk9 j J Jn x
 dsimp only at nativeCharge
 rw[<-gPow] at nativeCharge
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
theorem uCap
 (data:A.TerminalData B r) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
 (p2:p^2=(D.gj 2*D.gj 0).derivative)
 (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
 (Tn:T≠0) (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
  (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
 (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<529399)
 (cap: ∀ i,D.k i<=3)
 (primitive: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0\/
  D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
 (j:ℕ) (level:4<=j) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
 (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
 (C₄ root:G) (cPow:C₄^4=ext (A.terminalV B)*ext data.S*ext (A.terminalY B))
 (ratioPow:upA A B j e C₄=root^(2^(j-4))):
 let x:=terminalCoordinates A B r
 44*(524288-x 14)+16*x 18-22*x 19<=
  12*x 10+60*x 17+27*x 15+4*(-13*x 6+28*x 5+30*x 4):=by
 let g:=planeMap (A.secondG B)
 let kd:=udG p q r
 let v:=A.terminalD B
 let y:=A.terminalY B
 let places:=terminalSupport (ext g) ∪ (terminalSupport (ext R) ∪ (terminalSupport (ext kd) ∪
  (terminalSupport (ext v) ∪ (terminalSupport (ext y) ∪
  (uil D ∪ (uwH (fun i=>D.k i=1) ∪ uwH (fun i=>D.k i=0)))))))
 have hg:terminalSupport (ext g) ⊆ places:=Finset.subset_union_left
 have hr:terminalSupport (ext R) ⊆ places:=Finset.subset_union_left.trans Finset.subset_union_right
 have hk:terminalSupport (ext kd) ⊆ places:=Finset.subset_union_left.trans
  (Finset.subset_union_right.trans Finset.subset_union_right)
 have hv:terminalSupport (ext v) ⊆ places:=Finset.subset_union_left.trans
  (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_right))
 have hy:terminalSupport (ext y) ⊆ places:=Finset.subset_union_left.trans
  (Finset.subset_union_right.trans (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_right)))
 have markSub:uil D ∪ (uwH (fun i=>D.k i=1) ∪
  uwH (fun i=>D.k i=0)) ⊆ places:=
  Finset.subset_union_right.trans (Finset.subset_union_right.trans (Finset.subset_union_right.trans
   (Finset.subset_union_right.trans Finset.subset_union_right)))
 have ht:=Finset.subset_union_left.trans markSub
 have ho:=Finset.subset_union_left.trans (Finset.subset_union_right.trans markSub)
 have hz:=Finset.subset_union_right.trans (Finset.subset_union_right.trans markSub)
 have rootMass:=uDIA A B j J e Jn en df gPow dPow places
 have marker:=uDh7 D cap places ht ho hz
 have hpt (x:L) (_:x∈places):
  11*(ord x (ext g)-ord x (ext R))<=
   3*ord x (ext kd)+30*ord x (ext v)+6*ord x (ext y) +
   3*uf0 j J x+uACS D x:=by
  have h:=uCaq data p0 bn qn p2 q2 r2 Tn norm width cap primitive
   j level J e Jn en gPow dPow C₄ root cPow ratioPow x
  have hc:3*uf0 j J x=3*((2^j:ℕ):ℤ) *
   (ord x (ext (planeMap J))-ord x (ext (planeMap J)) % 2):=by
   unfold uf0;rw[ucj];ring
  linarith only[h,hc]
 have hsum:=Finset.sum_le_sum hpt
 simp only[Finset.sum_add_distrib,Finset.sum_sub_distrib,<- Finset.mul_sum,
  ucW (ext g) places hg,ucW (ext R) places hr,
  ucW (ext kd) places hk,ucW (ext v) places hv,
  ucW (ext y) places hy,marker] at hsum
 have gn:g≠0:=plane_ne data.secondG_ne
 have Rn:R≠0:=data.R_eq.symm ▸ mul_ne_zero (plane_ne data.secondG_ne) data.direction_ne
 rw[uec _ _ gn,uec _ _ Rn,uec _ _ data.det_ne,
  uec _ _ data.den_ne,uec _ _ (A.ulL B)] at hsum
 have bnd:44*(spatialDegree g-spatialDegree R)<=
  12*spatialDegree kd+120*spatialDegree v+24*spatialDegree y +
  3*(4*(B.den.natDegree:ℤ)+spatialDegree y) +
  4*(-13*(D.n3:ℤ)+28*(D.n1:ℤ)+30*(D.n0:ℤ)):=by
  linarith only[hsum,rootMass]
 have hb:=Int.cast_le (R:=ℚ).mpr bnd
 push_cast at hb
 have coords:=uA9r data bn qn p0 q2 r2 width
 have hG:=coords.degree_G
 have V:=coords.degree_D
 have YD:=coords.degree_Y
 have M:=uCSk (A:=A) (B:=B) (r:=r)
 dsimp only
 change (spatialDegree g:ℚ)=_ at hG
 change (spatialDegree v:ℚ)=_ at V
 change (spatialDegree y:ℚ)=_ at YD
 have hR:terminalCoordinates A B r 14=(spatialDegree R:ℚ):=rfl
 have hK:terminalCoordinates A B r 10=(spatialDegree kd:ℚ):=rfl
 have hn0:terminalCoordinates A B r 4=(D.n0:ℚ):=rfl
 have hn1:terminalCoordinates A B r 5=(D.n1:ℚ):=rfl
 have hn3:terminalCoordinates A B r 6=(D.n3:ℚ):=rfl
 linarith only[hb,hG,V,YD,M,hR,hK,hn0,hn1,hn3]
end
section
open ube u50 BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1400000
set_option maxRecDepth 5500
local notation "K" =>BinaryIRSProfile.Field
local notation "L" =>AlgebraicClosure K
local notation "E" =>FractionRing K[X]
local notation "EL" =>FractionRing L[X]
local notation "ext" =>extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
section
open ufC
private theorem uD1F (data:A.TerminalData B r) (input:NativeInputs A r)
 (j:ℕ) (j4:4<=j) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
 (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
 (f:EL) (hf:rho data=f^(2^(j-2))):
 let x:=terminalCoordinates A B r
 url x\/T60.uoJ A B r:=by
 have native:=input
 obtain ⟨C₄,cp,rp⟩:=uBEy data j j4 e dPow f hf
 obtain ⟨p0,bn,qn,p2,q2,r2,Tn,norm,width,cap,primitive⟩:=input
 have hw:=uCas data p0 bn qn p2 q2 r2 Tn norm width
  cap primitive j j4 J e Jn en df gPow dPow C₄ f cp rp
 let x:=terminalCoordinates A B r
 dsimp only at hw
 push_cast at hw
 rw[uqq (A:=A) (B:=B) (r:=r),
  umx (A:=A) (B:=B) (r:=r),
  u5t (A:=A) (B:=B) (r:=r)] at hw
 change VQ9 x\/(rationalDerivative f≠0/\hasseR (J.map (algebraMap K L)) (e.map (algebraMap K L)) (ratModel f).num (ratModel f).denom=0)\/(uAZR x/\uAZS x/\uAox x/\rationalDerivative f=0) at hw
 have qeq:qDegree x-524288=(x 18-x 19)/2:=by unfold qDegree;ring
 change url x\/T60.uoJ A B r
 rcases hw with hI | hII | ⟨_,_,mass,_⟩
 ·left
  unfold VQ9 u9w at hI
  obtain ⟨_,cor⟩:=hI
  unfold url qDegree uDegree yDegree
  linarith only[cor]
 ·right
  exact T60.uAuG data native j j4 J e Jn en df gPow dPow f hf hII.1 hII.2
 ·left
  exact mass
theorem Bill77.Coordinates.sharedFee77 {x:Scalar77.Point} {q:ℕ->ℚ} {z:ℚ}
 (c:Bill77.Coordinates x q z) (mass:0<=x.j8)
 (fee:96*(x.j8:ℚ)<=2097152+33*yDegree q+8*((q 18-q 19)/2))
 (direct:(x.j8:ℚ)<=yDegree q)
 (cover:yDegree q<=28672\/38464<=yDegree q\/yDegree q<=4*((q 18-q 19)/2)+1728) :
 Scalar77.Shared77 x:=by
 unfold yDegree at fee direct cover
 refine ⟨mass,?_,?_,?_⟩
 ·apply (Int.cast_le (R:=ℚ)).mp
  push_cast
  rw [c.c15,c.c19]
  exact direct
 ·apply (Int.cast_le (R:=ℚ)).mp
  push_cast
  rw [c.c15,c.c18,c.c19]
  linear_combination fee
 ·rcases cover with a | b | d
  ·left
   apply (Int.cast_le (R:=ℚ)).mp
   push_cast
   rw [c.c15,c.c19]
   exact a
  ·right;left
   apply (Int.cast_le (R:=ℚ)).mp
   push_cast
   rw [c.c15,c.c19]
   exact b
  ·right;right;left
   apply (Int.cast_le (R:=ℚ)).mp
   push_cast
   rw [c.c15,c.c18,c.c19]
   linear_combination d
private theorem finishTax128_77 {x:Scalar77.Point} {ι : Type*} {S:Finset ι}
 {v : ι->Bill77.Site} {J:ℕ} (common:Bill77.Common x) (u:Bill77.Unpaid x)
 (r : ∀ a ∈ S,Bill77.AQKFrame (v a)) (p : ∀ a ∈ S,Bill77.Pole77 (v a))
 (t : ∀ a ∈ S,Bill77.Tax77 J (v a)) (h:(2:ℤ)^J=128)
 (tot:Bill77.uAQK_0_h128Totals S v x) (r12:(-1)*x.x7<=0)
 (r83:(-1)*x.degreeGate+x.x25<=0) (r105:(-1)*x.x20<=0):False:=
 Bill77.uAQK_0_h128 tot (fun a w => (r a w).q06 (t a w))
  (fun a w => (r a w).q08 (t a w) (p a w) h)
  ⟨⟨⟨common.r0,⟨common.r1,common.r17⟩⟩,⟨⟨common.r3,common.r4⟩,⟨common.r6,common.r18⟩⟩⟩,
   ⟨⟨⟨common.r7,common.r19⟩,⟨common.r10,common.r54⟩⟩,⟨⟨r12,r83⟩,⟨r105,common.r123⟩⟩⟩⟩ u.uAQK_0_h128Unpaid
private theorem settleNative77
 (roots:2*((D.n3:ℤ)+ucu.nativeExceptional D+(u2S D).card+(uiU.spots D).card)<=
  ((uby.denominator (D.gj 2)).natDegree:ℤ)+(D.gj 2).natDegree)
 (bare:weY (terminalCoordinates A B r) (uby.denominator (D.gj 2)).natDegree)
 (extra:StableGuard63 (terminalCoordinates A B r) (uby.denominator (D.gj 2)).natDegree)
 (tickets:Bill77.Unpaid77 A B r)
 (gate:uqt (terminalCoordinates A B r) (uby.denominator (D.gj 2)).natDegree)
 (pending:NativeResidual77 (terminalCoordinates A B r) (uby.denominator (D.gj 2)).natDegree) :
 False:=by
 obtain ⟨g,bound,unpaid⟩:=tickets
 have c:=Bill77.terminalPoint_coordinates A B r g 0 0 0 0 0 0
 have nn:=Bill77.terminalPoint_counts A B r g 0 0 0 0 0 0 (Int.ofNat_le.mpr bound)
 have u:=unpaid 0 0 0 0 0 0
 have common:=c.degreeRows77 bare.row bare.hz
 have r12:=neg_nonpos.mpr nn.1
 have r68:=sub_nonpos.mpr nn.2.2.1
 have r83:=sub_nonpos.mpr nn.2.2.2.2
 have r105:=neg_nonpos.mpr nn.2.1
 have split:=uAAX bare.row
 cases pending with
 | uAE4 cc j cap short76 ht low j48 axis step pay sites =>
  obtain ⟨m,rfl,site⟩:=sites
  have cm:=Bill77.terminalPoint_coordinates A B r g 0 0 0 0 0 m
  obtain ⟨thin,ι,S,v,t,p⟩:=site _ cm rfl bare.row cc
  exact (cm.degreeRows77 bare.row bare.hz).closeFourth77 cm (unpaid 0 0 0 0 0 m) t p
   (by simpa only [Bill77.terminalPoint,neg_one_mul] using r12)
   (by simpa only [Bill77.terminalPoint,neg_one_mul,sub_eq_add_neg,add_comm] using r83)
   (by simpa only [Bill77.terminalPoint,neg_one_mul] using r105) thin short76 ht j48 (.inl step) pay
 | uACp row sites =>
  obtain ⟨fresh,ι,S,v,J,t0,t1,r,t⟩:=sites _ c bare.row
  rcases split with cc | ⟨a,b,d⟩
  ·exact common.finishRise77 u fresh (by simpa only [Bill77.terminalPoint,neg_one_mul] using r12) (c.riseRow row) t0 r t
  ·exact common.close_uACp_1 u (c.second a b d) t1 r t (by simpa only [Bill77.terminalPoint,neg_one_mul] using r12)
    (c.riseRow row)
 | uAQK cap row sites =>
  obtain ⟨ι,S,v,J,hj,f64,f256,high,r,s,p,t,t64,t128,t256,t512,t1⟩:=sites _ c bare.row
  rcases split with cc | ⟨a,b,d⟩
  ·rcases T60.heightCases77 hj with h|h|h|⟨h,_⟩
   ·exact common.finishTax6477 u (f64 h) (by simpa only [Bill77.terminalPoint,neg_one_mul] using r12)
     (c.taxRow row) (t64 h) r p t h
   ·exact finishTax128_77 common u r p t h (t128 h)
     (by simpa only [Bill77.terminalPoint,neg_one_mul] using r12)
     (by simpa only [Bill77.terminalPoint,neg_one_mul,sub_eq_add_neg,add_comm] using r83)
     (by simpa only [Bill77.terminalPoint,neg_one_mul] using r105)
   ·exact common.finishTax25677 u (f256 h) (by simpa only [Bill77.terminalPoint,neg_one_mul] using r12)
     (t256 h) r p t h
   ·exact common.finishHighTax77 u (by simpa only [Bill77.terminalPoint,neg_one_mul] using r12)
     (c.taxRow row) (t512 h) t1 r s p t h (high h)
  ·exact common.close_uAQK_1 u (c.second a b d) t1 s t (by simpa only [Bill77.terminalPoint,neg_one_mul] using r12)
    (c.taxRow row)
 | hPayYes73 row sites =>
  obtain ⟨fresh,ι,S,v,t0,t1,r,p,h45⟩:=sites _ c bare.row
  rcases split with cc | ⟨a,b,d⟩
  ·exact common.finishMiddle77 u fresh (by simpa only [Bill77.terminalPoint,neg_one_mul] using r12)
  ·exact common.close_hPayYes73_1 u (c.second a b d) t1 h45 (by simpa only [Bill77.terminalPoint,neg_one_mul] using r12) (c.middleRow row)
 | uAQG cap row sites =>
  obtain ⟨ι,S,v,t0,t1,p⟩:=sites _ c bare.row
  obtain ⟨h127,h128⟩:=c.eighthRows cap
  rcases split with cc | ⟨a,b,d⟩
  ·exact common.close_uAQG_0 u t0 p h127 h128
  ·exact common.close_uAQG_1 u (c.second a b d) t1 p (by simpa only [Bill77.terminalPoint,neg_one_mul] using r12) h127 h128
 | uAQF cap row sites =>
  obtain ⟨ι,S,v,t0,t1,r,h,p⟩:=sites _ c bare.row
  rcases split with cc | ⟨a,b,d⟩
  ·exact common.close_uAQF_0 u t0 r h p
    (by simpa only [Bill77.terminalPoint,neg_one_mul,sub_eq_add_neg,add_comm] using r68)
    (by simpa only [Bill77.terminalPoint,neg_one_mul] using r105) (c.flatRow row) (c.flatFee cap)
  ·exact common.close_uAQF_1 u (c.second a b d) t1 r h p
    (by simpa only [Bill77.terminalPoint,neg_one_mul,sub_eq_add_neg,add_comm] using r68)
    (by simpa only [Bill77.terminalPoint,neg_one_mul] using r105) (c.flatRow row) (c.flatFee cap)
 | u3lo63 j8 cap fee direct cover row sites =>
  obtain ⟨m,rfl,mn,site⟩:=sites
  have cm:=Bill77.terminalPoint_coordinates A B r g m 0 0 0 0 0
  obtain ⟨thin,plane,ι,S,v,t0,t1,r,h⟩:=site _ cm rfl bare.row
  have k:=cm.degreeRows77 bare.row bare.hz
  have um:=unpaid m 0 0 0 0 0
  have shared:=cm.sharedFee77 mn fee direct cover
  have h148:=cm.thirdRow cap
  have h152:=cm.jointRow row
  rcases split with cc | ⟨a,b,d⟩
  ·exact k.close_u3lo63_0 um t0 r h
    (by simpa only [Bill77.terminalPoint,neg_one_mul] using r12) (cm.first cc)
    (by simpa only [Bill77.terminalPoint,neg_one_mul,sub_eq_add_neg,add_comm] using r68)
    (by simpa only [Bill77.terminalPoint,neg_one_mul] using neg_nonpos.mpr nn.2.2.2.1)
    (by simpa only [Bill77.terminalPoint,neg_one_mul,sub_eq_add_neg,add_comm] using r83)
    (by simpa only [Bill77.terminalPoint,neg_one_mul] using r105) thin (plane cc) h148 h152 shared
  ·exact k.close_u3lo63_1 um (cm.second a b d) t1 r h
    (by simpa only [Bill77.terminalPoint,neg_one_mul] using r12)
    (by simpa only [Bill77.terminalPoint,neg_one_mul,sub_eq_add_neg,add_comm] using r68)
    (by simpa only [Bill77.terminalPoint,neg_one_mul,sub_eq_add_neg,add_comm] using r83)
    (by simpa only [Bill77.terminalPoint,neg_one_mul] using r105) thin h148 h152 shared
 | e8lo63 cap r0 r1 r2 r3 r4 n24 n25 marked alt =>
  obtain ⟨cr,mk,pu,ou,j8,atPoint⟩:=nativeJoint77 bare.row bare.hz extra gate alt r0
  have coords:=Bill77.terminalPoint_coordinates A B r g j8 pu ou cr mk 0
  have count:=Bill77.terminalPoint_counts A B r g j8 pu ou cr mk 0 (Int.ofNat_le.mpr bound)
  exact coords.closeEighth77 bare (unpaid j8 pu ou cr mk 0)
   (Int.ofNat_le.mpr (T60.tailCount77 D)) count.2.2.1 count.2.2.2.2
   roots atPoint cap r0 r1 r2 r3 r4 n24 n25 marked
theorem reviewBill77 {data:A.TerminalData B r} {j:ℕ} {J:K[X]}
 (rows:DegreeRows (terminalCoordinates A B r))
 (hz:((uby.denominator (D.gj 2)).natDegree:ℚ)<=terminalCoordinates A B r 8)
 (hs:let x:=terminalCoordinates A B r
  1000*x 1+1300*(2*x 4+x 5)<=318339000+1197*x 6)
 (ht:let x:=terminalCoordinates A B r
  1000*x 1+1317*(x 4+x 5)<=322017000+1145*x 6)
 (extra:StableGuard63 (terminalCoordinates A B r) (uby.denominator (D.gj 2)).natDegree)
 (tickets:Bill77.Unpaid77 A B r)
 (gate:uqt (terminalCoordinates A B r) (uby.denominator (D.gj 2)).natDegree)
 (nb : ¬T60.uoJ A B r)
 (branch:T60.NativeReceipt77 data j J\/T60.uoJ A B r) :
 let x:=terminalCoordinates A B r
 let z:ℚ:=(uby.denominator (D.gj 2)).natDegree
 terminalPrices x z:=by
 intro x z
 have n:=branch.resolve_right nb
 rcases uCBz rows hz hs ht extra gate n.bill with paid | ⟨miss,pending⟩
 ·exact paid
 have bare:weY x z:=⟨rows,hz,hs,ht,
  lt_of_not_ge fun h => miss (.inr (.inr h)),
  lt_of_not_ge fun h => miss (.inr (.inl h)),
  lt_of_not_ge fun h => miss (.inl h)⟩
 exact (settleNative77 n.ledger.rootCount bare extra tickets gate pending).elim
theorem uDiC77 (input:NativeInputs A r) (zero:A.secondPhi B=0) (nb:¬T60.uoJ A B r)
 (short39:1000*((D.W_F:ℤ)-5242874)+1300*(2*(D.n0:ℤ)+(D.n1:ℤ))<=318339000+1197*(D.n3:ℤ))
 (tight42:1000*((D.W_F:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ))<=322017000+1145*(D.n3:ℤ))
 (extra65:StableGuard63 (terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ))
 (tickets:Bill77.Unpaid77 A B r)
 (e8gate:uqt (terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ)):
 terminalPrices (terminalCoordinates A B r)
  ((uby.denominator (D.gj 2)).natDegree:ℚ)\/
  url (terminalCoordinates A B r):=by
 obtain ⟨data⟩:=A.u4y B input.p0 input.bn r input.p2 input.q2 input.r2
  input.Tn zero input.norm input.width
 have rows:=u7r data input
 have hz:=uAHe (A:=A) (B:=B) (r:=r)
 have hshort:let x:=terminalCoordinates A B r
  1000*x 1+1300*(2*x 4+x 5)<=318339000+1197*x 6:=by
  have c:=Int.cast_le (R:=ℚ).mpr short39
  simp only[terminalCoordinates]
  push_cast at c ⊢
  exact c
 have htight:let x:=terminalCoordinates A B r
  1000*x 1+1317*(x 4+x 5)<=322017000+1145*x 6:=by
  have c:=Int.cast_le (R:=ℚ).mpr tight42
  simp only[terminalCoordinates]
  push_cast at c ⊢
  exact c
 obtain ⟨j,J,e,_,Jn,en,_,gPow,dPow,df⟩:=A.uBFf B input.bn input.width
 rcases T60.alternatives77 data input j J e Jn en gPow dPow df with bill | ⟨j4,f,hf⟩
 ·exact .inl (reviewBill77 rows hz hshort htight extra65 tickets e8gate nb bill)
 ·rcases uD1F data input j j4 J e Jn en df gPow dPow f hf with cor | h
  ·exact Or.inr cor
  ·exact (nb h).elim
end
section
set_option maxHeartbeats 2000000
theorem uBUt (input:NativeInputs A r) (zero:A.secondPhi B=0)
 (short39:1000*((D.W_F:ℤ)-5242874)+1300*(2*(D.n0:ℤ)+(D.n1:ℤ))<=318339000+1197*(D.n3:ℤ))
 (tight42:1000*((D.W_F:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ))<=322017000+1145*(D.n3:ℤ))
 (no:¬terminalPrices (terminalCoordinates A B r)
  ((uby.denominator (D.gj 2)).natDegree:ℚ)):
 weY (terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ):=by
 obtain ⟨data⟩:=A.u4y B input.p0 input.bn r input.p2 input.q2 input.r2
  input.Tn zero input.norm input.width
 have rows:=u7r data input
 have hz:=uAHe (A:=A) (B:=B) (r:=r)
 have hshort:let x:=terminalCoordinates A B r
  1000*x 1+1300*(2*x 4+x 5)<=318339000+1197*x 6:=by
  have c:=Int.cast_le (R:=ℚ).mpr short39
  simp only[terminalCoordinates]
  push_cast at c ⊢
  exact c
 have htight:let x:=terminalCoordinates A B r
  1000*x 1+1317*(x 4+x 5)<=322017000+1145*x 6:=by
  have c:=Int.cast_le (R:=ℚ).mpr tight42
  simp only[terminalCoordinates]
  push_cast at c ⊢
  exact c
 exact ⟨rows,hz,hshort,htight,
  lt_of_not_ge (fun h=>no (Or.inr (Or.inr h))),lt_of_not_ge (fun h=>no (Or.inr (Or.inl h))),
  lt_of_not_ge (fun h=>no (Or.inl h))⟩
theorem uBhv77 (input:NativeInputs A r) (zero:A.secondPhi B=0) (nb:¬T60.uoJ A B r)
 (short39:1000*((D.W_F:ℤ)-5242874)+1300*(2*(D.n0:ℤ)+(D.n1:ℤ))<=318339000+1197*(D.n3:ℤ))
 (tight42:1000*((D.W_F:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ))<=322017000+1145*(D.n3:ℤ))
 (extra65:StableGuard63 (terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ))
 (tickets:Bill77.Unpaid77 A B r)
 (e8gate:uqt (terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ))
 (no:¬terminalPrices (terminalCoordinates A B r)
  ((uby.denominator (D.gj 2)).natDegree:ℚ)):
 Core48 (terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ):=by
 have cor:=(uDiC77 input zero nb short39 tight42 extra65 tickets e8gate).resolve_left no
 have b:=uBUt input zero short39 tight42 no
 exact ⟨b.row,b.hz,b.short39,b.tight42,cor,b.op1,b.op2,b.op3⟩
