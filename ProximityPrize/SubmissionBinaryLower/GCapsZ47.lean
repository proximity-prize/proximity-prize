import ProximityPrize.SubmissionBinaryLower.ExpenseGoal69
import ProximityPrize.SubmissionBinaryLower.Bare69
import ProximityPrize.SubmissionBinaryLower.GroupOfAlphaWallGlobal6434
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalLossE6410
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.u50
open Polynomial ubl lY Fl ubQ
open ufC jZ
open ProximityPrize.SubmissionBinaryLower.BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 4000
def u9y(degR zDen degK degU Qk nLow nThree:ℚ):Prop:=
 40*524288-40*degR+28*zDen <=
  12*degK+50*degU-15*Qk+72*nLow-120*nThree
theorem l1i{kind:oY}{n:TerminalPointNumbers}
  (pr:aaH kind n)
  (j:ℕ)(hj:4<=j)
  (b c:ℤ):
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
  b % 2=0 ->
  60*v-36*δ<=12*K+25*r-20*w-9*e+6*c:=by
 intro H r w δ v G K e hGdiv hzdiv hc hb_eq hb_ev
 obtain⟨hH16,hH16d,hH3,_⟩:=ayb j hj
 obtain⟨hc0,hG_cases,hG_2H⟩:=unj H G c hH16 pr.second_numerator_nonneg hGdiv hc
 obtain⟨hr_eq,hθ0,hK_lo,aCN,hshift_gt,he1,hδ01,hv01,hv1,hGpos_δ1⟩:=uod pr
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
  obtain⟨ho0,hr0,hδ1_e0,hw_le,_,hv1_A⟩:=ul6 pr hG0
  rcases hv01 with hv0 | hv1'
  ·rcases hδ01 with hδ0 | hδ1
   ·rcases he01 with he0 | he1'
    ·linarith only[hc0,aCN,hw_le,hr0,hv0,hδ0,he0]
    ·have hr1:=he1 hδ0 he1'
     have hθ1:1<=n.wronskianOrder:=by
      have:=pr.wronskian;have:=pr.first_numerator_nonneg
      have:=pr.second_factor;omega
     by_cases h2w:2*w>r
     ·have fresh81_hsg:=hshift_gt (by linarith only[h2w,hδ0])
      linarith only[hc0,fresh81_hsg,hw_le,hr1,hθ1,hv0,hδ0,he1']
     ·linarith only[hc0,aCN,h2w,hr1,hv0,hδ0,he1']
   ·have he0:=hδ1_e0 hδ1
    linarith only[hc0,aCN,hw_le,hr0,hv0,hδ1,he0]
  ·obtain⟨hδ0,_,h2Kw,_,_⟩:=hv1 hv1'
   obtain⟨hr2,hwle0,_⟩:=hv1_A hv1'
   linarith only[hc0,h2Kw,hr2,hwle0,hv1',hδ0,he_le1]
 ·
  have hGpos:0<G:=by rcases hG_pos_cases with h' | h'<;>linarith only[h',hH16]
  have hz0:n.secondDenominator=0:=by rcases pr.coprime_second with h' | h'<;>omega
  by_cases hwr:w<=r
  ·
   rcases hv01 with hv0 | hv1'
   ·rcases hδ01 with hδ0 | hδ1
    ·rcases he01 with he0 | he1'
     ·linarith only[hc0,aCN,hwr,hr_lo,hv0,hδ0,he0]
     ·have hr1:=he1 hδ0 he1'
      have hθ1:1<=n.wronskianOrder:=by
       have:=pr.wronskian;have:=pr.first_numerator_nonneg
       have:=pr.uiX;have:=pr.second_factor;omega
      by_cases h2w:2*w>r
      ·have fresh81_hsg:=hshift_gt (by linarith only[h2w,hδ0])
       linarith only[hc0,fresh81_hsg,hwr,hr1,hθ1,hv0,hδ0,he1']
      ·linarith only[hc0,aCN,h2w,hr1,hv0,hδ0,he1']
    ·linarith only[hc0,aCN,hwr,hr_lo,hv0,hδ1,he_le1]
   ·obtain⟨hδ0,_,h2Kw,_,_⟩:=hv1 hv1'
    have hr2:2<=r:=by
     by_cases hC:n.crossPolynomial<G
     ·exact(ukb pr hGpos hC).2.2.2.2 hv1'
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
   obtain⟨hC,huC,hθr,hr0,hmain_or_corner⟩:=uwK pr (by omega) hwr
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
      ·have⟨hδ0,ha1,h2Kw,_,_⟩:=hv1 hv1'
       linarith only[hGH,hH16,hc0,hw_eq,h2Kw,h10r8,ha1,hv1',hδ0,he_le1]
     ·have h4K6:6*H+4*r-4*w<=4*K:=by
       have hHb6:6*H<=H*b:=by nlinarith only[hb6,hH16]
       linarith only[hHb6,hb_eq,hz0]
      let t:=3*r-2*H
      have ht_lo:n.leading-δ+4*v<=t:=by
       dsimp only[t];linarith only[hw_2r,hw_eq,hGH]
      have h5a:5*n.leading<=3*t-2*e+5*δ+2:=by
       dsimp only[t];linarith only[h5w,hw_eq,hGH]
      have ht_ne0:t % 3≠0:=hTg r H hH3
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
           have hHev:H % 2=0:=by obtain⟨q,hq⟩:=hH16d;omega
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
      ·have⟨hδ0,ha1,_,_,_⟩:=hv1 hv1'
       linarith only[hc0,hLE_t,ht_lo,ha1,hv1',hδ0,he_le1]
    ·have⟨hc23,_⟩:=hG_2H hG2H
     rcases hv01 with hv0 | hv1'
     ·linarith only[hG2H,hH16,hc23,hw_eq,ha0,h2K,hw_2r,h5w,hv0,hδ_ge0,he_ge0,he_le1]
     ·have⟨hδ0,_,h2Kw,_,_⟩:=hv1 hv1'
      linarith only[hG2H,hH16,hc23,hw_eq,ha0,h2Kw,hw_2r,h5w,hv1',hδ0,he_ge0,he_le1]
   ·
    have he1':=hGpos_δ1 hGpos hδ1
    have hr1:r=1:=by dsimp only[r] at hr0 hr_le1 ⊢;omega
    linarith only[hc0,hδ1,hv0,hw_r1,hK_m1,hr1,he1']
section GlobalBridgeCuts
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
private lemma jRH(f:K[X])(h:f≠0):ji f≠0:=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h
variable {D:kA}{s:pX D}{p q r:K[X]}{R T:E}
variable {A:CQ s p q R T}
variable {B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q}
theorem hCe
  (data:A.OR B r)(p0:s.P0≠0)(bn:D.gj 1≠0)(qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative)(r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Tn:T≠0)(norm:(D.f1.map ji).eval (Ec s)/ji (D.gj 2) =
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<537681)
  (cap: ∀ i,D.k i<=3)
  (aij: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (j:ℕ)(level:4<=j)(J e:K[X])(Jn:J≠0)(en:e≠0)(df:(J*e).derivative≠0)
  (gPow:A.tA B=J^(2^j))(dPow:B.den=e^(2^j))
  (C₄ root:EL)(cPow:C₄^4=ext (A.apl B)*ext data.S*ext (A.Rq B))
  (ratioPow:upA A B j e C₄=root^(2^(j-4)))
  (hdr0:rationalDerivative root=0):
  let degR:ℚ:=jO R
  let zDen:ℚ:=(B.den.natDegree:ℤ)
  let degK:ℚ:=jO (PE p q r)
  let Qk:ℚ:=((Kr (C A.eta) B.num B.den).natDegree:ℤ)
  let degU:ℚ:=(jO A.P:ℚ)+(jO B.next:ℚ)+Qk
  let nLow:ℚ:=((D.n0+D.n1:ℕ):ℤ)
  let nThree:ℚ:=(D.n3:ℤ)
  u9y degR zDen degK degU Qk nLow nThree:=by
 let H:ℤ:=((2^j:ℕ):ℤ)
 have lift (w:E)(wn:w≠0):ext w≠0:=(_root_.map_ne_zero ext).mpr wn
 have Dn:=lift _ data.abU
 have Vn:=lift _ data.aMX
 have Sn:=lift _ data.aL9
 have Yn:=lift _ (A.ulL B)
 have zn:(ext (ji e))^(2^(j-2))≠0:=pow_ne_zero _ (lift _ (jRH _ en))
 have cn:C₄≠0:=fun z=>mul_ne_zero (mul_ne_zero Vn Sn) Yn
  (by rw[<- cPow,z,zero_pow (by decide)])
 have ratioN:upA A B j e C₄≠0:=div_ne_zero (mul_ne_zero zn (mul_ne_zero Dn Vn)) cn
 have rn:root≠0:=fun hz=>ratioN (by rw[ratioPow,hz,zero_pow (by positivity)])
 have hb_even_all: ∀ x:L,ord x root % 2=0:=
  (utr root rn).2.2.2.2.2.1 hdr0
 let gV:=ext (ji (A.tA B))
 let rV:=ext R
 let kV:=ext A.adO
 let dV:=ext (A.aeo B)
 let yV:=ext (A.Rq B)
 let GA:Finset L:=
  ((HQ gV∪HQ rV)∪(HQ kV∪HQ dV)) ∪
  (HQ yV∪uil D)
 have hsub_g:HQ gV⊆GA:=by intro x hx;simp only[GA,Finset.mem_union,hx,true_or,or_true]
 have hsub_r:HQ rV⊆GA:=by intro x hx;simp only[GA,Finset.mem_union,hx,true_or,or_true]
 have hsub_k:HQ kV⊆GA:=by intro x hx;simp only[GA,Finset.mem_union,hx,true_or,or_true]
 have hsub_d:HQ dV⊆GA:=by intro x hx;simp only[GA,Finset.mem_union,hx,true_or,or_true]
 have hsub_y:HQ yV⊆GA:=by intro x hx;simp only[GA,Finset.mem_union,hx,true_or,or_true]
 have hsub_th:uil D⊆GA:=by intro x hx;simp only[GA,Finset.mem_union,hx,true_or,or_true]
 have hpoint: ∀ x∈GA,
   60*PA D x-36*Fb D x <=
    12*ord x kV+25*(2*ord x dV+ord x yV) -
    20*(ord x gV-ord x rV)-9*ord x yV +
    6*uf0 j J x:=by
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
  have hGdiv:H∣(data.Em x m).secondNumerator:=
   Int.dvd_iff_emod_eq_zero.mpr hpowG.2.1
  have hzdiv:H∣(data.Em x m).secondDenominator:=
   Int.dvd_iff_emod_eq_zero.mpr hpowE.2.1
  have hc_eq:uf0 j J x =
    (data.Em x m).secondNumerator-H*((data.Em x m).secondNumerator/H % 2):=by
   change uf0 j J x =
    ord x (ext (ji (A.tA B)))-H*(ord x (ext (ji (A.tA B)))/H % 2)
   have hGdiv':((2^j:ℕ):ℤ)∣ord x (ext (ji (A.tA B))):=hGdiv
   dsimp only[H]
   rw[hpowG.2.2.1,mul_sub,Int.mul_ediv_cancel' hGdiv']
  have hb_eq:=u1K data j level e en dPow C₄ root cPow ratioPow rn x m pr
  exact l1i pr j level (ord x root) (uf0 j J x)
   hGdiv hzdiv hc_eq hb_eq (hb_even_all x)
 have hsum:=Finset.sum_le_sum hpoint
 simp only[Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,
  Fh gV GA hsub_g,Fh rV GA hsub_r,
  Fh kV GA hsub_k,Fh dV GA hsub_d,
  Fh yV GA hsub_y] at hsum
 have hth_sum:=uo9 D cap GA hsub_th
 have hlow_sum:=umP D GA
 have hc_cap:=u09 A B j J e Jn en df gPow dPow GA
 obtain⟨hdG,hdK,hdY,hdR,hdD⟩:=utx data bn qn q2 width
 have hInt:
   40*524288-40*jO R+28*(B.den.natDegree:ℤ) <=
    12*jO (PE p q r) +
    50*(jO A.P+jO B.next+((Kr (C A.eta) B.num B.den).natDegree:ℤ)) -
    15*((Kr (C A.eta) B.num B.den).natDegree:ℤ) +
    72*((D.n0+D.n1:ℕ):ℤ)-120*(D.n3:ℤ):=by
  rw[hth_sum,hdG,hdY,hdR] at hsum
  linarith only[hsum,hlow_sum,hc_cap,hdK,hdD]
 have hQ:=Int.cast_le (R:=ℚ).mpr hInt
 push_cast at hQ
 unfold u9y
 push_cast
 linarith only[hQ]
theorem l6j
  (data:A.OR B r)(p0:s.P0≠0)(bn:D.gj 1≠0)(qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative)(r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Tn:T≠0)(norm:(D.f1.map ji).eval (Ec s)/ji (D.gj 2) =
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<537681)
  (cap: ∀ i,D.k i<=3)
  (aij: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (j:ℕ)(level:4<=j)(J e:K[X])(Jn:J≠0)(en:e≠0)(df:(J*e).derivative≠0)
  (gPow:A.tA B=J^(2^j))(dPow:B.den=e^(2^j))
  (C₄ root:EL)(cPow:C₄^4=ext (A.apl B)*ext data.S*ext (A.Rq B))
  (ratioPow:upA A B j e C₄=root^(2^(j-4))):
  let degR:ℚ:=jO R
  let zDen:ℚ:=(B.den.natDegree:ℤ)
  let degK:ℚ:=jO (PE p q r)
  let Qk:ℚ:=((Kr (C A.eta) B.num B.den).natDegree:ℤ)
  let degU:ℚ:=(jO A.P:ℚ)+(jO B.next:ℚ)+Qk
  let nLow:ℚ:=((D.n0+D.n1:ℕ):ℤ)
  let nThree:ℚ:=(D.n3:ℤ)
  u9w degR zDen degK degU Qk nLow nThree \/
  (rationalDerivative root≠0/\ajD (J.map jK) (e.map jK)
   (ratModel root).num (ratModel root).denom=0) \/
  (u9x degR zDen degK degU Qk nLow nThree ((D.n1:ℤ):ℚ) /\
   u9y degR zDen degK degU Qk nLow nThree /\
   dhq degR zDen degK degU Qk nLow nThree/\rationalDerivative root=0):=by
 by_cases hdr:rationalDerivative root=0
 ·exact Or.inr (Or.inr ⟨
   hCb data p0 bn qn p2 q2 r2 Tn norm
    width cap aij j level J e Jn en df gPow dPow C₄ root cPow ratioPow hdr,
   hCe data p0 bn qn p2 q2 r2 Tn norm
    width cap aij j level J e Jn en df gPow dPow C₄ root cPow ratioPow hdr,
   fue data p0 bn qn p2 q2 r2 Tn norm
    width cap aij j level J e Jn en df gPow dPow C₄ root cPow ratioPow,hdr⟩)
 ·by_cases hR:ajD (J.map jK) (e.map jK) (ratModel root).num (ratModel root).denom=0
  ·exact Or.inr (Or.inl ⟨hdr,hR⟩)
  ·exact Or.inl (hCd data p0 bn qn p2 q2 r2 Tn norm
    width cap aij j level J e Jn en df gPow dPow C₄ root cPow ratioPow hdr hR)
end GlobalBridgeCuts
def edu(x:ℕ→ℚ):Prop:=
 u9w (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 6)
def hEw(x:ℕ→ℚ):Prop:=
 dhq (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 6)
def fmP(x:ℕ→ℚ):Prop:=
 u9x (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 6) (x 5)
def fmQ(x:ℕ→ℚ):Prop:=
 u9y (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 6)
end ProximityPrize.SubmissionBinaryLower.u50
namespace ProximityPrize.SubmissionBinaryLower.ucl
open Polynomial ubl lY Fl ubQ
section
open ufC jZ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1500000
set_option maxRecDepth 5500
attribute [local irreducible] jF
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
private theorem mo6{D:kA}{z:L}{k:oY}
  (Sp:ax8 D z k):
  k.u4o=cMs D z:=by
 have t:=Sp.aiF.2.2
 unfold cMs
 rw[t]
 cases Sp with
 | exterior n=>
  simp only[fyz _ _ n]
  decide
 | high j jj eq _=>
  simp only[bgJ _ _ _ jj,eq,show (2:ℕ)≠0 by decide,show (2:ℕ)≠1 by decide,ite_false]
  decide
 | exception j jj ex=>
  simp only[bgJ _ _ _ jj,ex.1,show (2:ℕ)≠0 by decide,show (2:ℕ)≠1 by decide,ite_false]
  decide
 | three j jj eq=>
  simp only[bgJ _ _ _ jj,eq,show (3:ℕ)≠0 by decide,show (3:ℕ)≠1 by decide,ite_false]
  decide
 | one j jj eq=>
  simp only[bgJ _ _ _ jj,eq,show (1:ℕ)≠0 by decide,ite_true,ite_false]
  decide
 | zero j jj eq=>
  simp only[bgJ _ _ _ jj,eq,show (0:ℕ)≠1 by decide,ite_true,ite_false]
  decide
variable {D:kA}{s:pX D}{p q r:K[X]}{R T:E}
variable {A:CQ s p q R T}
variable {B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q}
private theorem l0n:
  4*(B.den.natDegree:ℚ)+(jO (A.Rq B):ℚ) =
   pU A B r 15+2*pU A B r 18-4*pU A B r 19:=by
 rw[uqq (A:=A) (B:=B) (r:=r)]
 have src:=umx (A:=A) (B:=B) (r:=r)
 have h:(jO (A.Rq B):ℚ)=jH (pU A B r):=by
  rw[CQ.Rq,spatialDegree_algebraMap]
  exact_mod_cast src
 rw[h,jH]
 ring
private theorem mkY(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (j:ℕ)(J e:K[X])(Jn:J≠0)(en:e≠0)(df:(J*e).derivative≠0)
  (gPow:A.tA B=J^(2^j))(dPow:B.den=e^(2^j))(MA:Finset L):
  4*(∑ x∈MA,uf0 j J x) <=
   4*(B.den.natDegree:ℤ)+jO (A.Rq B):=by
 rw[CQ.Rq,spatialDegree_algebraMap]
 exact u09 A B j J e Jn en df gPow dPow MA
private theorem l6h
  (data:A.OR B r)(p0:s.P0≠0)(bn:D.gj 1≠0)(qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative)(r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Tn:T≠0)(norm:(D.f1.map ji).eval (Ec s)/ji (D.gj 2)=
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<537681)
  (cap: ∀ i,D.k i<=3)
  (aij: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (j:ℕ)(level:4<=j)(J e:K[X])(Jn:J≠0)(en:e≠0)
  (gPow:A.tA B=J^(2^j))(dPow:B.den=e^(2^j))
  (C₄ root:G)(cPow:C₄^4=ext (A.apl B)*ext data.S*ext (A.Rq B))
  (ratioPow:upA A B j e C₄=root^(2^(j-4)))(x:L):
  let μ:=ord x (ext (ji J))
  11*(ord x (ext (ji (A.tA B)))-ord x (ext R))<=
   3*ord x (ext (PE p q r))+
   30*ord x (ext (A.aeo B))+6*ord x (ext (A.Rq B))+
   3*((2^j:ℕ):ℤ)*(μ-μ%2)+cMs D x:=by
 let ratio:=upA A B j e C₄
 let d:=ext (A.aeo B)
 let v:=ext (A.apl B)
 let S:=ext data.S
 let y:=ext (A.Rq B)
 let zd:=ext (ji B.den)
 let z:=(ext (ji e))^(2^(j-2))
 have nz₀ (f:E)(h:f≠0):ext f≠0:=(_root_.map_ne_zero ext).mpr h
 have dn:=nz₀ _ data.abU
 have vn:=nz₀ _ data.aMX
 have sn:=nz₀ _ data.aL9
 have yn:=nz₀ _ (A.ulL B)
 have zn:z≠0:=pow_ne_zero _ (nz₀ _ (adZ en))
 have cn:C₄≠0:=fun z=>mul_ne_zero (mul_ne_zero vn sn) yn
  (by rw[<-cPow,z,zero_pow (by decide)])
 have ratioN:ratio≠0:=div_ne_zero (mul_ne_zero zn (mul_ne_zero dn vn)) cn
 have rn:root≠0:=fun e=>ratioN (by unfold ratio;rw[ratioPow,e,zero_pow (by positivity)])
 have pow:(2:ℕ)^(j-2)*4=2^j:=by
  rw[<-show (2:ℕ)^2=4 by decide,<-pow_add,Nat.sub_add_cancel ((by decide:2<=4).trans level)]
 have zEq:z^4=zd:=by unfold z zd;rw[<-pow_mul,pow,dPow,map_pow,map_pow]
 have ordR:=hTI x d v S y zd z C₄ dn vn sn yn zn cn zEq cPow
 have ordBase:ord x ratio=((2^(j-4):ℕ):ℤ)*ord x root:=by
  unfold ratio
  rw[ratioPow,tI x rn]
 have gap:=mLt j level (ord x ratio) (ord x root) ordBase
 obtain⟨kind,Sp⟩:=ujT D cap x
 obtain⟨m,pr⟩:=data.alx p0 bn qn p2 q2 r2 Tn norm width cap aij x Sp
 dsimp only
 rw[<-mo6 Sp]
 have nativeCharge:=uk9 j J Jn x
 dsimp only at nativeCharge
 rw[<-gPow] at nativeCharge
 have hH:(16:ℤ)<=((2^j:ℕ):ℤ):=by
  have base:16<=(2^j:ℕ):=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) level
  exact_mod_cast base
 have h:=pr.l1A (ord x ratio) ((2^j:ℕ):ℤ) (uf0 j J x)
  hH ordR nativeCharge.2.2.2.1 nativeCharge.2.2.2.2.1 nativeCharge.2.2.2.2.2.1
  nativeCharge.2.2.2.2.2.2 gap
 have charge:3*uf0 j J x=3*((2^j:ℕ):ℤ)*
   (ord x (ext (ji J))-ord x (ext (ji J))%2):=by
  unfold uf0
  rw[LD]
  ring
 rwa [charge] at h
theorem l6g
  (data:A.OR B r)(p0:s.P0≠0)(bn:D.gj 1≠0)(qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative)(r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Tn:T≠0)(norm:(D.f1.map ji).eval (Ec s)/ji (D.gj 2) =
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<537681)
  (cap: ∀ i,D.k i<=3)
  (aij: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (j:ℕ)(level:4<=j)(J e:K[X])(Jn:J≠0)(en:e≠0)(df:(J*e).derivative≠0)
  (gPow:A.tA B=J^(2^j))(dPow:B.den=e^(2^j))
  (C₄ root:G)(cPow:C₄^4=ext (A.apl B)*ext data.S*ext (A.Rq B))
  (ratioPow:upA A B j e C₄=root^(2^(j-4))):
  let x:=pU A B r
  44*(524288-x 14)+16*x 18-22*x 19 <=
   12*x 10+60*x 17+27*x 15+4*(-13*x 6+28*x 5+30*x 4):=by
 let g:=ji (A.tA B)
 let kd:=PE p q r
 let v:=A.aeo B
 let y:=A.Rq B
 let MA:=HQ (ext g)∪(HQ (ext R)∪(HQ (ext kd) ∪
  (HQ (ext v)∪(HQ (ext y) ∪
  (uil D∪(uwH (fun i=>D.k i=1)∪uwH (fun i=>D.k i=0)))))))
 have hg:HQ (ext g)⊆MA:=Finset.subset_union_left
 have hr:HQ (ext R)⊆MA:=Finset.subset_union_left.trans Finset.subset_union_right
 have hk:HQ (ext kd)⊆MA:=Finset.subset_union_left.trans
  (Finset.subset_union_right.trans Finset.subset_union_right)
 have hv:HQ (ext v)⊆MA:=Finset.subset_union_left.trans
  (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_right))
 have hy:HQ (ext y)⊆MA:=Finset.subset_union_left.trans
  (Finset.subset_union_right.trans (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_right)))
 have markSub:uil D∪(uwH (fun i=>D.k i=1) ∪
   uwH (fun i=>D.k i=0))⊆MA:=
  Finset.subset_union_right.trans (Finset.subset_union_right.trans (Finset.subset_union_right.trans
   (Finset.subset_union_right.trans Finset.subset_union_right)))
 have ht:=Finset.subset_union_left.trans markSub
 have ho:=Finset.subset_union_left.trans (Finset.subset_union_right.trans markSub)
 have hz:=Finset.subset_union_right.trans (Finset.subset_union_right.trans markSub)
 have rootMass:=mkY A B j J e Jn en df gPow dPow MA
 have marker:=mKo D cap MA ht ho hz
 have hpt (x:L)(_:x∈MA):
   11*(ord x (ext g)-ord x (ext R)) <=
    3*ord x (ext kd)+30*ord x (ext v)+6*ord x (ext y) +
    3*uf0 j J x+cMs D x:=by
  have h:=l6h data p0 bn qn p2 q2 r2 Tn norm width cap aij
   j level J e Jn en gPow dPow C₄ root cPow ratioPow x
  have hc:3*uf0 j J x=3*((2^j:ℕ):ℤ) *
    (ord x (ext (ji J))-ord x (ext (ji J)) % 2):=by
   unfold uf0;rw[LD];ring
  linarith only[h,hc]
 have hsum:=Finset.sum_le_sum hpt
 simp only[Finset.sum_add_distrib,Finset.sum_sub_distrib,<- Finset.mul_sum,
  Fh (ext g) MA hg,Fh (ext R) MA hr,
  Fh (ext kd) MA hk,Fh (ext v) MA hv,
  Fh (ext y) MA hy,marker] at hsum
 have gn:g≠0:=adZ data.secondG_ne
 have Rn:R≠0:=data.R_eq.symm ▸ mul_ne_zero (adZ data.secondG_ne) data.direction_ne
 rw[uec _ _ gn,uec _ _ Rn,uec _ _ data.bis,
  uec _ _ data.abU,uec _ _ (A.ulL B)] at hsum
 have bnd:44*(jO g-jO R) <=
   12*jO kd+120*jO v+24*jO y +
   3*(4*(B.den.natDegree:ℤ)+jO y) +
   4*(-13*(D.n3:ℤ)+28*(D.n1:ℤ)+30*(D.n0:ℤ)):=by
  linarith only[hsum,rootMass]
 have hb:=Int.cast_le (R:=ℚ).mpr bnd
 push_cast at hb
 have coords:=hB8 data bn qn p0 q2 r2 width
 have hG:=coords.degree_G
 have V:=coords.degree_D
 have YD:=coords.degree_Y
 have M:=l0n (A:=A) (B:=B) (r:=r)
 dsimp only
 change (jO g:ℚ)=_ at hG
 change (jO v:ℚ)=_ at V
 change (jO y:ℚ)=_ at YD
 have hR:pU A B r 14=(jO R:ℚ):=rfl
 have hK:pU A B r 10=(jO kd:ℚ):=rfl
 have hn0:pU A B r 4=(D.n0:ℚ):=rfl
 have hn1:pU A B r 5=(D.n1:ℚ):=rfl
 have hn3:pU A B r 6=(D.n3:ℚ):=rfl
 linarith only[hb,hG,V,YD,M,hR,hK,hn0,hn1,hn3]
end
section
open jZ u50 BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] jF
set_option maxHeartbeats 1400000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:kA}{s:pX D}{p q r:K[X]}{R T:E}
variable {A:CQ s p q R T}
variable {B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q}
section
open ufC
private theorem mfq(data:A.OR B r)(input:aeF A r)
  (j:ℕ)(j4:4<=j)(J e:K[X])(Jn:J≠0)(en:e≠0)(df:(J*e).derivative≠0)
  (gPow:A.tA B=J^(2^j))(dPow:B.den=e^(2^j))
  (f:EL)(hf:rho data=f^(2^(j-2))) :
  let x:=pU A B r
  url x\/T60.uoJ A B r:=by
 have native:=input
 obtain⟨C₄,cp,rp⟩:=hRp data j j4 e dPow f hf
 obtain⟨p0,bn,qn,p2,q2,r2,Tn,norm,width,cap,aij⟩:=input
 have hw:=l6j data p0 bn qn p2 q2 r2 Tn norm width
  cap aij j j4 J e Jn en df gPow dPow C₄ f cp rp
 let x:=pU A B r
 dsimp only at hw
 push_cast at hw
 rw[uqq (A:=A) (B:=B) (r:=r),
  umx (A:=A) (B:=B) (r:=r),
  u5t (A:=A) (B:=B) (r:=r)] at hw
 change edu x\/(rationalDerivative f≠0/\ajD (J.map (algebraMap K L)) (e.map (algebraMap K L)) (ratModel f).num (ratModel f).denom=0)\/(fmP x/\fmQ x/\hEw x/\rationalDerivative f=0) at hw
 have qeq:kH x-524288=(x 18-x 19)/2:=by unfold kH;ring
 change url x\/T60.uoJ A B r
 rcases hw with hI | hII | ⟨_,_,mass,_⟩
 ·left
  unfold edu u9w at hI
  obtain⟨_,cor⟩:=hI
  unfold url kH nJ jH
  linarith only[cor]
 ·right
  exact T60.hJw data native j j4 J e Jn en df gPow dPow f hf hII.1 hII.2
 ·left
  exact mass
theorem mLn[ProximityPrize.SubmissionBinaryLower.ucl.ExpenseProof69](input:aeF A r)(zero:A.ag5 B=0)(nb:¬T60.uoJ A B r)
  (short39:1000*((D.W_F:ℤ)-5242874)+1300*(2*(D.n0:ℤ)+(D.n1:ℤ))<=320796000+1197*(D.n3:ℤ))
  (tight42:1000*((D.W_F:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ))<=324779000+1145*(D.n3:ℤ))
  (extra65:Xu (pU A B r) ((sY.denominator (D.gj 2)).natDegree:ℚ))
  (e8gate:uqt (pU A B r) ((sY.denominator (D.gj 2)).natDegree:ℚ)) :
  a8B (pU A B r)
   ((sY.denominator (D.gj 2)).natDegree:ℚ) \/
   url (pU A B r):=by
 obtain⟨data⟩:=A.u4y B input.p0 input.bn r input.p2 input.q2 input.r2
  input.Tn zero input.norm input.width
 have rows:=u7r data input
 have hz:=djF (A:=A) (B:=B) (r:=r)
 have hshort:let x:=pU A B r
        1000*x 1+1300*(2*x 4+x 5)<=320796000+1197*x 6:=by
  have c:=Int.cast_le (R:=ℚ).mpr short39
  simp only[pU]
  push_cast at c ⊢
  exact c
 have htight:let x:=pU A B r
        1000*x 1+1317*(x 4+x 5)<=324779000+1145*x 6:=by
  have c:=Int.cast_le (R:=ℚ).mpr tight42
  simp only[pU]
  push_cast at c ⊢
  exact c
 have finish:=ExpenseProof69.settle rows hz hshort htight extra65 e8gate
 obtain⟨j,J,e,_,Jn,en,_,gPow,dPow,df⟩:=A.hR3 B input.bn input.width
 rcases T60.enU ExpenseProof69.balanced81 data input j J e Jn en gPow dPow df with OZ | ⟨j4,f,hf⟩
 ·exact Or.inl (finish (OZ.resolve_right nb))
 ·rcases mfq data input j j4 J e Jn en df gPow dPow f hf with cor | h
  ·exact Or.inr cor
  ·exact(nb h).elim
end
section
set_option maxHeartbeats 2000000
theorem liC(input:aeF A r)(zero:A.ag5 B=0)
  (short39:1000*((D.W_F:ℤ)-5242874)+1300*(2*(D.n0:ℤ)+(D.n1:ℤ))<=320796000+1197*(D.n3:ℤ))
  (tight42:1000*((D.W_F:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ))<=324779000+1145*(D.n3:ℤ))
  (no:¬a8B (pU A B r)
   ((sY.denominator (D.gj 2)).natDegree:ℚ)) :
  axw (pU A B r) ((sY.denominator (D.gj 2)).natDegree:ℚ):=by
 obtain⟨data⟩:=A.u4y B input.p0 input.bn r input.p2 input.q2 input.r2
  input.Tn zero input.norm input.width
 have rows:=u7r data input
 have hz:=djF (A:=A) (B:=B) (r:=r)
 have hshort:let x:=pU A B r
        1000*x 1+1300*(2*x 4+x 5)<=320796000+1197*x 6:=by
  have c:=Int.cast_le (R:=ℚ).mpr short39
  simp only[pU]
  push_cast at c ⊢
  exact c
 have htight:let x:=pU A B r
        1000*x 1+1317*(x 4+x 5)<=324779000+1145*x 6:=by
  have c:=Int.cast_le (R:=ℚ).mpr tight42
  simp only[pU]
  push_cast at c ⊢
  exact c
 exact⟨rows,hz,hshort,htight,
  lt_of_not_ge (fun h=>no (Or.inr (Or.inr h))),lt_of_not_ge (fun h=>no (Or.inr (Or.inl h))),
  lt_of_not_ge (fun h=>no (Or.inl h))⟩
theorem lsf[ProximityPrize.SubmissionBinaryLower.ucl.ExpenseProof69](input:aeF A r)(zero:A.ag5 B=0)(nb:¬T60.uoJ A B r)
  (short39:1000*((D.W_F:ℤ)-5242874)+1300*(2*(D.n0:ℤ)+(D.n1:ℤ))<=320796000+1197*(D.n3:ℤ))
  (tight42:1000*((D.W_F:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ))<=324779000+1145*(D.n3:ℤ))
  (extra65:Xu (pU A B r) ((sY.denominator (D.gj 2)).natDegree:ℚ))
  (e8gate:uqt (pU A B r) ((sY.denominator (D.gj 2)).natDegree:ℚ))
  (no:¬a8B (pU A B r)
   ((sY.denominator (D.gj 2)).natDegree:ℚ)) :
  bP7 (pU A B r) ((sY.denominator (D.gj 2)).natDegree:ℚ):=by
 have cor:=(mLn input zero nb short39 tight42 extra65 e8gate).resolve_left no
 obtain⟨data⟩:=A.u4y B input.p0 input.bn r input.p2 input.q2 input.r2
  input.Tn zero input.norm input.width
 have rows:=u7r data input
 have hz:=djF (A:=A) (B:=B) (r:=r)
 have hshort:let x:=pU A B r
        1000*x 1+1300*(2*x 4+x 5)<=320796000+1197*x 6:=by
  have c:=Int.cast_le (R:=ℚ).mpr short39
  simp only[pU]
  push_cast at c ⊢
  exact c
 have htight:let x:=pU A B r
        1000*x 1+1317*(x 4+x 5)<=324779000+1145*x 6:=by
  have c:=Int.cast_le (R:=ℚ).mpr tight42
  simp only[pU]
  push_cast at c ⊢
  exact c
 exact⟨rows,hz,hshort,htight,cor,
  lt_of_not_ge (fun h=>no (Or.inr (Or.inr h))),lt_of_not_ge (fun h=>no (Or.inr (Or.inl h))),
  lt_of_not_ge (fun h=>no (Or.inl h))⟩
