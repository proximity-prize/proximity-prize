import ProximityPrize.SubmissionBinaryLower.AlphaWallHeight6436
import ProximityPrize.SubmissionBinaryLower.GroupOfAlphaWallGlobal6434
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalLossE6410
import ProximityPrize.SubmissionBinaryLower.TJoin60
import ProximityPrize.SubmissionBinaryLower.EvenBridge47







set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1Cuts
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2 B6430Wall1R
open ProximityPrize.SubmissionBinaryLower.BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 4000
def Wall1RowLossEven72_6430 (degR zDen degK degU degY nLow nThree:ℚ):Prop:=
 40*524288-40*degR+28*zDen ≤
  12*degK+50*degU-15*degY+72*nLow-120*nThree
theorem local_wall1_lossEven72_6430 {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (pr:TerminalPointRows kind n)
  (j:ℕ) (hj:4≤j)
  (b c:ℤ):
  let H:ℤ:=((2^j:ℕ):ℤ)
  let r:=2*n.terminalDenominator+n.finalSource
  let w:=n.secondNumerator-n.firstDirection
  let δ:=kind.lowAllowance
  let v:=kind.threeCredit
  let G:=n.secondNumerator
  let K:=n.determinantRoot
  let e:=n.finalSource
  H∣G→H∣n.secondDenominator →
  c=G-H*((G/H) % 2) →
  H*b=4*(n.secondDenominator+K-r+w) →
  b % 2=0 →
  60*v-36*δ≤12*K+25*r-20*w-9*e+6*c:=by
 intro H r w δ v G K e hGdiv hzdiv hc hb_eq hb_ev
 obtain ⟨hH16,hH16d,hH3,_⟩:=H_properties j hj
 obtain ⟨hc0,hG_cases,hG_2H⟩:=charge_properties H G c hH16 pr.second_numerator_nonneg hGdiv hc
 obtain ⟨hr_eq,hθ0,hK_lo,hshift,hshift_gt,he1,hδ01,hv01,hv1,hGpos_δ1⟩:=wall1_basic pr
 have he01:e=0∨e=1:=pr.second_source_simple
 have he_ge0:0≤e:=by rcases he01 with h' | h'<;>linarith only[h']
 have he_le1:e≤1:=by rcases he01 with h' | h'<;>linarith only[h']
 have ha0:0≤n.leading:=pr.leading_nonneg
 have hδ_ge0:0≤δ:=by rcases hδ01 with h' | h'<;>linarith only[h']
 have hδ_le1:δ≤1:=by rcases hδ01 with h' | h'<;>linarith only[h']
 have hr_lo: -δ≤r:=by
  have ho:=pr.source_lower;have hC:=pr.cross_polynomial_nonneg
  linarith only[hr_eq,ho,hC]
 rcases hG_cases with hG0 | hG_pos_cases
 ·
  obtain ⟨ho0,hr0,hδ1_e0,hw_le,_,hv1_A⟩:=wall1_caseA_bounds pr hG0
  rcases hv01 with hv0 | hv1'
  ·rcases hδ01 with hδ0 | hδ1
   ·rcases he01 with he0 | he1'
    ·linarith only[hc0,hshift,hw_le,hr0,hv0,hδ0,he0]
    ·have hr1:=he1 hδ0 he1'
     have hθ1:1≤n.wronskianOrder:=by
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
  by_cases hwr:w≤r
  ·
   rcases hv01 with hv0 | hv1'
   ·rcases hδ01 with hδ0 | hδ1
    ·rcases he01 with he0 | he1'
     ·linarith only[hc0,hshift,hwr,hr_lo,hv0,hδ0,he0]
     ·have hr1:=he1 hδ0 he1'
      have hθ1:1≤n.wronskianOrder:=by
       have:=pr.wronskian;have:=pr.first_numerator_nonneg
       have:=pr.source_lower;have:=pr.second_factor;omega
      by_cases h2w:2*w>r
      ·have hsg:=hshift_gt (by linarith only[h2w,hδ0])
       linarith only[hc0,hsg,hwr,hr1,hθ1,hv0,hδ0,he1']
      ·linarith only[hc0,hshift,h2w,hr1,hv0,hδ0,he1']
    ·linarith only[hc0,hshift,hwr,hr_lo,hv0,hδ1,he_le1]
   ·obtain ⟨hδ0,_,h2Kw,_,_⟩:=hv1 hv1'
    have hr2:2≤r:=by
     by_cases hC:n.crossPolynomial<G
     ·exact (wall1_caseB_lt pr hGpos hC).2.2.2.2 hv1'
     ·push Not at hC
      have hr2G:=(wall1_caseB_ge pr hGpos hC).2.1
      rcases hG_pos_cases with h' | h'<;>linarith only[hr2G,h',hH16,hδ0]
    have hb_ev_split:2≤b∨b≤0:=by omega
    rcases hb_ev_split with hb2 | hb0
    ·have hHb2:2*H≤H*b:=by nlinarith only[hb2,hH16]
     have hKrw8:8≤K-r+w:=by linarith only[hHb2,hb_eq,hz0,hH16]
     linarith only[hc0,hKrw8,hwr,hr2,hv1',hδ0,he_le1]
    ·have hHb0:H*b≤0:=by nlinarith only[hb0,hH16]
     have hKrw0:K-r+w≤0:=by linarith only[hHb0,hb_eq,hz0]
     linarith only[hc0,hKrw0,h2Kw,hr2,hv1',hδ0,he_le1]
  ·
   push Not at hwr
   have hG16:16≤G:=by rcases hG_pos_cases with h' | h'<;>linarith only[h',hH16]
   obtain ⟨hC,huC,hθr,hr0,hmain_or_corner⟩:=wall1_caseC_dichotomy pr (by omega) hwr
   rcases hmain_or_corner with ⟨hw_eq,hm_eq,hw_2r,h2K,h5w,h2K_odd⟩ |
     ⟨hδ1,hv0,hw_r1,hK_m1,hr_le1,_,_⟩
   ·rcases hG_pos_cases with hGH | hG2H
    ·have hb_split:b≤4∨6≤b:=by omega
     rcases hb_split with hb4 | hb6
     ·have h4K_b:4*K=H*b+8*r-8*H-4*n.leading:=by
       linarith only[hb_eq,hz0,hw_eq,hGH]
      have hHb4:H*b≤4*H:=by nlinarith only[hb4,hH16]
      have h10r8:8*H+6*n.leading-6*δ≤10*r:=by
       linarith only[h4K_b,h2K,hw_eq,hGH,hHb4]
      rcases hv01 with hv0 | hv1'
      ·linarith only[hGH,hH16,hc0,hw_eq,h2K,h10r8,ha0,hv0,hδ_ge0,hδ_le1,he_le1]
      ·have ⟨hδ0,ha1,h2Kw,_,_⟩:=hv1 hv1'
       linarith only[hGH,hH16,hc0,hw_eq,h2Kw,h10r8,ha1,hv1',hδ0,he_le1]
     ·have h4K6:6*H+4*r-4*w≤4*K:=by
       have hHb6:6*H≤H*b:=by nlinarith only[hb6,hH16]
       linarith only[hHb6,hb_eq,hz0]
      let t:=3*r-2*H
      have ht_lo:n.leading-δ+4*v≤t:=by
       dsimp only[t];linarith only[hw_2r,hw_eq,hGH]
      have h5a:5*n.leading≤3*t-2*e+5*δ+2:=by
       dsimp only[t];linarith only[h5w,hw_eq,hGH]
      have ht_ne0:t % 3≠0:=sub_mul_three_mod_three_ne_zero r H hH3
      have hLE_t:23*t-32*n.leading-9*e≤12*K+25*r-20*w-9*e:=by
       dsimp only[t];linarith only[h4K6,hw_eq,hGH]
      rcases hv01 with hv0 | hv1'
      ·rcases hδ01 with hδ0 | hδ1
       ·by_cases ht4:4≤t
        ·linarith only[hc0,hLE_t,h5a,ht4,hv0,hδ0,he_ge0,he_le1]
        ·have ht12:t=1∨t=2:=by omega
         rcases ht12 with ht1 | ht2
         ·rcases he01 with he0 | he1'
          ·have hrev:r % 2=0:=by dsimp only[r];omega
           have hHev:H % 2=0:=by obtain ⟨q,hq⟩:=hH16d;omega
           have:(3*r-2*H) % 2=0:=by omega
           have:t % 2=0:=this
           omega
          ·have ha_z:n.leading=0:=by omega
           linarith only[hc0,hLE_t,ht1,ha_z,hv0,hδ0,he1']
         ·have ha_le1:n.leading≤1:=by omega
          linarith only[hc0,hLE_t,ht2,ha_le1,hv0,hδ0,he_le1]
       ·have he1':=hGpos_δ1 hGpos hδ1
        by_cases ht2:2≤t
        ·linarith only[hc0,hLE_t,h5a,ht2,hv0,hδ1,he1']
        ·have ht_m1_1:t = -1∨t=1:=by omega
         rcases ht_m1_1 with htm1 | ht1
         ·have ha_z:n.leading=0:=by omega
          linarith only[hc0,hLE_t,htm1,ha_z,hv0,hδ1,he1']
         ·have ha_le1:n.leading≤1:=by omega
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
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
private lemma nzK_c (f:K[X]) (h:f≠0):planeMap f≠0:=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
theorem native_terminal_wall1_lossEven72_global_6430
  (data:A.TerminalData B r) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Tn:T≠0) (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<501249)
  (cap: ∀ i,D.k i≤3)
  (primitive: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (j:ℕ) (level:4≤j) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
  (C₄ root:EL) (cPow:C₄^4=ext (A.terminalV B)*ext data.S*ext (A.terminalY B))
  (ratioPow:wall1NormalizedV A B j e C₄=root^(2^(j-4)))
  (hdr0:rationalDerivative root=0):
  let degR:ℚ:=spatialDegree R
  let zDen:ℚ:=(B.den.natDegree:ℤ)
  let degK:ℚ:=spatialDegree (nativeDeterminantValue p q r)
  let degY:ℚ:=((alphaY (C A.eta) B.num B.den).natDegree:ℤ)
  let degU:ℚ:=(spatialDegree A.P:ℚ)+(spatialDegree B.next:ℚ)+degY
  let nLow:ℚ:=((D.n0+D.n1:ℕ):ℤ)
  let nThree:ℚ:=(D.n3:ℤ)
  Wall1RowLossEven72_6430 degR zDen degK degU degY nLow nThree:=by
 let H:ℤ:=((2^j:ℕ):ℤ)
 have lift (w:E) (wn:w≠0):ext w≠0:=(_root_.map_ne_zero ext).mpr wn
 have Dn:=lift _ data.den_ne
 have Vn:=lift _ data.terminalV_ne
 have Sn:=lift _ data.S_ne
 have Yn:=lift _ (A.terminalY_ne B)
 have zn:(ext (planeMap e))^(2^(j-2))≠0:=pow_ne_zero _ (lift _ (nzK_c _ en))
 have cn:C₄≠0:=fun z=> mul_ne_zero (mul_ne_zero Vn Sn) Yn
  (by rw[← cPow,z,zero_pow (by decide)])
 have ratioN:wall1NormalizedV A B j e C₄≠0:=div_ne_zero (mul_ne_zero zn (mul_ne_zero Dn Vn)) cn
 have rn:root≠0:=fun hz=> ratioN (by rw[ratioPow,hz,zero_pow (by positivity)])
 have hb_even_all: ∀ x:L,ord x root % 2=0:=
  (ratModel_root_relations root rn).2.2.2.2.2.1 hdr0
 let gV:=ext (planeMap (A.secondG B))
 let rV:=ext R
 let kV:=ext A.terminalK
 let dV:=ext (A.terminalD B)
 let yV:=ext (A.terminalY B)
 let sites:Finset L:=
  ((terminalSupport gV ∪ terminalSupport rV) ∪ (terminalSupport kV ∪ terminalSupport dV)) ∪
  (terminalSupport yV ∪ alphaThreeSites D)
 have hsub_g:terminalSupport gV ⊆ sites:=by intro x hx;simp[sites,hx]
 have hsub_r:terminalSupport rV ⊆ sites:=by intro x hx;simp[sites,hx]
 have hsub_k:terminalSupport kV ⊆ sites:=by intro x hx;simp[sites,hx]
 have hsub_d:terminalSupport dV ⊆ sites:=by intro x hx;simp[sites,hx]
 have hsub_y:terminalSupport yV ⊆ sites:=by intro x hx;simp[sites,hx]
 have hsub_th:alphaThreeSites D ⊆ sites:=by intro x hx;simp[sites,hx]
 have hpoint: ∀ x∈sites,
   60*alphaThreeCredit D x-36*squarePolarAllowance D x ≤
    12*ord x kV+25*(2*ord x dV+ord x yV) -
    20*(ord x gV-ord x rV)-9*ord x yV +
    6*terminalDerivativeCharge j J x:=by
  intro x _
  obtain ⟨kind,atSite⟩:=exists_terminalSiteAt D cap x
  obtain ⟨m,pr⟩:=data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite
  obtain ⟨_,hδ_eq,hv_eq⟩:=atSite.site_values
  rw[hδ_eq,hv_eq]
  have hpowG:=terminal_power_order j J Jn x
  have hpowE:=terminal_power_order j e en x
  dsimp only at hpowG hpowE
  rw[← gPow] at hpowG
  rw[← dPow] at hpowE
  have hGdiv:H∣(data.pointNumbers x m).secondNumerator:=
   Int.dvd_iff_emod_eq_zero.mpr hpowG.2.1
  have hzdiv:H∣(data.pointNumbers x m).secondDenominator:=
   Int.dvd_iff_emod_eq_zero.mpr hpowE.2.1
  have hc_eq:terminalDerivativeCharge j J x =
    (data.pointNumbers x m).secondNumerator-H*((data.pointNumbers x m).secondNumerator/H % 2):=by
   change terminalDerivativeCharge j J x =
    ord x (ext (planeMap (A.secondG B)))-H*(ord x (ext (planeMap (A.secondG B)))/H % 2)
   have hGdiv':((2^j:ℕ):ℤ)∣ord x (ext (planeMap (A.secondG B))):=hGdiv
   dsimp only[H]
   rw[hpowG.2.2.1,mul_sub,Int.mul_ediv_cancel' hGdiv']
  have hb_eq:=wall1_local_b_eq data j level e en dPow C₄ root cPow ratioPow rn x m pr
  exact local_wall1_lossEven72_6430 pr j level (ord x root) (terminalDerivativeCharge j J x)
   hGdiv hzdiv hc_eq hb_eq (hb_even_all x)
 have hsum:=Finset.sum_le_sum hpoint
 simp only[Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
  terminal_sum_degree gV sites hsub_g,terminal_sum_degree rV sites hsub_r,
  terminal_sum_degree kV sites hsub_k,terminal_sum_degree dV sites hsub_d,
  terminal_sum_degree yV sites hsub_y] at hsum
 have hth_sum:=sum_three_credit D cap sites hsub_th
 have hlow_sum:=sum_allowance_le D sites
 have hc_cap:=second_ratio_even_root_cap_tight A B j J e Jn en df gPow dPow sites
 obtain ⟨hdG,hdK,hdY,hdR,hdD⟩:=wall1_global_degrees data bn qn q2 width
 have hInt:
   40*524288-40*spatialDegree R+28*(B.den.natDegree:ℤ) ≤
    12*spatialDegree (nativeDeterminantValue p q r) +
    50*(spatialDegree A.P+spatialDegree B.next+((alphaY (C A.eta) B.num B.den).natDegree:ℤ)) -
    15*((alphaY (C A.eta) B.num B.den).natDegree:ℤ) +
    72*((D.n0+D.n1:ℕ):ℤ)-120*(D.n3:ℤ):=by
  rw[hth_sum,hdG,hdY,hdR] at hsum
  linarith only[hsum,hlow_sum,hc_cap,hdK,hdD]
 have hQ:=Int.cast_le (R:=ℚ).mpr hInt
 push_cast at hQ
 unfold Wall1RowLossEven72_6430
 push_cast
 linarith only[hQ]
theorem native_terminal_wall1_complete_global_6436
  (data:A.TerminalData B r) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Tn:T≠0) (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<501249)
  (cap: ∀ i,D.k i≤3)
  (primitive: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (j:ℕ) (level:4≤j) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
  (C₄ root:EL) (cPow:C₄^4=ext (A.terminalV B)*ext data.S*ext (A.terminalY B))
  (ratioPow:wall1NormalizedV A B j e C₄=root^(2^(j-4))):
  let degR:ℚ:=spatialDegree R
  let zDen:ℚ:=(B.den.natDegree:ℤ)
  let degK:ℚ:=spatialDegree (nativeDeterminantValue p q r)
  let degY:ℚ:=((alphaY (C A.eta) B.num B.den).natDegree:ℤ)
  let degU:ℚ:=(spatialDegree A.P:ℚ)+(spatialDegree B.next:ℚ)+degY
  let nLow:ℚ:=((D.n0+D.n1:ℕ):ℤ)
  let nThree:ℚ:=(D.n3:ℤ)
  (Wall1RowI6434 degR zDen degK degU degY nLow nThree ∧
   WallRows45 (B6407LowTangent.nativeDegreeOne D) degR zDen degK degU degY nLow ((D.n1:ℤ):ℚ) nThree) ∨
  Wall1RowII6434 degR zDen degK degU degY nLow nThree ∨
  (Wall1RowIII6438 degR zDen degK degU degY nLow nThree ((D.n1:ℤ):ℚ) ∧
   Wall1RowLossEven72_6430 degR zDen degK degU degY nLow nThree ∧
   Wall1RowMass6435 degR zDen degK degU degY nLow nThree∧rationalDerivative root=0):=by
 by_cases hdr:rationalDerivative root=0
 ·exact Or.inr (Or.inr ⟨
   native_terminal_wall1_III_global_6438 data p0 bn qn p2 q2 r2 Tn norm
    width cap primitive j level J e Jn en df gPow dPow C₄ root cPow ratioPow hdr,
   native_terminal_wall1_lossEven72_global_6430 data p0 bn qn p2 q2 r2 Tn norm
    width cap primitive j level J e Jn en df gPow dPow C₄ root cPow ratioPow hdr,
   native_terminal_wall1_mass_global_6435 data p0 bn qn p2 q2 r2 Tn norm
    width cap primitive j level J e Jn en df gPow dPow C₄ root cPow ratioPow,hdr⟩)
 ·by_cases hR:hasseR (J.map jK) (e.map jK) (ratModel root).num (ratModel root).denom=0
  ·exact Or.inr (Or.inl (native_terminal_wall1_II_global_6434 data p0 bn qn p2 q2 r2 Tn norm
    width cap primitive j level J e Jn en df gPow dPow C₄ root cPow ratioPow hdr hR))
  ·exact Or.inl ⟨native_terminal_wall1_I_global_6434 data p0 bn qn p2 q2 r2 Tn norm
    width cap primitive j level J e Jn en df gPow dPow C₄ root cPow ratioPow hdr hR,
    native_terminal_wall1_rows_global_6436 data p0 bn qn p2 q2 r2 Tn norm
     width cap primitive j level J e Jn en df gPow dPow C₄ root cPow ratioPow hdr hR⟩
end GlobalBridgeCuts
def Wall1RowI_x34 (x:ℕ→ℚ):Prop:=
 Wall1RowI6434 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 6)
def Wall1RowMass_x35 (x:ℕ→ℚ):Prop:=
 Wall1RowMass6435 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 6)
def Wall1RowII_x34 (x:ℕ→ℚ):Prop:=
 Wall1RowII6434 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 6)
def Wall1RowIII_x38 (x:ℕ→ℚ):Prop:=
 Wall1RowIII6438 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 6) (x 5)
def Wall1RowLossEven72_x (x:ℕ→ℚ):Prop:=
 Wall1RowLossEven72_6430 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 6)
end ProximityPrize.SubmissionBinaryLower.B6430Wall1Cuts
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open BetaKernel.Table B6430Wall1R
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
section
theorem ec_enough47 {x:ℕ→ℚ} {z:ℚ} (row:DegreeRows x)
  (hz:z≤x 8)
  (short39:1000*x 1+1310*(2*x 4+x 5)≤310202242+1195*x 6)
  (tight42:1000*x 1+1317*(x 4+x 5)≤312344919+1142*x 6)
  (ri:wall1RowI x) (cor:wall1Correction x) (le:lossE x)
  (ar:Erows45 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19)
   (x 4+x 5) (x 5) (x 6)):terminalPrices x z:=by
 by_contra paid
 unfold terminalPrices directObjective leadingObjective evenObjective47 at paid
 push Not at paid
 obtain ⟨di,le2,op⟩:=paid
 have disj:=cut_disjunction row
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=row
 unfold terminalSmall.Predicate0 at n0
 unfold terminalSmall.Predicate1 at n1
 unfold terminalSmall.Predicate2 at n3
 unfold terminalSmall.Predicate8 at p8
 unfold terminalSmall.Predicate9 at p9
 unfold terminalSmall.Predicate10 at p10
 unfold terminalSmall.Predicate11 at p11
 unfold terminalSmall.Predicate12 at p12
 unfold terminalSmall.Predicate13 at p13
 unfold terminalSmall.Predicate14 at p14
 unfold terminalSmall.Predicate15 at p15
 unfold terminalSmall.Predicate16 at p16
 unfold terminalSmall.Predicate17 at p17
 unfold sRow qDegree at s
 have r:524288+4*x 6-x 14-x 10-3*(x 4+x 5)≤0:=by linarith only[s,p14,n1]
 have hzt:z≤x 1:=hz.trans p9
 unfold wall1RowI qDegree uDegree yDegree at ri
 unfold wall1Correction qDegree uDegree yDegree at cor
 unfold lossE at le
 rcases disj with cc | ⟨c,p,bb⟩
 ·cases ar
  case high16m1 lo _sgn amount =>
   linarith only[hz,op,n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,lo,amount]
  case high16m0 lo _sgn amount =>
   linarith only[hz,op,n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,p13,p16,lo,amount,cc,cor]
  all_goals linarith
 ·unfold terminalSmall.Predicate33 at c
  unfold terminalSmall.Predicate35 at p
  cases ar
  case high16m1 lo _sgn amount =>
   linarith only[hz,op,n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,lo,amount]
  case high16m0 lo _sgn amount =>
   linarith only[hz,op,n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,p13,p16,lo,amount,c,p,bb]
  all_goals linarith
end
section
theorem pc_enough47 {x:ℕ→ℚ} {z:ℚ} (row:DegreeRows x)
  (hz:z≤x 8)
  (short39:1000*x 1+1310*(2*x 4+x 5)≤310202242+1195*x 6)
  (tight42:1000*x 1+1317*(x 4+x 5)≤312344919+1142*x 6)
  (ri:wall1RowI x) (cor:wall1Correction x) (le:lossE x)
  (ar:Prows45 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19)
   (x 4+x 5) (x 5) (x 6)):False:=by
 have disj:=cut_disjunction row
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=row
 unfold terminalSmall.Predicate0 at n0
 unfold terminalSmall.Predicate1 at n1
 unfold terminalSmall.Predicate2 at n3
 unfold terminalSmall.Predicate8 at p8
 unfold terminalSmall.Predicate9 at p9
 unfold terminalSmall.Predicate10 at p10
 unfold terminalSmall.Predicate11 at p11
 unfold terminalSmall.Predicate12 at p12
 unfold terminalSmall.Predicate13 at p13
 unfold terminalSmall.Predicate14 at p14
 unfold terminalSmall.Predicate15 at p15
 unfold terminalSmall.Predicate16 at p16
 unfold terminalSmall.Predicate17 at p17
 unfold sRow qDegree at s
 have r:524288+4*x 6-x 14-x 10-3*(x 4+x 5)≤0:=by linarith only[s,p14,n1]
 have hzt:z≤x 1:=hz.trans p9
 unfold wall1RowI qDegree uDegree yDegree at ri
 unfold wall1Correction qDegree uDegree yDegree at cor
 unfold lossE at le
 rcases disj with cc | ⟨c,p,bb⟩
 ·cases ar<;>linarith
 ·unfold terminalSmall.Predicate33 at c
  unfold terminalSmall.Predicate35 at p
  cases ar<;>linarith
end
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
section
open B6430Wall1Hasse2 B6430Wall1R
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
def tsABonus6419:TerminalSiteKind→ℤ
 | .three=> -36
 | .one=> 24
 | .zero=> 33
 | _=> 0
private theorem site_lossEBonus6410 {D:KerD45Data} {z:L} {k:TerminalSiteKind}
  (atSite:TerminalSiteAt D z k):
  k.lossEBonus6410=terminalLossEBonus6410 D z:=by
 have t:=atSite.site_values.2.2
 unfold terminalLossEBonus6410
 rw[t]
 cases atSite with
 | exterior n=>
  simp only[terminalSiteCredit_exterior _ _ n]
  decide
 | high j jj eq _=>
  simp only[terminalSiteCredit_at _ _ _ jj,eq,show (2:ℕ)≠0 by decide,show (2:ℕ)≠1 by decide,ite_false]
  decide
 | exception j jj ex=>
  simp only[terminalSiteCredit_at _ _ _ jj,ex.1,show (2:ℕ)≠0 by decide,show (2:ℕ)≠1 by decide,ite_false]
  decide
 | three j jj eq=>
  simp only[terminalSiteCredit_at _ _ _ jj,eq,show (3:ℕ)≠0 by decide,show (3:ℕ)≠1 by decide,ite_false]
  decide
 | one j jj eq=>
  simp only[terminalSiteCredit_at _ _ _ jj,eq,show (1:ℕ)≠0 by decide,ite_true,ite_false]
  decide
 | zero j jj eq=>
  simp only[terminalSiteCredit_at _ _ _ jj,eq,show (0:ℕ)≠1 by decide,ite_true,ite_false]
  decide
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
private theorem line100_mass_eq:
  4*(B.den.natDegree:ℚ)+(spatialDegree (A.terminalY B):ℚ) =
   terminalCoordinates A B r 15+2*terminalCoordinates A B r 18-4*terminalCoordinates A B r 19:=by
 rw[denominator_coordinate (A:=A) (B:=B) (r:=r)]
 have src:=source_coordinate (A:=A) (B:=B) (r:=r)
 have h:(spatialDegree (A.terminalY B):ℚ)=yDegree (terminalCoordinates A B r):=by
  rw[NativeAlphaData.terminalY,spatialDegree_algebraMap]
  exact_mod_cast src
 rw[h,yDegree]
 ring
private theorem rootMass_tight_of (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (j:ℕ) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j)) (places:Finset L):
  4*(∑ x∈places,terminalDerivativeCharge j J x) ≤
   4*(B.den.natDegree:ℤ)+spatialDegree (A.terminalY B):=by
 rw[NativeAlphaData.terminalY,spatialDegree_algebraMap]
 exact second_ratio_even_root_cap_tight A B j J e Jn en df gPow dPow places
private theorem native_terminal_loss_E_place_6430
  (data:A.TerminalData B r) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Tn:T≠0) (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<501249)
  (cap: ∀ i,D.k i≤3)
  (primitive: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (j:ℕ) (level:4≤ j) (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
  (C₄ root:G) (cPow:C₄^4=ext (A.terminalV B)*ext data.S*ext (A.terminalY B))
  (ratioPow:wall1NormalizedV A B j e C₄=root^(2^(j-4))) (x:L):
  let μ:=ord x (ext (planeMap J))
  11*(ord x (ext (planeMap (A.secondG B)))-ord x (ext R))≤
   3*ord x (ext (nativeDeterminantValue p q r))+
   30*ord x (ext (A.terminalD B))+6*ord x (ext (A.terminalY B))+
   3*((2^j:ℕ):ℤ)*(μ-μ%2)+terminalLossEBonus6410 D x:=by
 let ratio:=wall1NormalizedV A B j e C₄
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
 have yn:=nz₀ _ (A.terminalY_ne B)
 have zn:z≠0:=pow_ne_zero _ (nz₀ _ (plane_ne en))
 have cn:C₄≠0:=fun z=> mul_ne_zero (mul_ne_zero vn sn) yn
  (by rw[←cPow,z,zero_pow (by decide)])
 have ratioN:ratio≠0:=div_ne_zero (mul_ne_zero zn (mul_ne_zero dn vn)) cn
 have rn:root≠0:=fun e=> ratioN (by unfold ratio;rw[ratioPow,e,zero_pow (by positivity)])
 have pow:(2:ℕ)^(j-2)*4=2^j:=by
  rw[←show (2:ℕ)^2=4 by decide,←pow_add,Nat.sub_add_cancel ((by decide:2≤4).trans level)]
 have zEq:z^4=zd:=by unfold z zd;rw[←pow_mul,pow,dPow,map_pow,map_pow]
 have ordR:=terminal_normalized_order x d v S y zd z C₄ dn vn sn yn zn cn zEq cPow
 have ordBase:ord x ratio=((2^(j-4):ℕ):ℤ)*ord x root:=by
  unfold ratio
  rw[ratioPow,ord_pow x rn]
 have gap:=terminal_power_ratio_gap j level (ord x ratio) (ord x root) ordBase
 obtain ⟨kind,atSite⟩:=exists_terminalSiteAt D cap x
 obtain ⟨m,pr⟩:=data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite
 dsimp only
 rw[←site_lossEBonus6410 atSite]
 have nativeCharge:=terminal_power_order j J Jn x
 dsimp only at nativeCharge
 rw[←gPow] at nativeCharge
 have hH:(16:ℤ)≤((2^j:ℕ):ℤ):=by
  have base:16≤(2^j:ℕ):=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) level
  exact_mod_cast base
 have h:=pr.loss_E_6410 (ord x ratio) ((2^j:ℕ):ℤ) (terminalDerivativeCharge j J x)
  hH ordR nativeCharge.2.2.2.1 nativeCharge.2.2.2.2.1 nativeCharge.2.2.2.2.2.1
  nativeCharge.2.2.2.2.2.2 gap
 have charge:3*terminalDerivativeCharge j J x=3*((2^j:ℕ):ℤ)*
   (ord x (ext (planeMap J))-ord x (ext (planeMap J))%2):=by
  unfold terminalDerivativeCharge
  rw[extended_polynomial_order]
  ring
 rwa [charge] at h
theorem native_terminal_lossE_global_6430
  (data:A.TerminalData B r) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Tn:T≠0) (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<501249)
  (cap: ∀ i,D.k i≤3)
  (primitive: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (j:ℕ) (level:4≤j) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
  (C₄ root:G) (cPow:C₄^4=ext (A.terminalV B)*ext data.S*ext (A.terminalY B))
  (ratioPow:wall1NormalizedV A B j e C₄=root^(2^(j-4))):
  let x:=terminalCoordinates A B r
  44*(524288-x 14)+16*x 18-22*x 19 ≤
   12*x 10+60*x 17+27*x 15+4*(-13*x 6+28*x 5+30*x 4):=by
 let g:=planeMap (A.secondG B)
 let kd:=nativeDeterminantValue p q r
 let v:=A.terminalD B
 let y:=A.terminalY B
 let places:=terminalSupport (ext g) ∪ (terminalSupport (ext R) ∪ (terminalSupport (ext kd) ∪
  (terminalSupport (ext v) ∪ (terminalSupport (ext y) ∪
  (alphaThreeSites D ∪ (terminalMarkedSites (fun i=> D.k i=1) ∪ terminalMarkedSites (fun i=> D.k i=0)))))))
 have hg:terminalSupport (ext g) ⊆ places:=Finset.subset_union_left
 have hr:terminalSupport (ext R) ⊆ places:=Finset.subset_union_left.trans Finset.subset_union_right
 have hk:terminalSupport (ext kd) ⊆ places:=Finset.subset_union_left.trans
  (Finset.subset_union_right.trans Finset.subset_union_right)
 have hv:terminalSupport (ext v) ⊆ places:=Finset.subset_union_left.trans
  (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_right))
 have hy:terminalSupport (ext y) ⊆ places:=Finset.subset_union_left.trans
  (Finset.subset_union_right.trans (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_right)))
 have markSub:alphaThreeSites D ∪ (terminalMarkedSites (fun i=> D.k i=1) ∪
   terminalMarkedSites (fun i=> D.k i=0)) ⊆ places:=
  Finset.subset_union_right.trans (Finset.subset_union_right.trans (Finset.subset_union_right.trans
   (Finset.subset_union_right.trans Finset.subset_union_right)))
 have ht:=Finset.subset_union_left.trans markSub
 have ho:=Finset.subset_union_left.trans (Finset.subset_union_right.trans markSub)
 have hz:=Finset.subset_union_right.trans (Finset.subset_union_right.trans markSub)
 have rootMass:=rootMass_tight_of A B j J e Jn en df gPow dPow places
 have marker:=terminalLossEBonus6410_sum D cap places ht ho hz
 have hpt (x:L) (_:x∈places):
   11*(ord x (ext g)-ord x (ext R)) ≤
    3*ord x (ext kd)+30*ord x (ext v)+6*ord x (ext y) +
    3*terminalDerivativeCharge j J x+terminalLossEBonus6410 D x:=by
  have h:=native_terminal_loss_E_place_6430 data p0 bn qn p2 q2 r2 Tn norm width cap primitive
   j level J e Jn en gPow dPow C₄ root cPow ratioPow x
  have hc:3*terminalDerivativeCharge j J x=3*((2^j:ℕ):ℤ) *
    (ord x (ext (planeMap J))-ord x (ext (planeMap J)) % 2):=by
   unfold terminalDerivativeCharge;rw[extended_polynomial_order];ring
  linarith only[h,hc]
 have hsum:=Finset.sum_le_sum hpt
 simp only[Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
  terminal_sum_degree (ext g) places hg,terminal_sum_degree (ext R) places hr,
  terminal_sum_degree (ext kd) places hk,terminal_sum_degree (ext v) places hv,
  terminal_sum_degree (ext y) places hy,marker] at hsum
 have gn:g≠0:=plane_ne data.secondG_ne
 have Rn:R≠0:=data.R_eq.symm ▸ mul_ne_zero (plane_ne data.secondG_ne) data.direction_ne
 rw[spatialDegree_extend _ _ gn,spatialDegree_extend _ _ Rn,spatialDegree_extend _ _ data.det_ne,
  spatialDegree_extend _ _ data.den_ne,spatialDegree_extend _ _ (A.terminalY_ne B)] at hsum
 have bnd:44*(spatialDegree g-spatialDegree R) ≤
   12*spatialDegree kd+120*spatialDegree v+24*spatialDegree y +
   3*(4*(B.den.natDegree:ℤ)+spatialDegree y) +
   4*(-13*(D.n3:ℤ)+28*(D.n1:ℤ)+30*(D.n0:ℤ)):=by
  linarith only[hsum,rootMass]
 have hb:=Int.cast_le (R:=ℚ).mpr bnd
 push_cast at hb
 have coords:=native_terminal_high_degrees data bn qn p0 q2 r2 width
 have hG:=coords.degree_G
 have V:=coords.degree_D
 have YD:=coords.degree_Y
 have M:=line100_mass_eq (A:=A) (B:=B) (r:=r)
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
open B6430Wall1R B6430Wall1Cuts BetaKernel.Table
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
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
section
private theorem wall1_complement (data:A.TerminalData B r) (input:NativeInputs A r)
  (j:ℕ) (j4:4≤j) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
  (f:EL) (hf:rho data=f^(2^(j-2))) :
  let x:=terminalCoordinates A B r
  (wall1RowI x∧wall1Correction x∧lossE x∧WallRows_x45 (B6407LowTangent.nativeDegreeOne D) x)∨wall1RowII48 x∨(wall1RowIII x∧lossEven72 x∧wall1Correction x∧(EvenSmall51 x ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ)∨EvenRows49 x ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ) 0 0)):=by
 obtain ⟨C₄,cp,rp⟩:=rho_power_normalized data j j4 e dPow f hf
 obtain ⟨p0,bn,qn,p2,q2,r2,Tn,norm,width,cap,primitive⟩:=input
 have hw:=native_terminal_wall1_complete_global_6436 data p0 bn qn p2 q2 r2 Tn norm width
  cap primitive j j4 J e Jn en df gPow dPow C₄ f cp rp
 let x:=terminalCoordinates A B r
 dsimp only at hw
 push_cast at hw
 rw[denominator_coordinate (A:=A) (B:=B) (r:=r),
  source_coordinate (A:=A) (B:=B) (r:=r),
  u_coordinate (A:=A) (B:=B) (r:=r)] at hw
 change (Wall1RowI_x34 x∧WallRows_x45 (B6407LowTangent.nativeDegreeOne D) x)∨Wall1RowII_x34 x∨(Wall1RowIII_x38 x∧Wall1RowLossEven72_x x∧Wall1RowMass_x35 x∧rationalDerivative f=0) at hw
 have qeq:qDegree x-524288=(x 18-x 19)/2:=by unfold qDegree; ring
 change (wall1RowI x∧wall1Correction x∧lossE x∧WallRows_x45 (B6407LowTangent.nativeDegreeOne D) x)∨wall1RowII48 x∨(wall1RowIII x∧lossEven72 x∧wall1Correction x∧(EvenSmall51 x ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ)∨EvenRows49 x ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ) 0 0))
 rcases hw with ⟨hI,ar⟩ | hII | ⟨hIII,h72,mass,hdr⟩
 ·left
  unfold Wall1RowI_x34 Wall1RowI6434 at hI
  obtain ⟨hI,cor⟩:=hI
  refine ⟨?_, ?_, ?_,ar⟩
  ·unfold Wall1PoleRow6435 at hI
   unfold wall1RowI uDegree yDegree
   rw[qeq]
   linarith only[hI]
  ·unfold wall1Correction qDegree uDegree yDegree
   linarith only[cor]
  ·exact native_terminal_lossE_global_6430 data p0 bn qn p2 q2 r2 Tn norm width cap primitive
    j j4 J e Jn en df gPow dPow C₄ f cp rp
 ·right
  left
  unfold Wall1RowII_x34 Wall1RowII6434 at hII
  unfold wall1RowII48 uDegree yDegree
  rw[qeq]
  exact ⟨by linarith only[hII.1], by linarith only[hII.2]⟩
 ·right
  right
  unfold Wall1RowIII_x38 Wall1RowIII6438 at hIII
  unfold Wall1RowLossEven72_x Wall1RowLossEven72_6430 at h72
  unfold wall1RowIII lossEven72 uDegree yDegree
  rw[qeq]
  have n1:0≤x 5:=by simp[x,terminalCoordinates]
  have n3:0≤x 6:=by simp[x,terminalCoordinates]
  refine ⟨by linarith only[hIII,n1,n3],by linarith only[h72],mass,?_⟩
  simpa only [natDegree_one,Nat.cast_zero] using
   third47 data ⟨p0,bn,qn,p2,q2,r2,Tn,norm,width,cap,primitive⟩ 1 1 one_ne_zero one_ne_zero (freeSupport48 data) j j4 J e Jn en df gPow dPow f hf hdr
/-  The native terminal case yields one of the 64.47 leading objectives or the nonflat Hasse case at the exact maximal level. -/
theorem terminal_short41b63 (short41b:1000*((D.W_F:ℤ)-5242874)+1289*(2*(D.n0:ℤ)+(D.n1:ℤ))≤309384512+1209*(D.n3:ℤ)):
  let x:=terminalCoordinates A B r
  1000*x 1+1289*(2*x 4+x 5)≤309384512+1209*x 6:=by
 have c:=Int.cast_le (R:=ℚ).mpr short41b
 simp only[terminalCoordinates]
 push_cast at c ⊢
 exact c
theorem terminal_leading_reduction47 (input:NativeInputs A r) (zero:A.secondPhi B=0)
  (short39:1000*((D.W_F:ℤ)-5242874)+1310*(2*(D.n0:ℤ)+(D.n1:ℤ))≤310202242+1195*(D.n3:ℤ))
  (short41b:1000*((D.W_F:ℤ)-5242874)+1289*(2*(D.n0:ℤ)+(D.n1:ℤ))≤309384512+1209*(D.n3:ℤ))
  (extra:unpaid63 (terminalCoordinates A B r) ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ))
  (tight42:1000*((D.W_F:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ))≤312344919+1142*(D.n3:ℤ)) :
  terminalPrices (terminalCoordinates A B r)
   ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ) ∨
   (let x:=terminalCoordinates A B r
    wall1Correction x∧((wall1RowI x∧lossE x∧Grows45 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6)) ∨
     (wall1RowIII x∧lossEven72 x∧EvenRows49 x ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ) 0 0))):=by
 obtain ⟨data⟩:=A.native_terminal_data B input.p0 input.bn r input.p2 input.q2 input.r2
  input.Tn zero input.norm input.width
 have rows:=native_degree_rows data input
 have hz:=reduced_leading_coordinate (A:=A) (B:=B) (r:=r)
 have hshort:let x:=terminalCoordinates A B r
        1000*x 1+1310*(2*x 4+x 5)≤310202242+1195*x 6:=by
  have c:=Int.cast_le (R:=ℚ).mpr short39
  simp only[terminalCoordinates]
  push_cast at c ⊢
  exact c
 have htight:let x:=terminalCoordinates A B r
        1000*x 1+1317*(x 4+x 5)≤312344919+1142*x 6:=by
  have c:=Int.cast_le (R:=ℚ).mpr tight42
  simp only[terminalCoordinates]
  push_cast at c ⊢
  exact c
 have h41b:=terminal_short41b63 (A:=A) (B:=B) (r:=r) short41b
 have finish:=expense_cut rows hz hshort h41b extra htight
 have even:=even_cut47 rows hz hshort htight
 obtain ⟨j,J,e,_,Jn,en,_,gPow,dPow,df⟩:=A.second_exact_level B input.bn input.width
 rcases T60.alternatives data input j J e Jn en gPow dPow df with bill | ⟨j4,f,hf⟩
 ·exact Or.inl (finish (Or.inl bill))
 ·rcases wall1_complement data input j j4 J e Jn en df gPow dPow f hf with h | h | h
  ·obtain ⟨ri,cor,le,ar⟩:=h
   unfold WallRows_x45 WallRows45 at ar
   rcases ar with g|p|e
   ·exact Or.inr ⟨cor,Or.inl ⟨ri,le,g⟩⟩
   ·exact False.elim (pc_enough47 rows hz hshort htight ri cor le p)
   ·exact Or.inl (ec_enough47 rows hz hshort htight ri cor le e)
  ·exact Or.inl (finish (Or.inr h))
  ·rcases h with ⟨ri,le,cor,h|h⟩
   ·exact Or.inl (even ⟨ri,le,cor,h⟩)
   exact Or.inr ⟨cor,Or.inr ⟨ri,le,h⟩⟩
end
section
set_option maxHeartbeats 2000000
theorem core_leading48 (input:NativeInputs A r) (zero:A.secondPhi B=0)
  (short39:1000*((D.W_F:ℤ)-5242874)+1310*(2*(D.n0:ℤ)+(D.n1:ℤ))≤310202242+1195*(D.n3:ℤ))
  (short41b:1000*((D.W_F:ℤ)-5242874)+1289*(2*(D.n0:ℤ)+(D.n1:ℤ))≤309384512+1209*(D.n3:ℤ))
  (extra:unpaid63 (terminalCoordinates A B r) ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ))
  (tight42:1000*((D.W_F:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ))≤312344919+1142*(D.n3:ℤ))
  (no:¬terminalPrices (terminalCoordinates A B r)
   ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ)) :
  Core48 (terminalCoordinates A B r) ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ) ∧
  Core48.still (terminalCoordinates A B r) ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ):=by
 obtain ⟨cor,proof⟩:=(terminal_leading_reduction47 input zero short39 short41b extra tight42).resolve_left no
 obtain ⟨data⟩:=A.native_terminal_data B input.p0 input.bn r input.p2 input.q2 input.r2
  input.Tn zero input.norm input.width
 have rows:=native_degree_rows data input
 have hz:=reduced_leading_coordinate (A:=A) (B:=B) (r:=r)
 have hshort:let x:=terminalCoordinates A B r
        1000*x 1+1310*(2*x 4+x 5)≤310202242+1195*x 6:=by
  have c:=Int.cast_le (R:=ℚ).mpr short39
  simp only[terminalCoordinates]
  push_cast at c ⊢
  exact c
 have htight:let x:=terminalCoordinates A B r
        1000*x 1+1317*(x 4+x 5)≤312344919+1142*x 6:=by
  have c:=Int.cast_le (R:=ℚ).mpr tight42
  simp only[terminalCoordinates]
  push_cast at c ⊢
  exact c
 exact ⟨⟨rows,hz,hshort,htight,cor,
  lt_of_not_ge (fun h=>no (Or.inr (Or.inr h))),lt_of_not_ge (fun h=>no (Or.inr (Or.inl h))),
  lt_of_not_ge (fun h=>no (Or.inl h))⟩,proof⟩
