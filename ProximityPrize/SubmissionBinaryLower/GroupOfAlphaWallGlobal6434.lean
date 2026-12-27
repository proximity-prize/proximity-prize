import ProximityPrize.SubmissionBinaryLower.WallMass12869
import ProximityPrize.SubmissionBinaryLower.WallMass6469
import ProximityPrize.SubmissionBinaryLower.TSharp68
import ProximityPrize.SubmissionBinaryLower.TLongCaps68
import ProximityPrize.SubmissionBinaryLower.WallLaw67
import ProximityPrize.SubmissionBinaryLower.WallMass12868
set_option Elab.async false
set_option linter.all false



section
set_option maxHeartbeats 3500000
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
variable {K r w e v i a H G L c:ℤ}
theorem WallPoint6434.first (q:WallPoint6434 K r w e v i a H G)
  (h0:G=0 → w ≤ r+i∧(i=1 → e=0))
  (hmain:0<G → r<w → (w≤2*r+i-4*v∧w-3*i≤2*K) ∨
    (i=1∧w=r+1∧K = -1∧r≤1)) :
  0≤K+r-2*e-w+2*v+2*i:=by
 rcases q with ⟨hH,ha,hi,hv,he,hr,hp,hK,hshift,hv1,hm,hG⟩
 rcases hG with hz|hn
 ·obtain ⟨hw,hie⟩:=h0 hz.symm
  by_cases h1:e=1<;>omega
 ·by_cases hw:w ≤ r
  ·by_cases h1:e=1<;>by_cases h2:i=1<;>omega
  ·rcases hmain (by omega) (by omega) with ⟨hw1,hw2⟩|bad
   ·by_cases h1:e=1<;>by_cases h2:i=1<;>omega
   ·omega
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
section
set_option maxHeartbeats 3500000
private lemma wall_point {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (pr:TerminalPointRows kind n) (H b:ℤ) (hH:16≤H) (hdiv:16∣H)
  (hg:H∣n.secondNumerator) (hz:H∣n.secondDenominator):
  let r:=2*n.terminalDenominator+n.finalSource
  let w:=n.secondNumerator-n.firstDirection
  let K:=n.determinantRoot
  H*b=4*(n.secondDenominator+K-r+w) →
  WallPoint6434 K r w n.finalSource kind.threeCredit kind.lowAllowance n.leading H n.secondNumerator:=by
 intro r w K hb
 obtain ⟨hr_eq,_,hK,hshift,_,_,hi,hv,hv1,_⟩:=wall1_basic pr
 have he:=pr.second_source_simple
 have vlo:kind.threeCredit+kind.lowAllowance≤1:=by
  rcases hv with h|h
  ·omega
  ·have:=(hv1 h).1
   omega
 have hn:=pr.second_numerator_nonneg
 have hg':0=n.secondNumerator∨H≤n.secondNumerator:=by
  rcases eq_or_lt_of_le hn with h|h
  ·exact Or.inl h
  ·exact Or.inr (Int.le_of_dvd h hg)
 have hr:0≤r:=by
  by_cases h:n.secondNumerator=0
  ·exact (wall1_caseA_bounds pr h).2.1
  have hp:0<n.secondNumerator:=by omega
  by_cases hc:n.secondNumerator≤n.crossPolynomial
  ·have hh:=(wall1_caseB_ge pr hp hc).2.1
   omega
  ·exact (wall1_caseB_lt pr hp (by omega)).2.2.1
 have hm:4∣K-r+w:=by
  obtain ⟨qH,hqH⟩:=hdiv
  obtain ⟨qz,hqz⟩:=hz
  have hh:H*b=4*(H*qz+K-r+w):=by rw[← hqz];exact hb
  rw[hqH] at hh
  refine ⟨qH*(b-4*qz), ?_⟩
  linarith only[hh]
 exact ⟨hH,pr.leading_nonneg,by omega,by omega,by omega,hr,by unfold r;omega,hK,hshift,
  fun h=> ⟨(hv1 h).2.2.1,(hv1 h).2.1,(hv1 h).2.2.2.1⟩,hm,hg'⟩
theorem local_wall1_I_mass {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (pr:TerminalPointRows kind n)
  (j:ℕ) (hj:4≤j) (b:ℤ):
  let H:ℤ:=((2^j:ℕ):ℤ)
  let r:=2*n.terminalDenominator+n.finalSource
  let w:=n.secondNumerator-n.firstDirection
  let G:=n.secondNumerator
  let K:=n.determinantRoot
  H∣G→H∣n.secondDenominator →
  H*b=4*(n.secondDenominator+K-r+w) →
  0≤K+r-2*n.finalSource-w+2*kind.threeCredit+2*kind.lowAllowance:=by
 intro H r w G K hg hz hb
 obtain ⟨hH,hd,_,_⟩:=H_properties j hj
 have q:=wall_point pr H b hH hd hg hz hb
 apply q.first
 ·intro h
  obtain ⟨_,_,hi,hw,_,_⟩:=wall1_caseA_bounds pr h
  exact ⟨hw,hi⟩
 ·intro hp hw
  have:=q.hG
  obtain ⟨_,_,_,_,hmain⟩:=wall1_caseC_dichotomy pr (by omega) hw
  rcases hmain with h|h
  ·exact Or.inl ⟨h.2.2.1,h.2.2.2.1⟩
  ·exact Or.inr ⟨h.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩
end
section
set_option maxHeartbeats 800000
set_option maxRecDepth 4000
def Wall1RowMass6435 (degR zDen degK degU degY nLow nThree:ℚ):Prop:=
 524288+zDen+2*degY≤degK/2+degU+degR+2*nThree+2*nLow
def Wall1RowI6434 (degR zDen degK degU degY nLow nThree:ℚ):Prop:=
 Wall1PoleRow6435 degR zDen degK degU degY nLow nThree ∧
 524288+zDen+2*degY≤degK/2+degU+degR+2*nThree+2*nLow
section GlobalBridge
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
private lemma nzK (f:K[X]) (h:f≠0):planeMap f≠0:=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
attribute [local irreducible] Ndom
theorem native_terminal_wall1_mass_global_6435
  (data:A.TerminalData B r) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Tn:T≠0) (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<518751)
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
  Wall1RowMass6435 degR zDen degK degU degY nLow nThree:=by
 let H:ℤ:=((2^j:ℕ):ℤ)
 have lift (w:E) (wn:w≠0):ext w≠0:=(_root_.map_ne_zero ext).mpr wn
 have Dn:=lift _ data.den_ne
 have Vn:=lift _ data.terminalV_ne
 have Sn:=lift _ data.S_ne
 have Yn:=lift _ (A.terminalY_ne B)
 have zn:(ext (planeMap e))^(2^(j-2))≠0:=pow_ne_zero _ (lift _ (nzK _ en))
 have cn:C₄≠0:=fun z=> mul_ne_zero (mul_ne_zero Vn Sn) Yn
  (by rw[← cPow,z,zero_pow (by decide)])
 have ratioN:wall1NormalizedV A B j e C₄≠0:=div_ne_zero (mul_ne_zero zn (mul_ne_zero Dn Vn)) cn
 have rn:root≠0:=fun hz=> ratioN (by rw[ratioPow,hz,zero_pow (by positivity)])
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
   0≤ord x kV+(2*ord x dV+ord x yV)-2*ord x yV -
    (ord x gV-ord x rV)+2*alphaThreeCredit D x+2*squarePolarAllowance D x:=by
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
  have hb_eq:=wall1_local_b_eq data j level e en dPow C₄ root cPow ratioPow rn x m pr
  apply local_wall1_I_mass pr j level (ord x root) hGdiv hzdiv hb_eq
 have hsum:=Finset.sum_le_sum hpoint
 simp only[Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
  terminal_sum_degree gV sites hsub_g,terminal_sum_degree rV sites hsub_r,
  terminal_sum_degree kV sites hsub_k,terminal_sum_degree dV sites hsub_d,
  terminal_sum_degree yV sites hsub_y,Finset.sum_const_zero] at hsum
 have hth_sum:=sum_three_credit D cap sites hsub_th
 have hlow_sum:=sum_allowance_le D sites
 obtain ⟨hdG,hdK,hdY,hdR,hdD⟩:=wall1_global_degrees data bn qn q2 width
 have hInt:
   2*(524288+(B.den.natDegree:ℤ)+2*((alphaY (C A.eta) B.num B.den).natDegree:ℤ)) ≤
    spatialDegree (nativeDeterminantValue p q r) +
    2*(spatialDegree A.P+spatialDegree B.next+((alphaY (C A.eta) B.num B.den).natDegree:ℤ)) +
    2*spatialDegree R+4*(D.n3:ℤ)+4*((D.n0+D.n1:ℕ):ℤ):=by
  rw[hth_sum,hdG,hdY,hdR] at hsum
  linarith only[hsum,hlow_sum,hdK,hdD]
 have hQ:=Int.cast_le (R:=ℚ).mpr hInt
 push_cast at hQ
 dsimp only[Wall1RowMass6435]
 push_cast
 linarith only[hQ]
theorem native_terminal_wall1_I_global_6434
  (data:A.TerminalData B r) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Tn:T≠0) (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<518751)
  (cap: ∀ i,D.k i≤3)
  (primitive: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (j:ℕ) (level:4≤j) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
  (C₄ root:EL) (cPow:C₄^4=ext (A.terminalV B)*ext data.S*ext (A.terminalY B))
  (ratioPow:wall1NormalizedV A B j e C₄=root^(2^(j-4)))
  (hdr:rationalDerivative root≠0)
  (hRn:hasseR (J.map jK) (e.map jK) (ratModel root).num (ratModel root).denom≠0):
  let degR:ℚ:=spatialDegree R
  let zDen:ℚ:=(B.den.natDegree:ℤ)
  let degK:ℚ:=spatialDegree (nativeDeterminantValue p q r)
  let degY:ℚ:=((alphaY (C A.eta) B.num B.den).natDegree:ℤ)
  let degU:ℚ:=(spatialDegree A.P:ℚ)+(spatialDegree B.next:ℚ)+degY
  let nLow:ℚ:=((D.n0+D.n1:ℕ):ℤ)
  let nThree:ℚ:=(D.n3:ℤ)
  Wall1RowI6434 degR zDen degK degU degY nLow nThree:=by
 let H:ℤ:=((2^j:ℕ):ℤ)
 refine ⟨native_terminal_wall1_pole_global_6435 data p0 bn qn p2 q2 r2 Tn norm
  width cap primitive j level J e Jn en df gPow dPow C₄ root cPow ratioPow hdr hRn, ?_⟩
 exact native_terminal_wall1_mass_global_6435 data p0 bn qn p2 q2 r2 Tn norm
  width cap primitive j level J e Jn en df gPow dPow C₄ root cPow ratioPow
end GlobalBridge
end
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
