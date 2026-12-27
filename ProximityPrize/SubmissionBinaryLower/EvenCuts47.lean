import ProximityPrize.SubmissionBinaryLower.EvenLocal72
import ProximityPrize.SubmissionBinaryLower.Root67
import ProximityPrize.SubmissionBinaryLower.PayD53
set_option Elab.async false

set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2 B6430Wall1R BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend (algebraMap K L)
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
section
theorem evenSite {kind:TerminalSiteKind} {n:TerminalPointNumbers} {b c P:ℤ}
  (pr:TerminalPointRows kind n)
  (s:AstraLog6430.Site kind.lowAllowance b kind.threeCredit n.determinantRoot
   (2*n.terminalDenominator+n.finalSource) n.finalSource (n.secondNumerator-n.firstDirection))
  (p0:P=8∨16≤ P)
  (hg:P∣n.secondNumerator)
  (hc:c=n.secondNumerator-P*((n.secondNumerator/P)%2))
  (hp:P∣2*(n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
   (n.secondNumerator-n.firstDirection))):
  AstraLog6430.EvenSite47 P kind.lowAllowance b kind.threeCredit n.determinantRoot
   (2*n.terminalDenominator+n.finalSource) n.finalSource (n.secondNumerator-n.firstDirection)
   n.leading n.secondNumerator c:=by
 obtain ⟨_,_,_,_,_,_,_,_,h3,_⟩:=wall1_basic pr
 have split:0≤c∧(n.secondNumerator=0∨n.secondNumerator=P ∨
   (2*P≤n.secondNumerator∧2*n.secondNumerator≤3*c)):=by
  rcases p0 with h|h
  ·have:=pr.second_numerator_nonneg
   subst P
   omega
  obtain ⟨cn,hg',hg''⟩:=charge_properties P _ c h pr.second_numerator_nonneg hg hc
  exact ⟨cn,hg'.imp_right <| Or.imp_right fun h=> ⟨h,(hg'' h).1⟩⟩
 refine ⟨s,pr.leading_nonneg,fun h=> (h3 h).2.1,split.1,hp,hg,?_⟩
 rcases split.2 with g0|gp
 ·exact Or.inl (wall1_caseA_bounds pr g0).2.2.2.1
 have g8:8≤n.secondNumerator:=by omega
 by_cases hw:n.secondNumerator-n.firstDirection≤2*n.terminalDenominator+n.finalSource+kind.lowAllowance
 ·exact Or.inl hw
 obtain ⟨_,_,_,_,main|corner⟩:=wall1_caseC_dichotomy pr g8 (by have:=s.ii;omega)
 ·obtain ⟨we,_,wu,_,pay,_⟩:=main
  exact Or.inr ⟨we,wu,pay,gp⟩
 obtain ⟨one,_,ww,_⟩:=corner
 omega
def EvenRow47 (A0 A1 V D0 U F W AA C0 GG:ℤ) (x:ℕ→ℚ) (z cost:ℚ):Prop:=
 V*x 6-A0*(x 4+x 5)+A1*x 5≤D0*(x 10/2)+U*uDegree x-W*(qDegree x-x 14)-
  F*yDegree x+AA*(x 8-z)+C0*((qDegree x-524288)+yDegree x/4)+cost-GG*qDegree x
abbrev EvenSmall51 (x:ℕ→ℚ) (z:ℚ):Prop:=
 EvenRow47 202568 113359 84205 16375 54000 25000 44250 0 18125 0 x z 0 ∨
 (yDegree x ≤ 13520 ∧ EvenRow47 1134137232 567139830 545532108 297614262 151079754 101104816 213329754 49305984 64522623 57704754 x z
    (137466784*((2097152+199*yDegree x)/448))) ∨
 (13520 ≤ yDegree x ∧ EvenRow47 9178672 4589904 4415204 2397478 1215826 2613304 1715826 386696 517087 465826 x z
    (2886696*((2097152+133*yDegree x)/320))) ∨
 (31600 ≤ yDegree x ∧ EvenRow47 3205167044 1602654522 1526070290 882150250 374611750 1063414000 471285750 48337000 90631875 229600750 x z 0)
theorem even_floor47 (input:NativeInputs A r) (j:ℕ) (J e:K[X])
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j)):
  let x:=terminalCoordinates A B r
  2*((2^j:ℕ):ℚ)+4*(qDegree x-524288)≤ yDegree x:=by
 have hj:=A.locator_height_le_6422 B input.bn input.width j J e gPow dPow
 obtain ⟨low,high,ld,_,split⟩:=native_locator_exact_split j hj
 have deg:=A.locator_degree_exact_6422 B j J e gPow dPow low high ld split
 have he:2*2^j+4*B.den.natDegree≤(alphaY (C A.eta) B.num B.den).natDegree:=by
  rw[deg]
  exact le_max_left _ _
 have row:=Nat.cast_le (α:=ℚ) |>.mpr he
 rw[Nat.cast_add,Nat.cast_mul,Nat.cast_mul,denominator_coordinate (A:=A) (B:=B) (r:=r),
  source_coordinate (A:=A) (B:=B) (r:=r)] at row
 dsimp only[qDegree]
 norm_num only [Nat.cast_ofNat] at row
 linarith only[row]
def EvenPowers47 (data:A.TerminalData B r) (j:ℕ):Prop:=
 ∀ (x:L) (m:ℤ) {kind:TerminalSiteKind},TerminalPointRows kind (data.pointNumbers x m) →
  let n:=data.pointNumbers x m
  ((2^j:ℕ):ℤ)∣2*(n.secondDenominator+n.determinantRoot-
   (2*n.terminalDenominator+n.finalSource)+(n.secondNumerator-n.firstDirection))
theorem even_global47 (data:A.TerminalData B r) (input:NativeInputs A r)
  (level:((2^4:ℕ):ℤ)=8∨16≤((2^4:ℕ):ℤ))
  (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gPow:A.secondG B=J^(2^4)) (dPow:B.den=e^(2^4))
  (hpower:EvenPowers47 data 4)
  (f:EL) (fn:f≠0) (hf:rho data=f^8) (active:Bool) (flag:active=true ↔ rationalDerivative f≠0)
  (A0 A1 V D0 U F W AA C0 GG DD:ℤ) (hD:0≤DD) (off:active=false → DD=0)
  (hA:0≤A0) (hC:0≤C0)
  (M:ℤ) (cost:ℚ)
  (mb:∀sites:Finset L,(M:ℚ)*B6444Jet.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) sites ≤ cost)
  (pay: ∀ {i b v k t y w a G c Ld:ℤ},
    EvenSlot72 active i b v k t y w a G c Ld →
     V*v-A0*i+A1*b≤D0*k+U*t-W*w-F*y+AA*(a-a%2)+C0*c+M*(if 0<G then y else 0)-GG*G+DD*Ld):
  EvenRow47 A0 A1 V D0 U F W AA C0 GG (terminalCoordinates A B r)
   ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ) cost:=by
 let H:=((2^4:ℕ):ℤ)
 let g:=ext (planeMap (A.secondG B))
 let rv:=ext R
 let k:=ext A.terminalK
 let d:=ext (A.terminalD B)
 let y:=ext (A.terminalY B)
 let lead:=planeMap (D.gj 2)
 let logf:=rationalDerivative f/f
 let sites:Finset L:= terminalSupport logf ∪ (
  ((((terminalSupport g ∪ terminalSupport rv) ∪ (terminalSupport k ∪ terminalSupport d)) ∪
   (terminalSupport y ∪ (alphaThreeSites D ∪ orderOneSites D))) ∪ terminalSupport (ext lead)) ∪
   ((D.gj 2).map jK).roots.toFinset)
 have sg:terminalSupport g ⊆ sites:=by intro x hx;simp[sites,hx]
 have sr:terminalSupport rv ⊆ sites:=by intro x hx;simp[sites,hx]
 have sk:terminalSupport k ⊆ sites:=by intro x hx;simp[sites,hx]
 have sd:terminalSupport d ⊆ sites:=by intro x hx;simp[sites,hx]
 have sy:terminalSupport y ⊆ sites:=by intro x hx;simp[sites,hx]
 have sv:alphaThreeSites D ⊆ sites:=by intro x hx;simp[sites,hx]
 have sb:orderOneSites D ⊆ sites:=by intro x hx;simp[sites,hx]
 have sa:terminalSupport (ext lead) ⊆ sites:=by intro x hx;simp[sites,hx]
 let odd (x:L):=ord x (ext lead)%2
 have osum:(∑ x∈sites,odd x)=((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ):=by
  have h:=reduced_leading_degree_eq_odd_sum jK (D.gj 2) D.g2_ne_zero sites (Finset.subset_union_right.trans Finset.subset_union_right)
  rw[h,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only[odd,lead]
  rw[extended_polynomial_order];omega
 have asum:(∑ x∈sites,ord x (ext lead))=((D.gj 2).natDegree:ℤ):=by
  rw[terminal_sum_degree (ext lead) sites sa,spatialDegree_extend jK lead (plane_ne D.g2_ne_zero)]
  exact spatialDegree_algebraMap _
 have hpoint (x:L) (_:x∈sites):
   V*alphaThreeCredit D x-A0*squarePolarAllowance D x+A1*orderOneCredit D x ≤
    D0*ord x k+U*(2*ord x d+ord x y)-W*(ord x g-ord x rv)-F*ord x y +
    AA*(ord x (ext lead)-odd x)+C0*terminalDerivativeCharge 4 J x+M*(if 0<ord x g then ord x y else 0)-GG*ord x g+DD*ord x logf:=by
  obtain ⟨kind,atSite⟩:=exists_terminalSiteAt D input.cap x
  obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
   input.Tn input.norm input.width input.cap input.primitive x atSite
  obtain ⟨_,ai,av⟩:=atSite.site_values
  let n:=data.pointNumbers x m
  change TerminalPointRows kind n at pr
  have hg:=terminal_power_order 4 J Jn x
  have hz:=terminal_power_order 4 e en x
  dsimp only at hg hz
  rw[← gPow] at hg
  rw[← dPow] at hz
  have hGdiv:H∣n.secondNumerator:=Int.dvd_iff_emod_eq_zero.mpr hg.2.1
  have hzdiv:H∣n.secondDenominator:=Int.dvd_iff_emod_eq_zero.mpr hz.2.1
  have hc:terminalDerivativeCharge 4 J x=n.secondNumerator-H*((n.secondNumerator/H)%2):=by
   change terminalDerivativeCharge 4 J x =
    ord x (ext (planeMap (A.secondG B)))-H*(ord x (ext (planeMap (A.secondG B)))/H % 2)
   have hd':((2^4:ℕ):ℤ)∣ord x (ext (planeMap (A.secondG B))):=hGdiv
   dsimp only[H]
   rw[hg.2.2.1,mul_sub,Int.mul_ediv_cancel' hd']
  have km:H∣2*(n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
    (n.secondNumerator-n.firstDirection)):=by
   have h:=hpower x m pr
   dsimp only at h
   rw[show 2*(n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
    (n.secondNumerator-n.firstDirection)) =
    2*(n.secondDenominator+n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
    (n.secondNumerator-n.firstDirection))-2*n.secondDenominator by ring]
   exact dvd_sub h (dvd_mul_of_dvd_right hzdiv 2)
  rw[ai,av]
  have es:=evenSite pr (arithmetic_site data input atSite pr) level hGdiv hc km
  refine pay ⟨es,pr.second_numerator_nonneg,hc,?_⟩
  split
  ·rename_i act
   rw[←ai,←av]
   exact ⟨_,_,_,T60.flex_frame false data input 4 3 (by decide) (by decide) (by simp)
    J e Jn en gPow dPow f (flag.mp act) hf x⟩
  ·rename_i inactive
   have df0:rationalDerivative f=0:=by by_contra ne;exact inactive (flag.mpr ne)
   have fe:= (ratModel_root_relations f fn).2.2.2.2.2.1 df0 x
   have hr:=rho_order data x m pr
   dsimp only at hr
   rw[hf,ord_pow x fn] at hr
   push_cast at hr
   change 16 ∣ n.secondDenominator at hzdiv
   change 8*ord x f=n.secondDenominator+n.determinantRoot-
    (2*n.terminalDenominator+n.finalSource)+(n.secondNumerator-n.firstDirection) at hr
   change 16 ∣ n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+(n.secondNumerator-n.firstDirection)
   clear * - hzdiv hr fe
   omega
 have logs:DD*(∑ x∈sites,ord x logf)≤0:=by
  by_cases act:active=true
  ·rw[terminal_sum_degree logf sites Finset.subset_union_left]
   exact mul_nonpos_of_nonneg_of_nonpos hD ((terminal_log_degree fn (flag.mp act)).trans (by decide))
  rw[off (Bool.eq_false_iff.mpr act)]
  simp
 have sum:=Finset.sum_le_sum hpoint
 simp only[Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
  terminal_sum_degree g sites sg,terminal_sum_degree rv sites sr,terminal_sum_degree k sites sk,
  terminal_sum_degree d sites sd,terminal_sum_degree y sites sy,sum_three_credit D input.cap sites sv,
  sum_one_credit D sites sb,osum,asum] at sum
 have low:=mul_le_mul_of_nonneg_left (sum_allowance_le D sites) hA
 have charge:=mul_le_mul_of_nonneg_left (second_ratio_even_root_cap_tight A B 4 J e Jn en df gPow dPow sites) hC
 obtain ⟨hg,hk,hy,hr,hd⟩:=wall1_global_degrees data input.bn input.qn input.q2 input.width
 change spatialDegree g=_ at hg
 change 2*spatialDegree k=_ at hk
 change spatialDegree y=_ at hy
 change spatialDegree rv=_ at hr
 change 2*spatialDegree d=_ at hd
 rw[hg,hy,hr] at sum
 let hits:ℤ:=∑x∈sites, if 0<ord x g then ord x y else 0
 have paid:(M:ℚ)*hits≤cost:=mb sites
 have row:
   4*(V*(D.n3:ℤ)-A0*((D.n0+D.n1:ℕ):ℤ)+A1*(D.n1:ℤ)) ≤
   2*D0*spatialDegree (nativeDeterminantValue p q r)+
   4*U*(spatialDegree A.P+spatialDegree B.next+(alphaY (C A.eta) B.num B.den).natDegree)-
   4*W*(524288+(B.den.natDegree:ℤ)-spatialDegree R)-
   4*F*(alphaY (C A.eta) B.num B.den).natDegree+
   4*AA*(((D.gj 2).natDegree:ℤ)-((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ))+
   C0*(4*(B.den.natDegree:ℤ)+(alphaY (C A.eta) B.num B.den).natDegree)+4*M*hits-4*GG*(524288+(B.den.natDegree:ℤ)):=by
  unfold hits
  linarith only[sum,low,charge,logs,congrArg (D0*·) hk,congrArg (U*·) hd]
 have qRow:=Int.cast_le (R:=ℚ).mpr row
 push_cast at qRow
 rw[denominator_coordinate (A:=A) (B:=B) (r:=r),
  source_coordinate (A:=A) (B:=B) (r:=r),
  u_coordinate (A:=A) (B:=B) (r:=r)] at qRow
 unfold EvenRow47 qDegree
 simp only[terminalCoordinates] at qRow ⊢
 push_cast
 linarith only[qRow,paid]
end
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open BetaKernel.Table B6430Wall1R
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
theorem even_cut47 {x:ℕ→ℚ} {z:ℚ} (row:DegreeRows x)
  (hz:z≤x 8)
  (short39:1000*x 1+1300*(2*x 4+x 5)≤315865000+1197*x 6)
  (tight42:1000*x 1+1317*(x 4+x 5)≤319150000+1145*x 6)
  (cf:StableGuard63 x z) (e8:eighthGuard64 x z) (nx:0≤x 20)
  (cases:(wall1RowIII x∧lossEven72 x∧wall1Correction x∧EvenSmall51 x z)):
  terminalPrices x z:=by
 have c4:=cf.crossFour68
 unfold eighthGuard64 at e8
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
 unfold terminalPrices directObjective leadingObjective evenObjective47
 obtain ⟨riii,le,mass,row⟩:=cases
 ·unfold wall1RowIII qDegree uDegree yDegree at riii
  unfold wall1Correction qDegree uDegree yDegree at mass
  unfold lossEven72 qDegree uDegree yDegree at le
  by_contra fail
  push Not at fail
  obtain ⟨objD,objL,objE⟩:=fail
  rcases disj with cc | ⟨c,p,bb⟩
  ·unfold EvenSmall51 EvenRow47 qDegree uDegree yDegree at row
   rcases row with hrow|⟨hy,hrow⟩|⟨hy,hrow⟩|⟨hy,hrow⟩
   ·linarith only[n0,n1,n3,p9,p10,p11,p13,p15,p16,odd,s,short39,le,cc,hrow]
   ·linarith only[p9,p10,p11,p13,p15,p16,p17,odd,cf.crossFour73,cc,hrow]
   ·linarith only[p9,p10,p11,p13,p15,p16,p17,odd,cf.crossFour68,cc,hy,hrow]
   ·linarith only[n0,n1,p9,p10,p11,p13,p14,p15,p16,p17,s,hz,cf.cross13,cc,hy,hrow]
  ·unfold terminalSmall.Predicate33 at c
   unfold terminalSmall.Predicate35 at p
   unfold EvenSmall51 EvenRow47 qDegree uDegree yDegree at row
   rcases row with hrow|⟨hy,hrow⟩|⟨hy,hrow⟩|⟨hy,hrow⟩
   ·linarith only[n0,n1,p8,p9,p10,p13,p14,p15,p17,s,hz,cf.cross13,mass,bb,hrow]
   ·linarith only[p9,p10,p11,p12,p13,p15,p16,cf.crossFour73,c,p,bb,hrow]
   ·linarith only[p9,p10,p11,p12,p13,p14,p15,p16,cf.crossFour68,c,bb,hy,hrow]
   ·linarith only[n0,n1,n3,p9,p10,p11,p12,p13,p14,p15,p16,p17,hz,cf.cross15,c,hy,hrow]
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
