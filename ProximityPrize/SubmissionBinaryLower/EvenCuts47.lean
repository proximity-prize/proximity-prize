import ProximityPrize.SubmissionBinaryLower.JointEight63
import ProximityPrize.SubmissionBinaryLower.EvenSmall1663
import ProximityPrize.SubmissionBinaryLower.JMass48
import ProximityPrize.SubmissionBinaryLower.PayD53



set_option Elab.async false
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
def EvenRow47 (A0 A1 V D0 U F W AA C0:ℤ) (x:ℕ→ℚ) (z cost:ℚ):Prop:=
 V*x 6-A0*(x 4+x 5)+A1*x 5≤D0*(x 10/2)+U*uDegree x-W*(qDegree x-x 14)-
  F*yDegree x+AA*(x 8-z)+C0*((qDegree x-524288)+yDegree x/4)+cost
abbrev EvenSmall51 (x:ℕ→ℚ) (z:ℚ):Prop:=
 (yDegree x ≤ 31000 ∧ EvenRow47 10012 (-1416) 10616 4703 4108 2665 5298 760 1797 x z
    (2986*((2097152+133*yDegree x)/320))) ∨
 (31000 ≤ yDegree x ∧ EvenRow47 10012 (-2040) 11065 4823 4468 7857 5177 359 1075 x z 0)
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
  (j:ℕ) (level:((2^j:ℕ):ℤ)=8∨16≤((2^j:ℕ):ℤ))
  (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
  (hpower:EvenPowers47 data j)
  (A0 A1 V D0 U F W AA C0:ℤ)
  (hA:0≤A0) (hC:0≤C0)
  (M:ℤ) (cost:ℚ)
  (mb:∀sites:Finset L,(M:ℚ)*B6444Jet.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) sites ≤ cost)
  (pay: ∀ {i b v k t y w a G c:ℤ},
    AstraLog6430.EvenSite47 ((2^j:ℕ):ℤ) i b v k t y w a G c →
     V*v-A0*i+A1*b≤D0*k+U*t-W*w-F*y+AA*(a-a%2)+C0*c+M*(if 0<G then y else 0)):
  EvenRow47 A0 A1 V D0 U F W AA C0 (terminalCoordinates A B r)
   ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ) cost:=by
 let H:=((2^j:ℕ):ℤ)
 let g:=ext (planeMap (A.secondG B))
 let rv:=ext R
 let k:=ext A.terminalK
 let d:=ext (A.terminalD B)
 let y:=ext (A.terminalY B)
 let lead:=planeMap (D.gj 2)
 let sites:Finset L:=
  ((((terminalSupport g ∪ terminalSupport rv) ∪ (terminalSupport k ∪ terminalSupport d)) ∪
   (terminalSupport y ∪ (alphaThreeSites D ∪ orderOneSites D))) ∪ terminalSupport (ext lead)) ∪
   ((D.gj 2).map jK).roots.toFinset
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
  have h:=reduced_leading_degree_eq_odd_sum jK (D.gj 2) D.g2_ne_zero sites Finset.subset_union_right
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
    AA*(ord x (ext lead)-odd x)+C0*terminalDerivativeCharge j J x+M*(if 0<ord x g then ord x y else 0):=by
  obtain ⟨kind,atSite⟩:=exists_terminalSiteAt D input.cap x
  obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
   input.Tn input.norm input.width input.cap input.primitive x atSite
  obtain ⟨_,ai,av⟩:=atSite.site_values
  let n:=data.pointNumbers x m
  change TerminalPointRows kind n at pr
  have hg:=terminal_power_order j J Jn x
  have hz:=terminal_power_order j e en x
  dsimp only at hg hz
  rw[← gPow] at hg
  rw[← dPow] at hz
  have hGdiv:H∣n.secondNumerator:=Int.dvd_iff_emod_eq_zero.mpr hg.2.1
  have hzdiv:H∣n.secondDenominator:=Int.dvd_iff_emod_eq_zero.mpr hz.2.1
  have hc:terminalDerivativeCharge j J x=n.secondNumerator-H*((n.secondNumerator/H)%2):=by
   change terminalDerivativeCharge j J x =
    ord x (ext (planeMap (A.secondG B)))-H*(ord x (ext (planeMap (A.secondG B)))/H % 2)
   have hd':((2^j:ℕ):ℤ)∣ord x (ext (planeMap (A.secondG B))):=hGdiv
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
  exact pay (evenSite pr (arithmetic_site data input atSite pr) level hGdiv hc km)
 have sum:=Finset.sum_le_sum hpoint
 simp only[Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
  terminal_sum_degree g sites sg,terminal_sum_degree rv sites sr,terminal_sum_degree k sites sk,
  terminal_sum_degree d sites sd,terminal_sum_degree y sites sy,sum_three_credit D input.cap sites sv,
  sum_one_credit D sites sb,osum,asum] at sum
 have low:=mul_le_mul_of_nonneg_left (sum_allowance_le D sites) hA
 have charge:=mul_le_mul_of_nonneg_left (second_ratio_even_root_cap_tight A B j J e Jn en df gPow dPow sites) hC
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
   C0*(4*(B.den.natDegree:ℤ)+(alphaY (C A.eta) B.num B.den).natDegree)+4*M*hits:=by
  unfold hits
  linarith only[sum,low,charge,congrArg (D0*·) hk,congrArg (U*·) hd]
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
section
private theorem threeSource {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (pr:TerminalPointRows kind n) (hx:kind.threeCredit=1):
  n.finalSource=(if 0< n.secondNumerator then 1 else 0):=by
 apply pr.originY1
 cases kind<;>simp[TerminalSiteKind.threeCredit,TerminalSiteKind.isNode] at hx ⊢
private theorem zero_gap43 {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  (pr:TerminalPointRows kind n) (hg:n.secondNumerator=0) (he:n.finalSource=1):
  n.secondNumerator-n.firstDirection≤2*n.terminalDenominator+n.finalSource:=by
 obtain ⟨wf,hr,src,hw,_,_⟩:=wall1_caseA_bounds pr hg
 have hi:kind.lowAllowance=0:=by
  have hh:kind.lowAllowance=0∨kind.lowAllowance=1:=by cases kind<;>decide
  rcases hh with h|h
  ·exact h
  exact (by have:=src h;omega)
 rw[hi,add_zero] at hw
 exact hw
theorem evenReal48 {kind:TerminalSiteKind} {n:TerminalPointNumbers} {b c P:ℤ}
  (pr:TerminalPointRows kind n)
  (s:AstraLog6430.Site kind.lowAllowance b kind.threeCredit n.determinantRoot
   (2*n.terminalDenominator+n.finalSource) n.finalSource (n.secondNumerator-n.firstDirection))
  (p0:P=8∨16≤ P)
  (hg:P∣n.secondNumerator)
  (hc:c=n.secondNumerator-P*((n.secondNumerator/P)%2))
  (hp:P∣2*(n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
   (n.secondNumerator-n.firstDirection))):
  AstraLog6430.EvenReal48 P kind.lowAllowance b kind.threeCredit n.determinantRoot
   (2*n.terminalDenominator+n.finalSource) n.finalSource (n.secondNumerator-n.firstDirection)
   n.leading n.secondNumerator c:=by
 have atzero:=wall1_caseA_bounds pr
 obtain ⟨_,_,_,_,_,_,_,_,_,src⟩:=wall1_basic pr
 refine ⟨evenSite pr s p0 hg hc hp,pr.second_numerator_nonneg,fun h=> (atzero h).2.2.1,fun h=> (atzero h).2.2.2.2.1,?_,zero_gap43 pr,?_⟩
 ·intro h hv
  have e0:=threeSource pr hv
  rw[h] at e0
  exact ⟨by simpa using e0,(atzero h).2.2.2.2.2 hv⟩
 intro h
 by_cases hv:kind.threeCredit=1
 ·have hs:=threeSource pr hv
  rw[ite_eq_left h] at hs
  have ii:=s.iv
  clear * - ii hs;omega
 have h1:=s.vn
 have h2:=s.en
 have h3:=s.iv
 have h4:=s.ii
 have h5:=src h
 clear * - h1 h2 h3 h4 h5 hv;omega
end
section
open AstraLog6430
section
theorem tEven49 {kind:TerminalSiteKind} {n:TerminalPointNumbers} {bc c P d B m:ℤ}
  (pr:TerminalPointRows kind n)
  (raw:TPoint47 d kind n B m)
  (bcz:kind=.zero→bc=0)
  (st:EvenReal48 P kind.lowAllowance bc kind.threeCredit n.determinantRoot
   (2*n.terminalDenominator+n.finalSource) n.finalSource (n.secondNumerator-n.firstDirection)
   n.leading n.secondNumerator c)
  (hP:16≤ P) (hc:c=n.secondNumerator-P*((n.secondNumerator/P)%2)):
  EvenReal48 P kind.lowAllowance bc kind.threeCredit (n.determinantRoot-2*d)
   (2*n.terminalDenominator+n.finalSource-3*d+d%2) n.finalSource (n.secondNumerator-n.firstDirection-d+d%2)
   (n.leading-4*d+2*(d%2)) n.secondNumerator c:=by
 let G:=n.secondNumerator
 let w:=n.secondNumerator-n.firstDirection-d+d%2
 let r:=2*n.terminalDenominator+n.finalSource-3*d+d%2
 let kd:=n.determinantRoot-2*d
 let a:=n.leading-4*d+2*(d%2)
 let δ:=kind.lowAllowance
 have sh:=raw.normalize pr
 have vn:=raw.three
 have i0:0≤δ:=st.ii
 have bp:=sh.basic st.gnon
 refine ⟨⟨⟨st.ii,st.bi,st.bn,st.vn,st.iv,st.en,st.eu,sh.parity,bp.1,bp.2.1,raw.so pr bc st.bi bcz⟩,
  sh.lead,fun h=> by omega,st.cn,?_,st.gdiv,?_⟩,st.gnon,st.zsrc,fun z=>(sh.atZero z).2.2,fun _ h=> by omega,
  fun z hz=>((sh.atZero z).2.1 hz).le,st.gsrc⟩
 ·change P∣2*(kd-r+w)
  rw[show kd-r+w=n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+(n.secondNumerator-n.firstDirection) by unfold kd r w;ring]
  exact st.gap
 by_cases hw:w≤ r+δ
 ·exact Or.inl hw
 have gn:0< G:=by
  have ne:G≠0:=fun z=>hw (sh.atZero z).1
  exact lt_of_le_of_ne st.gnon (Ne.symm ne)
 have he:n.crossPolynomial< G:=by
  by_contra! h
  exact hw ((sh.atFar gn h).2.trans (le_add_of_nonneg_right i0))
 have ge:16≤ G:=by
  obtain ⟨q,hq⟩:=st.gdiv
  change G=P*q at hq
  have qp:0< q:=by by_contra! h;nlinarith only[h,hq,hP,gn]
  exact hP.trans (by nlinarith only[hq,hP,show 1≤ q from qp])
 have hf:a+2*G-w-r≤0:=by
  by_contra! h
  have eq:kd=r-w:=by
   have t:=sh.triP
   have u:=sh.triK
   have b:=(sh.cross gn).1 he
   have g:=sh.pay
   change r=_ at g
   change min kd (_-w)≤ a+2*G-2*w at t
   change min (a+2*G-2*w) (_-w)≤ kd at u
   have y:=sh.triS
   change min kd (a+2*G-2*w)≤_-w at y
   clear * - h t u b g y
   omega
  have:=sh.atNear gn he eq
  change 3*w≤2*r+3*δ at this
  have br:0≤ r:=bp.1
  omega
 obtain ⟨we,wu,wp⟩:=sh.atMain ge he hf (by change r< w;omega)
 right
 refine ⟨we,by rw[vn,mul_zero,sub_zero];exact wu,wp,?_⟩
 obtain ⟨_,hg,hc⟩:=charge_properties P _ c hP st.gnon st.gdiv hc
 rcases hg with h|h|h
 ·exact False.elim (by change G=0 at h;omega)
 ·exact Or.inl h
 exact Or.inr ⟨h,(hc h).1⟩
end
section
theorem sweep49 {kind:TerminalSiteKind} {n:TerminalPointNumbers}
  {bc c P db dt A0 A1 V D0 U F W AA C0 JT Q ρ lev52:ℤ}
  (pr:TerminalPointRows kind n)
  (raw:MoveAt48 db dt kind n)
  (bcz:kind=.zero→bc=0)
  (st:EvenReal48 P kind.lowAllowance bc kind.threeCredit n.determinantRoot
   (2*n.terminalDenominator+n.finalSource) n.finalSource (n.secondNumerator-n.firstDirection)
   n.leading n.secondNumerator c)
  (hP:16≤ P) (hc:c=n.secondNumerator-P*((n.secondNumerator/P)%2))
  (hC:0≤ C0) (hAA:0≤ AA) (hW:U≤ W)
  (hQ:0≤ Q) (nn:0≤ρ)
  (rb:8*(n.determinantRoot-2*db-dt)-4*(n.secondNumerator-n.firstDirection+db)+n.leading-34-31*kind.lowAllowance≤ρ)
  (mid:MidTicket52 kind n db dt (ρ+8*dt)) (hZ:0≤lev52)
  (pay:∀ {i b v k t y w a G c bck τ:ℤ},
    EvenReal48 P i b v k t y w a G c→0≤ bck→8*k-4*w-34-31*i≤ bck →
     0≤τ → MidBill52 i k t w a y G (bck+8*τ) →
     V*v-A0*i+A1*b≤D0*k+U*t-W*w-F*y+AA*(a-a%2)+C0*c+JT*(if 0< G then y else 0)+Q*(bck+lev52*τ)):
  2*(V*kind.threeCredit-A0*kind.lowAllowance+A1*bc)+
   2*(2*D0+U+W)*db+(2*D0+3*U-W)*dt ≤
  2*(D0*n.determinantRoot+U*(2*n.terminalDenominator+n.finalSource)-
   W*(n.secondNumerator-n.firstDirection)-F*n.finalSource+AA*(n.leading-n.leading%2)+
   C0*c+JT*(if 0< n.secondNumerator then n.finalSource else 0)+Q*(ρ+lev52*dt)):=by
 rcases raw with ⟨rfl,rfl⟩|⟨rfl,h⟩|⟨rfl,d,B,m,rfl,h⟩
 ·have ms:=mid 0 n.effectivePole rfl (by decide) (by
   simpa only [mul_zero,Int.zero_emod,sub_zero,add_zero] using plainShape52 pr)
  simp only[mul_zero,Int.zero_emod,sub_zero,add_zero] at ms
  simpa only [mul_zero,add_zero] using mul_le_mul_of_nonneg_left
   (pay (τ:=0) st nn (by have:=st.an;omega) le_rfl (by simpa only [mul_zero,add_zero] using ms)) (show (0:ℤ)≤2 by decide)
 ·obtain ⟨kd,r,w,e⟩:=h.paid pr
  have z:bc=0:=by have:=st.bi;have:=st.bn;have:=h.low;omega
  have aa:=mul_nonneg hAA (show 0≤ n.leading-n.leading%2 by have:=st.an;omega)
  have cc:=mul_nonneg hC st.cn
  have ww:=mul_nonneg (sub_nonneg.mpr hW) st.an
  rw[h.low,h.three,z,ite_eq_right (not_lt.mpr h.noG.le)]
  have nonneg:=mul_nonneg hQ (add_nonneg nn (mul_nonneg hZ st.an))
  linarith only[nonneg,aa,cc,ww,congrArg (D0*·) kd,congrArg (U*·) r,congrArg (W*·) w,
   congrArg (F*·) e]
 have z:=pay (τ:=2*d) (tEven49 pr h bcz st hP hc) nn (by have:=h.a;omega)
  (by have:=h.pos;omega) (mid d _ rfl rfl (h.normalize pr))
 have ss:=mul_nonneg (sub_nonneg.mpr hW) (show 0≤ d%2 by omega)
 have aa:=mul_le_mul_of_nonneg_left (show n.leading-4*d+2*(d%2)-(n.leading-4*d+2*(d%2))%2≤ n.leading-n.leading%2 by
  have:=h.pos;omega) hAA
 linarith only[z,ss,aa]
end
end
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open BetaKernel.Table B6430Wall1R
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
theorem even_cut47 {x:ℕ→ℚ} {z:ℚ} (row:DegreeRows x)
  (hz:z≤x 8)
  (short39:1000*x 1+1310*(2*x 4+x 5)≤312578000+1197*x 6)
  (tight42:1000*x 1+1317*(x 4+x 5)≤315000000+1145*x 6)
  (cases:(wall1RowIII x∧lossEven72 x∧wall1Correction x∧EvenSmall51 x z)):
  terminalPrices x z:=by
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
   rcases row with ⟨hy,hrow⟩|⟨hy,hrow⟩
   ·linarith only[n0,p8,p9,p10,p11,p13,p15,p16,odd,riii,le,mass,objE,cc,hy,hrow]
   ·linarith only[short39,n0,n1,p8,p9,p10,p11,p13,p15,p16,odd,objD,objE,cc,hy,hrow]
  ·unfold terminalSmall.Predicate33 at c
   unfold terminalSmall.Predicate35 at p
   unfold EvenSmall51 EvenRow47 qDegree uDegree yDegree at row
   rcases row with ⟨hy,hrow⟩|⟨hy,hrow⟩
   ·linarith only[n0,p9,p11,p12,p16,p17,odd,riii,le,mass,objE,c,p,bb,hy,hrow]
   ·linarith only[short39,n0,n1,p9,p11,p12,p16,p17,odd,objD,objE,c,p,bb,hy,hrow]
