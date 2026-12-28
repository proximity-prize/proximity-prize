import ProximityPrize.SubmissionBinaryLower.EvenMid72
import ProximityPrize.SubmissionBinaryLower.BinPack22
import ProximityPrize.SubmissionBinaryLower.Root67
import ProximityPrize.SubmissionBinaryLower.PayD53
import ProximityPrize.SubmissionBinaryLower.Layer74
set_option linter.all false
set_option Elab.async false
section
set_option maxHeartbeats 8000000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.ucl
variable {i b v k r e w a g c D:ℤ}
theorem uCBF (h:uADD true i b v k r e w a g c D):
  545532108*v-1134137232*i+(567139830)*b≤297614262*k+151079754*r-213329754*w-101104816*e+49305984*(a-a%2)+64522623*c+137466784*(if 0<g then e else 0)-57704754*g+461638032*D:=by
  obtain ⟨⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,km,gd,cs⟩,gn,hc,fr⟩:=h
  have re0:e≤r:=by clear * - rn er eu;omega
  have erd:2∣r-e:=Int.dvd_of_emod_eq_zero er
  have ng:g≤c+16:=by clear * - hc;omega
  have cd:32∣c:=by clear * - gd hc;omega
  have ax:a-1≤a-a%2:=by omega
  have ay:0≤a-a%2:=by clear * - an;omega
  have hd:2∣a-a%2:=by omega
  have vc0:v=0∨v=1:=by clear * - ii iv vn;omega
  simp only[if_true] at fr
  obtain ⟨z,u,n,_,_,zn,_,zd,ord,lo,parts⟩:=fr
  norm_num at parts zd ord
  have loD:-1≤D:=by clear * - lo;omega
  rcases parts with ⟨gz,hw,neg,three,away⟩|⟨gp,zz,ve0,pp⟩
  ·have od:8*(u-z/8)=k-r+w:=by clear * - ord zd;omega
   have vc:v=0∨v=1∧a=1∧2≤r∧w≤0:=
    vc0.imp_right fun hv=>⟨hv,av hv,(three hv).1,(three hv).2.1⟩
   have negc:0≤w∨w≤ -1∧-w≤k:=by
    obtain hw0|hl:=le_or_gt 0 w
    ·exact .inl hw0
    ·exact .inr ⟨by omega,neg hl⟩
   simp only[if_neg (show ¬0<g by omega)]
   rcases away with aw|aw
   ·rcases vc with nv0|⟨hv,va,vr,vl⟩
    ·rcases ugX (k) (0) with p2|p2
     ·linarith only[aw,ay,bi,cn,gz,ii,p2,re0,rn,so,vn]
     ·linarith only[aw,ay,bi,cn,eu,gz,hw,ii,nv0,p2,so]
    ·linarith only[aw,ay,bi,cn,eu,gz,hv,ii,so,vl,vr]
   ·rcases ugX (u-z/8) (-1) with p1|p1
    ·linarith only[ay,bi,cn,eu,gz,ii,iv,kn,loD,od,p1,so]
    ·linarith only[aw,ay,bi,cn,gz,ii,kn,od,p1,re0,so,vn]
  have gp1:16≤g:=by clear * - gp gd;omega
  have pos:0<g:=by omega
  have od:8*u=k-r+w:=by clear * - ord zz;omega
  have ua:0≤u%2:=by omega
  have ub:u%2≤1:=by omega
  have ud:2∣u-u%2:=by omega
  have vc:v=0∨v=1∧a=1∧e=1:=vc0.imp_right fun hv=>⟨hv,av hv,ve0 hv⟩
  simp only[if_pos pos]
  rcases cs with hw|⟨we,wu,wp,hg⟩
  ·have normal (gr0:g≤r) (bg:5*g≤4*r∨2*g≤w+r):545532108*v-1134137232*i+(567139830)*b≤297614262*k+151079754*r-213329754*w-101104816*e+49305984*(a-a%2)+64522623*c+137466784*e-57704754*g+461638032*D:=by
    linarith only[ay,bi,cn,en,gp1,gr0,hw,ii,loD,so,vn]
   rcases pp with ⟨gr0,_,bg,_,_⟩|⟨kr,nd,vr0,hu,hn,alt⟩|⟨wr,wl,ww,va0⟩
   ·exact normal gr0 bg
   ·have vc:v=0∨v=1∧a=1∧e=1∧2≤r:=vc0.imp_right fun hv=>⟨hv,av hv,ve0 hv,vr0 hv⟩
    have d2:8≤r∨2≤D:=by clear * - alt kr ii iv vn kn an gp1 nd;omega
    have nr:0≤D:=by clear * - hn nd;omega
    have ke:e≤k+i:=by clear * - kr so re0 bn vn eu;omega
    have ta:2*g+a≤w+r+8*(D+1)∨2*g≤r+i+16*(D+1):=by clear * - alt nd;omega
    have gt:2*g≤2*r+i+16*D+16:=by clear * - ta hw nr rn an;omega
    obtain dr|dd:=d2
    ·rcases ta with ta1|ta2
     ·linarith only[an,ay,bi,cn,dr,en,gp1,ii,kr,so,ta1,vn]
     ·linarith only[ay,bi,cn,dr,en,ii,kr,so,ta2,vn]
    ·linarith only[ay,bi,cn,dd,en,ii,kr,ng,rn,so,vn]
   ·exact normal (by clear * - hw wr an ii iv vn;omega) (.inr (by omega))
  rcases hg with g16|⟨ge,gr⟩
  ·rcases ugX (u) (2) with p0|p0
   ·rcases uh2 ud (by decide) (0) with p1|p1
    ·linarith only[an,ay,bi,cn,en,gp1,ii,loD,od,p1,so,ub,vn,we]
    ·rcases uh2 erd (by decide) (6) with p2|p2
     ·rcases ugX (w-r) (6) with p3|p3
      ·rcases vc with nv0|⟨hv,va,ve⟩
       ·linarith only[ay,bi,cn,eu,g16,ii,lo,nv0,od,p1,p2,p3,ua]
       ·linarith only[bn,eu,gp1,hv,iv,od,p0,p2,so,va,we]
      ·rcases ugX (r) (12) with p4|p4
       ·linarith only[an,bn,gp1,iv,od,p0,p4,so,vn,we]
       ·linarith only[ay,bi,cn,g16,lo,od,p0,p1,p2,p3,p4,so,vn]
     ·rcases uh2 hd (by decide) (0) with p3|p3
      ·linarith only[ax,bi,cn,en,g16,ii,lo,od,p0,p1,p2,p3,so,we]
      ·linarith only[bi,cn,en,g16,ii,lo,od,p0,p1,p2,p3,so,vn]
   ·rcases vc with nv0|⟨hv,va,ve⟩
    ·rcases uh2 erd (by decide) (5) with p2|p2
     ·rcases ugX (w-r) (10) with p3|p3
      ·linarith only[ay,bi,cn,eu,g16,ii,loD,nv0,od,p0,p2,p3]
      ·rcases ugX (r) (10) with p4|p4
       ·linarith only[an,gp1,iv,p4,vn,we,wu]
       ·rcases ugX (i) (0) with p5|p5
        ·linarith only[g16,p2,p3,p4,p5,wp]
        ·rcases ugX (w-r) (11) with p6|p6
         ·linarith only[ax,bi,cn,g16,loD,nv0,od,p0,p2,p4,p5,p6,we]
         ·linarith only[g16,iv,p2,p4,p6,vn,wp]
     ·rcases ugX (w-r) (10) with p3|p3
      ·rcases uh2 hd (by decide) (0) with p4|p4
       ·linarith only[ax,bi,cn,en,g16,ii,loD,nv0,od,p0,p2,p4,we]
       ·rcases ugX (r) (12) with p5|p5
        ·linarith only[bi,cn,en,g16,ii,loD,nv0,od,p0,p3,p4,p5]
        ·rcases uh2 erd (by decide) (6) with p6|p6
         ·linarith only[ax,bi,cn,g16,ii,loD,nv0,od,p0,p3,p5,p6,we]
         ·linarith only[ax,bi,cn,en,g16,ii,loD,nv0,od,p0,p3,p6,we]
      ·rcases ugX (i) (0) with p4|p4
       ·linarith only[en,g16,p2,p3,p4,wp]
       ·rcases uh2 hd (by decide) (1) with p5|p5
        ·linarith only[ax,bi,cn,en,g16,loD,nv0,od,p0,p2,p4,p5,we]
        ·rcases ugX (w-r) (11) with p6|p6
         ·linarith only[ax,bi,cn,en,g16,loD,nv0,od,p0,p4,p5,p6,we]
         ·linarith only[en,g16,iv,p2,p6,vn,wp]
    ·linarith only[ay,bi,cn,g16,hv,ii,loD,od,p0,va,ve,we,wu]
  ·rcases uh2 cd (by decide) (0) with p0|p0
   ·linarith only[ge,ng,p0]
   ·rcases uh2 ud (by decide) (3) with p1|p1
    ·rcases uh2 gd (by decide) (2) with p2|p2
     ·linarith only[an,ay,bi,en,ii,loD,p0,p2,so,vn,we,wu]
     ·linarith only[an,ay,bi,en,ii,loD,od,p0,p1,p2,so,ub,vn,we]
    ·rcases uh2 gd (by decide) (3) with p2|p2
     ·rcases ugX (w-r) (32) with p3|p3
      ·linarith only[ay,bi,en,ii,lo,od,p0,p1,p2,p3,so,vn,wu]
      ·linarith only[ax,bi,en,lo,od,p0,p1,p2,p3,so,vn,we,wp,wu]
     ·rcases uh2 cd (by decide) (1) with p3|p3
      ·linarith only[ng,p2,p3]
      ·linarith only[an,ay,bi,en,ii,loD,ng,p3,so,vn,we,wu]
end ProximityPrize.SubmissionBinaryLower.ucl
end
section
namespace ProximityPrize.SubmissionBinaryLower.ucl
open Polynomial ubl ubY ucB ubQ
open ufC ube BetaKernel.Table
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
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
section
theorem evenSite {kind:TerminalSiteKind} {n:TerminalPointNumbers} {b c P:ℤ}
  (pr:TerminalPointRows kind n)
  (s:ugh.Site kind.lowAllowance b kind.threeCredit n.determinantRoot
   (2*n.terminalDenominator+n.finalSource) n.finalSource (n.secondNumerator-n.firstDirection))
  (p0:P=8∨16≤ P)
  (hg:P∣n.secondNumerator)
  (hc:c=n.secondNumerator-P*((n.secondNumerator/P)%2))
  (hp:P∣2*(n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
   (n.secondNumerator-n.firstDirection))):
  ugh.EvenSite47 P kind.lowAllowance b kind.threeCredit n.determinantRoot
   (2*n.terminalDenominator+n.finalSource) n.finalSource (n.secondNumerator-n.firstDirection)
   n.leading n.secondNumerator c:=by
 obtain ⟨_,_,_,_,_,_,_,_,h3,_⟩:=uod pr
 have split:0≤c∧(n.secondNumerator=0∨n.secondNumerator=P ∨
   (2*P≤n.secondNumerator∧2*n.secondNumerator≤3*c)):=by
  obtain h|h:=p0
  ·have:=pr.second_numerator_nonneg
   subst P
   omega
  obtain ⟨cn,hg',hg''⟩:=unj P _ c h pr.second_numerator_nonneg hg hc
  exact ⟨cn,hg'.imp_right <| Or.imp_right fun h=> ⟨h,(hg'' h).1⟩⟩
 refine ⟨s,pr.leading_nonneg,fun h=> (h3 h).2.1,split.1,hp,hg,?_⟩
 rcases split.2 with g0|gp
 ·exact Or.inl (ul6 pr g0).2.2.2.1
 have g8:8≤n.secondNumerator:=by omega
 by_cases hw:n.secondNumerator-n.firstDirection≤2*n.terminalDenominator+n.finalSource+kind.lowAllowance
 ·exact Or.inl hw
 obtain ⟨_,_,_,_,main|corner⟩:=uwK pr g8 (by have:=s.ii;omega)
 ·obtain ⟨we,_,wu,_,pay,_⟩:=main
  exact Or.inr ⟨we,wu,pay,gp⟩
 obtain ⟨one,_,ww,_⟩:=corner
 omega
def uwR (A0 A1 V D0 U F W AA C0 GG:ℤ) (x:ℕ→ℚ) (z cost:ℚ):Prop:=
 V*x 6-A0*(x 4+x 5)+A1*x 5≤D0*(x 10/2)+U*uDegree x-W*(qDegree x-x 14)-
  F*yDegree x+AA*(x 8-z)+C0*((qDegree x-524288)+yDegree x/4)+cost-GG*qDegree x
abbrev u9W (x:ℕ→ℚ) (z:ℚ):Prop:=
 uwR 202568 113359 84205 16375 54000 25000 44250 0 18125 0 x z 0 ∨
 (∃j:ℚ, ucG.uADL (yDegree x) j ∧
   uwR 1134137232 567139830 545532108 297614262 151079754 101104816 213329754 49305984 64522623 57704754 x z (137466784*j) ∧
   uwR 9178672 4589904 4415204 2397478 1215826 2613304 1715826 386696 517087 465826 x z (2886696*j)) ∨
 (15232 ≤ yDegree x ∧ uwR 9178672 4589904 4415204 2397478 1215826 2613304 1715826 386696 517087 465826 x z
    (2886696*((2097152+133*yDegree x)/320))) ∨
 (31600 ≤ yDegree x ∧ uwR 3205167044 1602654522 1526070290 882150250 374611750 1063414000 471285750 48337000 90631875 229600750 x z 0)
def uADC (data:A.TerminalData B r) (j:ℕ):Prop:=
 ∀ (x:L) (m:ℤ) {kind:TerminalSiteKind},TerminalPointRows kind (data.pointNumbers x m) →
  let n:=data.pointNumbers x m
  ((2^j:ℕ):ℤ)∣2*(n.secondDenominator+n.determinantRoot-
   (2*n.terminalDenominator+n.finalSource)+(n.secondNumerator-n.firstDirection))
theorem uCBD (data:A.TerminalData B r) (input:NativeInputs A r)
  (level:((2^4:ℕ):ℤ)=8∨16≤((2^4:ℕ):ℤ))
  (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gPow:A.secondG B=J^(2^4)) (dPow:B.den=e^(2^4))
  (hpower:uADC data 4)
  (f:EL) (fn:f≠0) (hf:rho data=f^8) (active:Bool) (flag:active=true ↔ rationalDerivative f≠0)
  (A0 A1 V D0 U F W AA C0 GG DD:ℤ) (hD:0≤DD) (off:active=false → DD=0)
  (hA:0≤A0) (hC:0≤C0)
  (M:ℤ) (cost:ℚ)
  (mb:∀sites:Finset L,(M:ℚ)*ucG.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) sites ≤ cost)
  (pay: ∀ {i b v k t y w a G c Ld:ℤ},
    uADD active i b v k t y w a G c Ld →
     V*v-A0*i+A1*b≤D0*k+U*t-W*w-F*y+AA*(a-a%2)+C0*c+M*(if 0<G then y else 0)-GG*G+DD*Ld):
  uwR A0 A1 V D0 U F W AA C0 GG (terminalCoordinates A B r)
   ((uby.denominator (D.gj 2)).natDegree:ℚ) cost:=by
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
   (terminalSupport y ∪ (uil D ∪ ui8 D))) ∪ terminalSupport (ext lead)) ∪
   ((D.gj 2).map jK).roots.toFinset)
 have sg:terminalSupport g ⊆ sites:=by intro x hx;simp only[sites,Finset.mem_union,hx,true_or,or_true]
 have sr:terminalSupport rv ⊆ sites:=by intro x hx;simp only[sites,Finset.mem_union,hx,true_or,or_true]
 have sk:terminalSupport k ⊆ sites:=by intro x hx;simp only[sites,Finset.mem_union,hx,true_or,or_true]
 have sd:terminalSupport d ⊆ sites:=by intro x hx;simp only[sites,Finset.mem_union,hx,true_or,or_true]
 have sy:terminalSupport y ⊆ sites:=by intro x hx;simp only[sites,Finset.mem_union,hx,true_or,or_true]
 have sv:uil D ⊆ sites:=by intro x hx;simp only[sites,Finset.mem_union,hx,true_or,or_true]
 have sb:ui8 D ⊆ sites:=by intro x hx;simp only[sites,Finset.mem_union,hx,true_or,or_true]
 have sa:terminalSupport (ext lead) ⊆ sites:=by intro x hx;simp only[sites,Finset.mem_union,hx,true_or,or_true]
 let odd (x:L):=ord x (ext lead)%2
 have osum:(∑ x∈sites,odd x)=((uby.denominator (D.gj 2)).natDegree:ℤ):=by
  have h:=unq jK (D.gj 2) D.ucc sites (Finset.subset_union_right.trans Finset.subset_union_right)
  rw[h,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only[odd,lead]
  rw[ucj];omega
 have asum:(∑ x∈sites,ord x (ext lead))=((D.gj 2).natDegree:ℤ):=by
  rw[ucW (ext lead) sites sa,uec jK lead (plane_ne D.ucc)]
  exact spatialDegree_algebraMap _
 have hpoint (x:L) (_:x∈sites):
   V*udQ D x-A0*ucY D x+A1*uem D x ≤
    D0*ord x k+U*(2*ord x d+ord x y)-W*(ord x g-ord x rv)-F*ord x y +
    AA*(ord x (ext lead)-odd x)+C0*uf0 4 J x+M*(if 0<ord x g then ord x y else 0)-GG*ord x g+DD*ord x logf:=by
  obtain ⟨kind,atSite⟩:=ujT D input.cap x
  obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
   input.Tn input.norm input.width input.cap input.primitive x atSite
  obtain ⟨_,ai,av⟩:=atSite.site_values
  let n:=data.pointNumbers x m
  change TerminalPointRows kind n at pr
  have hg:=uk9 4 J Jn x
  have hz:=uk9 4 e en x
  dsimp only at hg hz
  rw[← gPow] at hg
  rw[← dPow] at hz
  have hGdiv:H∣n.secondNumerator:=Int.dvd_iff_emod_eq_zero.mpr hg.2.1
  have hzdiv:H∣n.secondDenominator:=Int.dvd_iff_emod_eq_zero.mpr hz.2.1
  have hc:uf0 4 J x=n.secondNumerator-H*((n.secondNumerator/H)%2):=by
   change uf0 4 J x =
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
  have es:=evenSite pr (u6G data input atSite pr) level hGdiv hc km
  refine pay ⟨es,pr.second_numerator_nonneg,hc,?_⟩
  split
  ·rename_i act
   rw[←ai,←av]
   exact ⟨_,_,_,T60.flex_frame false data input 4 3 (by decide) (by decide) (by simp)
    J e Jn en gPow dPow f (flag.mp act) hf x⟩
  ·rename_i inactive
   have df0:rationalDerivative f=0:=by by_contra ne;exact inactive (flag.mpr ne)
   have fe:= (utr f fn).2.2.2.2.2.1 df0 x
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
  ·rw[ucW logf sites Finset.subset_union_left]
   exact mul_nonpos_of_nonneg_of_nonpos hD ((utG fn (flag.mp act)).trans (by decide))
  rw[off (Bool.eq_false_iff.mpr act)]
  simp
 have sum:=Finset.sum_le_sum hpoint
 simp only[Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
  ucW g sites sg,ucW rv sites sr,ucW k sites sk,
  ucW d sites sd,ucW y sites sy,uo9 D input.cap sites sv,
  urE D sites sb,osum,asum] at sum
 have low:=mul_le_mul_of_nonneg_left (umP D sites) hA
 have charge:=mul_le_mul_of_nonneg_left (u09 A B 4 J e Jn en df gPow dPow sites) hC
 obtain ⟨hg,hk,hy,hr,hd⟩:=utx data input.bn input.qn input.q2 input.width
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
   2*D0*spatialDegree (udG p q r)+
   4*U*(spatialDegree A.P+spatialDegree B.next+(alphaY (C A.eta) B.num B.den).natDegree)-
   4*W*(524288+(B.den.natDegree:ℤ)-spatialDegree R)-
   4*F*(alphaY (C A.eta) B.num B.den).natDegree+
   4*AA*(((D.gj 2).natDegree:ℤ)-((uby.denominator (D.gj 2)).natDegree:ℤ))+
   C0*(4*(B.den.natDegree:ℤ)+(alphaY (C A.eta) B.num B.den).natDegree)+4*M*hits-4*GG*(524288+(B.den.natDegree:ℤ)):=by
  unfold hits
  linarith only[sum,low,charge,logs,congrArg (D0*·) hk,congrArg (U*·) hd]
 have qRow:=Int.cast_le (R:=ℚ).mpr row
 push_cast at qRow
 rw[uqq (A:=A) (B:=B) (r:=r),
  umx (A:=A) (B:=B) (r:=r),
  u5t (A:=A) (B:=B) (r:=r)] at qRow
 unfold uwR qDegree
 simp only[terminalCoordinates] at qRow ⊢
 push_cast
 linarith only[qRow,paid]
end
end ProximityPrize.SubmissionBinaryLower.ucl
namespace ProximityPrize.SubmissionBinaryLower.ucl
open BetaKernel.Table ube
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
theorem uCBG {x:ℕ→ℚ} {z j:ℚ} (row:DegreeRows x) (le:uo1 x)
 (crossFour68:1000000*x 1+2294668*x 4+1147192*x 5-1103801*x 6-96674*z<285316000000)
 (crossFour73:1000000*x 1+2277384*x 4+1138549*x 5-1095446*x 6-99008*z<284615317267)
 (crossPlus73:1000000*x 1+2308008*x 4+1153875*x 5-1087569*x 6-89769*z<287511314695)
 (hrow:uwR 1134137232 567139830 545532108 297614262 151079754 101104816 213329754 49305984 64522623 57704754 x z (137466784*j))
 (mid:uwR 9178672 4589904 4415204 2397478 1215826 2613304 1715826 386696 517087 465826 x z (2886696*j))
 (caps:ucG.uADL (yDegree x) j):False:=by
 have disj:=uAAX row
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=row;unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3;unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at p10;unfold terminalSmall.uhP at p11;unfold terminalSmall.uhX at p12;unfold terminalSmall.uhh at p13;unfold terminalSmall.uhY at p14;unfold terminalSmall.uhi at p15;unfold terminalSmall.uhj at p16;unfold terminalSmall.uhk at p17;unfold uwR qDegree uDegree yDegree at hrow mid;unfold uo1 qDegree uDegree yDegree at le;unfold ucG.uADL yDegree at caps;rcases disj with cc | ⟨c,p,bb⟩;rcases caps with ⟨top,cap⟩|⟨lo,cap⟩|⟨lo,cap⟩|⟨lo,cap⟩|⟨lo,cap⟩|⟨lo,cap⟩;linarith only[top,cap,hrow,crossFour73,cc,odd,p17,p16,p15,p13,p11,p10,p9];linarith only[p9,p10,p11,mid,p13,crossFour73,p15,p16,p17,cap,crossPlus73,hrow,odd,le,n0,n3,cc];linarith only[p11,cc,p10,p16,mid,p17,odd,crossFour68,p13,p15,lo,p9,cap];linarith only[p16,p17,odd,crossFour68,lo,mid,p15,p10,p11,p9,p13,cap,cc];linarith only[lo,crossFour68,p16,p10,cc,p15,p13,mid,p9,p17,odd,p11,cap];linarith only[p9,cap,p11,p17,p10,lo,crossFour68,cc,odd,mid,p16,p15,p13];unfold terminalSmall.umR at c;unfold terminalSmall.utU at p
 rcases caps with ⟨top,cap⟩|⟨lo,cap⟩|⟨lo,cap⟩|⟨lo,cap⟩|⟨lo,cap⟩|⟨lo,cap⟩;linarith only[top,cap,p11,p,bb,crossFour73,p10,p13,c,p9,hrow,p16,p12,p15];linarith only[p11,p12,p15,cap,mid,p10,p9,p14,p16,hrow,crossFour68,bb,p13,c,crossFour73];linarith only[p12,bb,p13,p10,p15,mid,crossFour68,lo,p,p16,c,p9,cap,p11];linarith only[p,c,cap,p15,crossFour68,p13,p16,bb,p10,lo,p11,p12,p9,mid];linarith only[mid,p13,p11,bb,lo,p9,c,p16,p15,p,p10,crossFour68,cap,p12];linarith only[p10,p9,p11,cap,lo,p13,p16,bb,mid,p12,p15,p,c,crossFour68]

theorem uCBA {x:ℕ→ℚ} {z:ℚ} (row:DegreeRows x)
  (hz:z≤x 8)
  (short39:1000*x 1+1300*(2*x 4+x 5)≤316483000+1197*x 6)
  (tight42:1000*x 1+1317*(x 4+x 5)≤319855000+1145*x 6)
  (cf:StableGuard63 x z) (e8:uqt x z) (nx:0≤x 20)
  (cases:(upy x∧uo1 x∧url x∧u9W x z)):
  terminalPrices x z:=by
 have skip (j:ℚ):=uCBG (j:=j) row cases.2.1 cf.crossFour68 cf.crossFour73 cf.crossPlus73
 have c4:=cf.crossFour68
 unfold uqt at e8
 have disj:=uAAX row
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=row
 unfold terminalSmall.uhg at n0
 unfold terminalSmall.uhV at n1
 unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8
 unfold terminalSmall.uhl at p9
 unfold terminalSmall.uhW at p10
 unfold terminalSmall.uhP at p11
 unfold terminalSmall.uhX at p12
 unfold terminalSmall.uhh at p13
 unfold terminalSmall.uhY at p14
 unfold terminalSmall.uhi at p15
 unfold terminalSmall.uhj at p16
 unfold terminalSmall.uhk at p17
 unfold sRow qDegree at s
 have r:524288+4*x 6-x 14-x 10-3*(x 4+x 5)≤0:=by linarith only[s,p14,n1]
 have hzt:z≤x 1:=hz.trans p9
 unfold terminalPrices directObjective leadingObjective uhL
 obtain ⟨riii,le,mass,row⟩:=cases
 ·unfold upy qDegree uDegree yDegree at riii
  unfold url qDegree uDegree yDegree at mass
  unfold uo1 qDegree uDegree yDegree at le
  by_contra fail
  push Not at fail
  obtain ⟨objD,objL,objE⟩:=fail
  rcases disj with cc | ⟨c,p,bb⟩
  ·unfold u9W uwR qDegree uDegree yDegree at row
   rcases row with hrow|⟨j,cap,lo,md⟩|⟨hy,hrow⟩|⟨hy,hrow⟩
   ·linarith only[n0,n1,n3,p9,p10,p11,p13,p15,p16,odd,short39,riii,cc,hrow]
   ·exact skip j lo md cap
   ·linarith only[p9,p10,p11,p13,p15,p16,p17,odd,cf.crossFour68,cc,hy,hrow]
   ·linarith only[n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,p17,s,hz,c4,cc,hy,hrow]
  ·unfold terminalSmall.umR at c
   unfold terminalSmall.utU at p
   unfold u9W uwR qDegree uDegree yDegree at row
   rcases row with hrow|⟨j,cap,lo,md⟩|⟨hy,hrow⟩|⟨hy,hrow⟩
   ·linarith only[n0,n1,p8,p9,p10,p13,p14,p15,p17,s,hz,cf.cross13,mass,bb,hrow]
   ·exact skip j lo md cap
   ·linarith only[p8,p9,p11,p12,p13,p16,cf.crossFour68,c,p,bb,hy,hrow]
   ·linarith only[n0,n1,n3,p9,p10,p11,p12,p13,p14,p15,p16,p17,hz,cf.cross15,c,hy,hrow]
end ProximityPrize.SubmissionBinaryLower.ucl
end
