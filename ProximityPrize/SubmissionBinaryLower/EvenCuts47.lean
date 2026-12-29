import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.G4Even77
import ProximityPrize.SubmissionBinaryLower.SiteCuts77
import ProximityPrize.SubmissionBinaryLower.TZH4New66
import ProximityPrize.SubmissionBinaryLower.Root67
import ProximityPrize.SubmissionBinaryLower.PayD53
import ProximityPrize.SubmissionBinaryLower.Layer74
import ProximityPrize.SubmissionBinaryLower.ScoreSiteE32x60
set_option Elab.async false
set_option linter.all false
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
set_option maxRecDepth 8000
section
open ube ufC BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1600000
local notation "K" =>BinaryIRSProfile.Field
local notation "L" =>AlgebraicClosure K
local notation "E" =>FractionRing K[X]
local notation "EL" =>FractionRing L[X]
local notation "ext" =>extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
section
noncomputable def why (A:NativeAlphaData s p q R T)
 (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q):Finset L:=
 let g:=ext (planeMap (A.secondG B))
 let rv:=ext R
 let k:=ext A.terminalK
 let d:=ext (A.terminalD B)
 let y:=ext (A.terminalY B)
 let lead:=ext (planeMap (D.gj 2))
 (((terminalSupport g ∪ terminalSupport rv) ∪ (terminalSupport k ∪ terminalSupport d)) ∪
  (terminalSupport y ∪ (uil D ∪ ui8 D))) ∪
  (terminalSupport lead ∪ ((D.gj 2).map (algebraMap K L)).roots.toFinset)
theorem account (data:A.TerminalData B r) (input:NativeInputs A r)
 (j:ℕ) (J e:K[X]) (Jn:J≠0) (en:e≠0)
 (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
 (df₂:(J*e).derivative≠0) (sites:Finset L) (hs:why A B ⊆ sites):
 let g:=ext (planeMap (A.secondG B))
 let rv:=ext R
 let k:=ext A.terminalK
 let d:=ext (A.terminalD B)
 let y:=ext (A.terminalY B)
 let lead:=ext (planeMap (D.gj 2))
 Account (terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ)
  (∑ x∈sites,ucY D x) (∑ x∈sites,uem D x)
  (∑ x∈sites,udQ D x) (∑ x∈sites,ord x k) (∑ x∈sites,ord x d)
  (∑ x∈sites,ord x y) (∑ x∈sites,ord x rv) (∑ x∈sites,ord x g)
  (∑ x∈sites,ord x lead) (∑ x∈sites,ord x lead%2) (∑ x∈sites,uf0 j J x):=by
 intro g rv k d y lead
 have us:(((terminalSupport g ∪ terminalSupport rv) ∪ (terminalSupport k ∪ terminalSupport d)) ∪
  (terminalSupport y ∪ (uil D ∪ ui8 D))) ∪
  (terminalSupport lead ∪ ((D.gj 2).map (algebraMap K L)).roots.toFinset) ⊆ sites:=hs
 have sg:terminalSupport g ⊆ sites:=by intro x hx;apply us;simp[hx]
 have sr:terminalSupport rv ⊆ sites:=by intro x hx;apply us;simp[hx]
 have sk:terminalSupport k ⊆ sites:=by intro x hx;apply us;simp[hx]
 have sd:terminalSupport d ⊆ sites:=by intro x hx;apply us;simp[hx]
 have sy:terminalSupport y ⊆ sites:=by intro x hx;apply us;simp[hx]
 have sv:uil D ⊆ sites:=by intro x hx;apply us;simp[hx]
 have sb:ui8 D ⊆ sites:=by intro x hx;apply us;simp[hx]
 have av:=umP D sites
 obtain ⟨hg,hk,hy,hr,hd⟩:=utx data input.bn input.qn input.q2 input.width
 change spatialDegree g=_ at hg
 change 2*spatialDegree k=_ at hk
 change spatialDegree y=_ at hy
 change spatialDegree rv=_ at hr
 change 2*spatialDegree d=_ at hd
 have osum:(∑ x∈sites,ord x lead%2)=((uby.denominator (D.gj 2)).natDegree:ℤ):=by
  have cover:((D.gj 2).map (algebraMap K L)).roots.toFinset ⊆ sites:=by
   intro x hx;apply us;simp[hx]
  have he:=unq (algebraMap K L) (D.gj 2) D.ucc sites cover
  rw[he,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only[lead]
  rw[ucj]
  omega
 have asum:(∑ x∈sites,ord x lead)=((D.gj 2).natDegree:ℤ):=by
  have cover:terminalSupport lead⊆sites:=by intro x hx;apply us;simp[hx]
  have nz:planeMap (D.gj 2)≠0:=fun he =>
   D.ucc ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using he))
  rw[ucW lead sites cover]
  dsimp only[lead]
  rw[uec _ _ nz,spatialDegree_algebraMap]
 have ch:=u09 A B j J e Jn en df₂ gPow dPow sites
 have den:=uqq (A:=A) (B:=B) (r:=r)
 have yo:=umx (A:=A) (B:=B) (r:=r)
 have uo:=u5t (A:=A) (B:=B) (r:=r)
 rw[uo9 D input.cap sites sv,urE D sites sb,asum,osum,
  ucW k sites sk,ucW d sites sd,ucW y sites sy,
  ucW rv sites sr,ucW g sites sg,hg,hy,hr]
 constructor
 ·have av':=Int.cast_le (R:=ℚ).mpr av
  push_cast at av'
  simpa only [terminalCoordinates,Nat.cast_add,Int.cast_natCast,Int.cast_sum] using av'
 ·simp[terminalCoordinates]
 ·simp[terminalCoordinates]
 ·have hk':=congrArg (fun a:ℤ =>(a:ℚ)) hk
  push_cast at hk'
  exact hk'
 ·have hd':=congrArg (fun a:ℤ =>(a:ℚ)) hd
  push_cast at hd' ⊢
  linarith only[yo,uo,hd']
 ·push_cast;exact yo
 ·rfl
 ·unfold qDegree
  push_cast
  rw[den]
 ·rfl
 ·simp
 ·have hi:=Int.cast_le (R:=ℚ).mpr ch
  push_cast at hi ⊢
  linarith only[hi,den,yo]
end
def sitePoint77 (A:NativeAlphaData s p q R T)
 (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
 (j:ℕ) (J:K[X]) (f χ δ₂ : EL) (x:L):Site77.Point:=
 ⟨ucY D x,uem D x,udQ D x,ord x (ext A.terminalK),ord x (ext (A.terminalD B)),
  ord x (ext (A.terminalY B)),ord x (ext R),ord x (ext (planeMap (A.secondG B))),
  ord x (ext (planeMap (D.gj 2))),ord x (ext (planeMap B.den)),ord x f,ord x (f+1),
  ord x (rationalDerivative f/f),ord x (ext (planeMap (D.gj 1)))-ord x (ext (planeMap Ndom)),
  ord x χ,ord x δ₂,uf0 j J x⟩
theorem sitePlace77 (data:A.TerminalData B r) (input:NativeInputs A r)
 (j:ℕ) (J:K[X]) (f χ δ₂ : EL) (x:L):(sitePoint77 A B j J f χ δ₂ x).place:=by
 obtain ⟨kind,site⟩:=ujT D input.cap x
 obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.cap input.primitive x site
 obtain ⟨_,ai,av⟩:=site.site_values
 have hs:=data.S_order_lower A B input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.cap input.primitive x
 rw [ai,av] at hs
 have direct:=data.uso input.p0 input.bn input.qn input.p2 input.q2 input.r2 input.Tn
  input.norm input.width input.cap input.primitive x site 1 1 pr
 have ticket:=data.utH input.p2 input.q2 input.r2 1 1 x site pr input.bn input.qn direct
 rw [map_one,map_one,ord_one] at ticket
 dsimp only [sitePoint77,Site77.Point.place,Site77.Point.r,Site77.Point.w]
 rw [ai,av]
 exact Site77.placeProjection (free53 pr hs ticket) pr.second_numerator_nonneg
theorem charge16 (J:K[X]) (Jn:J ≠ 0) (gPow:A.secondG B=J^(2^4)) (x:L) :
 let g:=ord x (ext (planeMap (A.secondG B)))
 uf0 4 J x=g-g%32:=by
 have h:=uk9 4 J Jn x
 dsimp only at h
 rw [<- gPow] at h
 have hd:=Int.dvd_iff_emod_eq_zero.mpr h.2.1
 dsimp only
 rw [h.2.2.1,mul_sub,Int.mul_ediv_cancel' hd]
 exact Site77.simplifyCharge16 _ hd
theorem charge32 (J:K[X]) (Jn:J ≠ 0) (gPow:A.secondG B=J^(2^5)) (x:L) :
 let g:=ord x (ext (planeMap (A.secondG B)))
 uf0 5 J x=g-g%64:=by
 have h:=uk9 5 J Jn x
 dsimp only at h
 rw [<- gPow] at h
 have hd:=Int.dvd_iff_emod_eq_zero.mpr h.2.1
 dsimp only
 rw [h.2.2.1,mul_sub,Int.mul_ediv_cancel' hd]
 exact Site77.simplifyCharge32 _ hd
end
end ProximityPrize.SubmissionBinaryLower.T60
section
set_option maxHeartbeats 8000000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.ucl
def xNW (active:Bool) (i b v k r e w a g c D:ℤ):Prop:=
 ugh.EvenSite47 16 i b v k r e w a g c/\
 0<=g/\c=g-16*((g/16)%2)/\
 (if active then ∃ z u n:ℤ,T60.EFrame false 4 3 i b v k r e w g a z u n D else 16∣k-r+w)
theorem uh2 {d t:ℤ} (div:d∣t) (hd:0<d) (n:ℤ):t<=d*n\/d*(n+1)<=t:=by
 obtain ⟨w,rfl⟩:=div
 obtain h|h:=le_or_gt w n
 ·exact .inl (mul_le_mul_of_nonneg_left h hd.le)
 exact .inr (mul_le_mul_of_nonneg_left (by omega) hd.le)
theorem ugX (x n:ℤ):x<=n\/n+1<=x:=by omega
variable {i b v k r e w a g c D:ℤ}
theorem uCBL (h:xNW false i b v k r e w a g c D):
 84205*v-202568*i+(113359)*b<=16375*k+54000*r-44250*w-25000*e+18125*c:=by
 obtain ⟨⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,km,gd,cs⟩,gn,hc,fr⟩:=h
 have re0:e<=r:=by clear*-rn er eu;omega
 have erd:2∣r-e:=Int.dvd_of_emod_eq_zero er
 have ng:g<=c+16:=by clear*-hc;omega
 have cd:32∣c:=by clear*-gd hc;omega
 have ax:a-1<=a-a%2:=by omega
 have ay:0<=a-a%2:=by clear*-an;omega
 have hd:2∣a-a%2:=by omega
 have vc0:v=0\/v=1:=by clear*-ii iv vn;omega
 have h16:16∣k-r+w:=fr
 have vc:v=0\/v=1/\a=1:=vc0.imp_right fun hv=>⟨hv,av hv⟩
 rcases cs with hw|⟨we,wu,wp,hg⟩
 ·rcases vc with nv0|⟨hv,va⟩
  ·rcases ugX (k) (0) with p1|p1
   ·linarith only[bi,cn,ii,p1,re0,rn,so,vn]
   ·linarith only[bi,cn,eu,hw,ii,nv0,p1,re0]
  ·rcases uh2 h16 (by decide) (0) with p1|p1
   ·rcases ugX (w-r) (-2) with p2|p2
    ·linarith only[bi,cn,hv,ii,p1,p2,re0,so]
    ·linarith only[bn,hv,iv,p1,p2,rn,so]
   ·linarith only[bi,cn,eu,hv,hw,ii,p1,re0]
 rcases hg with g16|⟨ge,gr⟩
 ·rcases uh2 h16 (by decide) (1) with p0|p0
  ·rcases ugX (w-r) (6) with p1|p1
   ·rcases vc with nv0|⟨hv,va⟩
    ·rcases ugX (k) (9) with p3|p3
     ·linarith only[an,bi,cn,eu,g16,p1,p3,so,vn,we]
     ·linarith only[an,bi,cn,eu,g16,ii,nv0,p0,p3,we]
    ·linarith only[bi,cn,eu,g16,hv,ii,p0,so,va,we]
   ·linarith only[an,bi,cn,eu,g16,p0,p1,so,vn,we]
  ·rcases vc with nv0|⟨hv,va⟩
   ·rcases ugX (w-r) (10) with p2|p2
    ·linarith only[an,bi,cn,eu,g16,ii,nv0,p0,p2,we]
    ·rcases uh2 erd (by decide) (5) with p3|p3
     ·rcases ugX (r) (10) with p4|p4
      ·linarith only[an,g16,iv,p4,vn,we,wu]
      ·rcases ugX (i) (0) with p5|p5
       ·linarith only[g16,p2,p3,p4,p5,wp]
       ·rcases ugX (w-r) (11) with p6|p6
        ·linarith only[bi,cn,eu,nv0,p0,p4,p5,p6]
        ·linarith only[g16,iv,p3,p4,p6,vn,wp]
     ·rcases ugX (i) (0) with p4|p4
      ·linarith only[en,g16,p2,p3,p4,wp]
      ·linarith only[bi,cn,en,g16,nv0,p0,p3,p4,wp]
   ·linarith only[bi,cn,eu,g16,hv,ii,p0,va,we,wu]
 ·rcases uh2 h16 (by decide) (2) with p0|p0
  ·linarith only[an,bi,eu,ge,gr,ii,p0,so,vn,we]
  ·rcases uh2 erd (by decide) (11) with p1|p1
   ·linarith only[bi,eu,gr,ii,p0,p1,vn,wp,wu]
   ·rcases uh2 gd (by decide) (2) with p2|p2
    ·linarith only[bi,eu,gr,ii,p1,p2,so,wp,wu]
    ·rcases uh2 erd (by decide) (15) with p3|p3
     ·linarith only[an,bi,eu,ng,p2,p3,so,vn,we,wu]
     ·rcases uh2 h16 (by decide) (4) with p4|p4
      ·linarith only[bi,ii,ng,p2,p3,p4,so,vn,wu]
      ·linarith only[bi,eu,ii,ng,p4,so,vn,wp,wu]
end ProximityPrize.SubmissionBinaryLower.ucl
end
section
section ProofsEvenMid72
set_option maxHeartbeats 8000000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.ucl
variable {i b v k r e w a g c D:ℤ}
theorem uAuW (h:xNW true i b v k r e w a g c D):
 4415204*v-9178672*i+(4589904)*b<=2397478*k+1215826*r-1715826*w-2613304*e+386696*(a-a%2)+517087*c+2886696*(if 0<g then e else 0)-465826*g+3726608*D:=by
 obtain ⟨⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,km,gd,cs⟩,gn,hc,fr⟩:=h
 have re0:e<=r:=by clear*-rn er eu;omega
 have erd:2∣r-e:=Int.dvd_of_emod_eq_zero er
 have ng:g<=c+16:=by clear*-hc;omega
 have cd:32∣c:=by clear*-gd hc;omega
 have ax:a-1<=a-a%2:=by omega
 have ay:0<=a-a%2:=by clear*-an;omega
 have hd:2∣a-a%2:=by omega
 have vc0:v=0\/v=1:=by clear*-ii iv vn;omega
 simp only[if_true] at fr
 obtain ⟨z,u,n,_,_,zn,_,zd,ord,lo,parts⟩:=fr
 norm_num at parts zd ord
 have loD:-1<=D:=by clear*-lo;omega
 rcases parts with ⟨gz,hw,neg,three,away⟩|⟨gp,zz,ve0,pp⟩
 ·have od:8*(u-z/8)=k-r+w:=by clear*-ord zd;omega
  have vc:v=0\/v=1/\a=1/\2<=r/\w<=0:=
   vc0.imp_right fun hv=>⟨hv,av hv,(three hv).1,(three hv).2.1⟩
  have negc:0<=w\/w<=-1/\-w<=k:=by
   obtain hw0|hl:=le_or_gt 0 w
   ·exact .inl hw0
   ·exact .inr ⟨by omega,neg hl⟩
  simp only[if_neg (show ¬0<g by omega)]
  rcases away with aw|aw
  ·rcases vc with nv0|⟨hv,va,vr,vl⟩
   ·rcases ugX (k) (0) with p2|p2
    ·rcases ugX (u-z/8) (-1) with p3|p3
     ·linarith only[ay,bi,cn,eu,gz,ii,kn,loD,nv0,od,p3,so]
     ·rcases ugX (i) (0) with p4|p4
      ·linarith only[aw,ay,bi,cn,gz,od,p2,p3,p4,re0,so,vn]
      ·rcases ugX (u-z/8) (0) with p5|p5
       ·linarith only[aw,ay,bi,cn,eu,gz,od,p4,p5,re0,so,vn]
       ·linarith only[bn,iv,od,p2,p5,rn,so,vn]
    ·rcases uh2 erd (by decide) (0) with p3|p3
     ·rcases ugX (u-z/8) (0) with p4|p4
      ·linarith only[aw,ay,bi,cn,eu,gz,ii,nv0,od,p2,p3,p4]
      ·linarith only[ay,bi,cn,eu,gz,hw,ii,loD,nv0,od,p3,p4]
     ·rcases ugX (u-z/8) (0) with p4|p4
      ·linarith only[aw,ay,bi,cn,eu,gz,ii,od,p3,p4,so,vn]
      ·linarith only[ay,bi,cn,eu,gz,hw,ii,loD,nv0,od,p4,so]
   ·linarith only[aw,ay,bi,cn,eu,gz,hv,ii,so,vl,vr]
  ·rcases ugX (u-z/8) (-1) with p1|p1
   ·linarith only[ay,bi,cn,eu,gz,ii,iv,kn,loD,od,p1,so]
   ·rcases ugX (w-r) (-1) with p2|p2
    ·rcases vc with nv0|⟨hv,va,vr,vl⟩
     ·linarith only[aw,ay,bi,cn,eu,gz,ii,nv0,od,p1,p2,so]
     ·linarith only[aw,ay,bi,cn,eu,gz,hv,ii,od,p1,so,vr]
    ·rcases ugX (k) (0) with p3|p3
     ·rcases ugX (i) (0) with p4|p4
      ·linarith only[aw,ay,bi,cn,gz,od,p1,p3,p4,re0,so,vn]
      ·linarith only[aw,ay,bi,cn,eu,gz,od,p1,p4,re0,so,vn]
     ·rcases vc with nv0|⟨hv,va,vr,vl⟩
      ·rcases uh2 erd (by decide) (0) with p5|p5
       ·rcases ugX (u-z/8) (0) with p6|p6
        ·linarith only[aw,ay,bi,cn,eu,gz,ii,nv0,od,p3,p5,p6]
        ·linarith only[ay,bi,cn,eu,gz,hw,ii,loD,nv0,od,p5,p6]
       ·linarith only[aw,ay,bi,cn,eu,gz,ii,p3,p5,so,vn]
      ·linarith only[aw,ay,bi,cn,eu,gz,hv,ii,od,p1,so,vr]
 have gp1:16<=g:=by clear*-gp gd;omega
 have pos:0<g:=by omega
 have od:8*u=k-r+w:=by clear*-ord zz;omega
 have ua:0<=u%2:=by omega
 have ub:u%2<=1:=by omega
 have ud:2∣u-u%2:=by omega
 have vc:v=0\/v=1/\a=1/\e=1:=vc0.imp_right fun hv=>⟨hv,av hv,ve0 hv⟩
 simp only[if_pos pos]
 rcases cs with hw|⟨we,wu,wp,hg⟩
 ·have normal (gr0:g<=r) (bg:5*g<=4*r\/2*g<=w+r):4415204*v-9178672*i+(4589904)*b<=2397478*k+1215826*r-1715826*w-2613304*e+386696*(a-a%2)+517087*c+2886696*e-465826*g+3726608*D:=by
   linarith only[ay,bi,cn,en,gp1,gr0,hw,ii,loD,so,vn]
  rcases pp with ⟨gr0,_,bg,_,_⟩|⟨kr,nd,vr0,hu,hn,alt⟩|⟨wr,wl,ww,va0⟩
  ·exact normal gr0 bg
  ·have vc:v=0\/v=1/\a=1/\e=1/\2<=r:=vc0.imp_right fun hv=>⟨hv,av hv,ve0 hv,vr0 hv⟩
   have d2:8<=r\/2<=D:=by clear*-alt kr ii iv vn kn an gp1 nd;omega
   have nr:0<=D:=by clear*-hn nd;omega
   have ke:e<=k+i:=by clear*-kr so re0 bn vn eu;omega
   have ta:2*g+a<=w+r+8*(D+1)\/2*g<=r+i+16*(D+1):=by clear*-alt nd;omega
   have gt:2*g<=2*r+i+16*D+16:=by clear*-ta hw nr rn an;omega
   obtain dr|dd:=d2
   ·rcases ta with ta1|ta2
    ·linarith only[an,ay,bi,cn,dr,en,gp1,ii,kr,so,ta1,vn]
    ·linarith only[ay,bi,cn,dr,en,ii,kr,so,ta2,vn]
   ·linarith only[ay,bi,cn,dd,en,ii,kr,ng,rn,so,vn]
  ·exact normal (by clear*-hw wr an ii iv vn;omega) (.inr (by omega))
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
end ProofsEvenMid72
section ProofsEvenHigh72
set_option maxHeartbeats 8000000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.ucl
variable {i b v k r e w a g c D:ℤ}
theorem uCBE (h:xNW true i b v k r e w a g c D):
 1526070290*v-3205167044*i+(1602654522)*b<=882150250*k+374611750*r-471285750*w-1063414000*e+48337000*(a-a%2)+90631875*c-229600750*g+1836806000*D:=by
 obtain ⟨⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,km,gd,cs⟩,gn,hc,fr⟩:=h
 have re0:e<=r:=by clear*-rn er eu;omega
 have erd:2∣r-e:=Int.dvd_of_emod_eq_zero er
 have ng:g<=c+16:=by clear*-hc;omega
 have cd:32∣c:=by clear*-gd hc;omega
 have ax:a-1<=a-a%2:=by omega
 have ay:0<=a-a%2:=by clear*-an;omega
 have hd:2∣a-a%2:=by omega
 have vc0:v=0\/v=1:=by clear*-ii iv vn;omega
 simp only[if_true] at fr
 obtain ⟨z,u,n,_,_,zn,_,zd,ord,lo,parts⟩:=fr
 norm_num at parts zd ord
 have loD:-1<=D:=by clear*-lo;omega
 rcases parts with ⟨gz,hw,neg,three,away⟩|⟨gp,zz,ve0,pp⟩
 ·have od:8*(u-z/8)=k-r+w:=by clear*-ord zd;omega
  have vc:v=0\/v=1/\a=1/\2<=r/\w<=0:=
   vc0.imp_right fun hv=>⟨hv,av hv,(three hv).1,(three hv).2.1⟩
  have negc:0<=w\/w<=-1/\-w<=k:=by
   obtain hw0|hl:=le_or_gt 0 w
   ·exact .inl hw0
   ·exact .inr ⟨by omega,neg hl⟩
  rcases away with aw|aw
  ·rcases vc with nv0|⟨hv,va,vr,vl⟩
   ·rcases ugX (k) (0) with p2|p2
    ·rcases ugX (u-z/8) (-1) with p3|p3
     ·linarith only[ay,bi,cn,eu,gz,ii,kn,loD,nv0,od,p3,so]
     ·rcases ugX (i) (0) with p4|p4
      ·linarith only[aw,ay,bi,cn,gz,od,p2,p3,p4,re0,so,vn]
      ·rcases ugX (u-z/8) (0) with p5|p5
       ·rcases ugX (w-r) (0) with p6|p6
        ·linarith only[aw,ay,bi,cn,eu,gz,nv0,od,p3,p4,p6,so]
        ·linarith only[aw,ay,bi,cn,gz,iv,od,p5,p6,re0,so,vn]
       ·linarith only[bn,iv,od,p2,p5,rn,so,vn]
    ·rcases uh2 erd (by decide) (0) with p3|p3
     ·rcases ugX (u-z/8) (0) with p4|p4
      ·linarith only[aw,ay,bi,cn,eu,gz,ii,nv0,od,p2,p3,p4]
      ·linarith only[ay,bi,cn,eu,gz,hw,ii,loD,nv0,od,p3,p4]
     ·rcases ugX (u-z/8) (0) with p4|p4
      ·linarith only[aw,ay,bi,cn,eu,gz,ii,od,p3,p4,so,vn]
      ·linarith only[ay,bi,cn,eu,gz,hw,ii,loD,nv0,od,p4,so]
   ·rcases uh2 erd (by decide) (0) with p2|p2
    ·linarith only[eu,p2,vr]
    ·linarith only[aw,ay,bi,cn,eu,gz,hv,ii,p2,so,vl]
  ·rcases vc with nv0|⟨hv,va,vr,vl⟩
   ·rcases ugX (u-z/8) (-1) with p2|p2
    ·linarith only[ay,bi,cn,eu,gz,ii,kn,loD,nv0,od,p2,so]
    ·rcases ugX (w-r) (-1) with p3|p3
     ·linarith only[aw,ay,bi,cn,eu,gz,ii,nv0,od,p2,p3,so]
     ·rcases ugX (k) (0) with p4|p4
      ·rcases ugX (i) (0) with p5|p5
       ·linarith only[aw,ay,bi,cn,gz,od,p2,p4,p5,re0,so,vn]
       ·rcases ugX (w-r) (0) with p6|p6
        ·linarith only[aw,ay,bi,cn,eu,gz,nv0,od,p2,p5,p6,so]
        ·linarith only[aw,ay,bi,cn,eu,gz,p5,p6,re0,so,vn]
      ·rcases uh2 erd (by decide) (0) with p5|p5
       ·rcases ugX (u-z/8) (0) with p6|p6
        ·linarith only[aw,ay,bi,cn,eu,gz,ii,nv0,od,p4,p5,p6]
        ·linarith only[ay,bi,cn,eu,gz,hw,ii,loD,nv0,od,p5,p6]
       ·linarith only[aw,ay,bi,cn,eu,gz,ii,nv0,p4,p5,so]
   ·rcases negc with wn|⟨wl,ww⟩
    ·rcases uh2 erd (by decide) (0) with p3|p3
     ·linarith only[eu,p3,vr]
     ·linarith only[aw,ay,bi,cn,eu,gz,hv,ii,p3,so,wn]
    ·rcases uh2 erd (by decide) (0) with p3|p3
     ·linarith only[eu,p3,vr]
     ·rcases ugX (u-z/8) (-1) with p4|p4
      ·linarith only[ay,bi,cn,eu,gz,hv,ii,loD,od,p4,so,ww]
      ·linarith only[ay,bi,cn,gz,hv,ii,loD,od,p3,p4,vr,wl]
 have gp1:16<=g:=by clear*-gp gd;omega
 have pos:0<g:=by omega
 have od:8*u=k-r+w:=by clear*-ord zz;omega
 have ua:0<=u%2:=by omega
 have ub:u%2<=1:=by omega
 have ud:2∣u-u%2:=by omega
 have vc:v=0\/v=1/\a=1/\e=1:=vc0.imp_right fun hv=>⟨hv,av hv,ve0 hv⟩
 rcases cs with hw|⟨we,wu,wp,hg⟩
 ·have normal (gr0:g<=r) (bg:5*g<=4*r\/2*g<=w+r):1526070290*v-3205167044*i+(1602654522)*b<=882150250*k+374611750*r-471285750*w-1063414000*e+48337000*(a-a%2)+90631875*c-229600750*g+1836806000*D:=by
   rcases uh2 erd (by decide) (7) with p0|p0
   ·linarith only[eu,gp1,gr0,p0]
   ·rcases ugX (k) (8) with p1|p1
    ·rcases bg with bg1|bg2
     ·linarith only[ay,bg1,bi,cn,eu,gp1,ii,loD,p1,so,vn]
     ·rcases ugX (u) (0) with p3|p3
      ·linarith only[ay,bg2,bi,cn,eu,gp1,ii,loD,od,p3,so,vn]
      ·rcases ugX (i) (0) with p4|p4
       ·linarith only[ay,bi,gr0,loD,ng,od,p0,p1,p3,p4,so,vn]
       ·rcases ugX (u) (1) with p5|p5
        ·rcases ugX (w-r) (0) with p6|p6
         ·linarith only[ay,bi,eu,gr0,iv,loD,ng,od,p3,p4,p6,so]
         ·linarith only[ay,cn,eu,gp1,gr0,iv,loD,od,p5,p6,so,vn]
        ·linarith only[hw,iv,od,p1,p5,vn]
    ·rcases vc with nv0|⟨hv,va,ve⟩
     ·rcases uh2 erd (by decide) (8) with p3|p3
      ·rcases ugX (u) (1) with p4|p4
       ·linarith only[ay,bi,eu,gr0,ii,loD,ng,nv0,od,p1,p3,p4]
       ·linarith only[ay,bi,eu,gr0,hw,ii,loD,ng,nv0,od,p3,p4]
      ·rcases ugX (u) (1) with p4|p4
       ·rcases bg with bg1|bg2
        ·linarith only[ay,bg1,bi,eu,ii,loD,ng,od,p3,p4,so,vn]
        ·rcases uh2 gd (by decide) (1) with p6|p6
         ·linarith only[ay,bi,cn,eu,ii,loD,od,p3,p4,p6,so,vn]
         ·linarith only[ay,bi,eu,gr0,hw,ii,loD,ng,p6,so,vn]
       ·linarith only[ay,bi,eu,gr0,hw,ii,loD,ng,nv0,od,p4,so]
     ·rcases ugX (u) (1) with p3|p3
      ·rcases bg with bg1|bg2
       ·linarith only[ay,bg1,bi,cn,eu,gp1,hv,hw,ii,loD,so]
       ·rcases ugX (w-r) (-2) with p5|p5
        ·rcases ugX (k) (9) with p6|p6
         ·rcases ugX (u) (0) with p7|p7
          ·linarith only[ay,bi,eu,gr0,hv,ii,loD,ng,od,p1,p7,so]
          ·linarith only[bn,hv,iv,od,p0,p6,p7,so,ve]
         ·rcases uh2 erd (by decide) (8) with p7|p7
          ·linarith only[ay,bg2,bi,eu,hv,ii,loD,ng,od,p3,p6,p7]
          ·linarith only[ay,bg2,bi,eu,hv,ii,loD,ng,od,p3,p7,so]
        ·linarith only[bn,hv,iv,od,p0,p3,p5,so,ve]
      ·linarith only[ay,bi,eu,gr0,hv,hw,ii,loD,ng,od,p3,so]
  rcases pp with ⟨gr0,_,bg,_,_⟩|⟨kr,nd,vr0,hu,hn,alt⟩|⟨wr,wl,ww,va0⟩
  ·exact normal gr0 bg
  ·have vc:v=0\/v=1/\a=1/\e=1/\2<=r:=vc0.imp_right fun hv=>⟨hv,av hv,ve0 hv,vr0 hv⟩
   have d2:8<=r\/2<=D:=by clear*-alt kr ii iv vn kn an gp1 nd;omega
   have nr:0<=D:=by clear*-hn nd;omega
   have ke:e<=k+i:=by clear*-kr so re0 bn vn eu;omega
   have ta:2*g+a<=w+r+8*(D+1)\/2*g<=r+i+16*(D+1):=by clear*-alt nd;omega
   have gt:2*g<=2*r+i+16*D+16:=by clear*-ta hw nr rn an;omega
   rcases vc with nv0|⟨hv,va,ve,vr⟩
   ·obtain dr|dd:=d2
    ·rcases ta with ta1|ta2
     ·linarith only[an,ay,bi,cn,eu,gp1,ii,kr,nr,so,ta1,vn]
     ·rcases uh2 erd (by decide) (3) with p3|p3
      ·linarith only[dr,eu,p3]
      ·rcases ugX (D) (0) with p4|p4
       ·linarith only[ay,bi,cn,eu,gp1,ii,kr,p4,so,ta2,vn]
       ·rcases uh2 gd (by decide) (1) with p5|p5
        ·linarith only[ay,bi,cn,eu,ii,kr,p3,p4,p5,so,vn]
        ·linarith only[ay,bi,eu,ii,kr,ng,p3,p5,so,ta2,vn]
    ·rcases ta with ta1|ta2
     ·linarith only[an,ay,bi,cn,dd,eu,gp1,ii,kr,so,ta1,vn]
     ·rcases uh2 gd (by decide) (1) with p3|p3
      ·linarith only[ay,bi,cn,dd,ii,ke,kr,nv0,p3,so]
      ·rcases uh2 cd (by decide) (0) with p4|p4
       ·linarith only[ng,p3,p4]
       ·linarith only[ay,bi,eu,gt,ii,kr,p4,rn,so,vn]
   ·obtain dr|dd:=d2
    ·rcases ta with ta1|ta2
     ·linarith only[ay,bi,cn,eu,gp1,hv,ii,kr,nr,so,ta1,va]
     ·rcases uh2 erd (by decide) (3) with p3|p3
      ·linarith only[dr,eu,p3]
      ·rcases ugX (D) (0) with p4|p4
       ·linarith only[ay,bi,cn,eu,gp1,hv,ii,kr,p4,so,ta2]
       ·rcases uh2 gd (by decide) (1) with p5|p5
        ·linarith only[ay,bi,cn,eu,hv,ii,kr,p3,p4,p5,so]
        ·linarith only[ay,bi,eu,hv,ii,kr,ng,p3,p5,so,ta2]
    ·rcases ta with ta1|ta2
     ·linarith only[ay,bi,cn,dd,eu,gp1,hv,ii,kr,so,ta1,va]
     ·rcases uh2 gd (by decide) (1) with p3|p3
      ·rcases uh2 erd (by decide) (0) with p4|p4
       ·linarith only[eu,p4,vr]
       ·linarith only[ay,bi,cn,dd,eu,hv,ii,kr,p3,p4,so]
      ·rcases uh2 cd (by decide) (0) with p4|p4
       ·linarith only[ng,p3,p4]
       ·linarith only[ay,bi,eu,gt,hv,ii,kr,p4,so,vr]
  ·exact normal (by clear*-hw wr an ii iv vn;omega) (.inr (by omega))
 rcases hg with g16|⟨ge,gr⟩
 ·rcases ugX (u) (2) with p0|p0
  ·rcases uh2 ud (by decide) (0) with p1|p1
   ·rcases uh2 erd (by decide) (7) with p2|p2
    ·linarith only[an,bn,eu,gp1,iv,od,p1,p2,so,ub,vn,we]
    ·rcases ugX (u) (0) with p3|p3
     ·linarith only[an,ay,bi,cn,eu,gp1,ii,loD,od,p3,so,vn,we]
     ·rcases uh2 hd (by decide) (0) with p4|p4
      ·rcases vc with nv0|⟨hv,va,ve⟩
       ·rcases ugX (r) (16) with p6|p6
        ·linarith only[ay,bi,cn,g16,ii,loD,od,p1,p2,p6,so,ub,vn]
        ·linarith only[ax,bi,cn,eu,g16,ii,loD,nv0,od,p3,p4,p6,we]
       ·rcases ugX (r) (17) with p6|p6
        ·linarith only[bn,gp1,hv,iv,od,p1,p6,so,ub,va,we]
        ·linarith only[ay,bi,cn,eu,g16,hv,ii,loD,od,p3,p6,va,we]
      ·rcases ugX (w-r) (-1) with p5|p5
       ·rcases vc with nv0|⟨hv,va,ve⟩
        ·linarith only[ax,bi,cn,eu,g16,ii,loD,nv0,od,p3,p5,we]
        ·rcases ugX (r) (17) with p7|p7
         ·linarith only[bn,gp1,hv,iv,od,p1,p7,so,ub,va,we]
         ·linarith only[bi,cn,eu,g16,hv,ii,loD,p4,p7,so,va,we]
       ·rcases ugX (i) (0) with p6|p6
        ·linarith only[bi,cn,g16,loD,od,p1,p2,p4,p5,p6,so,ub,vn]
        ·linarith only[an,ax,bi,cn,eu,g16,loD,p2,p6,so,vn,we]
   ·rcases ugX (w-r) (6) with p2|p2
    ·rcases vc with nv0|⟨hv,va,ve⟩
     ·rcases ugX (r) (13) with p4|p4
      ·linarith only[ay,bi,cn,eu,g16,ii,lo,nv0,od,p1,p2,p4,ua]
      ·rcases uh2 erd (by decide) (6) with p5|p5
       ·linarith only[eu,p4,p5]
       ·linarith only[ax,bi,cn,eu,g16,ii,lo,od,p0,p1,p5,so,vn,we]
     ·linarith only[ay,bi,cn,eu,gp1,hv,ii,lo,od,p0,p1,so,va,we]
    ·rcases ugX (r) (12) with p3|p3
     ·linarith only[an,bn,gp1,iv,od,p0,p3,so,vn,we]
     ·linarith only[ay,bi,cn,eu,g16,lo,od,p0,p1,p2,p3,so,vn]
  ·rcases vc with nv0|⟨hv,va,ve⟩
   ·rcases ugX (w-r) (10) with p2|p2
    ·rcases ugX (r) (11) with p3|p3
     ·linarith only[ay,bi,cn,eu,g16,ii,loD,nv0,od,p0,p2,p3]
     ·rcases uh2 erd (by decide) (5) with p4|p4
      ·linarith only[eu,p3,p4]
      ·rcases uh2 hd (by decide) (1) with p5|p5
       ·linarith only[ax,bi,cn,g16,ii,loD,nv0,od,p0,p2,p4,p5,we]
       ·rcases ugX (r) (13) with p6|p6
        ·linarith only[bi,cn,eu,g16,ii,loD,nv0,od,p0,p2,p5,p6]
        ·rcases uh2 erd (by decide) (6) with p7|p7
         ·linarith only[eu,p6,p7]
         ·linarith only[ax,bi,cn,eu,g16,ii,loD,nv0,od,p0,p7,we,wp]
    ·rcases ugX (r) (10) with p3|p3
     ·linarith only[an,gp1,iv,p3,vn,we,wu]
     ·rcases ugX (i) (0) with p4|p4
      ·rcases uh2 erd (by decide) (5) with p5|p5
       ·linarith only[g16,p2,p3,p4,p5,wp]
       ·linarith only[en,g16,p2,p4,p5,wp]
      ·rcases ugX (w-r) (11) with p5|p5
       ·linarith only[ax,bi,cn,eu,g16,loD,nv0,od,p0,p4,p5,we]
       ·linarith only[ax,bi,cn,g16,iv,loD,nv0,od,p0,p3,p5,we,wp]
   ·linarith only[ay,bi,cn,eu,g16,hv,ii,loD,od,p0,va,we,wu]
 ·rcases uh2 cd (by decide) (0) with p0|p0
  ·linarith only[ge,ng,p0]
  ·rcases uh2 ud (by decide) (3) with p1|p1
   ·rcases uh2 gd (by decide) (2) with p2|p2
    ·rcases ugX (u) (5) with p3|p3
     ·rcases uh2 erd (by decide) (10) with p4|p4
      ·linarith only[an,bn,eu,ge,iv,od,p3,p4,so,vn,we]
      ·linarith only[ay,bi,eu,ii,loD,od,p0,p2,p3,p4,so,vn]
     ·linarith only[ay,bi,eu,ii,loD,od,p0,p2,p3,so,vn,wu]
    ·linarith only[an,ay,bi,eu,ii,loD,od,p0,p1,p2,so,ub,vn,we]
   ·rcases uh2 gd (by decide) (3) with p2|p2
    ·linarith only[ax,bi,eu,ii,lo,od,p0,p1,p2,so,vn,we,wu]
    ·linarith only[an,ay,bi,eu,ii,loD,ng,p2,so,vn,we,wu]
end ProximityPrize.SubmissionBinaryLower.ucl
end ProofsEvenHigh72
end
section
set_option maxHeartbeats 8000000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.ucl
variable {i b v k r e w a g c D:ℤ}
end ProximityPrize.SubmissionBinaryLower.ucl
end
section
namespace ProximityPrize.SubmissionBinaryLower.ucl
open Polynomial ubl ubY ucB ubQ
open ufC ube BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 5000000
set_option maxRecDepth 5500
local notation "K" =>BinaryIRSProfile.Field
local notation "L" =>AlgebraicClosure K
local notation "E" =>FractionRing K[X]
local notation "EL" =>FractionRing L[X]
local notation "jK" =>(algebraMap K L)
local notation "ext" =>extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
section
theorem qbB {kind:TerminalSiteKind} {n:TerminalPointNumbers} {b c P:ℤ}
 (pr:TerminalPointRows kind n)
 (s:ugh.Site kind.lowAllowance b kind.threeCredit n.determinantRoot
  (2*n.terminalDenominator+n.finalSource) n.finalSource (n.secondNumerator-n.firstDirection))
 (p0:P=8\/16<=P)
 (hg:P∣n.secondNumerator)
 (hc:c=n.secondNumerator-P*((n.secondNumerator/P)%2))
 (hp:P∣2*(n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
  (n.secondNumerator-n.firstDirection))):
 ugh.EvenSite47 P kind.lowAllowance b kind.threeCredit n.determinantRoot
  (2*n.terminalDenominator+n.finalSource) n.finalSource (n.secondNumerator-n.firstDirection)
  n.leading n.secondNumerator c:=by
 obtain ⟨_,_,_,_,_,_,_,_,h3,_⟩:=uod pr
 have split:0<=c/\(n.secondNumerator=0\/n.secondNumerator=P\/
  (2*P<=n.secondNumerator/\2*n.secondNumerator<=3*c)):=by
  obtain h|h:=p0
  ·have:=pr.second_numerator_nonneg
   subst P
   omega
  obtain ⟨cn,hg',hg''⟩:=unj P _ c h pr.second_numerator_nonneg hg hc
  exact ⟨cn,hg'.imp_right <| Or.imp_right fun h=>⟨h,(hg'' h).1⟩⟩
 refine ⟨s,pr.leading_nonneg,fun h=>(h3 h).2.1,split.1,hp,hg,?_⟩
 rcases split.2 with g0|gp
 ·exact Or.inl (ul6 pr g0).2.2.2.1
 have g8:8<=n.secondNumerator:=by omega
 by_cases hw:n.secondNumerator-n.firstDirection<=2*n.terminalDenominator+n.finalSource+kind.lowAllowance
 ·exact Or.inl hw
 obtain ⟨_,_,_,_,main|corner⟩:=uwK pr g8 (by have:=s.ii;omega)
 ·obtain ⟨we,_,wu,_,pay,_⟩:=main
  exact Or.inr ⟨we,wu,pay,gp⟩
 obtain ⟨one,_,ww,_⟩:=corner
 omega
def xUC (data:A.TerminalData B r) (j:ℕ):Prop:=
 ∀ (x:L) (m:ℤ) {kind:TerminalSiteKind},TerminalPointRows kind (data.pointNumbers x m)->
  let n:=data.pointNumbers x m
  ((2^j:ℕ):ℤ)∣2*(n.secondDenominator+n.determinantRoot-
   (2*n.terminalDenominator+n.finalSource)+(n.secondNumerator-n.firstDirection))
section
variable {i b v k r e w a g c D ds db H:ℤ}
structure zUy (i b v k r e w a g c D db ds H:ℤ):Prop where
 base:xNW true i b v k r e w a g c D
 pay:0<=H
 dto:4*ds<=a-a%2
 d0:0<=ds
 bp:0<=db
 charge:db=0\/(g=0/\k=a+2*db/\r=a+db/\w=-db/\e=0/\v=0/\ds=0)
 one:i=0->k=14->r=11->w=21->a=0->g=16->40<=H
 two:i=0->k=14->r=12->w=22->a=2->g=16->30<=H
theorem xJM {i b v k r e w a g c D:ℤ}
 (h:xNW true i b v k r e w a g c D):
  0<=17*i-22*v+10*k+5*r-7*w+(a-a%2)+2*c-2*g+16*D:=by
 obtain ⟨⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,km,gd,cs⟩,gn,hc,fr⟩:=h
 have re0:e<=r:=by clear*-rn er eu;omega
 have ng:g<=c+16:=by clear*-hc;omega
 have vc0:v=0\/v=1:=by clear*-ii iv vn;omega
 simp only[if_true] at fr
 obtain ⟨z,u,n,_,_,zn,_,zd,ord,loU,parts⟩:=fr
 norm_num at parts zd ord
 have loD:-1<=D:=by omega
 let A0:=a/2
 let U0:=u/2
 let N0:=n/2
 let G0:=g/16
 let G1:=G0/2
 let Z0:=z/16
 let R0:=(r-e)/2
 have g0:g=16*G0:=by dsimp only[G0];omega
 have g1:c=32*G1:=by dsimp only[G1,G0];omega
 have gd1:G0-2*G1<=1:=by dsimp only[G1];omega
 have z0:z=16*Z0:=by dsimp only[Z0];omega
 have r0:r-e=2*R0:=by dsimp only[R0];omega
 have ax0:0<=a-2*A0:=by dsimp only[A0];omega
 have ax1:a-2*A0<=1:=by dsimp only[A0];omega
 have an0:0<=A0:=by dsimp only[A0];omega
 have uo0:0<=u-2*U0:=by dsimp only[U0];omega
 have uo1:u-2*U0<=1:=by dsimp only[U0];omega
 have no1:n-2*N0<=1:=by dsimp only[N0];omega
 have rnn:0<=R0:=by dsimp only[R0];omega
 have uord:8*(u-2*Z0)=k-r+w:=by linarith only[ord,z0]
 have loU:2*U0-u<=D:=by dsimp only[U0];omega
 rw[show a-a%2=2*A0 by dsimp only[A0];omega]
 rcases parts with ⟨gz,hw,neg,three,away⟩|⟨gp,zz,ve0,pp⟩
 ·have cz:c=0:=by rw[gz] at hc;simpa using hc
  rcases vc0 with vh|vh
  ·rcases le_or_gt 0 w with wn|wn
   ·rcases away with aw|aw
    ·linarith only[bn,en,so,cn,r0,an0,rnn,gz,hw,vh,aw]
    ·linarith only[bn,en,kn,so,cn,r0,an0,rnn,gz,vh,aw]
   ·have wk:=neg wn
    have wn:w<=-1:=by omega
    rcases away with aw|aw
    ·linarith only[ii,en,cn,r0,an0,rnn,gz,vh,wn,wk,aw]
    ·linarith only[ii,en,cn,r0,an0,rnn,gz,vh,wn,wk,aw]
  ·obtain ⟨vr,vl,vneg⟩:=three vh
   have va:=av vh
   rcases le_or_gt 0 w with wn|wn
   ·rcases away with aw|aw
    ·linarith only[ii,bn,so,cn,an0,gz,vh,vr,vl,aw]
    ·linarith only[bn,iv,so,cn,an0,gz,vh,vr,wn,aw]
   ·have wk:=vneg wn
    have wn:w<=-1:=by omega
    rcases away with aw|aw
    ·linarith only[ii,cn,an0,gz,vh,vr,wn,wk,aw]
    ·linarith only[ii,cn,an0,gz,vh,vr,wn,wk,aw]
 have gp1:16<=g:=by clear*-gp gd;omega
 have zz0:Z0=0:=by simp[Z0,zz]
 rcases vc0 with vh|vh
 ·rcases cs with hw|⟨we,wu,wp,hg⟩
  ·rcases pp with ⟨gr,_,_,_,_⟩|⟨kr,nd,vr0,hu,hn,alt⟩|⟨we,wu,wp,_⟩
   ·linarith only[bn,so,g0,g1,gd1,an0,loD,gp1,vh,hw,gr]
   ·have nd:2*N0<=D:=by dsimp only[N0];omega
    have nr:0<=D:=by dsimp only[N0] at nd;omega
    have hdp:8<=r\/2<=D:=by
     dsimp only[N0] at nd
     clear*-alt nd kr ii iv vn kn an gp1
     omega
    rcases alt with ta|ta
    ·rcases hdp with dp|dp
     ·linarith only[bn,vn,iv,so,an,zn,g0,g1,gd1,an0,no1,ord,gp1,nd,hu,ta,dp]
     ·linarith only[bn,vn,iv,so,an,zn,g0,g1,gd1,an0,no1,ord,gp1,hw,nd,hu,ta]
    ·rcases hdp with dp|dp
     ·linarith only[bn,vn,iv,so,zn,g0,g1,gd1,an0,no1,ord,gp1,nd,hu,ta,dp]
     ·linarith only[bn,vn,en,so,zn,g0,g1,gd1,r0,an0,ord,rnn,hu,dp]
   ·rcases (show (r)<=(15:ℤ)\/(16:ℤ)<=(r) by omega) with s0|s0
    ·linarith only[vn,iv,an,gp1,hw,we,s0]
    ·linarith only[bn,so,g0,g1,gd1,an0,loD,vh,hw,s0]
  ·rcases hg with g16|⟨ge,gr⟩
   ·have cz:c=0:=by rw[g16] at hc;norm_num at hc;exact hc
    have gu:G0=1:=by simp[G0,g16]
    have gv:G1=0:=by simp[G1,gu]
    have rmin:11<=r:=by clear*-we wu iv vn an g16;omega
    rcases (show u<=2\/3<=u by omega) with ul|ul
    ·rcases (show (r)<=(12:ℤ)\/(13:ℤ)<=(r) by omega) with s0|s0
     ·linarith only[bn,vn,iv,so,an,zn,ord,gp1,we,ul,s0]
     ·rcases (show (U0)<=(0:ℤ)\/(1:ℤ)<=(U0) by omega) with s1|s1
      ·rcases (show (r)<=(15:ℤ)\/(16:ℤ)<=(r) by omega) with s2|s2
       ·linarith only[bn,vn,iv,so,an,zn,uo1,ord,gp1,we,s1,s2]
       ·linarith only[bn,vn,so,cn,zn,an0,uo1,ord,loD,g16,s1,s2]
      ·rcases (show (w-g)<=(3:ℤ)\/(4:ℤ)<=(w-g) by omega) with s2|s2
       ·linarith only[ii,cn,ax0,an0,uo0,ord,loU,zz,vh,we,g16,s1,s2]
       ·rcases (show (i)<=(0:ℤ)\/(1:ℤ)<=(i) by omega) with s3|s3
        ·rcases (show (A0)<=(0:ℤ)\/(1:ℤ)<=(A0) by omega) with s4|s4
         ·linarith only[bn,vn,so,zn,ax1,ord,gp1,we,ul,s2,s3,s4]
         ·linarith only[bn,vn,so,cn,zn,ax0,ord,loU,gp1,we,ul,s1,s3,s4]
        ·rcases (show (r-w)<=(-8:ℤ)\/(-7:ℤ)<=(r-w) by omega) with s4|s4
         ·linarith only[bn,vn,iv,so,zn,ord,ul,s0,s4]
         ·linarith only[cn,ax1,uo0,ord,loU,zz,vh,we,g16,s1,s3,s4]
    ·rcases (show u<=3\/4<=u by omega) with uu|uu
     ·rcases (show (R0)<=(5:ℤ)\/(6:ℤ)<=(R0) by omega) with s0|s0
      ·rcases (show (k)<=(13:ℤ)\/(14:ℤ)<=(k) by omega) with s1|s1
       ·rcases (show (i)<=(0:ℤ)\/(1:ℤ)<=(i) by omega) with s2|s2
        ·linarith only[r0,ord,zz,wp,g16,rmin,ul,s0,s1,s2]
        ·rcases (show (r-w)<=(-12:ℤ)\/(-11:ℤ)<=(r-w) by omega) with s3|s3
         ·linarith only[vn,iv,r0,wp,g16,rmin,s0,s3]
         ·linarith only[eu,cn,r0,an0,uo1,loU,uord,zz0,vh,g16,ul,s0,s2,s3]
       ·linarith only[ii,eu,cn,r0,an0,uo1,loU,uord,zz0,vh,g16,uu,s0,s1]
      ·rcases (show (A0)<=(0:ℤ)\/(1:ℤ)<=(A0) by omega) with s1|s1
       ·linarith only[ii,en,cn,r0,ax1,uo1,ord,loU,zz,vh,we,g16,ul,s0,s1]
       ·rcases (show (w-g)<=(6:ℤ)\/(7:ℤ)<=(w-g) by omega) with s2|s2
        ·linarith only[ii,en,cn,r0,uo1,ord,loU,zz,vh,g16,ul,s0,s1,s2]
        ·rcases (show (i)<=(0:ℤ)\/(1:ℤ)<=(i) by omega) with s3|s3
         ·rcases (show (r-w)<=(-11:ℤ)\/(-10:ℤ)<=(r-w) by omega) with s4|s4
          ·linarith only[en,wp,g16,s2,s3,s4]
          ·rcases (show (A0)<=(1:ℤ)\/(2:ℤ)<=(A0) by omega) with s5|s5
           ·linarith only[ax1,we,s2,s4,s5]
           ·rcases (show (r)<=(13:ℤ)\/(14:ℤ)<=(r) by omega) with s6|s6
            ·linarith only[ii,cn,uo1,loU,uord,zz0,vh,g16,ul,s4,s5,s6]
            ·rcases (show (A0)<=(2:ℤ)\/(3:ℤ)<=(A0) by omega) with s7|s7
             ·linarith only[ii,cn,ax1,uo1,loU,uord,zz0,vh,we,g16,ul,s6,s7]
             ·rcases (show (k+w)<=(38:ℤ)\/(39:ℤ)<=(k+w) by omega) with s8|s8
              ·linarith only[ii,cn,uo1,ord,loU,zz,vh,g16,ul,s4,s7,s8]
              ·rcases (show (A0)<=(3:ℤ)\/(4:ℤ)<=(A0) by omega) with s9|s9
               ·linarith only[ii,cn,zn,ax1,uo1,ord,loU,vh,we,g16,uu,s8,s9]
               ·rcases (show (R0)<=(7:ℤ)\/(8:ℤ)<=(R0) by omega) with s10|s10
                ·linarith only[eu,r0,ax0,gp1,we,wp,s3,s9,s10]
                ·rcases (show (A0)<=(4:ℤ)\/(5:ℤ)<=(A0) by omega) with s11|s11
                 ·linarith only[ii,en,cn,r0,ax1,uo1,ord,loU,zz,vh,we,g16,ul,s10,s11]
                 ·linarith only[ii,en,cn,uo1,ord,loU,zz,vh,wp,g16,ul,s4,s11]
         ·rcases (show (r-w)<=(-12:ℤ)\/(-11:ℤ)<=(r-w) by omega) with s4|s4
          ·linarith only[vn,iv,en,r0,wp,g16,s0,s4]
          ·linarith only[cn,ax1,uo1,ord,loU,zz,vh,we,g16,ul,s3,s4]
     ·have ul:=uu
      linarith only[en,cn,an0,ord,loD,zz,vh,wp,g16,rmin,ul]
   ·have cp:32<=c:=by clear*-ge gr g1;omega
    rcases (show (U0)<=(3:ℤ)\/(4:ℤ)<=(U0) by omega) with s0|s0
    ·rcases (show (G0)<=(2:ℤ)\/(3:ℤ)<=(G0) by omega) with s1|s1
     ·linarith only[bn,vn,iv,so,g0,ax0,an0,loD,we,wu,cp,s1]
     ·linarith only[bn,vn,iv,so,an,zn,g0,an0,uo1,ord,loD,we,gr,s0,s1]
    ·rcases (show (G1)<=(1:ℤ)\/(2:ℤ)<=(G1) by omega) with s1|s1
     ·rcases (show (u-2*Z0)<=(8:ℤ)\/(9:ℤ)<=(u-2*Z0) by omega) with s2|s2
      ·linarith only[bn,vn,so,g1,an0,ord,loU,zz,zz0,wu,gr,s0,s1,s2]
      ·linarith only[en,g1,an0,ord,loD,zz,zz0,vh,wu,wp,gr,s1,s2]
     ·linarith only[bn,vn,iv,so,an,g0,g1,gd1,an0,loD,we,wu,s1]
 ·have va:=av vh
  have ve:=ve0 vh
  rcases cs with hw|⟨we,wu,wp,hg⟩
  ·rcases pp with ⟨gr,_,_,_,_⟩|⟨kr,nd,vr0,hu,hn,alt⟩|⟨we,wu,wp,_⟩
   ·rcases (show (R0)<=(7:ℤ)\/(8:ℤ)<=(R0) by omega) with s0|s0
    ·linarith only[eu,r0,gp1,gr,s0]
    ·linarith only[bn,so,g0,g1,gd1,r0,an0,loD,vh,ve,hw,s0]
   ·have vr:=vr0 vh
    have nd:2*N0<=D:=by dsimp only[N0];omega
    have nr:0<=D:=by dsimp only[N0] at nd;omega
    have hdp:8<=r\/2<=D:=by
     dsimp only[N0] at nd
     clear*-alt nd kr ii iv vn kn an gp1
     omega
    rcases alt with ta|ta
    ·rcases hdp with dp|dp
     ·linarith only[bn,iv,so,zn,g0,g1,gd1,an0,no1,ord,gp1,vh,va,nd,hu,ta,dp]
     ·linarith only[bn,iv,so,zn,g0,g1,gd1,an0,no1,ord,gp1,vh,va,nd,hu,vr,ta]
    ·rcases hdp with dp|dp
     ·linarith only[bn,iv,so,zn,g0,g1,gd1,an0,no1,ord,gp1,vh,nd,hu,ta,dp]
     ·linarith only[bn,so,zn,g0,g1,gd1,an0,ord,vh,hu,vr,dp]
   ·rcases (show (w-g)<=(0:ℤ)\/(1:ℤ)<=(w-g) by omega) with s0|s0
    ·linarith only[ii,bn,so,g0,g1,gd1,an0,loD,gp1,vh,va,we,s0]
    ·linarith only[iv,vh,va,hw,we,s0]
  ·rcases hg with g16|⟨ge,gr⟩
   ·have cz:c=0:=by rw[g16] at hc;norm_num at hc;exact hc
    have gu:G0=1:=by simp[G0,g16]
    have gv:G1=0:=by simp[G1,gu]
    have rmin:11<=r:=by clear*-we wu iv vn an g16;omega
    rcases (show u<=2\/3<=u by omega) with ul|ul
    ·rcases (show (r-e)<=(13:ℤ)\/(14:ℤ)<=(r-e) by omega) with s0|s0
     ·linarith only[bn,iv,eu,so,zn,ord,gp1,vh,va,we,ul,s0]
     ·rcases (show (U0)<=(0:ℤ)\/(1:ℤ)<=(U0) by omega) with s1|s1
      ·linarith only[bn,iv,so,cn,zn,an0,uo1,ord,loD,gp1,vh,va,we,s1]
      ·linarith only[ii,cn,an0,uo0,ord,loU,zz,vh,va,ve,we,g16,s0,s1]
    ·rcases (show u<=3\/4<=u by omega) with uu|uu
     ·linarith only[ii,cn,an0,uo1,ord,loU,zz,vh,va,we,wu,g16,ul]
     ·have ul:=uu
      linarith only[ii,cn,an0,ord,loD,zz,vh,va,we,wu,g16,ul]
   ·have cp:32<=c:=by clear*-ge gr g1;omega
    rcases (show (U0)<=(3:ℤ)\/(4:ℤ)<=(U0) by omega) with s0|s0
    ·rcases (show (w-g)<=(13:ℤ)\/(14:ℤ)<=(w-g) by omega) with s1|s1
     ·linarith only[ii,bn,so,an0,loD,vh,va,we,wu,cp,s1]
     ·linarith only[bn,iv,so,zn,uo1,ord,vh,va,we,wu,s0,s1]
    ·rcases (show (G1)<=(1:ℤ)\/(2:ℤ)<=(G1) by omega) with s1|s1
     ·linarith only[ii,g1,an0,uo0,ord,loU,zz,vh,va,we,wu,gr,s0,s1]
     ·linarith only[bn,iv,so,g0,g1,gd1,an0,loD,vh,va,we,wu,s1]
theorem xmj {i b v k r e w a g c D db ds H:ℤ}
 (h:zUy i b v k r e w a g c D db ds H):
  0<=96*i+91*b+56*v+50*k+30*r-46*w+80*e+48*(a-a%2)+21*c-6*g+48*D-104*db-160*ds:=by
 obtain ⟨h,hp,dt,d0,bp,raw,one,two⟩:=h
 obtain ⟨⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,km,gd,cs⟩,gn,hc,fr⟩:=h
 have re0:e<=r:=by clear*-rn er eu;omega
 have ng:g<=c+16:=by clear*-hc;omega
 have vc0:v=0\/v=1:=by clear*-ii iv vn;omega
 simp only[if_true] at fr
 obtain ⟨z,u,n,_,_,zn,_,zd,ord,loU,parts⟩:=fr
 norm_num at parts zd ord
 have loD:-1<=D:=by omega
 let A0:=a/2
 let U0:=u/2
 let N0:=n/2
 let G0:=g/16
 let G1:=G0/2
 let Z0:=z/16
 let R0:=(r-e)/2
 have g0:g=16*G0:=by dsimp only[G0];omega
 have g1:c=32*G1:=by dsimp only[G1,G0];omega
 have gd1:G0-2*G1<=1:=by dsimp only[G1];omega
 have z0:z=16*Z0:=by dsimp only[Z0];omega
 have r0:r-e=2*R0:=by dsimp only[R0];omega
 have ax0:0<=a-2*A0:=by dsimp only[A0];omega
 have ax1:a-2*A0<=1:=by dsimp only[A0];omega
 have an0:0<=A0:=by dsimp only[A0];omega
 have uo0:0<=u-2*U0:=by dsimp only[U0];omega
 have uo1:u-2*U0<=1:=by dsimp only[U0];omega
 have no1:n-2*N0<=1:=by dsimp only[N0];omega
 have rnn:0<=R0:=by dsimp only[R0];omega
 have uord:8*(u-2*Z0)=k-r+w:=by linarith only[ord,z0]
 have loU:2*U0-u<=D:=by dsimp only[U0];omega
 rw[show a-a%2=2*A0 by dsimp only[A0];omega] at dt ⊢
 rcases raw with bz|⟨rg,kk,rr,ww,ee,vv,ss⟩
 swap
 ·have dn:0<=D:=by clear*-ord z0 kk rr ww loU;omega
  linarith only[ii,bi,bn,an,an0,cn,hp,bp,rg,kk,rr,ww,ee,vv,ss,dn]
 rcases parts with ⟨gz,hw,neg,three,away⟩|⟨gp,zz,ve0,pp⟩
 ·have cz:c=0:=by rw[gz] at hc;simpa using hc
  rcases vc0 with vh|vh
  ·rcases le_or_gt 0 w with wn|wn
   ·rcases away with aw|aw
    ·linarith only[bn,vn,en,so,cn,r0,an0,rnn,bz,dt,gz,hw,aw]
    ·linarith only[bn,vn,en,so,cn,r0,an0,rnn,bz,dt,gz,hw,aw]
   ·have wk:=neg wn
    have wn:w<=-1:=by omega
    rcases away with aw|aw
    ·linarith only[ii,bn,vn,en,cn,r0,an0,rnn,bz,dt,gz,wn,wk,aw]
    ·linarith only[ii,bn,vn,en,cn,r0,an0,rnn,bz,dt,gz,wn,wk,aw]
  ·obtain ⟨vr,vl,vneg⟩:=three vh
   have va:=av vh
   rcases le_or_gt 0 w with wn|wn
   ·rcases away with aw|aw
    ·linarith only[ii,bn,en,so,cn,an0,bz,dt,gz,vh,vr,vl,aw]
    ·linarith only[ii,bn,en,so,cn,an0,bz,dt,gz,vh,vr,vl,aw]
   ·have wk:=vneg wn
    have wn:w<=-1:=by omega
    rcases away with aw|aw
    ·linarith only[ii,bn,en,cn,an0,bz,dt,gz,vh,vr,wn,wk,aw]
    ·linarith only[ii,bn,en,cn,an0,bz,dt,gz,vh,vr,wn,wk,aw]
 have gp1:16<=g:=by clear*-gp gd;omega
 have zz0:Z0=0:=by simp[Z0,zz]
 rcases vc0 with vh|vh
 ·rcases cs with hw|⟨we,wu,wp,hg⟩
  ·rcases pp with ⟨gr,_,_,_,_⟩|⟨kr,nd,vr0,hu,hn,alt⟩|⟨we,wu,wp,_⟩
   ·linarith only[bn,vn,en,so,g0,g1,gd1,an0,loD,bz,dt,gp1,hw,gr]
   ·have nd:2*N0<=D:=by dsimp only[N0];omega
    have nr:0<=D:=by dsimp only[N0] at nd;omega
    have hdp:8<=r\/2<=D:=by
     dsimp only[N0] at nd
     clear*-alt nd kr ii iv vn kn an gp1
     omega
    rcases alt with ta|ta
    ·rcases hdp with dp|dp
     ·linarith only[bn,vn,iv,en,so,an,zn,g0,g1,gd1,an0,no1,ord,bz,dt,gp1,nd,hu,ta,dp]
     ·linarith only[bn,vn,iv,en,so,an,zn,g0,g1,gd1,an0,no1,ord,bz,dt,gp1,hw,nd,hu,ta]
    ·rcases hdp with dp|dp
     ·linarith only[bn,vn,iv,en,so,zn,g0,g1,gd1,an0,no1,ord,bz,dt,gp1,nd,hu,ta,dp]
     ·linarith only[bn,vn,en,so,zn,g0,g1,gd1,r0,an0,ord,rnn,bz,dt,gp1,hu,dp]
   ·rcases (show (r+e)<=(15:ℤ)\/(16:ℤ)<=(r+e) by omega) with s0|s0
    ·linarith only[vn,iv,en,an,gp1,hw,we,s0]
    ·linarith only[bn,vn,en,so,g0,g1,gd1,an0,loD,bz,dt,gp1,hw,s0]
  ·rcases hg with g16|⟨ge,gr⟩
   ·have cz:c=0:=by rw[g16] at hc;norm_num at hc;exact hc
    have gu:G0=1:=by simp[G0,g16]
    have gv:G1=0:=by simp[G1,gu]
    have rmin:11<=r:=by clear*-we wu iv vn an g16;omega
    rcases (show u<=2\/3<=u by omega) with ul|ul
    ·rcases (show (r+e)<=(12:ℤ)\/(13:ℤ)<=(r+e) by omega) with s0|s0
     ·linarith only[bn,vn,iv,en,so,an,zn,ord,gp1,we,ul,s0]
     ·rcases (show (U0)<=(0:ℤ)\/(1:ℤ)<=(U0) by omega) with s1|s1
      ·rcases (show (r+e)<=(15:ℤ)\/(16:ℤ)<=(r+e) by omega) with s2|s2
       ·linarith only[bn,vn,iv,en,so,an,zn,uo1,ord,gp1,we,s1,s2]
       ·linarith only[bn,vn,en,so,cn,zn,an0,uo1,ord,loD,bz,dt,g16,s1,s2]
      ·rcases (show (R0)<=(6:ℤ)\/(7:ℤ)<=(R0) by omega) with s2|s2
       ·rcases (show (k+w)<=(28:ℤ)\/(29:ℤ)<=(k+w) by omega) with s3|s3
        ·linarith only[bn,vn,iv,so,an,uo0,ord,gp1,zz,we,s1,s3]
        ·rcases (show (r-w)<=(-7:ℤ)\/(-6:ℤ)<=(r-w) by omega) with s4|s4
         ·rcases (show (i)<=(0:ℤ)\/(1:ℤ)<=(i) by omega) with s5|s5
          ·linarith only[bn,vn,so,zn,ord,ul,s3,s4,s5]
          ·rcases (show (r-w)<=(-8:ℤ)\/(-7:ℤ)<=(r-w) by omega) with s6|s6
           ·linarith only[bn,vn,iv,so,zn,ord,ul,s3,s6]
           ·linarith only[bn,vn,cn,zn,r0,an0,ord,loU,bz,dt,g16,ul,s1,s2,s3,s5,s6]
         ·linarith only[ii,bn,vn,an,cn,r0,an0,loU,bz,dt,gp1,we,ul,s1,s2,s3,s4]
       ·rcases (show (A0)<=(0:ℤ)\/(1:ℤ)<=(A0) by omega) with s3|s3
        ·linarith only[ii,bn,vn,en,cn,r0,ax1,uo0,ord,loU,bz,dt,zz,we,g16,s1,s2,s3]
        ·rcases (show (ds)<=(0:ℤ)\/(1:ℤ)<=(ds) by omega) with s4|s4
         ·linarith only[bn,vn,en,so,cn,zn,r0,ord,loU,bz,g16,ul,s1,s2,s3,s4]
         ·rcases (show (r-w)<=(-7:ℤ)\/(-6:ℤ)<=(r-w) by omega) with s5|s5
          ·linarith only[bn,vn,iv,so,zn,ax0,ord,dt,gp1,we,ul,s4,s5]
          ·rcases (show (R0)<=(7:ℤ)\/(8:ℤ)<=(R0) by omega) with s6|s6
           ·linarith only[bn,vn,so,cn,zn,r0,ax0,ord,loU,bz,dt,gp1,we,ul,s1,s4,s5,s6]
           ·rcases (show (ds)<=(1:ℤ)\/(2:ℤ)<=(ds) by omega) with s7|s7
            ·rcases (show (A0)<=(2:ℤ)\/(3:ℤ)<=(A0) by omega) with s8|s8
             ·linarith only[ii,bn,vn,en,cn,r0,ax1,uo0,ord,loU,bz,zz,we,g16,s1,s6,s7,s8]
             ·linarith only[bn,vn,en,so,cn,zn,r0,ord,loU,bz,g16,ul,s1,s6,s7,s8]
            ·linarith only[bn,vn,iv,en,so,cn,zn,ax0,ord,loU,bz,dt,gp1,we,ul,s1,s7]
    ·rcases (show u<=3\/4<=u by omega) with uu|uu
     ·rcases (show (R0)<=(5:ℤ)\/(6:ℤ)<=(R0) by omega) with s0|s0
      ·rcases (show (r-w)<=(-11:ℤ)\/(-10:ℤ)<=(r-w) by omega) with s1|s1
       ·rcases (show (i)<=(0:ℤ)\/(1:ℤ)<=(i) by omega) with s2|s2
        ·linarith only[r0,wp,g16,rmin,s0,s1,s2]
        ·rcases (show (r-w)<=(-12:ℤ)\/(-11:ℤ)<=(r-w) by omega) with s3|s3
         ·linarith only[vn,iv,r0,wp,g16,rmin,s0,s3]
         ·linarith only[bn,vn,cn,r0,an0,uo1,loU,uord,bz,dt,zz0,g16,rmin,ul,s0,s2,s3]
       ·linarith only[ii,bn,vn,cn,r0,an0,uo1,loU,uord,bz,dt,zz0,g16,rmin,ul,s0,s1]
      ·rcases (show (A0)<=(0:ℤ)\/(1:ℤ)<=(A0) by omega) with s1|s1
       ·linarith only[ii,bn,vn,en,cn,r0,ax1,uo1,ord,loU,bz,dt,zz,we,g16,ul,s0,s1]
       ·rcases (show (ds)<=(0:ℤ)\/(1:ℤ)<=(ds) by omega) with s2|s2
        ·rcases (show (w-g)<=(6:ℤ)\/(7:ℤ)<=(w-g) by omega) with s3|s3
         ·linarith only[ii,bn,vn,en,cn,r0,uo1,ord,loU,bz,zz,g16,ul,s0,s1,s2,s3]
         ·rcases (show (i)<=(0:ℤ)\/(1:ℤ)<=(i) by omega) with s4|s4
          ·rcases (show (r-w)<=(-11:ℤ)\/(-10:ℤ)<=(r-w) by omega) with s5|s5
           ·linarith only[en,wp,g16,s3,s4,s5]
           ·linarith only[ii,bn,vn,en,cn,ax1,uo1,ord,loU,bz,zz,we,g16,ul,s2,s3,s5]
          ·rcases (show (r-w)<=(-12:ℤ)\/(-11:ℤ)<=(r-w) by omega) with s5|s5
           ·linarith only[vn,iv,en,r0,wp,g16,s0,s5]
           ·linarith only[bn,vn,en,cn,r0,ax1,uo1,ord,loU,bz,zz,we,g16,ul,s0,s2,s4,s5]
        ·rcases (show (k+w)<=(36:ℤ)\/(37:ℤ)<=(k+w) by omega) with s3|s3
         ·linarith only[vn,iv,en,ax0,ord,dt,gp1,zz,we,wp,ul,s2,s3]
         ·rcases (show (R0)<=(6:ℤ)\/(7:ℤ)<=(R0) by omega) with s4|s4
          ·rcases (show (a)<=(4:ℤ)\/(5:ℤ)<=(a) by omega) with s5|s5
           ·linarith only[ii,bn,vn,cn,zn,r0,uo1,ord,loU,bz,dt,we,g16,uu,s2,s3,s4,s5]
           ·rcases (show (i)<=(0:ℤ)\/(1:ℤ)<=(i) by omega) with s6|s6
            ·linarith only[eu,r0,gp1,we,wp,s4,s5,s6]
            ·rcases (show (r-w)<=(-12:ℤ)\/(-11:ℤ)<=(r-w) by omega) with s7|s7
             ·linarith only[vn,iv,r0,we,wp,g16,s4,s5,s7]
             ·linarith only[bn,vn,cn,r0,ax1,uo1,loU,bz,dt,gp1,we,s3,s4,s5,s6,s7]
          ·rcases (show (A0)<=(2:ℤ)\/(3:ℤ)<=(A0) by omega) with s5|s5
           ·linarith only[ii,bn,vn,en,cn,r0,ax1,uo1,ord,loU,bz,dt,zz,we,g16,ul,s4,s5]
           ·rcases (show (ds)<=(1:ℤ)\/(2:ℤ)<=(ds) by omega) with s6|s6
            ·rcases (show (w-g)<=(8:ℤ)\/(9:ℤ)<=(w-g) by omega) with s7|s7
             ·linarith only[ii,bn,vn,en,cn,r0,uo1,ord,loU,bz,zz,g16,ul,s4,s5,s6,s7]
             ·rcases (show (i)<=(0:ℤ)\/(1:ℤ)<=(i) by omega) with s8|s8
              ·linarith only[bn,vn,en,cn,ax1,uo1,ord,loU,bz,zz,we,wp,g16,ul,s6,s7,s8]
              ·rcases (show (r-w)<=(-12:ℤ)\/(-11:ℤ)<=(r-w) by omega) with s9|s9
               ·linarith only[vn,iv,en,r0,wp,g16,s4,s9]
               ·linarith only[bn,vn,en,cn,ax1,uo1,ord,loU,bz,zz,we,g16,ul,s5,s6,s8,s9]
            ·rcases (show (k+w)<=(38:ℤ)\/(39:ℤ)<=(k+w) by omega) with s7|s7
             ·linarith only[vn,iv,en,ax0,ord,dt,gp1,zz,we,wp,ul,s6,s7]
             ·rcases (show (R0)<=(7:ℤ)\/(8:ℤ)<=(R0) by omega) with s8|s8
              ·linarith only[bn,vn,cn,zn,r0,uo1,ord,loU,bz,dt,wp,g16,uu,s6,s7,s8]
              ·rcases (show (A0)<=(4:ℤ)\/(5:ℤ)<=(A0) by omega) with s9|s9
               ·linarith only[ii,bn,vn,en,cn,r0,ax1,uo1,ord,loU,bz,dt,zz,we,g16,ul,s8,s9]
               ·rcases (show (ds)<=(2:ℤ)\/(3:ℤ)<=(ds) by omega) with s10|s10
                ·linarith only[bn,vn,en,cn,r0,uo1,ord,loU,bz,zz,wp,g16,ul,s8,s9,s10]
                ·rcases (show (r-w)<=(-11:ℤ)\/(-10:ℤ)<=(r-w) by omega) with s11|s11
                 ·linarith only[vn,iv,en,ax0,dt,we,wp,g16,s10,s11]
                 ·rcases (show (R0)<=(8:ℤ)\/(9:ℤ)<=(R0) by omega) with s12|s12
                  ·linarith only[bn,vn,cn,r0,ax0,uo1,ord,loU,bz,dt,gp1,zz,we,wp,ul,s10,s11,s12]
                  ·rcases (show (A0)<=(6:ℤ)\/(7:ℤ)<=(A0) by omega) with s13|s13
                   ·linarith only[ii,bn,vn,en,cn,r0,ax1,uo1,ord,loU,bz,dt,zz,we,g16,ul,s12,s13]
                   ·rcases (show (ds)<=(3:ℤ)\/(4:ℤ)<=(ds) by omega) with s14|s14
                    ·linarith only[bn,vn,en,cn,r0,uo1,ord,loU,bz,zz,wp,g16,ul,s12,s13,s14]
                    ·rcases (show (i)<=(0:ℤ)\/(1:ℤ)<=(i) by omega) with s15|s15
                     ·rcases (show (r-w)<=(-10:ℤ)\/(-9:ℤ)<=(r-w) by omega) with s16|s16
                      ·linarith only[en,ax0,dt,we,wp,g16,s14,s15,s16]
                      ·linarith only[ii,bn,vn,en,cn,ax1,uo1,ord,loU,bz,dt,zz,we,g16,ul,s16]
                     ·linarith only[bn,vn,en,cn,ax1,uo1,ord,loU,bz,dt,zz,we,g16,ul,s11,s15]
     ·have ul:=uu
      linarith only[bn,vn,en,cn,an0,ord,loD,bz,dt,zz,wp,g16,rmin,ul]
   ·have cp:32<=c:=by clear*-ge gr g1;omega
    rcases (show (U0)<=(3:ℤ)\/(4:ℤ)<=(U0) by omega) with s0|s0
    ·linarith only[bn,vn,iv,en,so,an,zn,an0,uo1,ord,loD,bz,dt,we,wu,cp,s0]
    ·rcases (show (G1)<=(1:ℤ)\/(2:ℤ)<=(G1) by omega) with s1|s1
     ·rcases (show (u-2*Z0)<=(8:ℤ)\/(9:ℤ)<=(u-2*Z0) by omega) with s2|s2
      ·linarith only[bn,vn,en,so,zn,an0,ord,loU,bz,dt,zz0,wu,gr,cp,s0,s2]
      ·linarith only[bn,vn,en,g1,an0,ord,loD,bz,dt,zz,zz0,wu,wp,gr,s1,s2]
     ·linarith only[bn,vn,en,so,g0,g1,gd1,an0,loD,bz,dt,wu,wp,s1]
 ·have va:=av vh
  have ve:=ve0 vh
  rcases cs with hw|⟨we,wu,wp,hg⟩
  ·rcases pp with ⟨gr,_,_,_,_⟩|⟨kr,nd,vr0,hu,hn,alt⟩|⟨we,wu,wp,_⟩
   ·linarith only[bn,so,g0,g1,gd1,an0,loD,bz,dt,gp1,vh,ve,hw,gr]
   ·have vr:=vr0 vh
    have nd:2*N0<=D:=by dsimp only[N0];omega
    have nr:0<=D:=by dsimp only[N0] at nd;omega
    have hdp:8<=r\/2<=D:=by
     dsimp only[N0] at nd
     clear*-alt nd kr ii iv vn kn an gp1
     omega
    rcases alt with ta|ta
    ·rcases hdp with dp|dp
     ·linarith only[bn,iv,so,zn,g0,g1,gd1,an0,no1,ord,bz,dt,gp1,vh,va,ve,nd,hu,ta,dp]
     ·linarith only[bn,iv,so,zn,g0,g1,gd1,an0,no1,ord,bz,dt,gp1,vh,va,ve,nd,hu,vr,ta]
    ·rcases hdp with dp|dp
     ·linarith only[bn,iv,so,zn,g0,g1,gd1,an0,no1,ord,bz,dt,gp1,vh,ve,nd,hu,ta,dp]
     ·linarith only[bn,so,zn,g0,g1,gd1,an0,ord,bz,dt,gp1,vh,ve,hu,vr,dp]
   ·linarith only[bn,iv,so,g0,g1,gd1,an0,loD,bz,dt,gp1,vh,va,ve,hw,we]
  ·rcases hg with g16|⟨ge,gr⟩
   ·have cz:c=0:=by rw[g16] at hc;norm_num at hc;exact hc
    have gu:G0=1:=by simp[G0,g16]
    have gv:G1=0:=by simp[G1,gu]
    have rmin:11<=r:=by clear*-we wu iv vn an g16;omega
    rcases (show u<=2\/3<=u by omega) with ul|ul
    ·linarith only[bn,iv,so,cn,zn,an0,ord,loD,bz,dt,gp1,vh,va,ve,we,ul]
    ·rcases (show u<=3\/4<=u by omega) with uu|uu
     ·linarith only[ii,bn,cn,an0,uo1,ord,loU,bz,dt,zz,vh,va,ve,we,wu,g16,ul]
     ·have ul:=uu
      linarith only[ii,bn,cn,an0,ord,loD,bz,dt,zz,vh,va,ve,we,wu,g16,ul]
   ·have cp:32<=c:=by clear*-ge gr g1;omega
    linarith only[ii,bn,so,g0,g1,gd1,an0,loD,bz,dt,vh,va,ve,we,wu,cp]
theorem xmK {i b v k r e w a g c D db ds H:ℤ}
 (h:zUy i b v k r e w a g c D db ds H):
  0<=1000000*i-655756*v+443544*k+263233*r-335355*w+110551*e+91338*(a-a%2)+113583*c-99764*g+798112*D+7370*H-1485671*db:=by
 obtain ⟨h,hp,dt,d0,bp,raw,one,two⟩:=h
 obtain ⟨⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,km,gd,cs⟩,gn,hc,fr⟩:=h
 have re0:e<=r:=by clear*-rn er eu;omega
 have ng:g<=c+16:=by clear*-hc;omega
 have vc0:v=0\/v=1:=by clear*-ii iv vn;omega
 simp only[if_true] at fr
 obtain ⟨z,u,n,_,_,zn,_,zd,ord,loU,parts⟩:=fr
 norm_num at parts zd ord
 have loD:-1<=D:=by omega
 let A0:=a/2
 let U0:=u/2
 let N0:=n/2
 let G0:=g/16
 let G1:=G0/2
 let Z0:=z/16
 let R0:=(r-e)/2
 have g0:g=16*G0:=by dsimp only[G0];omega
 have g1:c=32*G1:=by dsimp only[G1,G0];omega
 have gd1:G0-2*G1<=1:=by dsimp only[G1];omega
 have z0:z=16*Z0:=by dsimp only[Z0];omega
 have r0:r-e=2*R0:=by dsimp only[R0];omega
 have ax0:0<=a-2*A0:=by dsimp only[A0];omega
 have ax1:a-2*A0<=1:=by dsimp only[A0];omega
 have an0:0<=A0:=by dsimp only[A0];omega
 have uo0:0<=u-2*U0:=by dsimp only[U0];omega
 have uo1:u-2*U0<=1:=by dsimp only[U0];omega
 have no1:n-2*N0<=1:=by dsimp only[N0];omega
 have rnn:0<=R0:=by dsimp only[R0];omega
 have uord:8*(u-2*Z0)=k-r+w:=by linarith only[ord,z0]
 have loU:2*U0-u<=D:=by dsimp only[U0];omega
 rw[show a-a%2=2*A0 by dsimp only[A0];omega] at dt ⊢
 rcases raw with bz|⟨rg,kk,rr,ww,ee,vv,ss⟩
 swap
 ·have dn:0<=D:=by clear*-ord z0 kk rr ww loU;omega
  linarith only[ii,bi,bn,an,an0,cn,hp,bp,rg,kk,rr,ww,ee,vv,ss,dn]
 rcases parts with ⟨gz,hw,neg,three,away⟩|⟨gp,zz,ve0,pp⟩
 ·have cz:c=0:=by rw[gz] at hc;simpa using hc
  rcases vc0 with vh|vh
  ·rcases le_or_gt 0 w with wn|wn
   ·rcases away with aw|aw
    ·linarith only[ii,bn,vn,en,so,cn,r0,an0,rnn,bz,hp,gz,hw,aw]
    ·linarith only[ii,bn,vn,en,so,cn,r0,an0,rnn,bz,hp,gz,wn,aw]
   ·have wk:=neg wn
    have wn:w<=-1:=by omega
    rcases away with aw|aw
    ·linarith only[ii,en,cn,r0,an0,rnn,bz,hp,gz,vh,wn,wk,aw]
    ·linarith only[ii,en,cn,r0,an0,rnn,bz,hp,gz,vh,wn,wk,aw]
  ·obtain ⟨vr,vl,vneg⟩:=three vh
   have va:=av vh
   rcases le_or_gt 0 w with wn|wn
   ·rcases away with aw|aw
    ·linarith only[ii,bn,en,so,cn,an0,bz,hp,gz,vh,vr,vl,aw]
    ·linarith only[ii,bn,en,so,cn,an0,bz,hp,gz,vh,vr,wn,aw]
   ·have wk:=vneg wn
    have wn:w<=-1:=by omega
    rcases away with aw|aw
    ·linarith only[ii,en,cn,an0,bz,hp,gz,vh,vr,wn,wk,aw]
    ·linarith only[ii,en,cn,an0,bz,hp,gz,vh,vr,wn,wk,aw]
 have gp1:16<=g:=by clear*-gp gd;omega
 have zz0:Z0=0:=by simp[Z0,zz]
 rcases vc0 with vh|vh
 ·rcases cs with hw|⟨we,wu,wp,hg⟩
  ·rcases pp with ⟨gr,_,_,_,_⟩|⟨kr,nd,vr0,hu,hn,alt⟩|⟨we,wu,wp,_⟩
   ·linarith only[ii,bn,vn,en,so,g0,g1,gd1,an0,loD,bz,hp,gp1,hw,gr]
   ·have nd:2*N0<=D:=by dsimp only[N0];omega
    have nr:0<=D:=by dsimp only[N0] at nd;omega
    have hdp:8<=r\/2<=D:=by
     dsimp only[N0] at nd
     clear*-alt nd kr ii iv vn kn an gp1
     omega
    rcases alt with ta|ta
    ·rcases hdp with dp|dp
     ·linarith only[ii,bn,vn,en,so,an,zn,g0,g1,gd1,an0,no1,ord,bz,hp,gp1,nd,hu,ta,dp]
     ·linarith only[ii,bn,vn,en,so,an,zn,g0,g1,gd1,an0,no1,ord,bz,hp,gp1,hw,nd,hu,ta]
    ·rcases hdp with dp|dp
     ·linarith only[ii,bn,vn,en,so,zn,g0,g1,gd1,an0,no1,ord,bz,hp,gp1,nd,hu,ta,dp]
     ·linarith only[ii,bn,vn,en,so,zn,g0,g1,gd1,r0,an0,ord,rnn,bz,hp,gp1,hu,dp]
   ·linarith only[ii,bn,vn,en,so,g0,g1,gd1,ax0,an0,loD,bz,hp,gp1,hw,we]
  ·rcases hg with g16|⟨ge,gr⟩
   ·have cz:c=0:=by rw[g16] at hc;norm_num at hc;exact hc
    have gu:G0=1:=by simp[G0,g16]
    have gv:G1=0:=by simp[G1,gu]
    have rmin:11<=r:=by clear*-we wu iv vn an g16;omega
    rcases (show u<=2\/3<=u by omega) with ul|ul
    ·rcases (show (r)<=(12:ℤ)\/(13:ℤ)<=(r) by omega) with s0|s0
     ·linarith only[bn,vn,iv,so,an,zn,ord,gp1,we,ul,s0]
     ·rcases (show (U0)<=(0:ℤ)\/(1:ℤ)<=(U0) by omega) with s1|s1
      ·linarith only[ii,bn,vn,en,so,cn,zn,ax0,an0,uo1,ord,loD,bz,hp,gp1,we,s1]
      ·rcases (show (w-g)<=(3:ℤ)\/(4:ℤ)<=(w-g) by omega) with s2|s2
       ·rcases (show (R0)<=(6:ℤ)\/(7:ℤ)<=(R0) by omega) with s3|s3
        ·linarith only[ii,cn,r0,an0,uo0,loU,uord,bz,hp,zz0,vh,g16,s0,s1,s2,s3]
        ·linarith only[ii,en,cn,r0,an0,uo0,ord,loU,bz,hp,zz,vh,g16,s1,s2,s3]
       ·rcases (show (R0)<=(6:ℤ)\/(7:ℤ)<=(R0) by omega) with s3|s3
        ·rcases (show (i)<=(0:ℤ)\/(1:ℤ)<=(i) by omega) with s4|s4
         ·linarith only[bn,vn,eu,so,zn,r0,ord,gp1,ul,s2,s3,s4]
         ·rcases (show (r-w)<=(-8:ℤ)\/(-7:ℤ)<=(r-w) by omega) with s5|s5
          ·linarith only[bn,vn,iv,so,zn,ord,ul,s0,s5]
          ·linarith only[cn,r0,an0,uo0,loU,uord,bz,hp,zz0,vh,g16,s0,s1,s3,s4,s5]
        ·rcases (show (A0)<=(0:ℤ)\/(1:ℤ)<=(A0) by omega) with s4|s4
         ·linarith only[en,r0,ax1,we,g16,s2,s3,s4]
         ·linarith only[ii,bn,vn,en,so,cn,zn,r0,ord,loU,bz,hp,g16,ul,s1,s3,s4]
    ·rcases (show u<=3\/4<=u by omega) with uu|uu
     ·rcases (show r=11\/r=12\/13<=r by omega) with hr|hr|hr
      ·rcases (show a=0\/1<=a by omega) with ha|ha
       ·rcases (show i=0\/1<=i by omega) with hi|hi
        ·have wk:w=21:=by clear*-we g16 ha hr;omega
         have kk:k=14:=by clear*-ord zz ul uu wk hr;omega
         have credit:=one hi kk hr wk ha g16
         rcases (show (R0)<=(5:ℤ)\/(6:ℤ)<=(R0) by omega) with s0|s0
         ·linarith only[ii,cn,r0,an0,uo1,loU,uord,bz,zz0,vh,we,g16,rmin,ul,ha,credit,s0]
         ·linarith only[en,r0,hr,s0]
        ·linarith only[en,cn,an0,uo1,loU,uord,bz,hp,zz0,vh,we,g16,rmin,ul,ha,hi]
       ·rcases (show (R0)<=(5:ℤ)\/(6:ℤ)<=(R0) by omega) with s0|s0
        ·rcases (show (i)<=(0:ℤ)\/(1:ℤ)<=(i) by omega) with s1|s1
         ·linarith only[r0,gp1,we,wp,hr,ha,s0,s1]
         ·rcases (show (r-w)<=(-12:ℤ)\/(-11:ℤ)<=(r-w) by omega) with s2|s2
          ·linarith only[vn,iv,r0,wp,g16,rmin,s0,s2]
          ·linarith only[cn,r0,an0,uo1,loU,uord,bz,hp,zz0,vh,g16,rmin,ul,s0,s1,s2]
        ·linarith only[en,r0,hr,s0]
      ·rcases (show a<=1\/a=2\/3<=a by omega) with ha|ha|ha
       ·linarith only[ii,en,cn,an0,uo1,ord,loU,bz,hp,zz,vh,we,g16,ul,hr,ha]
       ·rcases (show i=0\/1<=i by omega) with hi|hi
        ·have wk:w=22:=by clear*-we g16 ha hr;omega
         have kk:k=14:=by clear*-ord zz ul uu wk hr;omega
         have credit:=two hi kk hr wk ha g16
         rcases (show (A0)<=(0:ℤ)\/(1:ℤ)<=(A0) by omega) with s0|s0
         ·linarith only[ax1,ha,s0]
         ·linarith only[ii,en,cn,uo1,loU,uord,bz,zz0,vh,we,g16,ul,hr,ha,credit,s0]
        ·linarith only[en,cn,ax1,uo1,loU,uord,bz,hp,zz0,vh,we,g16,ul,hr,ha,hi]
       ·rcases (show (i)<=(0:ℤ)\/(1:ℤ)<=(i) by omega) with s0|s0
        ·linarith only[en,gp1,we,wp,hr,ha,s0]
        ·rcases (show (r-w)<=(-12:ℤ)\/(-11:ℤ)<=(r-w) by omega) with s1|s1
         ·linarith only[vn,iv,en,wp,g16,hr,s1]
         ·linarith only[en,cn,ax1,uo1,loU,uord,bz,hp,zz0,vh,g16,ul,hr,ha,s0,s1]
      ·rcases (show (A0)<=(1:ℤ)\/(2:ℤ)<=(A0) by omega) with s0|s0
       ·linarith only[ii,en,cn,ax1,uo1,ord,loU,bz,hp,zz,vh,we,g16,ul,hr,s0]
       ·rcases (show (R0)<=(6:ℤ)\/(7:ℤ)<=(R0) by omega) with s1|s1
        ·rcases (show (k)<=(13:ℤ)\/(14:ℤ)<=(k) by omega) with s2|s2
         ·linarith only[cn,r0,ax1,uo1,ord,loU,bz,hp,zz,vh,we,wp,g16,ul,hr,s1,s2]
         ·linarith only[ii,cn,r0,uo1,loU,uord,bz,hp,zz0,vh,g16,uu,hr,s0,s1,s2]
        ·rcases (show (A0)<=(2:ℤ)\/(3:ℤ)<=(A0) by omega) with s2|s2
         ·linarith only[ii,en,cn,r0,ax1,uo1,ord,loU,bz,hp,zz,vh,we,g16,ul,s1,s2]
         ·rcases (show (w)<=(24:ℤ)\/(25:ℤ)<=(w) by omega) with s3|s3
          ·linarith only[ii,en,cn,r0,uo1,ord,loU,bz,hp,zz,vh,g16,ul,s1,s2,s3]
          ·rcases (show (R0)<=(7:ℤ)\/(8:ℤ)<=(R0) by omega) with s4|s4
           ·rcases (show (i)<=(0:ℤ)\/(1:ℤ)<=(i) by omega) with s5|s5
            ·linarith only[eu,r0,wp,g16,s3,s4,s5]
            ·rcases (show (r-w)<=(-12:ℤ)\/(-11:ℤ)<=(r-w) by omega) with s6|s6
             ·linarith only[vn,iv,en,r0,wp,g16,s1,s6]
             ·linarith only[en,cn,r0,ax1,uo1,ord,loU,bz,hp,zz,vh,we,g16,ul,s1,s5,s6]
           ·linarith only[ii,en,cn,r0,ax1,uo1,ord,loU,bz,hp,zz,vh,we,wp,g16,ul,s4]
     ·have ul:=uu
      linarith only[ii,en,cn,an0,ord,loD,bz,hp,zz,vh,wp,g16,rmin,ul]
   ·have cp:32<=c:=by clear*-ge gr g1;omega
    rcases (show (U0)<=(3:ℤ)\/(4:ℤ)<=(U0) by omega) with s0|s0
    ·rcases (show (G0)<=(2:ℤ)\/(3:ℤ)<=(G0) by omega) with s1|s1
     ·linarith only[ii,bn,vn,en,so,g0,ax0,an0,loD,bz,hp,we,wu,cp,s1]
     ·linarith only[ii,bn,vn,en,so,an,zn,g0,an0,uo1,ord,loD,bz,hp,we,gr,s0,s1]
    ·rcases (show (G1)<=(1:ℤ)\/(2:ℤ)<=(G1) by omega) with s1|s1
     ·rcases (show (u-2*Z0)<=(8:ℤ)\/(9:ℤ)<=(u-2*Z0) by omega) with s2|s2
      ·linarith only[ii,bn,vn,en,so,zn,ax0,an0,ord,loU,bz,hp,zz0,we,wu,cp,s0,s2]
      ·linarith only[ii,en,g1,an0,ord,loD,bz,hp,zz,zz0,vh,wu,wp,gr,s1,s2]
     ·linarith only[ii,bn,vn,en,so,an,g0,g1,gd1,an0,loD,bz,hp,we,wu,s1]
 ·have va:=av vh
  have ve:=ve0 vh
  rcases cs with hw|⟨we,wu,wp,hg⟩
  ·rcases pp with ⟨gr,_,_,_,_⟩|⟨kr,nd,vr0,hu,hn,alt⟩|⟨we,wu,wp,_⟩
   ·linarith only[ii,bn,so,g0,g1,gd1,an0,loD,bz,hp,gp1,vh,ve,hw,gr]
   ·have vr:=vr0 vh
    have nd:2*N0<=D:=by dsimp only[N0];omega
    have nr:0<=D:=by dsimp only[N0] at nd;omega
    have hdp:8<=r\/2<=D:=by
     dsimp only[N0] at nd
     clear*-alt nd kr ii iv vn kn an gp1
     omega
    rcases alt with ta|ta
    ·rcases hdp with dp|dp
     ·linarith only[ii,bn,so,zn,g0,g1,gd1,an0,no1,ord,bz,hp,gp1,vh,va,ve,nd,hu,ta,dp]
     ·linarith only[ii,bn,so,zn,g0,g1,gd1,an0,no1,ord,bz,hp,gp1,vh,va,ve,nd,hu,vr,ta]
    ·rcases hdp with dp|dp
     ·linarith only[ii,bn,so,zn,g0,g1,gd1,an0,no1,ord,bz,hp,gp1,vh,ve,nd,hu,ta,dp]
     ·linarith only[ii,bn,so,zn,g0,g1,gd1,an0,ord,bz,hp,gp1,vh,ve,hu,vr,dp]
   ·linarith only[ii,bn,so,g0,g1,gd1,an0,loD,bz,hp,gp1,vh,va,ve,hw,we]
  ·rcases hg with g16|⟨ge,gr⟩
   ·have cz:c=0:=by rw[g16] at hc;norm_num at hc;exact hc
    have gu:G0=1:=by simp[G0,g16]
    have gv:G1=0:=by simp[G1,gu]
    have rmin:11<=r:=by clear*-we wu iv vn an g16;omega
    rcases (show u<=2\/3<=u by omega) with ul|ul
    ·rcases (show (U0)<=(0:ℤ)\/(1:ℤ)<=(U0) by omega) with s0|s0
     ·linarith only[ii,bn,so,cn,zn,an0,uo1,ord,loD,bz,hp,gp1,vh,va,ve,we,s0]
     ·linarith only[ii,bn,so,cn,zn,an0,ord,loU,bz,hp,gp1,vh,va,ve,we,ul,s0]
    ·rcases (show u<=3\/4<=u by omega) with uu|uu
     ·linarith only[ii,cn,an0,uo1,ord,loU,bz,hp,zz,vh,va,ve,we,wu,g16,ul]
     ·have ul:=uu
      linarith only[ii,cn,an0,ord,loD,bz,hp,zz,vh,va,ve,we,wu,g16,ul]
   ·have cp:32<=c:=by clear*-ge gr g1;omega
    linarith only[ii,bn,so,g0,g1,gd1,an0,loD,bz,hp,vh,va,ve,we,wu,cp]
theorem pay0 (m:zUy i b v k r e w a g c D db ds H):
 11534*v-10000*i<=5818*k+2959*r-4182*w+797*e+1010*(a-a%2)+1273*c-1123*g+8990*D-16800*db-1200*ds:=by
 obtain ⟨h,hp,dt,d0,bp,raw,one,two⟩:=m
 obtain ⟨⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,km,gd,cs⟩,gn,hc,fr⟩:=h
 have re0:e<=r:=by clear*-rn er eu;omega
 have ng:g<=c+16:=by clear*-hc;omega
 have cd:32∣c:=by clear*-gd hc;omega
 have ax:a-1<=a-a%2:=by omega
 have ay:0<=a-a%2:=by omega
 have vc0:v=0\/v=1:=by clear*-ii iv vn;omega
 simp only[if_true] at fr
 obtain ⟨z,u,n,_,_,zn,_,zd,ord,lo,parts⟩:=fr
 norm_num at parts zd ord
 have loD:-1<=D:=by clear*-lo;omega
 rcases parts with ⟨gz,hw,neg,three,away⟩|⟨gp,zz,ve0,pp⟩
 ·rcases raw with bz|⟨_,kk,rr,ww,ee,vv,ss⟩
  ·have od:8*(u-z/8)=k-r+w:=by clear*-ord zd;omega
   clear*-ii bn bi vn iv en eu er re0 rn kn so hp dt d0 bz gz hw neg three away od loD cn
   rcases away with ah|ah<;>rcases le_or_gt k 0 with ak|ak<;>omega
  ·clear*-ii hp ay an cn bp kk rr ww ee vv ss gz away
   omega
 have gp1:16<=g:=by clear*-gp gd;omega
 have bz:db=0:=by clear*-raw gp;omega
 have od:8*u=k-r+w:=by clear*-ord zz;omega
 rw[bz,mul_zero,sub_zero]
 have so:4*v-3*i<=2*k-w:=by clear*-so bn;omega
 have ve:v<=e:=by clear*-vn vc0 en ve0;omega
 have ab:a-a%2<=a:=by omega
 have ee:e<=r:=re0
 have ua:0<=u%2:=by omega
 have ub:u%2<=1:=by omega
 have ud:2∣u-u%2:=by omega
 have hd:2∣a-a%2:=by omega
 have erd:2∣r-e:=Int.dvd_of_emod_eq_zero er
 rcases cs with hw|⟨we,wu,wp,hg⟩
 ·have normal (gr0:g<=r):11534*v-10000*i<=5818*k+2959*r-4182*w+797*e+1010*(a-a%2)+1273*c-1123*g+8990*D-1200*ds:=by
   linarith only[ii,vn,en,hp,dt,ay,so,ng,gp1,loD,hw,gr0]
  rcases pp with ⟨gr0,_,_,_,_⟩|⟨kr,nd,vr0,hu,hn,alt⟩|⟨wr,wl,ww,va0⟩
  ·exact normal gr0
  ·have d2:8<=r\/2<=D:=by clear*-alt kr ii iv vn kn an gp1 nd;omega
   have ta:2*g+a<=w+r+8*(D+1)\/2*g<=r+i+16*(D+1):=by clear*-alt nd;omega
   rcases d2 with dr|dd
   ·rcases ta with ta1|ta2
    ·linarith only[vn,iv,en,an,hp,dt,ay,so,ng,gp1,kr,dr,ta1]
    ·linarith only[ii,vn,iv,en,hp,dt,ay,so,ng,gp1,kr,dr,ta2]
   ·linarith only[ii,vn,en,rn,hp,dt,ay,so,ng,gp1,kr,dd]
  ·exact normal (by clear*-wr hw an iv vn;omega)
 rcases hg with g16|⟨ge,cc⟩
 ·rcases vc0 with nv|hv
  ·rcases ugX (r) (10) with z0|z0
   ·linarith only[vn,iv,an,gp1,we,wu,z0]
   ·rcases ugX (u) (2) with z1|z1
    ·rcases ugX (r) (12) with z2|z2
     ·linarith only[vn,iv,an,so,gp1,we,od,z1,z2]
     ·rcases uh2 ud (by decide) (0) with z3|z3
      ·rcases uh2 erd (by decide) (7) with z4|z4
       ·linarith only[vn,iv,eu,an,so,gp1,we,od,ub,z3,z4]
       ·linarith only[vn,en,dt,ay,so,ng,gp1,od,lo,ub,z3,z4]
      ·rcases uh2 erd (by decide) (6) with z4|z4
       ·rcases ugX (w-r) (6) with z5|z5
        ·linarith only[ii,eu,cn,dt,ay,lo,ua,od,g16,nv,z3,z4,z5]
        ·rcases ugX (i) (0) with z6|z6
         ·linarith only[vn,so,od,z1,z2,z5,z6]
         ·rcases ugX (k) (8) with z7|z7
          ·linarith only[vn,iv,so,z2,z5,z7]
          ·linarith only[eu,cn,dt,ay,od,lo,g16,nv,z1,z3,z4,z6,z7]
       ·rcases uh2 hd (by decide) (0) with z5|z5
        ·linarith only[ii,en,cn,dt,ax,lo,ua,we,od,g16,nv,z3,z4,z5]
        ·rcases ugX (ds) (0) with z6|z6
         ·linarith only[vn,en,cn,so,od,lo,g16,z1,z3,z4,z5,z6]
         ·linarith only[vn,iv,en,cn,dt,ab,so,gp1,we,od,lo,z1,z3,z6]
    ·rcases uh2 erd (by decide) (5) with z2|z2
     ·rcases ugX (a) (0) with z3|z3
      ·linarith only[ii,cn,dt,ay,lo,ub,we,od,g16,nv,z0,z1,z2,z3]
      ·rcases ugX (i) (0) with z4|z4
       ·linarith only[eu,gp1,we,wp,z2,z3,z4]
       ·rcases uh2 hd (by decide) (0) with z5|z5
        ·linarith only[cn,dt,ax,lo,ub,we,od,g16,nv,z0,z1,z2,z4,z5]
        ·linarith only[vn,iv,eu,ab,gp1,we,wp,z2,z5]
     ·rcases uh2 hd (by decide) (0) with z3|z3
      ·linarith only[ii,en,dt,ax,ng,lo,ub,we,od,g16,nv,z1,z2,z3]
      ·rcases ugX (a) (2) with z4|z4
       ·rcases ugX (ds) (0) with z5|z5
        ·linarith only[ii,en,ng,lo,ub,we,od,g16,nv,z1,z2,z3,z4,z5]
        ·linarith only[dt,ab,z4,z5]
       ·rcases ugX (ds) (0) with z5|z5
        ·rcases ugX (i) (0) with z6|z6
         ·rcases ugX (w-r) (10) with z7|z7
          ·rcases uh2 erd (by decide) (6) with z8|z8
           ·rcases ugX (w) (22) with z9|z9
            ·linarith only[ii,ng,gp1,we,lo,ub,od,nv,z1,z3,z4,z5,z8,z9]
            ·linarith only[ii,ax,ng,lo,ub,we,od,g16,nv,z1,z5,z7,z8,z9]
           ·linarith only[ii,en,ax,ng,lo,ub,we,od,g16,nv,z1,z5,z7,z8]
          ·linarith only[en,we,wp,g16,z4,z6,z7]
         ·rcases ugX (w-r) (11) with z7|z7
          ·linarith only[en,ax,ng,lo,ub,we,od,g16,nv,z1,z4,z5,z6,z7]
          ·linarith only[vn,iv,en,wp,g16,z2,z7]
        ·rcases ugX (r) (12) with z6|z6
         ·linarith only[vn,iv,en,dt,ab,gp1,we,wp,z5,z6]
         ·rcases uh2 erd (by decide) (6) with z7|z7
          ·rcases ugX (a) (4) with z8|z8
           ·linarith only[ii,cn,dt,lo,ub,we,od,g16,nv,z1,z5,z6,z7,z8]
           ·rcases ugX (i) (0) with z9|z9
            ·linarith only[eu,gp1,we,wp,z7,z8,z9]
            ·rcases ugX (w-r) (11) with z10|z10
             ·linarith only[eu,cn,dt,lo,ub,od,g16,nv,z1,z5,z7,z9,z10]
             ·linarith only[vn,iv,wp,g16,z6,z7,z10]
          ·rcases uh2 hd (by decide) (2) with z8|z8
           ·linarith only[ii,en,dt,ax,ng,lo,ub,we,od,g16,nv,z1,z7,z8]
           ·rcases ugX (ds) (1) with z9|z9
            ·rcases ugX (w) (24) with z10|z10
             ·linarith only[ii,en,ab,ng,gp1,we,lo,ub,od,nv,z1,z8,z9,z10]
             ·rcases ugX (i) (0) with z11|z11
              ·rcases uh2 erd (by decide) (7) with z12|z12
               ·linarith only[eu,wp,g16,z10,z11,z12]
               ·linarith only[ii,en,ax,ng,wp,lo,ub,we,od,g16,nv,z1,z9,z12]
              ·rcases ugX (w-r) (11) with z12|z12
               ·linarith only[en,ax,ng,lo,ub,we,od,g16,nv,z1,z7,z9,z11,z12]
               ·linarith only[vn,iv,en,wp,g16,z7,z12]
            ·rcases ugX (r) (14) with z10|z10
             ·linarith only[vn,iv,en,dt,ab,gp1,we,wp,z9,z10]
             ·rcases uh2 erd (by decide) (7) with z11|z11
              ·linarith only[cn,dt,wp,lo,ub,od,g16,nv,z1,z9,z10,z11]
              ·rcases uh2 hd (by decide) (4) with z12|z12
               ·linarith only[ii,en,dt,ax,ng,lo,ub,we,od,g16,nv,z1,z11,z12]
               ·linarith only[en,dt,ng,wp,lo,ub,od,g16,nv,z1,z11,z12]
  ·have va:=av hv
   have va2:=va
   rcases ugX (u) (2) with z0|z0
   ·rcases uh2 ud (by decide) (0) with z1|z1
    ·linarith only[iv,dt,ay,so,ng,gp1,we,od,lo,ub,ve,hv,va2,z1]
    ·linarith only[iv,cn,dt,ay,so,gp1,we,od,lo,ve,hv,va2,z0,z1]
   ·linarith only[ii,dt,ay,ng,wu,lo,ub,ve,we,od,g16,hv,va,z0]
 ·rcases uh2 cd (by decide) (0) with z0|z0
  ·linarith only[ge,cc,z0]
  ·rcases uh2 ud (by decide) (3) with z1|z1
   ·rcases uh2 gd (by decide) (2) with z2|z2
    ·linarith only[vn,iv,en,an,dt,ay,so,we,wu,lo,ub,z0,z2]
    ·linarith only[vn,iv,en,an,dt,ay,so,we,od,lo,ub,z0,z1,z2]
   ·rcases uh2 cd (by decide) (1) with z2|z2
    ·rcases ugX (u) (8) with z3|z3
     ·linarith only[vn,en,dt,ay,so,wu,lo,od,cc,z1,z2,z3]
     ·linarith only[ii,eu,dt,ax,wu,wp,lo,ub,ve,we,od,cc,z2,z3]
    ·linarith only[vn,iv,en,an,dt,ay,so,ng,we,wu,lo,ub,z2]
theorem pay1 (m:zUy i b v k r e w a g c D db ds H):
 9810*v-10000*i<=5214*k+2799*r-3765*w+511*e+738*(a-a%2)+1158*c-1093*g+8751*D+34*H-16991*db:=by
 obtain ⟨h,hp,dt,d0,bp,raw,one,two⟩:=m
 obtain ⟨⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,km,gd,cs⟩,gn,hc,fr⟩:=h
 have re0:e<=r:=by clear*-rn er eu;omega
 have ng:g<=c+16:=by clear*-hc;omega
 have cd:32∣c:=by clear*-gd hc;omega
 have ax:a-1<=a-a%2:=by omega
 have ay:0<=a-a%2:=by omega
 have vc0:v=0\/v=1:=by clear*-ii iv vn;omega
 simp only[if_true] at fr
 obtain ⟨z,u,n,_,_,zn,_,zd,ord,lo,parts⟩:=fr
 norm_num at parts zd ord
 have loD:-1<=D:=by clear*-lo;omega
 rcases parts with ⟨gz,hw,neg,three,away⟩|⟨gp,zz,ve0,pp⟩
 ·rcases raw with bz|⟨_,kk,rr,ww,ee,vv,ss⟩
  ·have od:8*(u-z/8)=k-r+w:=by clear*-ord zd;omega
   clear*-ii bn bi vn iv en eu er re0 rn kn so hp dt d0 bz gz hw neg three away od loD cn
   rcases away with ah|ah<;>rcases le_or_gt k 0 with ak|ak<;>omega
  ·clear*-ii hp ay an cn bp kk rr ww ee vv ss gz away
   omega
 have gp1:16<=g:=by clear*-gp gd;omega
 have bz:db=0:=by clear*-raw gp;omega
 have od:8*u=k-r+w:=by clear*-ord zz;omega
 rw[bz,mul_zero,sub_zero]
 have so:4*v-3*i<=2*k-w:=by clear*-so bn;omega
 have ve:v<=e:=by clear*-vn vc0 en ve0;omega
 have ab:a-a%2<=a:=by omega
 have ee:e<=r:=re0
 have ua:0<=u%2:=by omega
 have ub:u%2<=1:=by omega
 have ud:2∣u-u%2:=by omega
 have hd:2∣a-a%2:=by omega
 have erd:2∣r-e:=Int.dvd_of_emod_eq_zero er
 rcases cs with hw|⟨we,wu,wp,hg⟩
 ·have normal (gr0:g<=r):9810*v-10000*i<=5214*k+2799*r-3765*w+511*e+738*(a-a%2)+1158*c-1093*g+8751*D+34*H:=by
   linarith only[ii,vn,en,hp,dt,ay,so,ng,gp1,loD,hw,gr0]
  rcases pp with ⟨gr0,_,_,_,_⟩|⟨kr,nd,vr0,hu,hn,alt⟩|⟨wr,wl,ww,va0⟩
  ·exact normal gr0
  ·have d2:8<=r\/2<=D:=by clear*-alt kr ii iv vn kn an gp1 nd;omega
   have ta:2*g+a<=w+r+8*(D+1)\/2*g<=r+i+16*(D+1):=by clear*-alt nd;omega
   rcases d2 with dr|dd
   ·rcases ta with ta1|ta2
    ·linarith only[vn,iv,en,an,hp,dt,ay,so,ng,gp1,kr,dr,ta1]
    ·linarith only[ii,vn,iv,en,hp,dt,ay,so,ng,gp1,kr,dr,ta2]
   ·linarith only[ii,vn,en,rn,hp,dt,ay,so,ng,gp1,kr,dd]
  ·exact normal (by clear*-wr hw an iv vn;omega)
 rcases hg with g16|⟨ge,cc⟩
 ·rcases vc0 with nv|hv
  ·rcases ugX (r) (10) with z0|z0
   ·linarith only[vn,iv,an,gp1,we,wu,z0]
   ·rcases ugX (u) (2) with z1|z1
    ·rcases ugX (r) (12) with z2|z2
     ·linarith only[vn,iv,an,so,gp1,we,od,z1,z2]
     ·rcases uh2 ud (by decide) (0) with z3|z3
      ·rcases uh2 erd (by decide) (7) with z4|z4
       ·linarith only[vn,iv,eu,an,so,gp1,we,od,ub,z3,z4]
       ·linarith only[ii,vn,en,hp,ay,so,ng,gp1,od,lo,ub,z3,z4]
      ·rcases ugX (a) (0) with z4|z4
       ·rcases uh2 erd (by decide) (6) with z5|z5
        ·linarith only[ii,cn,hp,ay,lo,ua,we,od,g16,nv,z2,z3,z4,z5]
        ·linarith only[ii,en,cn,hp,ay,lo,ua,we,od,g16,nv,z3,z4,z5]
       ·rcases uh2 erd (by decide) (6) with z5|z5
        ·rcases ugX (i) (0) with z6|z6
         ·linarith only[vn,eu,so,gp1,we,od,z1,z4,z5,z6]
         ·rcases ugX (w-r) (7) with z7|z7
          ·linarith only[eu,cn,hp,ay,lo,ua,od,g16,nv,z3,z5,z6,z7]
          ·linarith only[vn,iv,so,od,z1,z2,z7]
        ·rcases uh2 hd (by decide) (0) with z6|z6
         ·linarith only[ii,en,cn,hp,ax,lo,ua,we,od,g16,nv,z3,z5,z6]
         ·linarith only[ii,vn,en,cn,hp,so,od,lo,g16,z1,z3,z5,z6]
    ·rcases uh2 erd (by decide) (5) with z2|z2
     ·rcases ugX (a) (0) with z3|z3
      ·rcases ugX (u) (3) with z4|z4
       ·rcases ugX (i) (0) with z5|z5
        ·have credit:30<=H:=by clear*-one two od we g16 an ii iv vn en eu er so z0 z1 z2 z3 z4 z5;omega
         linarith only[ii,cn,ay,lo,ub,we,od,g16,nv,z0,z1,z2,z3,credit]
        ·linarith only[cn,hp,ay,lo,ub,we,od,g16,nv,z0,z1,z2,z3,z5]
       ·linarith only[ii,cn,hp,ay,lo,ub,we,od,g16,nv,z0,z2,z3,z4]
      ·rcases ugX (i) (0) with z4|z4
       ·linarith only[eu,gp1,we,wp,z2,z3,z4]
       ·rcases uh2 hd (by decide) (0) with z5|z5
        ·linarith only[cn,hp,ax,lo,ub,we,od,g16,nv,z0,z1,z2,z4,z5]
        ·linarith only[vn,iv,eu,ab,gp1,we,wp,z2,z5]
     ·rcases uh2 hd (by decide) (0) with z3|z3
      ·linarith only[ii,en,hp,ax,ng,lo,ub,we,od,g16,nv,z1,z2,z3]
      ·rcases ugX (w) (22) with z4|z4
       ·rcases ugX (u) (3) with z5|z5
        ·rcases ugX (w-r) (9) with z6|z6
         ·linarith only[ii,en,hp,ng,gp1,lo,ub,od,nv,z1,z3,z4,z6]
         ·rcases ugX (i) (0) with z7|z7
          ·have credit:30<=H:=by clear*-one two od we g16 an ii iv vn en eu er so z0 z1 z2 z3 z4 z5 z6 z7;omega
           linarith only[ii,en,ng,gp1,lo,ub,od,nv,z1,z2,z3,z4,credit]
          ·linarith only[en,hp,ng,gp1,lo,ub,od,nv,z1,z2,z3,z4,z7]
        ·linarith only[ii,en,hp,ab,ng,gp1,we,lo,ub,od,nv,z3,z4,z5]
       ·rcases ugX (i) (0) with z5|z5
        ·rcases ugX (w-r) (10) with z6|z6
         ·rcases uh2 hd (by decide) (1) with z7|z7
          ·linarith only[ax,we,g16,z4,z6,z7]
          ·rcases uh2 erd (by decide) (6) with z8|z8
           ·linarith only[ii,eu,hp,ng,gp1,lo,ub,od,nv,z1,z6,z7,z8]
           ·rcases uh2 hd (by decide) (2) with z9|z9
            ·linarith only[ii,en,hp,ax,ng,lo,ub,we,od,g16,nv,z1,z8,z9]
            ·rcases uh2 erd (by decide) (7) with z10|z10
             ·rcases ugX (w) (24) with z11|z11
              ·linarith only[ii,en,hp,ng,gp1,lo,ub,od,nv,z1,z8,z9,z11]
              ·linarith only[eu,wp,g16,z5,z10,z11]
             ·linarith only[ii,en,hp,ax,ng,wp,lo,ub,we,od,g16,nv,z1,z10]
         ·linarith only[en,wp,g16,z4,z5,z6]
        ·rcases ugX (w-r) (11) with z6|z6
         ·linarith only[en,hp,ax,ng,lo,ub,we,od,g16,nv,z1,z2,z5,z6]
         ·linarith only[vn,iv,en,wp,g16,z2,z6]
  ·have va:=av hv
   have va2:=va
   rcases ugX (u) (2) with z0|z0
   ·rcases uh2 ud (by decide) (0) with z1|z1
    ·linarith only[iv,hp,ay,so,ng,gp1,we,od,lo,ub,ve,hv,va2,z1]
    ·linarith only[iv,cn,hp,ay,so,gp1,we,od,lo,ve,hv,va2,z0,z1]
   ·linarith only[ii,hp,ay,ng,wu,lo,ub,ve,we,od,g16,hv,va,z0]
 ·rcases uh2 cd (by decide) (0) with z0|z0
  ·linarith only[ge,cc,z0]
  ·rcases uh2 ud (by decide) (3) with z1|z1
   ·rcases uh2 gd (by decide) (2) with z2|z2
    ·linarith only[ii,vn,en,an,hp,ay,so,we,wu,lo,ub,z0,z2]
    ·linarith only[vn,iv,en,an,hp,ay,so,we,od,lo,ub,z0,z1,z2]
   ·rcases uh2 cd (by decide) (1) with z2|z2
    ·rcases ugX (u) (8) with z3|z3
     ·linarith only[ii,vn,en,an,hp,ay,so,we,wu,od,lo,z0,z1,z3]
     ·linarith only[ii,en,hp,ax,wu,wp,lo,ub,ve,we,od,cc,z2,z3]
    ·linarith only[ii,vn,en,an,hp,ay,so,ng,we,wu,lo,ub,z2]
end
structure zi8 (x:ℕ->ℚ) (z db δ back:ℚ):Prop where
 top:yDegree x<=4500
 tier:uwR 10000 0 11534 5818 2959 (-797) 4182 1010 1273 1123 x z (-16800*db-1200*δ)
 care:uwR 10000 0 9810 5214 2799 (-511) 3765 738 1158 1093 x z (34*back-16991*db)
 fitCover:uwR 17 0 22 10 5 0 7 1 2 2 x z 0
 spanCover:uwR 96 (-91) (-56) 50 30 (-80) 46 48 21 6 x z (-104*db-160*δ)
 workCover:uwR 1000000 0 655756 443544 263233 (-110551) 335355 91338 113583 99764 x z (7370*back-1485671*db)
private theorem xIS {kind:TerminalSiteKind} {n:TerminalPointNumbers}
 {b c Dd db dt ds H:ℤ} (pr:TerminalPointRows kind n)
 (h:xNW true kind.lowAllowance b kind.threeCredit n.determinantRoot
  (2*n.terminalDenominator+n.finalSource) n.finalSource (n.secondNumerator-n.firstDirection)
  n.leading n.secondNumerator c Dd)
 (db0:0<=db) (ds0:0<=ds) (hp:0<=H)
 (move:ukf db dt ds kind n) (ticket:up7 kind n db dt H):
 zUy kind.lowAllowance b kind.threeCredit n.determinantRoot
  (2*n.terminalDenominator+n.finalSource) n.finalSource (n.secondNumerator-n.firstDirection)
  n.leading n.secondNumerator c Dd db ds H:=by
 have an:=pr.leading_nonneg
 rcases move with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,raw⟩|⟨rfl,_,_,_,raw⟩
 ·refine ⟨h,hp,by omega,ds0,db0,.inl rfl,?_,?_⟩
  ·intro hi hk hr hw ha hg
   have he:=pr.second_source_simple
   have ht:=(ticket.free pr).litH (by omega) (by omega) (by omega) rfl
   have hv:=h.1.toSite.iv
   have ee:n.finalSource=1:=by omega
   have vv:kind.threeCredit=0:=by have:=h.1.toSite.vn;have av:=h.1.av;omega
   unfold uct.SH uct.HighLimit at ht
   rw[hk,hr,hw,ha,ee,hi,vv] at ht
   norm_num at ht
   omega
  ·intro hi hk hr hw ha hg
   have he:=pr.second_source_simple
   have ht:=(ticket.free pr).litH (by omega) (by omega) (by omega) rfl
   have hv:=h.1.toSite.iv
   have ee:n.finalSource=0:=by omega
   have vv:kind.threeCredit=0:=by have:=h.1.toSite.vn;have av:=h.1.av;omega
   unfold uct.SH uct.HighLimit at ht
   rw[hk,hr,hw,ha,ee,hi,vv] at ht
   norm_num at ht
   omega
 ·obtain ⟨k,r,w,e⟩:=raw.paid pr
  have gz:=raw.noG
  exact ⟨h,hp,by omega,ds0,db0,.inr ⟨gz,by omega,by omega,by omega,e,raw.three,rfl⟩,
   by intros;omega,by intros;omega⟩
 ·have af:=raw.a
  have ap:=raw.pos
  exact ⟨h,hp,by omega,ds0,db0,.inl rfl,by intros;omega,by intros;omega⟩
theorem sum75 (data:A.TerminalData B r) (input:NativeInputs A r)
 (level:((2^4:ℕ):ℤ)=8\/16<=((2^4:ℕ):ℤ))
 (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
 (gPow:A.secondG B=J^(2^4)) (dPow:B.den=e^(2^4))
 (hpower:xUC data 4)
 (f:EL) (fn:f≠0) (hf:rho data=f^8) (df8:rationalDerivative f≠0)
 (cut pole T₀:K[X]) (cn:cut≠0) (pn:pole≠0) (tn:T₀≠0) (moved:um0 data cut pole T₀)
 (A0 A1 V D0 U F W AA C0 GG DD CC BB SS:ℤ) (hD:0<=DD) (hp:0<=CC)
 (hA:0<=A0) (hC:0<=C0)
 (pay:∀ {i b v k t y w a G c Ld db ds H:ℤ},
  zUy i b v k t y w a G c Ld db ds H->
   V*v-A0*i+A1*b<=D0*k+U*t-W*w-F*y+AA*(a-a%2)+C0*c-GG*G+DD*Ld+CC*H-BB*db-SS*ds):
 uwR A0 A1 V D0 U F W AA C0 GG (terminalCoordinates A B r)
  ((uby.denominator (D.gj 2)).natDegree:ℚ)
  (CC*(ujD D cut pole:ℚ)-BB*cut.natDegree-SS*T₀.natDegree):=by
 let db:=ext (planeMap cut)
 let ds:=ext (planeMap T₀)
 let H:=((2^4:ℕ):ℤ)
 let g:=ext (planeMap (A.secondG B))
 let rv:=ext R
 let k:=ext A.terminalK
 let d:=ext (A.terminalD B)
 let y:=ext (A.terminalY B)
 let lead:=planeMap (D.gj 2)
 let logf:=rationalDerivative f/f
 let sites:Finset L:=(terminalSupport db ∪ terminalSupport ds) ∪ terminalSupport logf ∪ (
  ((((terminalSupport g ∪ terminalSupport rv) ∪ (terminalSupport k ∪ terminalSupport d)) ∪
   (terminalSupport y ∪ (uil D ∪ ui8 D))) ∪ terminalSupport (ext lead)) ∪
   ((D.gj 2).map jK).roots.toFinset)
 have sg:terminalSupport g ⊆ sites:=by intro x hx;simp[sites,hx]
 have sr:terminalSupport rv ⊆ sites:=by intro x hx;simp[sites,hx]
 have sk:terminalSupport k ⊆ sites:=by intro x hx;simp[sites,hx]
 have sd:terminalSupport d ⊆ sites:=by intro x hx;simp[sites,hx]
 have sy:terminalSupport y ⊆ sites:=by intro x hx;simp[sites,hx]
 have sv:uil D ⊆ sites:=by intro x hx;simp[sites,hx]
 have sb:ui8 D ⊆ sites:=by intro x hx;simp[sites,hx]
 have sa:terminalSupport (ext lead) ⊆ sites:=by intro x hx;simp[sites,hx]
 let odd (x:L):=ord x (ext lead)%2
 have osum:(∑ x∈sites,odd x)=((uby.denominator (D.gj 2)).natDegree:ℤ):=by
  have h:=unq jK (D.gj 2) D.ucc sites (by intro x hx;simp[sites,hx])
  rw[h,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only[odd,lead]
  rw[ucj];omega
 have asum:(∑ x∈sites,ord x (ext lead))=((D.gj 2).natDegree:ℤ):=by
  rw[ucW (ext lead) sites sa,uec jK lead (plane_ne D.ucc)]
  exact spatialDegree_algebraMap _
 have hpoint (x:L) (_:x∈sites):
  V*udQ D x-A0*ucY D x+A1*uem D x<=
   D0*ord x k+U*(2*ord x d+ord x y)-W*(ord x g-ord x rv)-F*ord x y +
   AA*(ord x (ext lead)-odd x)+C0*uf0 4 J x-GG*ord x g+DD*ord x logf+CC*(uhB D cut pole x:ℤ)-BB*ord x db-SS*ord x ds:=by
  obtain ⟨kind,atSite⟩:=ujT D input.cap x
  obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
   input.Tn input.norm input.width input.cap input.primitive x atSite
  obtain ⟨_,ai,av⟩:=atSite.site_values
  let n:=data.pointNumbers x m
  change TerminalPointRows kind n at pr
  have hg:=uk9 4 J Jn x
  have hz:=uk9 4 e en x
  dsimp only at hg hz
  rw[<- gPow] at hg
  rw[<- dPow] at hz
  have hGdiv:H∣n.secondNumerator:=Int.dvd_iff_emod_eq_zero.mpr hg.2.1
  have hzdiv:H∣n.secondDenominator:=Int.dvd_iff_emod_eq_zero.mpr hz.2.1
  have hc:uf0 4 J x=n.secondNumerator-H*((n.secondNumerator/H)%2):=by
   change uf0 4 J x=
    ord x (ext (planeMap (A.secondG B)))-H*(ord x (ext (planeMap (A.secondG B)))/H % 2)
   have hd':((2^4:ℕ):ℤ)∣ord x (ext (planeMap (A.secondG B))):=hGdiv
   dsimp only[H]
   rw[hg.2.2.1,mul_sub,Int.mul_ediv_cancel' hd']
  have km:H∣2*(n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
   (n.secondNumerator-n.firstDirection)):=by
   have h:=hpower x m pr
   dsimp only at h
   rw[show 2*(n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
    (n.secondNumerator-n.firstDirection))=
    2*(n.secondDenominator+n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
    (n.secondNumerator-n.firstDirection))-2*n.secondDenominator by ring]
   exact dvd_sub h (dvd_mul_of_dvd_right hzdiv 2)
  rw[ai,av]
  have es:=qbB pr (u6G data input atSite pr) level hGdiv hc km
  have direct:=data.uso input.p0 input.bn input.qn input.p2 input.q2 input.r2 input.Tn
   input.norm input.width input.cap input.primitive x atSite cut pole pr
  have ticket:=data.utH input.p2 input.q2 input.r2 cut pole x atSite pr input.bn input.qn direct
  have db0:0<=ord x db:=by unfold db;rw[ucj];positivity
  have ds0:0<=ord x ds:=by unfold ds;rw[ucj];positivity
  apply pay
  apply xIS pr _ db0 ds0 (Int.natCast_nonneg _) (moved x m kind atSite pr) ticket
  refine ⟨es,pr.second_numerator_nonneg,hc,?_⟩
  rw[<-ai,<-av]
  simp only [if_true]
  exact ⟨_,_,_,T60.flex_frame false data input 4 3 (by decide) (by decide) (by simp)
   J e Jn en gPow dPow f df8 hf x⟩
 have logs:DD*(∑ x∈sites,ord x logf)<=0:=by
  have su:terminalSupport logf⊆sites:=by intro x hx;simp[sites,hx]
  rw[ucW logf sites su]
  exact mul_nonpos_of_nonneg_of_nonpos hD ((utG fn df8).trans (by decide))
 have sds:terminalSupport ds ⊆ sites:=by intro x hx;simp[sites,hx]
 have dgds:spatialDegree ds=T₀.natDegree:=by rw[uec jK _ (plane_ne tn)];exact spatialDegree_algebraMap _
 have sdb:terminalSupport db ⊆ sites:=by intro x hx;simp[sites,hx]
 have dgdb:spatialDegree db=cut.natDegree:=by rw[uec jK _ (plane_ne cn)];exact spatialDegree_algebraMap _
 have bd:(∑x∈sites,(uhB D cut pole x:ℤ))<=(ujD D cut pole:ℤ):=by exact_mod_cast usT D cut pole sites
 have sum:=Finset.sum_le_sum hpoint
 simp only[Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,
  ucW g sites sg,ucW rv sites sr,ucW k sites sk,
  ucW d sites sd,ucW y sites sy,uo9 D input.cap sites sv,
  urE D sites sb,osum,asum,ucW db sites sdb,ucW ds sites sds,dgds,dgdb] at sum
 have low:=mul_le_mul_of_nonneg_left (umP D sites) hA
 have charge:=mul_le_mul_of_nonneg_left (u09 A B 4 J e Jn en df gPow dPow sites) hC
 obtain ⟨hg,hk,hy,hr,hd⟩:=utx data input.bn input.qn input.q2 input.width
 change spatialDegree g=_ at hg
 change 2*spatialDegree k=_ at hk
 change spatialDegree y=_ at hy
 change spatialDegree rv=_ at hr
 change 2*spatialDegree d=_ at hd
 rw[hg,hy,hr] at sum
 have row:
  4*(V*(D.n3:ℤ)-A0*((D.n0+D.n1:ℕ):ℤ)+A1*(D.n1:ℤ))<=
  2*D0*spatialDegree (udG p q r)+
  4*U*(spatialDegree A.P+spatialDegree B.next+(alphaY (C A.eta) B.num B.den).natDegree)-
  4*W*(524288+(B.den.natDegree:ℤ)-spatialDegree R)-
  4*F*(alphaY (C A.eta) B.num B.den).natDegree+
  4*AA*(((D.gj 2).natDegree:ℤ)-((uby.denominator (D.gj 2)).natDegree:ℤ))+
  C0*(4*(B.den.natDegree:ℤ)+(alphaY (C A.eta) B.num B.den).natDegree)-4*GG*(524288+(B.den.natDegree:ℤ))+4*(CC*(ujD D cut pole:ℤ)-BB*cut.natDegree-SS*T₀.natDegree):=by
  linarith only[sum,low,charge,logs,mul_le_mul_of_nonneg_left bd hp,congrArg (D0*·) hk,congrArg (U*·) hd]
 have qRow:=Int.cast_le (R:=ℚ).mpr row
 push_cast at qRow
 rw[uqq (A:=A) (B:=B) (r:=r),
  umx (A:=A) (B:=B) (r:=r),
  u5t (A:=A) (B:=B) (r:=r)] at qRow
 unfold uwR qDegree
 simp only[terminalCoordinates] at qRow ⊢
 push_cast
 linarith only[qRow]
theorem uCBD (data:A.TerminalData B r) (input:NativeInputs A r)
 (level:((2^4:ℕ):ℤ)=8\/16<=((2^4:ℕ):ℤ))
 (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
 (gPow:A.secondG B=J^(2^4)) (dPow:B.den=e^(2^4))
 (hpower:xUC data 4)
 (f:EL) (fn:f≠0) (hf:rho data=f^8) (active:Bool) (flag:active=true↔rationalDerivative f≠0)
 (A0 A1 V D0 U F W AA C0 GG DD:ℤ) (hD:0<=DD) (off:active=false->DD=0)
 (hA:0<=A0) (hC:0<=C0)
 (M:ℤ) (cost:ℚ)
 (mb:∀sites:Finset L,(M:ℚ)*ucG.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) sites<=cost)
 (pay: ∀ {i b v k t y w a G c Ld:ℤ},
  xNW active i b v k t y w a G c Ld->
   V*v-A0*i+A1*b<=D0*k+U*t-W*w-F*y+AA*(a-a%2)+C0*c+M*(if 0<G then y else 0)-GG*G+DD*Ld):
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
 let sites:Finset L:=terminalSupport logf ∪ (
  ((((terminalSupport g ∪ terminalSupport rv) ∪ (terminalSupport k ∪ terminalSupport d)) ∪
   (terminalSupport y ∪ (uil D ∪ ui8 D))) ∪ terminalSupport (ext lead)) ∪
   ((D.gj 2).map jK).roots.toFinset)
 have sg:terminalSupport g ⊆ sites:=by intro x hx;simp[sites,hx]
 have sr:terminalSupport rv ⊆ sites:=by intro x hx;simp[sites,hx]
 have sk:terminalSupport k ⊆ sites:=by intro x hx;simp[sites,hx]
 have sd:terminalSupport d ⊆ sites:=by intro x hx;simp[sites,hx]
 have sy:terminalSupport y ⊆ sites:=by intro x hx;simp[sites,hx]
 have sv:uil D ⊆ sites:=by intro x hx;simp[sites,hx]
 have sb:ui8 D ⊆ sites:=by intro x hx;simp[sites,hx]
 have sa:terminalSupport (ext lead) ⊆ sites:=by intro x hx;simp[sites,hx]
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
  V*udQ D x-A0*ucY D x+A1*uem D x<=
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
  rw[<- gPow] at hg
  rw[<- dPow] at hz
  have hGdiv:H∣n.secondNumerator:=Int.dvd_iff_emod_eq_zero.mpr hg.2.1
  have hzdiv:H∣n.secondDenominator:=Int.dvd_iff_emod_eq_zero.mpr hz.2.1
  have hc:uf0 4 J x=n.secondNumerator-H*((n.secondNumerator/H)%2):=by
   change uf0 4 J x=
    ord x (ext (planeMap (A.secondG B)))-H*(ord x (ext (planeMap (A.secondG B)))/H % 2)
   have hd':((2^4:ℕ):ℤ)∣ord x (ext (planeMap (A.secondG B))):=hGdiv
   dsimp only[H]
   rw[hg.2.2.1,mul_sub,Int.mul_ediv_cancel' hd']
  have km:H∣2*(n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
   (n.secondNumerator-n.firstDirection)):=by
   have h:=hpower x m pr
   dsimp only at h
   rw[show 2*(n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
    (n.secondNumerator-n.firstDirection))=
    2*(n.secondDenominator+n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
    (n.secondNumerator-n.firstDirection))-2*n.secondDenominator by ring]
   exact dvd_sub h (dvd_mul_of_dvd_right hzdiv 2)
  rw[ai,av]
  have es:=qbB pr (u6G data input atSite pr) level hGdiv hc km
  refine pay ⟨es,pr.second_numerator_nonneg,hc,?_⟩
  split
  ·rename_i act
   rw[<-ai,<-av]
   exact ⟨_,_,_,T60.flex_frame false data input 4 3 (by decide) (by decide) (by simp)
    J e Jn en gPow dPow f (flag.mp act) hf x⟩
  ·rename_i inactive
   have df0:rationalDerivative f=0:=by by_contra ne;exact inactive (flag.mpr ne)
   have fe:=(utr f fn).2.2.2.2.2.1 df0 x
   have hr:=rho_order data x m pr
   dsimp only at hr
   rw[hf,ord_pow x fn] at hr
   push_cast at hr
   change 16∣n.secondDenominator at hzdiv
   change 8*ord x f=n.secondDenominator+n.determinantRoot-
    (2*n.terminalDenominator+n.finalSource)+(n.secondNumerator-n.firstDirection) at hr
   change 16∣n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+(n.secondNumerator-n.firstDirection)
   clear*-hzdiv hr fe
   omega
 have logs:DD*(∑ x∈sites,ord x logf)<=0:=by
  by_cases act:active=true
  ·rw[ucW logf sites Finset.subset_union_left]
   exact mul_nonpos_of_nonneg_of_nonpos hD ((utG fn (flag.mp act)).trans (by decide))
  rw[off (Bool.eq_false_iff.mpr act)]
  simp
 have sum:=Finset.sum_le_sum hpoint
 simp only[Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,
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
 let hits:ℤ:=∑x∈sites,if 0<ord x g then ord x y else 0
 have paid:(M:ℚ)*hits<=cost:=mb sites
 have row:
  4*(V*(D.n3:ℤ)-A0*((D.n0+D.n1:ℕ):ℤ)+A1*(D.n1:ℤ))<=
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
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000
theorem qPg {i b v k r e w a g c D:ℤ}
 (h:xNW true i b v k r e w a g c D):
  10851970*v-10000000*i-1053452*b<=5807199*k+2961673*r-4192801*w-6306616*e+
   1080152*(a-a%2)+1289202*c+7235792*(if 0<g then e else 0)-1114981*g+8919848*D:=by
 obtain ⟨⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,km,gd,cs⟩,gn,hc,fr⟩:=h
 have re0:e<=r:=by clear*-rn er eu;omega
 have ng:g<=c+16:=by clear*-hc;omega
 have vc0:v=0\/v=1:=by clear*-ii iv vn;omega
 simp only[if_true] at fr
 obtain ⟨z,u,n,_,_,zn,_,zd,ord,loU,parts⟩:=fr
 norm_num at parts zd ord
 have loD:-1<=D:=by omega
 let A0:=a/2
 let U0:=u/2
 let N0:=n/2
 let G0:=g/16
 let G1:=G0/2
 let Z0:=z/16
 let R0:=(r-e)/2
 have g0:g=16*G0:=by dsimp only[G0];omega
 have g1:c=32*G1:=by dsimp only[G1,G0];omega
 have gd1:G0-2*G1<=1:=by dsimp only[G1];omega
 have z0:z=16*Z0:=by dsimp only[Z0];omega
 have r0:r-e=2*R0:=by dsimp only[R0];omega
 have ax0:0<=a-2*A0:=by dsimp only[A0];omega
 have ax1:a-2*A0<=1:=by dsimp only[A0];omega
 have an0:0<=A0:=by dsimp only[A0];omega
 have uo0:0<=u-2*U0:=by dsimp only[U0];omega
 have uo1:u-2*U0<=1:=by dsimp only[U0];omega
 have no1:n-2*N0<=1:=by dsimp only[N0];omega
 have rnn:0<=R0:=by dsimp only[R0];omega
 have uord:8*(u-2*Z0)=k-r+w:=by linarith only[ord,z0]
 have loU:2*U0-u<=D:=by dsimp only[U0];omega
 rw[show a-a%2=2*A0 by dsimp only[A0];omega]
 rcases parts with ⟨gz,hw,neg,three,away⟩|⟨gp,zz,ve0,pp⟩
 ·simp only[if_neg (show ¬0<g by omega)]
  have cz:c=0:=by rw[gz] at hc;simpa using hc
  rcases vc0 with vh|vh
  ·rcases le_or_gt 0 w with wn|wn
   ·rcases away with aw|aw
    ·rcases (show (u-2*Z0)<=(0:ℤ)\/(1:ℤ)<=(u-2*Z0) by omega) with s0|s0
     ·rcases (show (U0)<=(-1:ℤ)\/(0:ℤ)<=(U0) by omega) with s1|s1
      ·linarith only[bn,eu,kn,so,cn,zn,an0,uo1,ord,gz,vh,aw,s1]
      ·rcases (show (k)<=(0:ℤ)\/(1:ℤ)<=(k) by omega) with s2|s2
       ·rcases (show (i)<=(0:ℤ)\/(1:ℤ)<=(i) by omega) with s3|s3
        ·rcases (show (u-2*Z0)<=(-1:ℤ)\/(0:ℤ)<=(u-2*Z0) by omega) with s4|s4
         ·linarith only[bn,eu,kn,so,cn,z0,an0,ord,gz,vh,aw,s4]
         ·linarith only[bn,vn,so,cn,r0,an0,rnn,uord,gz,aw,s2,s3,s4]
        ·rcases (show (r-w)<=(-1:ℤ)\/(0:ℤ)<=(r-w) by omega) with s4|s4
         ·linarith only[bn,vn,iv,so,cn,z0,r0,an0,ord,rnn,gz,aw,s0,s4]
         ·rcases (show (u-2*Z0)<=(-1:ℤ)\/(0:ℤ)<=(u-2*Z0) by omega) with s5|s5
          ·linarith only[bn,eu,kn,so,cn,z0,an0,ord,gz,vh,aw,s5]
          ·linarith only[bn,eu,so,cn,an0,uord,gz,vh,aw,s3,s4,s5]
       ·linarith only[ii,bn,eu,so,cn,z0,an0,ord,gz,vh,aw,s0,s2]
     ·linarith only[bn,eu,so,cn,z0,an0,ord,loD,gz,hw,vh,s0]
    ·rcases (show (u-2*Z0)<=(-1:ℤ)\/(0:ℤ)<=(u-2*Z0) by omega) with s0|s0
     ·linarith only[bn,eu,kn,so,cn,z0,an0,ord,loD,gz,vh,s0]
     ·rcases (show (U0)<=(-1:ℤ)\/(0:ℤ)<=(U0) by omega) with s1|s1
      ·linarith only[zn,z0,uo1,s0,s1]
      ·rcases (show (r-w)<=(0:ℤ)\/(1:ℤ)<=(r-w) by omega) with s2|s2
       ·rcases (show (i)<=(0:ℤ)\/(1:ℤ)<=(i) by omega) with s3|s3
        ·rcases (show (u-2*Z0)<=(0:ℤ)\/(1:ℤ)<=(u-2*Z0) by omega) with s4|s4
         ·linarith only[bn,vn,so,cn,z0,r0,an0,ord,rnn,gz,aw,s2,s3,s4]
         ·linarith only[bn,eu,so,cn,z0,an0,ord,gz,hw,vh,aw,s4]
        ·rcases (show (k)<=(-1:ℤ)\/(0:ℤ)<=(k) by omega) with s4|s4
         ·linarith only[bn,vn,iv,so,cn,z0,r0,an0,ord,rnn,gz,aw,s0,s4]
         ·rcases (show (u-2*Z0)<=(0:ℤ)\/(1:ℤ)<=(u-2*Z0) by omega) with s5|s5
          ·linarith only[bn,eu,so,cn,z0,an0,ord,gz,vh,aw,s3,s4,s5]
          ·linarith only[bn,eu,so,cn,z0,an0,ord,gz,hw,vh,aw,s5]
       ·linarith only[ii,bn,eu,so,cn,z0,an0,ord,gz,vh,aw,s0,s2]
   ·have wk:=neg wn
    have wn:w<=-1:=by omega
    rcases away with aw|aw
    ·linarith only[ii,bn,eu,cn,r0,an0,rnn,gz,vh,wn,wk,aw]
    ·linarith only[ii,bn,eu,cn,r0,an0,rnn,gz,vh,wn,wk,aw]
  ·obtain ⟨vr,vl,vneg⟩:=three vh
   have va:=av vh
   rcases le_or_gt 0 w with wn|wn
   ·rcases away with aw|aw
    ·linarith only[ii,bn,eu,so,cn,an0,gz,vh,vr,vl,aw]
    ·linarith only[bn,iv,eu,so,cn,an0,gz,vh,vr,wn,aw]
   ·have wk:=vneg wn
    have wn:w<=-1:=by omega
    rcases away with aw|aw
    ·linarith only[ii,bn,eu,cn,an0,gz,vh,vr,wn,wk,aw]
    ·linarith only[ii,bn,eu,cn,an0,gz,vh,vr,wn,wk,aw]
 have gp1:16<=g:=by clear*-gp gd;omega
 have zz0:Z0=0:=by simp[Z0,zz]
 simp only[if_pos (show 0<g by omega)]
 rcases vc0 with vh|vh
 ·rcases cs with hw|⟨we,wu,wp,hg⟩
  ·rcases pp with ⟨gr,_,_,_,_⟩|⟨kr,nd,vr0,hu,hn,alt⟩|⟨we,wu,wp,_⟩
   ·linarith only[bn,vn,en,so,g0,g1,gd1,an0,loD,gp1,hw,gr]
   ·have nd:2*N0<=D:=by dsimp only[N0];omega
    have nr:0<=D:=by dsimp only[N0] at nd;omega
    have hdp:8<=r\/2<=D:=by
     dsimp only[N0] at nd
     clear*-alt nd kr ii iv vn kn an gp1
     omega
    rcases alt with ta|ta
    ·rcases hdp with dp|dp
     ·linarith only[bn,vn,iv,en,so,an,zn,g0,g1,gd1,an0,no1,ord,gp1,nd,hu,ta,dp]
     ·linarith only[bn,vn,iv,en,so,an,zn,g0,g1,gd1,an0,no1,ord,gp1,hw,nd,hu,ta]
    ·rcases hdp with dp|dp
     ·linarith only[bn,vn,iv,en,so,zn,g0,g1,gd1,an0,no1,ord,gp1,nd,hu,ta,dp]
     ·linarith only[bn,vn,en,so,zn,g0,g1,gd1,r0,an0,ord,rnn,gp1,hu,dp]
   ·rcases (show (r)<=(15:ℤ)\/(16:ℤ)<=(r) by omega) with s0|s0
    ·linarith only[vn,iv,an,gp1,hw,we,s0]
    ·linarith only[bn,vn,en,so,g0,g1,gd1,an0,loD,gp1,hw,s0]
  ·rcases hg with g16|⟨ge,gr⟩
   ·have cz:c=0:=by rw[g16] at hc;norm_num at hc;exact hc
    have gu:G0=1:=by simp[G0,g16]
    have gv:G1=0:=by simp[G1,gu]
    have rmin:11<=r:=by clear*-we wu iv vn an g16;omega
    rcases (show u<=2\/3<=u by omega) with ul|ul
    ·rcases (show (r)<=(12:ℤ)\/(13:ℤ)<=(r) by omega) with s0|s0
     ·linarith only[bn,vn,iv,so,an,zn,ord,gp1,we,ul,s0]
     ·rcases (show (U0)<=(0:ℤ)\/(1:ℤ)<=(U0) by omega) with s1|s1
      ·rcases (show (r)<=(15:ℤ)\/(16:ℤ)<=(r) by omega) with s2|s2
       ·linarith only[bn,vn,iv,so,an,zn,uo1,ord,gp1,we,s1,s2]
       ·linarith only[bn,vn,en,so,cn,zn,an0,uo1,ord,loD,g16,s1,s2]
      ·rcases (show (R0)<=(6:ℤ)\/(7:ℤ)<=(R0) by omega) with s2|s2
       ·rcases (show (k)<=(9:ℤ)\/(10:ℤ)<=(k) by omega) with s3|s3
        ·rcases (show (i)<=(0:ℤ)\/(1:ℤ)<=(i) by omega) with s4|s4
         ·linarith only[bn,vn,eu,so,an,r0,gp1,we,s2,s3,s4]
         ·rcases (show (r-w)<=(-8:ℤ)\/(-7:ℤ)<=(r-w) by omega) with s5|s5
          ·linarith only[bn,vn,iv,so,zn,ord,ul,s0,s5]
          ·linarith only[bn,eu,cn,r0,an0,uo0,ord,loU,zz,vh,g16,s1,s2,s4,s5]
        ·linarith only[ii,bn,eu,cn,r0,an0,loU,uord,zz0,vh,g16,ul,s1,s2,s3]
       ·rcases (show (A0)<=(0:ℤ)\/(1:ℤ)<=(A0) by omega) with s3|s3
        ·linarith only[ii,bn,en,cn,r0,ax1,uo0,ord,loU,zz,vh,we,g16,s1,s2,s3]
        ·linarith only[bn,vn,en,so,cn,zn,r0,ord,loU,g16,ul,s1,s2,s3]
    ·rcases (show u<=3\/4<=u by omega) with uu|uu
     ·rcases (show (R0)<=(5:ℤ)\/(6:ℤ)<=(R0) by omega) with s0|s0
      ·rcases (show (a)<=(0:ℤ)\/(1:ℤ)<=(a) by omega) with s1|s1
       ·linarith only[ii,bn,cn,r0,an0,uo1,loU,uord,zz0,vh,we,g16,rmin,ul,s0,s1]
       ·rcases (show (i)<=(0:ℤ)\/(1:ℤ)<=(i) by omega) with s2|s2
        ·linarith only[eu,r0,gp1,we,wp,s0,s1,s2]
        ·rcases (show (r-w)<=(-12:ℤ)\/(-11:ℤ)<=(r-w) by omega) with s3|s3
         ·linarith only[vn,iv,r0,wp,g16,rmin,s0,s3]
         ·linarith only[bn,eu,cn,r0,an0,uo1,loU,uord,zz0,vh,g16,ul,s0,s2,s3]
      ·rcases (show (A0)<=(0:ℤ)\/(1:ℤ)<=(A0) by omega) with s1|s1
       ·linarith only[ii,bn,en,cn,r0,ax1,uo1,ord,loU,zz,vh,we,g16,ul,s0,s1]
       ·rcases (show (w-g)<=(6:ℤ)\/(7:ℤ)<=(w-g) by omega) with s2|s2
        ·linarith only[ii,bn,en,cn,r0,uo1,ord,loU,zz,vh,g16,ul,s0,s1,s2]
        ·rcases (show (i)<=(0:ℤ)\/(1:ℤ)<=(i) by omega) with s3|s3
         ·rcases (show (r-w)<=(-11:ℤ)\/(-10:ℤ)<=(r-w) by omega) with s4|s4
          ·linarith only[en,wp,g16,s2,s3,s4]
          ·rcases (show (A0)<=(1:ℤ)\/(2:ℤ)<=(A0) by omega) with s5|s5
           ·linarith only[ax1,we,s2,s4,s5]
           ·linarith only[ii,bn,en,cn,ax1,uo1,ord,loU,zz,vh,we,g16,ul,s4,s5]
         ·rcases (show (r-w)<=(-12:ℤ)\/(-11:ℤ)<=(r-w) by omega) with s4|s4
          ·linarith only[vn,iv,en,r0,wp,g16,s0,s4]
          ·linarith only[bn,en,cn,r0,ax1,uo1,ord,loU,zz,vh,we,g16,ul,s0,s3,s4]
     ·have ul:=uu
      linarith only[bn,en,cn,an0,ord,loD,zz,vh,wp,g16,rmin,ul]
   ·have cp:32<=c:=by clear*-ge gr g1;omega
    rcases (show (U0)<=(3:ℤ)\/(4:ℤ)<=(U0) by omega) with s0|s0
    ·rcases (show (G0)<=(2:ℤ)\/(3:ℤ)<=(G0) by omega) with s1|s1
     ·linarith only[bn,vn,iv,en,so,g0,ax0,an0,loD,we,wu,cp,s1]
     ·linarith only[bn,vn,iv,en,so,an,zn,g0,an0,uo1,ord,loD,we,gr,s0,s1]
    ·rcases (show (G1)<=(1:ℤ)\/(2:ℤ)<=(G1) by omega) with s1|s1
     ·rcases (show (u-2*Z0)<=(8:ℤ)\/(9:ℤ)<=(u-2*Z0) by omega) with s2|s2
      ·linarith only[bn,vn,en,so,g1,an0,ord,loU,zz,zz0,wu,gr,s0,s1,s2]
      ·linarith only[bn,en,g1,an0,ord,loD,zz,zz0,vh,wu,wp,gr,s1,s2]
     ·linarith only[bn,vn,iv,en,so,an,g0,g1,gd1,an0,loD,we,wu,s1]
 ·have va:=av vh
  have ve:=ve0 vh
  rcases cs with hw|⟨we,wu,wp,hg⟩
  ·rcases pp with ⟨gr,_,_,_,_⟩|⟨kr,nd,vr0,hu,hn,alt⟩|⟨we,wu,wp,_⟩
   ·linarith only[bn,so,g0,g1,gd1,an0,loD,gp1,vh,ve,hw,gr]
   ·have vr:=vr0 vh
    have nd:2*N0<=D:=by dsimp only[N0];omega
    have nr:0<=D:=by dsimp only[N0] at nd;omega
    have hdp:8<=r\/2<=D:=by
     dsimp only[N0] at nd
     clear*-alt nd kr ii iv vn kn an gp1
     omega
    rcases alt with ta|ta
    ·rcases hdp with dp|dp
     ·linarith only[bn,iv,so,zn,g0,g1,gd1,an0,no1,ord,gp1,vh,va,ve,nd,hu,ta,dp]
     ·linarith only[bn,iv,so,zn,g0,g1,gd1,an0,no1,ord,gp1,vh,va,ve,nd,hu,vr,ta]
    ·rcases hdp with dp|dp
     ·linarith only[bn,iv,so,zn,g0,g1,gd1,an0,no1,ord,gp1,vh,ve,nd,hu,ta,dp]
     ·linarith only[bn,so,zn,g0,g1,gd1,an0,ord,gp1,vh,ve,hu,vr,dp]
   ·linarith only[bn,iv,so,g0,g1,gd1,an0,loD,gp1,vh,va,ve,hw,we]
  ·rcases hg with g16|⟨ge,gr⟩
   ·have cz:c=0:=by rw[g16] at hc;norm_num at hc;exact hc
    have gu:G0=1:=by simp[G0,g16]
    have gv:G1=0:=by simp[G1,gu]
    have rmin:11<=r:=by clear*-we wu iv vn an g16;omega
    rcases (show u<=2\/3<=u by omega) with ul|ul
    ·rcases (show (U0)<=(0:ℤ)\/(1:ℤ)<=(U0) by omega) with s0|s0
     ·linarith only[bn,iv,so,cn,zn,an0,uo1,ord,loD,gp1,vh,va,ve,we,s0]
     ·linarith only[bn,iv,so,cn,zn,an0,ord,loU,gp1,vh,va,ve,we,ul,s0]
    ·rcases (show u<=3\/4<=u by omega) with uu|uu
     ·linarith only[ii,bn,cn,an0,uo1,ord,loU,zz,vh,va,ve,we,wu,g16,ul]
     ·have ul:=uu
      linarith only[ii,bn,cn,an0,ord,loD,zz,vh,va,ve,we,wu,g16,ul]
   ·have cp:32<=c:=by clear*-ge gr g1;omega
    rcases (show (U0)<=(3:ℤ)\/(4:ℤ)<=(U0) by omega) with s0|s0
    ·linarith only[bn,iv,so,zn,an0,uo1,ord,loD,vh,va,ve,we,wu,cp,s0]
    ·linarith only[ii,bn,so,g0,g1,gd1,an0,ord,loU,loD,zz,vh,va,ve,we,wu,s0]
section
open Site77
set_option maxHeartbeats 4800000
set_option maxRecDepth 11000
private theorem EvenCuts47L2008 {x:ℕ->ℚ} {z:ℚ}
 (hcrossFour73:1000000*x 1+2277384*x 4+1138549*x 5-1095446*x 6-99008*z<285987039201)
 (hcross3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<283326868238)
 (hn0:0<=x 4)
 (hn1:0<=x 5)
 (hn3:0<=x 6)
 (hp9:x 8<=x 1)
 (hp10:x 9+2<=x 1)
 (hp11:x 10+x 12+5<=2*x 1)
 (hp13:x 13=x 15+2*x 16)
 (hp15:2*x 17+x 15+1<=x 8+x 9)
 (hp16:x 11=2*x 15+2*x 16+x 17+(-x 18)+2*x 14)
 (hp17:x 8+(x 15-2*x 19)+4*(x 10+x 14-(524288+(x 18-x 19)/2))+2097176<=9*x 1)
 (hodd:2*x 18+1<=x 15)
 (hlo:4500<=x 15-2*x 19)
 (hcc:x 11-x 13-x 1+7/2-x 12/2<=0)
 (spair:pairSupply x z) :
 False:=by
 have hpair:=pairTotal spair
 have impossible:(1314601491699564:ℚ)<=0:=by
  linear_combination 25363968*hcrossFour73.le+23771136*hcross3.le+60965523400704*hn0+5397452852736*hn1+276688389120*hn3+7677360000000*hp9+5288848000000*hp10+2900336000000*hp11+5800672000000*hp13+5288848000000*hp15-5800672000000*hp16+2729728000000*hp17+767736000000*hodd+13376900109375*hlo+5800672000000*hcc+499828125*hpair
 norm_num at impossible
private theorem EvenCuts47L2011 {x:ℕ->ℚ} {z:ℚ}
 (hcrossFour73:1000000*x 1+2277384*x 4+1138549*x 5-1095446*x 6-99008*z<285987039201)
 (hcross3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<283326868238)
 (hn0:0<=x 4)
 (hn1:0<=x 5)
 (hn3:0<=x 6)
 (hp9:x 8<=x 1)
 (hp10:x 9+2<=x 1)
 (hp11:x 10+x 12+5<=2*x 1)
 (hp13:x 13=x 15+2*x 16)
 (hp15:2*x 17+x 15+1<=x 8+x 9)
 (hp16:x 11=2*x 15+2*x 16+x 17+(-x 18)+2*x 14)
 (hp17:x 8+(x 15-2*x 19)+4*(x 10+x 14-(524288+(x 18-x 19)/2))+2097176<=9*x 1)
 (hlo:4500<=x 15-2*x 19)
 (hc:x 11<=2*x 13+2*x 12-2)
 (hp:x 11<=2*x 8+4*x 14)
 (hbb:4*(x 17+x 14-x 16)-4*x 1+2*x 13+x 12+11<=0)
 (spair:pairSupply x z) :
 False:=by
 have hpair:=pairTotal spair
 have impossible:(1314601491699564:ℚ)<=0:=by
  linear_combination 25363968*hcrossFour73.le+23771136*hcross3.le+60965523400704*hn0+5397452852736*hn1+276688389120*hn3+6909624000000*hp9+1791384000000*hp10+853040000000*hp11-1535472000000*hp13+1791384000000*hp15-3241552000000*hp16+3241552000000*hp17+13376900109375*hlo+1620776000000*hc+1620776000000*hp+2388512000000*hbb+499828125*hpair
 norm_num at impossible
private theorem EvenCuts47L2054 {x:ℕ->ℚ} {z:ℚ}
 (hcrossFour68:1000000*x 1+2294668*x 4+1147192*x 5-1103801*x 6-96674*z<286690184010)
 (hn0:0<=x 4)
 (hn1:0<=x 5)
 (hp9:x 8<=x 1)
 (hp10:x 9+2<=x 1)
 (hp11:x 10+x 12+5<=2*x 1)
 (hp13:x 13=x 15+2*x 16)
 (hp15:2*x 17+x 15+1<=x 8+x 9)
 (hp16:x 11=2*x 15+2*x 16+x 17+(-x 18)+2*x 14)
 (hp17:x 8+(x 15-2*x 19)+4*(x 10+x 14-(524288+(x 18-x 19)/2))+2097176<=9*x 1)
 (hcc:x 11-x 13-x 1+7/2-x 12/2<=0)
 (hhy:32000<=x 15-2*x 19)
 (hhrow:1526070290*x 6-3205167044*(x 4+x 5)+1602654522*x 5<=882150250*(x 10/2)+374611750*uDegree x-471285750*(qDegree x-x 14)-1063414000*yDegree x+48337000*(x 8-z)+90631875*((qDegree x-524288)+yDegree x/4)+0-229600750*qDegree x)
 (hshort41b:1000*x 1+1278*(2*x 4+x 5)<=317345000+1210*x 6)
 (hcrossPlus73:1000000*x 1+2308008*x 4+1153875*x 5-1087569*x 6-89769*z<289020414745)
 (supper:upperSupply x z) :
 False:=by
 have hupper:=upperTotal supper
 simp only [qDegree,uDegree,yDegree] at hhrow
 have impossible:(562835334020381141031200:ℚ)<=0:=by
  linear_combination 1409319027292320*hcrossFour68.le+1215813902346068440896*hn0+54717605396027481888*hn1+386644868757035694000*hp9+327212410519771140000*hp10+105509307881885388000*hp11+211018615763770776000*hp13+327212410519771140000*hp15-211018615763770776000*hp16+188981861585908638000*hp17+211018615763770776000*hcc+1509253331430160379375*hhy+1326249482688*hhrow+177873842807926128*hshort41b+1249538394977280*hcrossPlus73.le+319978122532089125*hupper
 norm_num at impossible
private theorem EvenCuts47L2054Large {x:ℕ->ℚ} {z:ℚ}
 (hcrossFour68:1000000*x 1+2294668*x 4+1147192*x 5-1103801*x 6-96674*z<286690184010)
 (hp9:x 8<=x 1)
 (hp10:x 9+2<=x 1)
 (hp11:x 10+x 12+5<=2*x 1)
 (hp13:x 13=x 15+2*x 16)
 (hp14:x 19<=x 18)
 (hp15:2*x 17+x 15+1<=x 8+x 9)
 (hp16:x 11=2*x 15+2*x 16+x 17+(-x 18)+2*x 14)
 (hp17:x 8+(x 15-2*x 19)+4*(x 10+x 14-(524288+(x 18-x 19)/2))+2097176<=9*x 1)
 (hcc:x 11-x 13-x 1+7/2-x 12/2<=0)
 (hhrow:1526070290*x 6-3205167044*(x 4+x 5)+1602654522*x 5<=882150250*(x 10/2)+374611750*uDegree x-471285750*(qDegree x-x 14)-1063414000*yDegree x+48337000*(x 8-z)+90631875*((qDegree x-524288)+yDegree x/4)+0-229600750*qDegree x)
 (hshort41b:1000*x 1+1278*(2*x 4+x 5)<=317345000+1210*x 6)
 (hlarge:36000<=x 15-2*x 19) :
 False:=by
 simp only [qDegree,uDegree,yDegree] at hhrow
 have impossible:(43153957272000:ℚ)<=0:=by
  linear_combination 6000*hcrossFour68.le+1413857250*hp9+2126828000*hp10+120842500*hp11+241685000*hp13+833813250*hp14+2126828000*hp15-241685000*hp16+1293014750*hp17+241685000*hcc+12*hhrow+9661188*hshort41b+11655259125*hlarge
 norm_num at impossible
variable {x : ℕ → ℚ} {z : ℚ}
private theorem uCBG_pair (row:DegreeRows x) (gate:StableGuard63 x z)
 (lo:4500<=yDegree x) (hi:yDegree x < 17248) (book:pairBook x z):False:=by
 have suppair:=pairFromBook book lo hi
 rcases uAAX row with cc | ⟨c,p,bb⟩
 ·exact EvenCuts47L2008 (x:=x) (z:=z) gate.crossFour73 gate.cross3 row.n0 row.n1 row.n3 row.p9 row.p10 row.p11 row.p13 row.p15 row.p16 row.p17 row.odd lo cc suppair
 ·exact EvenCuts47L2011 (x:=x) (z:=z) gate.crossFour73 gate.cross3 row.n0 row.n1 row.n3 row.p9 row.p10 row.p11 row.p13 row.p15 row.p16 row.p17 lo c p bb suppair
private theorem uCBA_upper (row:DegreeRows x) (gate:StableGuard63 x z)
 (cc:x 11-x 13-x 1+7/2-x 12/2<=0)
 (hy:32000<=x 15-2*x 19)
 (hrow:uwR 3205167044 1602654522 1526070290 882150250 374611750 1063414000
  471285750 48337000 90631875 229600750 x z 0)
 (book:upperBook x z):False:=by
 unfold uwR at hrow
 norm_num only [Int.cast_ofNat,Int.cast_zero] at hrow
 rcases upperFromBook book hy with large|supupper
 ·exact EvenCuts47L2054Large (x:=x) (z:=z) gate.crossFour68 row.p9 row.p10 row.p11 row.p13 row.p14 row.p15 row.p16 row.p17 cc hrow gate.short41b large
 ·exact EvenCuts47L2054 (x:=x) (z:=z) gate.crossFour68 row.n0 row.n1 row.p9 row.p10 row.p11 row.p13 row.p15 row.p16 row.p17 cc hy hrow gate.short41b gate.crossPlus73 supupper
private theorem evenAll (row:DegreeRows x) (gate:StableGuard63 x z)
 (upy:80*524288-80*x 14+60*(qDegree x-524288)-40*x 10-60*uDegree x+15*yDegree x-200*(x 4+x 5)+176*x 6+16*x 5<=0)
 (pay:EvenPlus x z):False:=by
 have p9:x 8<=x 1:=row.p9
 have p10:x 9+2<=x 1:=row.p10
 have p11:x 10+x 12+5<=2*x 1:=row.p11
 have p12:2*x 13+x 12+3<=2*x 1:=row.p12
 have p13:x 13=x 15+2*x 16:=row.p13
 have p15:2*x 17+x 15+1<=x 8+x 9:=row.p15
 have p16:x 11=2*x 15+2*x 16+x 17+(-x 18)+2*x 14:=row.p16
 have p17:x 8+(x 15-2*x 19)+4*(x 10+x 14-(524288+(x 18-x 19)/2))+2097176<=9*x 1:=row.p17
 have odd:2*x 18+1<=x 15:=row.odd
 have short41b:1000*x 1+1278*(2*x 4+x 5)<=317345000+1210*x 6:=gate.short41b
 have crossFour68:1000000*x 1+2294668*x 4+1147192*x 5-1103801*x 6-96674*z<286690184010:=gate.crossFour68
 simp only [qDegree,uDegree,yDegree] at upy
 rcases pay with hrow | ⟨_,cap,hi,book,_⟩ | ⟨hy,hrow⟩ | ⟨hy,book,hrow⟩
 ·rcases uAAX row with cc|⟨c,p,bb⟩
  ·unfold uwR at hrow
   norm_num only [Int.cast_ofNat,Int.cast_zero] at hrow
   simp only [qDegree,uDegree,yDegree] at hrow
   have impossible:(2038232500:ℚ)<=0:=by
    linear_combination 69500*p9+69500*p10+55750*p11+111500*p13+69500*p15-111500*p16+21000*odd+362*short41b+111500*cc+575*upy+4*hrow
   norm_num at impossible
  ·unfold terminalSmall.umR at c
   unfold terminalSmall.utU at p
   unfold uwR at hrow
   norm_num only [Int.cast_ofNat,Int.cast_zero] at hrow
   simp only [qDegree,uDegree,yDegree] at hrow
   have impossible:(8152930000:ℚ)<=0:=by
    linear_combination 194000*p9+84000*p10+375*p12-167250*p13+84000*p15-166500*p16+55750*p17+1448*short41b+83625*c+82875*p+166875*bb+2300*upy+16*hrow
   norm_num at impossible
 ·exact uCBG_pair row gate cap.1 hi book
 ·rcases uAAX row with cc|⟨c,p,bb⟩
  ·unfold uwR at hrow
   norm_num only [Int.cast_ofNat,Int.cast_zero] at hrow
   simp only [qDegree,uDegree,yDegree] at hrow hy
   have impossible:(76387413678:ℚ)<=0:=by
    linear_combination 13575660*p9+10453216*p10+4136696*p11+8273392*p13+10453216*p15-8273392*p16+6158260*p17+307566*odd+96*crossFour68.le+8273392*cc+24*hrow+23140317*hy
   norm_num at impossible
  ·unfold terminalSmall.umR at c
   unfold terminalSmall.utU at p
   unfold uwR at hrow
   norm_num only [Int.cast_ofNat,Int.cast_zero] at hrow
   simp only [qDegree,uDegree,yDegree] at hrow hy
   have impossible:(76387413678:ℚ)<=0:=by
    linear_combination 13268094*p9+3102522*p10+3316520*p11-615132*p13+3102522*p15-7248172*p16+6363304*p17+96*crossFour68.le+3624086*c+3624086*p+3931652*bb+24*hrow+23140317*hy
   norm_num at impossible
 ·rcases uAAX row with cc|⟨c,p,bb⟩
  ·exact uCBA_upper row gate cc hy hrow book
  ·unfold terminalSmall.umR at c
   unfold terminalSmall.utU at p
   unfold uwR at hrow
   norm_num only [Int.cast_ofNat,Int.cast_zero] at hrow
   simp only [qDegree,uDegree,yDegree] at hrow hy
   have impossible:(3291171955125:ℚ)<=0:=by
    linear_combination 610254625*p9+211474375*p10+410864500*p11+277937750*p13+211474375*p15-543791250*p16+338359000*p17+3220396*short41b+2000*crossFour68.le+271895625*c+271895625*p+132926750*bb+4*hrow+4024055250*hy
   norm_num at impossible
theorem evenTerminal (row:DegreeRows x) (gate:StableGuard63 x z)
 (h:upy x) (pay:EvenPlus x z):terminalPrices x z:=
 (evenAll row gate h pay).elim
theorem uCBA {x:ℕ->ℚ} {z:ℚ} (row:DegreeRows x)
 (hz:z<=x 8)
 (short39:1000*x 1+1300*(2*x 4+x 5)<=318339000+1197*x 6)
 (tight42:1000*x 1+1317*(x 4+x 5)<=322017000+1145*x 6)
 (cf:StableGuard63 x z) (e8:uqt x z) (nx:0<=x 20)
 (cases:(upy x/\uo1 x/\url x/\EvenPlus x z)):
 terminalPrices x z:=by
 exact evenTerminal row cf cases.1 cases.2.2.2
end
end ProximityPrize.SubmissionBinaryLower.ucl
end
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option maxHeartbeats 1500000
private theorem evenSites77 {P:ℤ} {d:Line53} (hp:P ≠ 2048)
 (line : ∀ {k r e w a G c b v i p T u j:ℤ},
  uba k r e w a P G c b v i p T u 0 0 0->P ∣ 2*(k-r+w)->
  (G=0/\w<=r+i)\/(P<=G/\i+v<=e/\(w<=r+i\/
   (r<w/\w=2*G+a-r/\w<=2*r+i-4*v/\5*w<=4*G+4*r-2*e+5*i+2)))->
  0<=d.price k r e w a G c b v i p T u 0 0 0 0 j):EvenRules53 P d:=by
 constructor
 ·intro k r e w a H c b v i p T u site lev h zero _
  rw [ubJ,if_neg hp] at lev
  subst H
  exact line site h (.inl ⟨rfl,zero.hw⟩)
 ·intro k r e w a H G c b v i p T u site lev h big src small
  rw [ubJ,if_neg hp] at lev
  subst H
  exact line site h (.inr ⟨big,src,.inl small⟩)
 ·intro k r e w a H G c b v i p T u site lev h high
  rw [ubJ,if_neg hp] at lev
  subst H
  exact line site h (.inr ⟨high.hi,high.src,.inr ⟨high.hw,high.eq,high.w2,high.w5⟩⟩)
theorem evenRule1024:EvenRules53 1024 ⟨0,0,0,-14,32,0,-14,0,14,0,3,4,0,0,0,0,0⟩:=by
 apply evenSites77 (by decide)
 intro k r e w a G c b v i p T u j h div cases
 obtain ⟨ht,_,_,pole,odd,_⟩:=h.pay.pole
 obtain ⟨er,tu⟩:=G4Even77.parity r e u T h.q.hr h.q.he.2 h.q.hp ht
  (pole.imp_right And.left) odd
 have gn:0<=G:=by rcases cases with h|h <;> omega
 have bound:=G4Even77.assembled1024 c G T a b e i k p r u v w
  h.q.he.1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.bi h.so h.limit h.pay.pos ht
  pole h.pay.floor (fun hz => (h.pay.tight hz).1) div gn h.hg h.hc er tu
  h.pay.fixed67 h.pay.litH cases
 simpa only [Line53.price,Line53.val,zero_mul,add_zero,zero_add] using bound
theorem evenRule128:EvenRules53 128 ⟨0,0,0,-28,65,0,-28,0,28,0,6,12,0,0,0,0,0⟩:=by
 apply evenSites77 (by decide)
 intro k r e w a G c b v i p T u j h div cases
 obtain ⟨ht,_,_,pole,odd,_⟩:=h.pay.pole
 obtain ⟨er,tu⟩:=G4Even77.parity r e u T h.q.hr h.q.he.2 h.q.hp ht
  (pole.imp_right And.left) odd
 have gn:0<=G:=by rcases cases with h|h <;> omega
 have bound:=G4Even77.assembled128 c G T a b e i k p r u v w
  h.q.he.1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.bi h.so h.limit h.pay.pos ht
  pole h.pay.floor (fun hz => (h.pay.tight hz).1) div gn h.hg h.hc er tu
  h.pay.fixed67 h.pay.litH cases
 simpa only [Line53.price,Line53.val,zero_mul,add_zero,zero_add] using bound
end ProximityPrize.SubmissionBinaryLower.ube.ubf
