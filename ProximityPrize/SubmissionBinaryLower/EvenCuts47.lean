import ProximityPrize.SubmissionBinaryLower.Layer74
import ProximityPrize.SubmissionBinaryLower.EvenLocal72
import ProximityPrize.SubmissionBinaryLower.Root67
import ProximityPrize.SubmissionBinaryLower.PayD53
import ProximityPrize.SubmissionBinaryLower.ScoreSiteE32x60
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ucl
open Polynomial ubl ubY ucB ubQ
open ufC ube BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 5000000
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
 (∃j:ℚ, (4500≤yDegree x ∧ 512*j≤262144+281*yDegree x) ∧
   uwR 1134137232 567139830 545532108 297614262 151079754 101104816 213329754 49305984 64522623 57704754 x z (137466784*j) ∧
   uwR 9178672 4589904 4415204 2397478 1215826 2613304 1715826 386696 517087 465826 x z (2886696*j)) ∨
 (17248 ≤ yDegree x ∧ uwR 9178672 4589904 4415204 2397478 1215826 2613304 1715826 386696 517087 465826 x z
    (2886696*((2097152+133*yDegree x)/320))) ∨
 (31600 ≤ yDegree x ∧ uwR 3205167044 1602654522 1526070290 882150250 374611750 1063414000 471285750 48337000 90631875 229600750 x z 0)
def uADC (data:A.TerminalData B r) (j:ℕ):Prop:=
 ∀ (x:L) (m:ℤ) {kind:TerminalSiteKind},TerminalPointRows kind (data.pointNumbers x m) →
  let n:=data.pointNumbers x m
  ((2^j:ℕ):ℤ)∣2*(n.secondDenominator+n.determinantRoot-
   (2*n.terminalDenominator+n.finalSource)+(n.secondNumerator-n.firstDirection))
section
variable {i b v k r e w a g c D ds db H:ℤ}
structure Paid75 (i b v k r e w a g c D db ds H:ℤ) : Prop where
 base:uADD true i b v k r e w a g c D
 pay:0≤H
 dto:4*ds≤a-a%2
 d0:0≤ds
 bp:0≤db
 charge:db=0 ∨ (g=0 ∧ k=a+2*db ∧ r=a+db ∧ w= -db ∧ e=0 ∧ v=0 ∧ ds=0)
 one:i=0 → k=14 → r=11 → w=21 → a=0 → g=16 → 40≤H
 two:i=0 → k=14 → r=12 → w=22 → a=2 → g=16 → 30≤H

theorem pay0 (m:Paid75 i b v k r e w a g c D db ds H):
  11534*v-10000*i≤5818*k+2959*r-4182*w+797*e+1010*(a-a%2)+1273*c-1123*g+8990*D-16800*db-1200*ds:=by
  obtain ⟨h,hp,dt,d0,bp,raw,one,two⟩:=m
  obtain ⟨⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,km,gd,cs⟩,gn,hc,fr⟩:=h
  have re0:e≤r:=by clear * - rn er eu;omega
  have ng:g≤c+16:=by clear * - hc;omega
  have cd:32∣c:=by clear * - gd hc;omega
  have ax:a-1≤a-a%2:=by omega
  have ay:0≤a-a%2:=by omega
  have vc0:v=0∨v=1:=by clear * - ii iv vn;omega
  simp only[if_true] at fr
  obtain ⟨z,u,n,_,_,zn,_,zd,ord,lo,parts⟩:=fr
  norm_num at parts zd ord
  have loD:-1≤D:=by clear * - lo;omega
  rcases parts with ⟨gz,hw,neg,three,away⟩|⟨gp,zz,ve0,pp⟩
  ·rcases raw with bz|⟨_,kk,rr,ww,ee,vv,ss⟩
   ·have od:8*(u-z/8)=k-r+w:=by clear * - ord zd;omega
    clear * - ii bn bi vn iv en eu er re0 rn kn so hp dt d0 bz gz hw neg three away od loD cn
    rcases away with ah|ah <;> rcases le_or_gt k 0 with ak|ak <;> omega
   ·clear * - ii hp ay an cn bp kk rr ww ee vv ss gz away
    omega
  have gp1:16≤g:=by clear * - gp gd;omega
  have bz:db=0:=by clear * - raw gp;omega
  have od:8*u=k-r+w:=by clear * - ord zz;omega
  rw[bz,mul_zero,sub_zero]
  have so:4*v-3*i≤2*k-w:=by clear * - so bn;omega
  have ve:v≤e:=by clear * - vn vc0 en ve0;omega
  have ab:a-a%2≤a:=by omega
  have ee:e≤r:=re0
  have ua:0≤u%2:=by omega
  have ub:u%2≤1:=by omega
  have ud:2∣u-u%2:=by omega
  have hd:2∣a-a%2:=by omega
  have erd:2∣r-e:=Int.dvd_of_emod_eq_zero er
  rcases cs with hw|⟨we,wu,wp,hg⟩
  ·have normal (gr0:g≤r):11534*v-10000*i≤5818*k+2959*r-4182*w+797*e+1010*(a-a%2)+1273*c-1123*g+8990*D-1200*ds:=by
    linarith only[ii,vn,en,hp,dt,ay,so,ng,gp1,loD,hw,gr0]
   rcases pp with ⟨gr0,_,_,_,_⟩|⟨kr,nd,vr0,hu,hn,alt⟩|⟨wr,wl,ww,va0⟩
   ·exact normal gr0
   ·have d2:8≤r∨2≤D:=by clear * - alt kr ii iv vn kn an gp1 nd;omega
    have ta:2*g+a≤w+r+8*(D+1)∨2*g≤r+i+16*(D+1):=by clear * - alt nd;omega
    rcases d2 with dr|dd
    ·rcases ta with ta1|ta2
     ·linarith only[vn,iv,en,an,hp,dt,ay,so,ng,gp1,kr,dr,ta1]
     ·linarith only[ii,vn,iv,en,hp,dt,ay,so,ng,gp1,kr,dr,ta2]
    ·linarith only[ii,vn,en,rn,hp,dt,ay,so,ng,gp1,kr,dd]
   ·exact normal (by clear * - wr hw an iv vn;omega)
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

theorem pay1 (m:Paid75 i b v k r e w a g c D db ds H):
  9810*v-10000*i≤5214*k+2799*r-3765*w+511*e+738*(a-a%2)+1158*c-1093*g+8751*D+34*H-16991*db:=by
  obtain ⟨h,hp,dt,d0,bp,raw,one,two⟩:=m
  obtain ⟨⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,km,gd,cs⟩,gn,hc,fr⟩:=h
  have re0:e≤r:=by clear * - rn er eu;omega
  have ng:g≤c+16:=by clear * - hc;omega
  have cd:32∣c:=by clear * - gd hc;omega
  have ax:a-1≤a-a%2:=by omega
  have ay:0≤a-a%2:=by omega
  have vc0:v=0∨v=1:=by clear * - ii iv vn;omega
  simp only[if_true] at fr
  obtain ⟨z,u,n,_,_,zn,_,zd,ord,lo,parts⟩:=fr
  norm_num at parts zd ord
  have loD:-1≤D:=by clear * - lo;omega
  rcases parts with ⟨gz,hw,neg,three,away⟩|⟨gp,zz,ve0,pp⟩
  ·rcases raw with bz|⟨_,kk,rr,ww,ee,vv,ss⟩
   ·have od:8*(u-z/8)=k-r+w:=by clear * - ord zd;omega
    clear * - ii bn bi vn iv en eu er re0 rn kn so hp dt d0 bz gz hw neg three away od loD cn
    rcases away with ah|ah <;> rcases le_or_gt k 0 with ak|ak <;> omega
   ·clear * - ii hp ay an cn bp kk rr ww ee vv ss gz away
    omega
  have gp1:16≤g:=by clear * - gp gd;omega
  have bz:db=0:=by clear * - raw gp;omega
  have od:8*u=k-r+w:=by clear * - ord zz;omega
  rw[bz,mul_zero,sub_zero]
  have so:4*v-3*i≤2*k-w:=by clear * - so bn;omega
  have ve:v≤e:=by clear * - vn vc0 en ve0;omega
  have ab:a-a%2≤a:=by omega
  have ee:e≤r:=re0
  have ua:0≤u%2:=by omega
  have ub:u%2≤1:=by omega
  have ud:2∣u-u%2:=by omega
  have hd:2∣a-a%2:=by omega
  have erd:2∣r-e:=Int.dvd_of_emod_eq_zero er
  rcases cs with hw|⟨we,wu,wp,hg⟩
  ·have normal (gr0:g≤r):9810*v-10000*i≤5214*k+2799*r-3765*w+511*e+738*(a-a%2)+1158*c-1093*g+8751*D+34*H:=by
    linarith only[ii,vn,en,hp,dt,ay,so,ng,gp1,loD,hw,gr0]
   rcases pp with ⟨gr0,_,_,_,_⟩|⟨kr,nd,vr0,hu,hn,alt⟩|⟨wr,wl,ww,va0⟩
   ·exact normal gr0
   ·have d2:8≤r∨2≤D:=by clear * - alt kr ii iv vn kn an gp1 nd;omega
    have ta:2*g+a≤w+r+8*(D+1)∨2*g≤r+i+16*(D+1):=by clear * - alt nd;omega
    rcases d2 with dr|dd
    ·rcases ta with ta1|ta2
     ·linarith only[vn,iv,en,an,hp,dt,ay,so,ng,gp1,kr,dr,ta1]
     ·linarith only[ii,vn,iv,en,hp,dt,ay,so,ng,gp1,kr,dr,ta2]
    ·linarith only[ii,vn,en,rn,hp,dt,ay,so,ng,gp1,kr,dd]
   ·exact normal (by clear * - wr hw an iv vn;omega)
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
         ·have credit:30≤H:=by clear * - one two od we g16 an ii iv vn en eu er so z0 z1 z2 z3 z4 z5;omega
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
           ·have credit:30≤H:=by clear * - one two od we g16 an ii iv vn en eu er so z0 z1 z2 z3 z4 z5 z6 z7;omega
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


structure ReserveRows75 (x:ℕ→ℚ) (z db δ back:ℚ):Prop where
 top:yDegree x≤4500
 tier:uwR 10000 0 11534 5818 2959 (-797) 4182 1010 1273 1123 x z (-16800*db-1200*δ)
 care:uwR 10000 0 9810 5214 2799 (-511) 3765 738 1158 1093 x z (34*back-16991*db)

private theorem charge75 {kind:TerminalSiteKind} {n:TerminalPointNumbers}
    {b c Dd db dt ds H:ℤ} (pr:TerminalPointRows kind n)
    (h:uADD true kind.lowAllowance b kind.threeCredit n.determinantRoot
       (2*n.terminalDenominator+n.finalSource) n.finalSource (n.secondNumerator-n.firstDirection)
       n.leading n.secondNumerator c Dd)
    (db0:0≤db) (ds0:0≤ds) (hp:0≤H)
    (move:ukf db dt ds kind n) (ticket:up7 kind n db dt H):
    Paid75 kind.lowAllowance b kind.threeCredit n.determinantRoot
       (2*n.terminalDenominator+n.finalSource) n.finalSource (n.secondNumerator-n.firstDirection)
       n.leading n.secondNumerator c Dd db ds H:=by
 have an:=pr.leading_nonneg
 rcases move with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,raw⟩|⟨rfl,_,_,_,raw⟩
 ·refine ⟨h,hp,by omega,ds0,db0,.inl rfl,?_,?_⟩
  ·intro hi hk hr hw ha hg
   have he:=pr.second_source_simple
   have ht:= (ticket.free pr).litH (by omega) (by omega) (by omega) rfl
   have hv:=h.1.toSite.iv
   have ee:n.finalSource=1:=by omega
   have vv:kind.threeCredit=0:=by have:=h.1.toSite.vn;have av:=h.1.av;omega
   unfold uct.SH uct.HighLimit at ht
   rw[hk,hr,hw,ha,ee,hi,vv] at ht
   norm_num at ht
   omega
  ·intro hi hk hr hw ha hg
   have he:=pr.second_source_simple
   have ht:= (ticket.free pr).litH (by omega) (by omega) (by omega) rfl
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
  (level:((2^4:ℕ):ℤ)=8∨16≤((2^4:ℕ):ℤ))
  (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gPow:A.secondG B=J^(2^4)) (dPow:B.den=e^(2^4))
  (hpower:uADC data 4)
  (f:EL) (fn:f≠0) (hf:rho data=f^8) (df8:rationalDerivative f≠0)
  (cut pole T₀:K[X]) (cn:cut≠0) (pn:pole≠0) (tn:T₀≠0) (moved:um0 data cut pole T₀)
  (A0 A1 V D0 U F W AA C0 GG DD CC BB SS:ℤ) (hD:0≤DD) (hp:0≤CC)
  (hA:0≤A0) (hC:0≤C0)
  (pay:∀ {i b v k t y w a G c Ld db ds H:ℤ},
    Paid75 i b v k t y w a G c Ld db ds H →
     V*v-A0*i+A1*b≤D0*k+U*t-W*w-F*y+AA*(a-a%2)+C0*c-GG*G+DD*Ld+CC*H-BB*db-SS*ds):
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
 let sites:Finset L:= (terminalSupport db ∪ terminalSupport ds) ∪ terminalSupport logf ∪ (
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
   V*udQ D x-A0*ucY D x+A1*uem D x ≤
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
  have direct:=data.uso input.p0 input.bn input.qn input.p2 input.q2 input.r2 input.Tn
   input.norm input.width input.cap input.primitive x atSite cut pole pr
  have ticket:=data.utH input.p2 input.q2 input.r2 cut pole x atSite pr input.bn input.qn direct
  have db0:0≤ord x db:=by unfold db;rw[ucj];positivity
  have ds0:0≤ord x ds:=by unfold ds;rw[ucj];positivity
  apply pay
  apply charge75 pr _ db0 ds0 (Int.natCast_nonneg _) (moved x m kind atSite pr) ticket
  refine ⟨es,pr.second_numerator_nonneg,hc,?_⟩
  rw[←ai,←av]
  simp only [if_true]
  exact ⟨_,_,_,T60.flex_frame false data input 4 3 (by decide) (by decide) (by simp)
    J e Jn en gPow dPow f df8 hf x⟩
 have logs:DD*(∑ x∈sites,ord x logf)≤0:=by
  have su:terminalSupport logf⊆sites:=by intro x hx;simp[sites,hx]
  rw[ucW logf sites su]
  exact mul_nonpos_of_nonneg_of_nonpos hD ((utG fn df8).trans (by decide))
 have sds:terminalSupport ds ⊆ sites:=by intro x hx;simp[sites,hx]
 have dgds:spatialDegree ds=T₀.natDegree:=by rw[uec jK _ (plane_ne tn)];exact spatialDegree_algebraMap _
 have sdb:terminalSupport db ⊆ sites:=by intro x hx;simp[sites,hx]
 have dgdb:spatialDegree db=cut.natDegree:=by rw[uec jK _ (plane_ne cn)];exact spatialDegree_algebraMap _
 have bd:(∑x∈sites,(uhB D cut pole x:ℤ))≤(ujD D cut pole:ℤ):=by exact_mod_cast usT D cut pole sites
 have sum:=Finset.sum_le_sum hpoint
 simp only[Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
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
   4*(V*(D.n3:ℤ)-A0*((D.n0+D.n1:ℕ):ℤ)+A1*(D.n1:ℤ)) ≤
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
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000
theorem uCBG {x:ℕ→ℚ} {z j:ℚ} (row:DegreeRows x) (le:uo1 x)
 (crossFour68:1000000*x 1+2294668*x 4+1147192*x 5-1103801*x 6-96674*z<285932000000)
 (crossFour73:1000000*x 1+2277384*x 4+1138549*x 5-1095446*x 6-99008*z<285217528652)
 (crossPlus73:1000000*x 1+2308008*x 4+1153875*x 5-1087569*x 6-89769*z<288138749246)
 (hrow:uwR 1134137232 567139830 545532108 297614262 151079754 101104816 213329754 49305984 64522623 57704754 x z (137466784*j))
 (mid:uwR 9178672 4589904 4415204 2397478 1215826 2613304 1715826 386696 517087 465826 x z (2886696*j))
 (caps:(4500≤yDegree x ∧ 512*j≤262144+281*yDegree x)):False:=by
 have disj:=uAAX row
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=row;unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3;unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at p10;unfold terminalSmall.uhP at p11;unfold terminalSmall.uhX at p12;unfold terminalSmall.uhh at p13;unfold terminalSmall.uhY at p14;unfold terminalSmall.uhi at p15;unfold terminalSmall.uhj at p16;unfold terminalSmall.uhk at p17;unfold uwR qDegree uDegree yDegree at hrow mid;unfold uo1 qDegree uDegree yDegree at le;unfold yDegree at caps;rcases disj with cc | ⟨c,p,bb⟩;obtain ⟨lo,cap⟩:=caps;linarith only[p11,cc,p10,p16,mid,p17,odd,crossFour68,p13,p15,lo,p9,cap];unfold terminalSmall.umR at c;unfold terminalSmall.utU at p
 obtain ⟨lo,cap⟩:=caps;linarith only[p12,bb,p13,p10,p15,mid,crossFour68,lo,p,p16,c,p9,cap,p11]

theorem uCBA {x:ℕ→ℚ} {z:ℚ} (row:DegreeRows x)
  (hz:z≤x 8)
  (short39:1000*x 1+1300*(2*x 4+x 5)≤317102000+1197*x 6)
  (tight42:1000*x 1+1317*(x 4+x 5)≤320561000+1145*x 6)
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
   ·linarith only[p8,p9,p10,p11,p13,p14,p15,p16,cc,hy,hrow,c4,cf.short41b]
  ·unfold terminalSmall.umR at c
   unfold terminalSmall.utU at p
   unfold u9W uwR qDegree uDegree yDegree at row
   rcases row with hrow|⟨j,cap,lo,md⟩|⟨hy,hrow⟩|⟨hy,hrow⟩
   ·linarith only[n1,n3,p9,p10,p12,p13,p15,p16,p17,riii,c,p,bb,cf.short41b,hrow]
   ·exact skip j lo md cap
   ·linarith only[p8,p9,p11,p12,p13,p16,cf.crossFour68,c,p,bb,hy,hrow]
   ·linarith only[n0,n1,n3,p9,p10,p11,p12,p13,p14,p15,p16,p17,hz,cf.cross15,c,hy,hrow]
end ProximityPrize.SubmissionBinaryLower.ucl
