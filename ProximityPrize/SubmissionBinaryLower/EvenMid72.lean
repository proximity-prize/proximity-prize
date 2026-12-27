import ProximityPrize.SubmissionBinaryLower.EvenBase72
import ProximityPrize.SubmissionBinaryLower.TZH4New66
import ProximityPrize.SubmissionBinaryLower.Root67
import ProximityPrize.SubmissionBinaryLower.PayD53
set_option linter.all false
set_option Elab.async false
section ProofsEvenMid72
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
variable {i b v k r e w a g c D:ℤ}
theorem even_mid72 (h:EvenSlot72 true i b v k r e w a g c D):
  4415204*v-9178672*i+(4589904)*b≤2397478*k+1215826*r-1715826*w-2613304*e+386696*(a-a%2)+517087*c+2886696*(if 0<g then e else 0)-465826*g+3726608*D:=by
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
    rcases le_or_gt 0 w with hw0|hl
    ·exact .inl hw0
    ·exact .inr ⟨by omega,neg hl⟩
   simp only[if_neg (show ¬0<g by omega)]
   rcases away with aw|aw
   ·rcases vc with nv0|⟨hv,va,vr,vl⟩
    ·rcases evStep73 (k) (0) with p2|p2
     ·rcases evStep73 (u-z/8) (-1) with p3|p3
      ·linarith only[ay,bi,cn,eu,gz,ii,kn,loD,nv0,od,p3,so]
      ·rcases evStep73 (i) (0) with p4|p4
       ·linarith only[aw,ay,bi,cn,gz,od,p2,p3,p4,re0,so,vn]
       ·rcases evStep73 (u-z/8) (0) with p5|p5
        ·linarith only[aw,ay,bi,cn,eu,gz,od,p4,p5,re0,so,vn]
        ·linarith only[bn,iv,od,p2,p5,rn,so,vn]
     ·rcases evSplit73 erd (by decide) (0) with p3|p3
      ·rcases evStep73 (u-z/8) (0) with p4|p4
       ·linarith only[aw,ay,bi,cn,eu,gz,ii,nv0,od,p2,p3,p4]
       ·linarith only[ay,bi,cn,eu,gz,hw,ii,loD,nv0,od,p3,p4]
      ·rcases evStep73 (u-z/8) (0) with p4|p4
       ·linarith only[aw,ay,bi,cn,eu,gz,ii,od,p3,p4,so,vn]
       ·linarith only[ay,bi,cn,eu,gz,hw,ii,loD,nv0,od,p4,so]
    ·linarith only[aw,ay,bi,cn,eu,gz,hv,ii,so,vl,vr]
   ·rcases evStep73 (u-z/8) (-1) with p1|p1
    ·linarith only[ay,bi,cn,eu,gz,ii,iv,kn,loD,od,p1,so]
    ·rcases evStep73 (w-r) (-1) with p2|p2
     ·rcases vc with nv0|⟨hv,va,vr,vl⟩
      ·linarith only[aw,ay,bi,cn,eu,gz,ii,nv0,od,p1,p2,so]
      ·linarith only[aw,ay,bi,cn,eu,gz,hv,ii,od,p1,so,vr]
     ·rcases evStep73 (k) (0) with p3|p3
      ·rcases evStep73 (i) (0) with p4|p4
       ·linarith only[aw,ay,bi,cn,gz,od,p1,p3,p4,re0,so,vn]
       ·linarith only[aw,ay,bi,cn,eu,gz,od,p1,p4,re0,so,vn]
      ·rcases vc with nv0|⟨hv,va,vr,vl⟩
       ·rcases evSplit73 erd (by decide) (0) with p5|p5
        ·rcases evStep73 (u-z/8) (0) with p6|p6
         ·linarith only[aw,ay,bi,cn,eu,gz,ii,nv0,od,p3,p5,p6]
         ·linarith only[ay,bi,cn,eu,gz,hw,ii,loD,nv0,od,p5,p6]
        ·linarith only[aw,ay,bi,cn,eu,gz,ii,p3,p5,so,vn]
       ·linarith only[aw,ay,bi,cn,eu,gz,hv,ii,od,p1,so,vr]
  have gp1:16≤g:=by clear * - gp gd;omega
  have pos:0<g:=by omega
  have od:8*u=k-r+w:=by clear * - ord zz;omega
  have ua:0≤u%2:=by omega
  have ub:u%2≤1:=by omega
  have ud:2∣u-u%2:=by omega
  have vc:v=0∨v=1∧a=1∧e=1:=vc0.imp_right fun hv=>⟨hv,av hv,ve0 hv⟩
  simp only[if_pos pos]
  rcases cs with hw|⟨we,wu,wp,hg⟩
  ·have normal (gr0:g≤r) (bg:5*g≤4*r∨2*g≤w+r):4415204*v-9178672*i+(4589904)*b≤2397478*k+1215826*r-1715826*w-2613304*e+386696*(a-a%2)+517087*c+2886696*e-465826*g+3726608*D:=by
    linarith only[ay,bi,cn,en,gp1,gr0,hw,ii,loD,so,vn]
   rcases pp with ⟨gr0,_,bg,_,_⟩|⟨kr,nd,vr0,hu,hn,alt⟩|⟨wr,wl,ww,va0⟩
   ·exact normal gr0 bg
   ·have vc:v=0∨v=1∧a=1∧e=1∧2≤r:=vc0.imp_right fun hv=>⟨hv,av hv,ve0 hv,vr0 hv⟩
    have d2:8≤r∨2≤D:=by clear * - alt kr ii iv vn kn an gp1 nd;omega
    have nr:0≤D:=by clear * - hn nd;omega
    have ke:e≤k+i:=by clear * - kr so re0 bn vn eu;omega
    have ta:2*g+a≤w+r+8*(D+1)∨2*g≤r+i+16*(D+1):=by clear * - alt nd;omega
    have gt:2*g≤2*r+i+16*D+16:=by clear * - ta hw nr rn an;omega
    rcases d2 with dr|dd
    ·rcases ta with ta1|ta2
     ·linarith only[an,ay,bi,cn,dr,en,gp1,ii,kr,so,ta1,vn]
     ·linarith only[ay,bi,cn,dr,en,ii,kr,so,ta2,vn]
    ·linarith only[ay,bi,cn,dd,en,ii,kr,ng,rn,so,vn]
   ·exact normal (by clear * - hw wr an ii iv vn;omega) (.inr (by omega))
  rcases hg with g16|⟨ge,gr⟩
  ·rcases evStep73 (u) (2) with p0|p0
   ·rcases evSplit73 ud (by decide) (0) with p1|p1
    ·linarith only[an,ay,bi,cn,en,gp1,ii,loD,od,p1,so,ub,vn,we]
    ·rcases evSplit73 erd (by decide) (6) with p2|p2
     ·rcases evStep73 (w-r) (6) with p3|p3
      ·rcases vc with nv0|⟨hv,va,ve⟩
       ·linarith only[ay,bi,cn,eu,g16,ii,lo,nv0,od,p1,p2,p3,ua]
       ·linarith only[bn,eu,gp1,hv,iv,od,p0,p2,so,va,we]
      ·rcases evStep73 (r) (12) with p4|p4
       ·linarith only[an,bn,gp1,iv,od,p0,p4,so,vn,we]
       ·linarith only[ay,bi,cn,g16,lo,od,p0,p1,p2,p3,p4,so,vn]
     ·rcases evSplit73 hd (by decide) (0) with p3|p3
      ·linarith only[ax,bi,cn,en,g16,ii,lo,od,p0,p1,p2,p3,so,we]
      ·linarith only[bi,cn,en,g16,ii,lo,od,p0,p1,p2,p3,so,vn]
   ·rcases vc with nv0|⟨hv,va,ve⟩
    ·rcases evSplit73 erd (by decide) (5) with p2|p2
     ·rcases evStep73 (w-r) (10) with p3|p3
      ·linarith only[ay,bi,cn,eu,g16,ii,loD,nv0,od,p0,p2,p3]
      ·rcases evStep73 (r) (10) with p4|p4
       ·linarith only[an,gp1,iv,p4,vn,we,wu]
       ·rcases evStep73 (i) (0) with p5|p5
        ·linarith only[g16,p2,p3,p4,p5,wp]
        ·rcases evStep73 (w-r) (11) with p6|p6
         ·linarith only[ax,bi,cn,g16,loD,nv0,od,p0,p2,p4,p5,p6,we]
         ·linarith only[g16,iv,p2,p4,p6,vn,wp]
     ·rcases evStep73 (w-r) (10) with p3|p3
      ·rcases evSplit73 hd (by decide) (0) with p4|p4
       ·linarith only[ax,bi,cn,en,g16,ii,loD,nv0,od,p0,p2,p4,we]
       ·rcases evStep73 (r) (12) with p5|p5
        ·linarith only[bi,cn,en,g16,ii,loD,nv0,od,p0,p3,p4,p5]
        ·rcases evSplit73 erd (by decide) (6) with p6|p6
         ·linarith only[ax,bi,cn,g16,ii,loD,nv0,od,p0,p3,p5,p6,we]
         ·linarith only[ax,bi,cn,en,g16,ii,loD,nv0,od,p0,p3,p6,we]
      ·rcases evStep73 (i) (0) with p4|p4
       ·linarith only[en,g16,p2,p3,p4,wp]
       ·rcases evSplit73 hd (by decide) (1) with p5|p5
        ·linarith only[ax,bi,cn,en,g16,loD,nv0,od,p0,p2,p4,p5,we]
        ·rcases evStep73 (w-r) (11) with p6|p6
         ·linarith only[ax,bi,cn,en,g16,loD,nv0,od,p0,p4,p5,p6,we]
         ·linarith only[en,g16,iv,p2,p6,vn,wp]
    ·linarith only[ay,bi,cn,g16,hv,ii,loD,od,p0,va,ve,we,wu]
  ·rcases evSplit73 cd (by decide) (0) with p0|p0
   ·linarith only[ge,ng,p0]
   ·rcases evSplit73 ud (by decide) (3) with p1|p1
    ·rcases evSplit73 gd (by decide) (2) with p2|p2
     ·linarith only[an,ay,bi,en,ii,loD,p0,p2,so,vn,we,wu]
     ·linarith only[an,ay,bi,en,ii,loD,od,p0,p1,p2,so,ub,vn,we]
    ·rcases evSplit73 gd (by decide) (3) with p2|p2
     ·rcases evStep73 (w-r) (32) with p3|p3
      ·linarith only[ay,bi,en,ii,lo,od,p0,p1,p2,p3,so,vn,wu]
      ·linarith only[ax,bi,en,lo,od,p0,p1,p2,p3,so,vn,we,wp,wu]
     ·rcases evSplit73 cd (by decide) (1) with p3|p3
      ·linarith only[ng,p2,p3]
      ·linarith only[an,ay,bi,en,ii,loD,ng,p3,so,vn,we,wu]
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end ProofsEvenMid72

section ProofsEvenHigh72
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
variable {i b v k r e w a g c D:ℤ}
theorem even_high72 (h:EvenSlot72 true i b v k r e w a g c D):
  1526070290*v-3205167044*i+(1602654522)*b≤882150250*k+374611750*r-471285750*w-1063414000*e+48337000*(a-a%2)+90631875*c-229600750*g+1836806000*D:=by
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
    rcases le_or_gt 0 w with hw0|hl
    ·exact .inl hw0
    ·exact .inr ⟨by omega,neg hl⟩
   rcases away with aw|aw
   ·rcases vc with nv0|⟨hv,va,vr,vl⟩
    ·rcases evStep73 (k) (0) with p2|p2
     ·rcases evStep73 (u-z/8) (-1) with p3|p3
      ·linarith only[ay,bi,cn,eu,gz,ii,kn,loD,nv0,od,p3,so]
      ·rcases evStep73 (i) (0) with p4|p4
       ·linarith only[aw,ay,bi,cn,gz,od,p2,p3,p4,re0,so,vn]
       ·rcases evStep73 (u-z/8) (0) with p5|p5
        ·rcases evStep73 (w-r) (0) with p6|p6
         ·linarith only[aw,ay,bi,cn,eu,gz,nv0,od,p3,p4,p6,so]
         ·linarith only[aw,ay,bi,cn,gz,iv,od,p5,p6,re0,so,vn]
        ·linarith only[bn,iv,od,p2,p5,rn,so,vn]
     ·rcases evSplit73 erd (by decide) (0) with p3|p3
      ·rcases evStep73 (u-z/8) (0) with p4|p4
       ·linarith only[aw,ay,bi,cn,eu,gz,ii,nv0,od,p2,p3,p4]
       ·linarith only[ay,bi,cn,eu,gz,hw,ii,loD,nv0,od,p3,p4]
      ·rcases evStep73 (u-z/8) (0) with p4|p4
       ·linarith only[aw,ay,bi,cn,eu,gz,ii,od,p3,p4,so,vn]
       ·linarith only[ay,bi,cn,eu,gz,hw,ii,loD,nv0,od,p4,so]
    ·rcases evSplit73 erd (by decide) (0) with p2|p2
     ·linarith only[eu,p2,vr]
     ·linarith only[aw,ay,bi,cn,eu,gz,hv,ii,p2,so,vl]
   ·rcases vc with nv0|⟨hv,va,vr,vl⟩
    ·rcases evStep73 (u-z/8) (-1) with p2|p2
     ·linarith only[ay,bi,cn,eu,gz,ii,kn,loD,nv0,od,p2,so]
     ·rcases evStep73 (w-r) (-1) with p3|p3
      ·linarith only[aw,ay,bi,cn,eu,gz,ii,nv0,od,p2,p3,so]
      ·rcases evStep73 (k) (0) with p4|p4
       ·rcases evStep73 (i) (0) with p5|p5
        ·linarith only[aw,ay,bi,cn,gz,od,p2,p4,p5,re0,so,vn]
        ·rcases evStep73 (w-r) (0) with p6|p6
         ·linarith only[aw,ay,bi,cn,eu,gz,nv0,od,p2,p5,p6,so]
         ·linarith only[aw,ay,bi,cn,eu,gz,p5,p6,re0,so,vn]
       ·rcases evSplit73 erd (by decide) (0) with p5|p5
        ·rcases evStep73 (u-z/8) (0) with p6|p6
         ·linarith only[aw,ay,bi,cn,eu,gz,ii,nv0,od,p4,p5,p6]
         ·linarith only[ay,bi,cn,eu,gz,hw,ii,loD,nv0,od,p5,p6]
        ·linarith only[aw,ay,bi,cn,eu,gz,ii,nv0,p4,p5,so]
    ·rcases negc with wn|⟨wl,ww⟩
     ·rcases evSplit73 erd (by decide) (0) with p3|p3
      ·linarith only[eu,p3,vr]
      ·linarith only[aw,ay,bi,cn,eu,gz,hv,ii,p3,so,wn]
     ·rcases evSplit73 erd (by decide) (0) with p3|p3
      ·linarith only[eu,p3,vr]
      ·rcases evStep73 (u-z/8) (-1) with p4|p4
       ·linarith only[ay,bi,cn,eu,gz,hv,ii,loD,od,p4,so,ww]
       ·linarith only[ay,bi,cn,gz,hv,ii,loD,od,p3,p4,vr,wl]
  have gp1:16≤g:=by clear * - gp gd;omega
  have pos:0<g:=by omega
  have od:8*u=k-r+w:=by clear * - ord zz;omega
  have ua:0≤u%2:=by omega
  have ub:u%2≤1:=by omega
  have ud:2∣u-u%2:=by omega
  have vc:v=0∨v=1∧a=1∧e=1:=vc0.imp_right fun hv=>⟨hv,av hv,ve0 hv⟩
  rcases cs with hw|⟨we,wu,wp,hg⟩
  ·have normal (gr0:g≤r) (bg:5*g≤4*r∨2*g≤w+r):1526070290*v-3205167044*i+(1602654522)*b≤882150250*k+374611750*r-471285750*w-1063414000*e+48337000*(a-a%2)+90631875*c-229600750*g+1836806000*D:=by
    rcases evSplit73 erd (by decide) (7) with p0|p0
    ·linarith only[eu,gp1,gr0,p0]
    ·rcases evStep73 (k) (8) with p1|p1
     ·rcases bg with bg1|bg2
      ·linarith only[ay,bg1,bi,cn,eu,gp1,ii,loD,p1,so,vn]
      ·rcases evStep73 (u) (0) with p3|p3
       ·linarith only[ay,bg2,bi,cn,eu,gp1,ii,loD,od,p3,so,vn]
       ·rcases evStep73 (i) (0) with p4|p4
        ·linarith only[ay,bi,gr0,loD,ng,od,p0,p1,p3,p4,so,vn]
        ·rcases evStep73 (u) (1) with p5|p5
         ·rcases evStep73 (w-r) (0) with p6|p6
          ·linarith only[ay,bi,eu,gr0,iv,loD,ng,od,p3,p4,p6,so]
          ·linarith only[ay,cn,eu,gp1,gr0,iv,loD,od,p5,p6,so,vn]
         ·linarith only[hw,iv,od,p1,p5,vn]
     ·rcases vc with nv0|⟨hv,va,ve⟩
      ·rcases evSplit73 erd (by decide) (8) with p3|p3
       ·rcases evStep73 (u) (1) with p4|p4
        ·linarith only[ay,bi,eu,gr0,ii,loD,ng,nv0,od,p1,p3,p4]
        ·linarith only[ay,bi,eu,gr0,hw,ii,loD,ng,nv0,od,p3,p4]
       ·rcases evStep73 (u) (1) with p4|p4
        ·rcases bg with bg1|bg2
         ·linarith only[ay,bg1,bi,eu,ii,loD,ng,od,p3,p4,so,vn]
         ·rcases evSplit73 gd (by decide) (1) with p6|p6
          ·linarith only[ay,bi,cn,eu,ii,loD,od,p3,p4,p6,so,vn]
          ·linarith only[ay,bi,eu,gr0,hw,ii,loD,ng,p6,so,vn]
        ·linarith only[ay,bi,eu,gr0,hw,ii,loD,ng,nv0,od,p4,so]
      ·rcases evStep73 (u) (1) with p3|p3
       ·rcases bg with bg1|bg2
        ·linarith only[ay,bg1,bi,cn,eu,gp1,hv,hw,ii,loD,so]
        ·rcases evStep73 (w-r) (-2) with p5|p5
         ·rcases evStep73 (k) (9) with p6|p6
          ·rcases evStep73 (u) (0) with p7|p7
           ·linarith only[ay,bi,eu,gr0,hv,ii,loD,ng,od,p1,p7,so]
           ·linarith only[bn,hv,iv,od,p0,p6,p7,so,ve]
          ·rcases evSplit73 erd (by decide) (8) with p7|p7
           ·linarith only[ay,bg2,bi,eu,hv,ii,loD,ng,od,p3,p6,p7]
           ·linarith only[ay,bg2,bi,eu,hv,ii,loD,ng,od,p3,p7,so]
         ·linarith only[bn,hv,iv,od,p0,p3,p5,so,ve]
       ·linarith only[ay,bi,eu,gr0,hv,hw,ii,loD,ng,od,p3,so]
   rcases pp with ⟨gr0,_,bg,_,_⟩|⟨kr,nd,vr0,hu,hn,alt⟩|⟨wr,wl,ww,va0⟩
   ·exact normal gr0 bg
   ·have vc:v=0∨v=1∧a=1∧e=1∧2≤r:=vc0.imp_right fun hv=>⟨hv,av hv,ve0 hv,vr0 hv⟩
    have d2:8≤r∨2≤D:=by clear * - alt kr ii iv vn kn an gp1 nd;omega
    have nr:0≤D:=by clear * - hn nd;omega
    have ke:e≤k+i:=by clear * - kr so re0 bn vn eu;omega
    have ta:2*g+a≤w+r+8*(D+1)∨2*g≤r+i+16*(D+1):=by clear * - alt nd;omega
    have gt:2*g≤2*r+i+16*D+16:=by clear * - ta hw nr rn an;omega
    rcases vc with nv0|⟨hv,va,ve,vr⟩
    ·rcases d2 with dr|dd
     ·rcases ta with ta1|ta2
      ·linarith only[an,ay,bi,cn,eu,gp1,ii,kr,nr,so,ta1,vn]
      ·rcases evSplit73 erd (by decide) (3) with p3|p3
       ·linarith only[dr,eu,p3]
       ·rcases evStep73 (D) (0) with p4|p4
        ·linarith only[ay,bi,cn,eu,gp1,ii,kr,p4,so,ta2,vn]
        ·rcases evSplit73 gd (by decide) (1) with p5|p5
         ·linarith only[ay,bi,cn,eu,ii,kr,p3,p4,p5,so,vn]
         ·linarith only[ay,bi,eu,ii,kr,ng,p3,p5,so,ta2,vn]
     ·rcases ta with ta1|ta2
      ·linarith only[an,ay,bi,cn,dd,eu,gp1,ii,kr,so,ta1,vn]
      ·rcases evSplit73 gd (by decide) (1) with p3|p3
       ·linarith only[ay,bi,cn,dd,ii,ke,kr,nv0,p3,so]
       ·rcases evSplit73 cd (by decide) (0) with p4|p4
        ·linarith only[ng,p3,p4]
        ·linarith only[ay,bi,eu,gt,ii,kr,p4,rn,so,vn]
    ·rcases d2 with dr|dd
     ·rcases ta with ta1|ta2
      ·linarith only[ay,bi,cn,eu,gp1,hv,ii,kr,nr,so,ta1,va]
      ·rcases evSplit73 erd (by decide) (3) with p3|p3
       ·linarith only[dr,eu,p3]
       ·rcases evStep73 (D) (0) with p4|p4
        ·linarith only[ay,bi,cn,eu,gp1,hv,ii,kr,p4,so,ta2]
        ·rcases evSplit73 gd (by decide) (1) with p5|p5
         ·linarith only[ay,bi,cn,eu,hv,ii,kr,p3,p4,p5,so]
         ·linarith only[ay,bi,eu,hv,ii,kr,ng,p3,p5,so,ta2]
     ·rcases ta with ta1|ta2
      ·linarith only[ay,bi,cn,dd,eu,gp1,hv,ii,kr,so,ta1,va]
      ·rcases evSplit73 gd (by decide) (1) with p3|p3
       ·rcases evSplit73 erd (by decide) (0) with p4|p4
        ·linarith only[eu,p4,vr]
        ·linarith only[ay,bi,cn,dd,eu,hv,ii,kr,p3,p4,so]
       ·rcases evSplit73 cd (by decide) (0) with p4|p4
        ·linarith only[ng,p3,p4]
        ·linarith only[ay,bi,eu,gt,hv,ii,kr,p4,so,vr]
   ·exact normal (by clear * - hw wr an ii iv vn;omega) (.inr (by omega))
  rcases hg with g16|⟨ge,gr⟩
  ·rcases evStep73 (u) (2) with p0|p0
   ·rcases evSplit73 ud (by decide) (0) with p1|p1
    ·rcases evSplit73 erd (by decide) (7) with p2|p2
     ·linarith only[an,bn,eu,gp1,iv,od,p1,p2,so,ub,vn,we]
     ·rcases evStep73 (u) (0) with p3|p3
      ·linarith only[an,ay,bi,cn,eu,gp1,ii,loD,od,p3,so,vn,we]
      ·rcases evSplit73 hd (by decide) (0) with p4|p4
       ·rcases vc with nv0|⟨hv,va,ve⟩
        ·rcases evStep73 (r) (16) with p6|p6
         ·linarith only[ay,bi,cn,g16,ii,loD,od,p1,p2,p6,so,ub,vn]
         ·linarith only[ax,bi,cn,eu,g16,ii,loD,nv0,od,p3,p4,p6,we]
        ·rcases evStep73 (r) (17) with p6|p6
         ·linarith only[bn,gp1,hv,iv,od,p1,p6,so,ub,va,we]
         ·linarith only[ay,bi,cn,eu,g16,hv,ii,loD,od,p3,p6,va,we]
       ·rcases evStep73 (w-r) (-1) with p5|p5
        ·rcases vc with nv0|⟨hv,va,ve⟩
         ·linarith only[ax,bi,cn,eu,g16,ii,loD,nv0,od,p3,p5,we]
         ·rcases evStep73 (r) (17) with p7|p7
          ·linarith only[bn,gp1,hv,iv,od,p1,p7,so,ub,va,we]
          ·linarith only[bi,cn,eu,g16,hv,ii,loD,p4,p7,so,va,we]
        ·rcases evStep73 (i) (0) with p6|p6
         ·linarith only[bi,cn,g16,loD,od,p1,p2,p4,p5,p6,so,ub,vn]
         ·linarith only[an,ax,bi,cn,eu,g16,loD,p2,p6,so,vn,we]
    ·rcases evStep73 (w-r) (6) with p2|p2
     ·rcases vc with nv0|⟨hv,va,ve⟩
      ·rcases evStep73 (r) (13) with p4|p4
       ·linarith only[ay,bi,cn,eu,g16,ii,lo,nv0,od,p1,p2,p4,ua]
       ·rcases evSplit73 erd (by decide) (6) with p5|p5
        ·linarith only[eu,p4,p5]
        ·linarith only[ax,bi,cn,eu,g16,ii,lo,od,p0,p1,p5,so,vn,we]
      ·linarith only[ay,bi,cn,eu,gp1,hv,ii,lo,od,p0,p1,so,va,we]
     ·rcases evStep73 (r) (12) with p3|p3
      ·linarith only[an,bn,gp1,iv,od,p0,p3,so,vn,we]
      ·linarith only[ay,bi,cn,eu,g16,lo,od,p0,p1,p2,p3,so,vn]
   ·rcases vc with nv0|⟨hv,va,ve⟩
    ·rcases evStep73 (w-r) (10) with p2|p2
     ·rcases evStep73 (r) (11) with p3|p3
      ·linarith only[ay,bi,cn,eu,g16,ii,loD,nv0,od,p0,p2,p3]
      ·rcases evSplit73 erd (by decide) (5) with p4|p4
       ·linarith only[eu,p3,p4]
       ·rcases evSplit73 hd (by decide) (1) with p5|p5
        ·linarith only[ax,bi,cn,g16,ii,loD,nv0,od,p0,p2,p4,p5,we]
        ·rcases evStep73 (r) (13) with p6|p6
         ·linarith only[bi,cn,eu,g16,ii,loD,nv0,od,p0,p2,p5,p6]
         ·rcases evSplit73 erd (by decide) (6) with p7|p7
          ·linarith only[eu,p6,p7]
          ·linarith only[ax,bi,cn,eu,g16,ii,loD,nv0,od,p0,p7,we,wp]
     ·rcases evStep73 (r) (10) with p3|p3
      ·linarith only[an,gp1,iv,p3,vn,we,wu]
      ·rcases evStep73 (i) (0) with p4|p4
       ·rcases evSplit73 erd (by decide) (5) with p5|p5
        ·linarith only[g16,p2,p3,p4,p5,wp]
        ·linarith only[en,g16,p2,p4,p5,wp]
       ·rcases evStep73 (w-r) (11) with p5|p5
        ·linarith only[ax,bi,cn,eu,g16,loD,nv0,od,p0,p4,p5,we]
        ·linarith only[ax,bi,cn,g16,iv,loD,nv0,od,p0,p3,p5,we,wp]
    ·linarith only[ay,bi,cn,eu,g16,hv,ii,loD,od,p0,va,we,wu]
  ·rcases evSplit73 cd (by decide) (0) with p0|p0
   ·linarith only[ge,ng,p0]
   ·rcases evSplit73 ud (by decide) (3) with p1|p1
    ·rcases evSplit73 gd (by decide) (2) with p2|p2
     ·rcases evStep73 (u) (5) with p3|p3
      ·rcases evSplit73 erd (by decide) (10) with p4|p4
       ·linarith only[an,bn,eu,ge,iv,od,p3,p4,so,vn,we]
       ·linarith only[ay,bi,eu,ii,loD,od,p0,p2,p3,p4,so,vn]
      ·linarith only[ay,bi,eu,ii,loD,od,p0,p2,p3,so,vn,wu]
     ·linarith only[an,ay,bi,eu,ii,loD,od,p0,p1,p2,so,ub,vn,we]
    ·rcases evSplit73 gd (by decide) (3) with p2|p2
     ·linarith only[ax,bi,eu,ii,lo,od,p0,p1,p2,so,vn,we,wu]
     ·linarith only[an,ay,bi,eu,ii,loD,ng,p2,so,vn,we,wu]
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end ProofsEvenHigh72
