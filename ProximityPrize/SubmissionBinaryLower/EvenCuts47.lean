import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.TZH4New66
import ProximityPrize.SubmissionBinaryLower.Layer74
import ProximityPrize.SubmissionBinaryLower.EvenLocal72
import ProximityPrize.SubmissionBinaryLower.Root67
import ProximityPrize.SubmissionBinaryLower.PayD53
import ProximityPrize.SubmissionBinaryLower.GateRows75
set_option Elab.async false
set_option linter.all false
section ProofsEvenMid72
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.ucl
variable {i b v k r e w a g c D:ℤ}
theorem kTW (h:kqs true i b v k r e w a g c D) (pol:g=0->2*w-2*i<=a):
  105306*v-100010*i+(-11276)*b<=58367*k+29540*r-41633*w-87902*e+8879*(a-a%2)+12454*c+93565*(if 0<g then e else 0)-11387*g+91121*D:=by
  obtain ⟨⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,km,gd,cs⟩,gn,hc,fr⟩:=h
  have re0:e<=r:=by clear * - rn er eu;omega
  have erd:2∣r-e:=Int.dvd_of_emod_eq_zero er
  have ng:g<=c+16:=by clear * - hc;omega
  have cd:32∣c:=by clear * - gd hc;omega
  have ax:a-1<=a-a%2:=by omega
  have ay:0<=a-a%2:=by clear * - an;omega
  have hd:2∣a-a%2:=by omega
  have vc0:v=0\/v=1:=by clear * - ii iv vn;omega
  simp only[if_true] at fr
  obtain ⟨z,u,n,_,_,zn,_,zd,ord,lo,parts⟩:=fr
  norm_num at parts zd ord
  have loD:-1<=D:=by clear * - lo;omega
  rcases parts with ⟨gz,hw,neg,three,away⟩|⟨gp,zz,ve0,pp⟩
  ·have ap:=pol gz
   have hsq:2*w-2*i<=a-a%2:=by clear * - ap;omega
   have od:8*(u-z/8)=k-r+w:=by clear * - ord zd;omega
   have ua:0<=(u-z/8)%2:=by omega
   have ub:(u-z/8)%2<=1:=by omega
   have ud:2∣u-z/8-(u-z/8)%2:=by omega
   have l0: -((u-z/8)%2)<=D:=by clear * - lo zd;omega
   simp only[if_neg (show ¬0<g by omega)]
   rcases vc0 with h0|hv
   ·rcases le_or_gt 0 w with wp|hwneg
    ·rcases away with aw|aw
     ·rcases uh2 ud (by decide) (-1) with hh0|hh0
      ·linarith only[aw,ay,bn,cn,eu,gz,h0,hh0,ii,kn,od,so,ub]
      ·rcases uh2 hd (by decide) (0) with hh1|hh1
       ·linarith only[aw,bn,cn,gz,h0,hh0,hh1,hsq,ii,od,re0,so,ua]
       ·rcases ugX (w) (0) with hh2|hh2
        ·linarith only[aw,bn,cn,gz,h0,hh0,hh1,hh2,ii,kn,od,re0,ua]
        ·rcases uh2 ud (by decide) (0) with hh3|hh3
         ·rcases ugX ((u-z/8)) (0) with hh4|hh4
          ·rcases uh2 erd (by decide) (0) with hh5|hh5
           ·rcases ugX (D) (0) with hh6|hh6
            ·rcases ugX (i) (0) with hh7|hh7
             ·linarith only[bn,eu,hh2,hh4,hh5,hh7,od,so,vn]
             ·rcases ugX (w) (1) with hh8|hh8
              ·linarith only[aw,bn,cn,gz,h0,hh1,hh6,hh7,hh8,re0,rn]
              ·linarith only[bn,eu,hh4,hh5,hh8,iv,od,so,vn]
            ·linarith only[bn,cn,eu,gz,hh1,hh4,hh6,ii,od,re0,so,vn]
           ·linarith only[aw,bn,cn,eu,gz,hh4,hh5,hsq,ii,od,so,vn]
          ·linarith only[bn,cn,eu,gz,h0,hh1,hh4,hw,ii,loD,od,so]
         ·linarith only[bn,cn,eu,gz,h0,hh1,hh3,hw,ii,loD,od,so,ua]
     ·rcases uh2 ud (by decide) (-1) with hh0|hh0
      ·linarith only[ay,bn,cn,eu,gz,h0,hh0,ii,kn,loD,od,so,ub]
      ·rcases uh2 hd (by decide) (0) with hh1|hh1
       ·linarith only[bn,cn,gz,h0,hh0,hh1,hsq,ii,l0,od,re0,so,ua]
       ·rcases ugX (w) (0) with hh2|hh2
        ·linarith only[bn,cn,gz,h0,hh0,hh1,hh2,ii,kn,l0,od,re0,ua]
        ·rcases uh2 ud (by decide) (0) with hh3|hh3
         ·rcases ugX ((u-z/8)) (0) with hh4|hh4
          ·rcases uh2 erd (by decide) (0) with hh5|hh5
           ·rcases ugX (D) (0) with hh6|hh6
            ·rcases ugX (i) (0) with hh7|hh7
             ·linarith only[bn,eu,hh2,hh4,hh5,hh7,od,so,vn]
             ·rcases ugX (w) (1) with hh8|hh8
              ·linarith only[bn,cn,gz,h0,hh0,hh1,hh6,hh7,hh8,kn,l0,od,re0]
              ·linarith only[bn,eu,hh4,hh5,hh8,iv,od,so,vn]
            ·linarith only[bn,cn,eu,gz,hh1,hh4,hh6,ii,od,re0,so,vn]
           ·linarith only[bn,cn,eu,gz,hh0,hh4,hh5,hsq,ii,l0,od,so,vn]
          ·linarith only[bn,cn,eu,gz,h0,hh1,hh4,hw,ii,loD,od,so]
         ·linarith only[bn,cn,eu,gz,h0,hh1,hh3,hw,ii,loD,od,so,ua]
    ·have wn:w<= -1:=by omega
     have neg:=neg (by omega)
     rcases away with aw|aw
     ·linarith only[aw,ay,bn,cn,eu,gz,h0,ii,neg,re0,wn]
     ·linarith only[aw,ay,bn,cn,eu,gz,h0,ii,neg,rn,wn]
   ·have va:=av hv
    have vr:=(three hv).1
    have vl:=(three hv).2.1
    rcases le_or_gt 0 w with wp|hwneg
    ·rcases away with aw|aw
     ·rcases uh2 erd (by decide) (0) with hh0|hh0
      ·linarith only[eu,hh0,vr]
      ·linarith only[aw,ay,bn,cn,eu,gz,hh0,hv,ii,so,vl]
     ·rcases uh2 erd (by decide) (0) with hh0|hh0
      ·linarith only[eu,hh0,vr]
      ·linarith only[aw,ay,bn,cn,eu,gz,hh0,hv,iv,so,wp]
    ·have wn:w<= -1:=by omega
     have neg:=neg (by omega)
     have tr:1<=k+w:=(three hv).2.2 (by omega)
     rcases away with aw|aw
     ·linarith only[aw,ay,bn,cn,eu,gz,hv,ii,tr,vr,wn]
     ·linarith only[aw,ay,bn,cn,eu,gz,hv,ii,tr,vr,wn]
  ·have a7:16<=g:=by clear * - gp gd;omega
   have pos:0<g:=by omega
   have od:8*u=k-r+w:=by clear * - ord zz;omega
   have ua:0<=u%2:=by omega
   have ub:u%2<=1:=by omega
   have ud:2∣u-u%2:=by omega
   have vc:v=0\/v=1/\a=1/\e=1:=vc0.imp_right fun hv=>⟨hv,av hv,ve0 hv⟩
   simp only[if_pos pos]
   rcases vc with h0|⟨hv,va,ve⟩
   ·rcases cs with hw|⟨we,wu,wp,hg⟩
    ·rcases pp with ⟨gr,f1,f2,hc2,hc3⟩|⟨kh,lg,vr,un,np,nv0⟩|⟨we,wu,wp,va2⟩
     ·rcases f1 with hh|hh
      ·linarith only[ay,bn,cn,en,a7,gr,hw,ii,loD,so,vn]
      ·linarith only[ay,bn,cn,en,a7,gr,hw,ii,loD,so,vn]
     ·have ma:0<=n%2:=by omega
      have mb:n%2<=1:=by omega
      have nd:2∣n-n%2:=by omega
      have nr:0<=D:=by clear * - np lg;omega
      rcases nv0 with mv|mv
      ·linarith only[an,ay,bn,cn,en,a7,iv,lg,mb,mv,od,rn,so,un,vn]
      ·rcases uh2 nd (by decide) (0) with hh0|hh0
       ·linarith only[ay,bn,cn,en,a7,hh0,iv,lg,mb,mv,od,so,un,vn]
       ·linarith only[ay,bn,cn,en,hh0,ii,lg,ng,od,rn,so,un,vn]
     ·rcases ugX (D) (1) with hh0|hh0
      ·rcases ugX (w) (16) with hh1|hh1
       ·linarith only[an,ay,bn,cn,en,a7,hh1,ii,loD,so,vn,we]
       ·rcases uh2 ud (by decide) (0) with hh2|hh2
        ·linarith only[ay,bn,en,a7,hh1,hh2,iv,loD,ng,od,so,ub,vn]
        ·rcases uh2 erd (by decide) (6) with hh3|hh3
         ·rcases ugX (w) (19) with hh4|hh4
          ·linarith only[an,ay,bn,cn,a7,h0,hh2,hh3,hh4,ii,lo,od,ua,we]
          ·rcases uh2 ud (by decide) (1) with hh5|hh5
           ·rcases ugX (u) (2) with hh6|hh6
            ·rcases ugX (D) (0) with hh7|hh7
             ·rcases ugX (i) (0) with hh8|hh8
              ·linarith only[bn,eu,hh3,hh4,hh6,hh8,od,so,vn]
              ·rcases ugX (k) (8) with hh9|hh9
               ·linarith only[bn,hh4,hh9,iv,so,vn]
               ·linarith only[ay,bn,cn,eu,h0,hh2,hh3,hh6,hh8,hh9,lo,ng,od]
             ·linarith only[ay,bn,cn,en,hh4,hh6,hh7,iv,ng,od,so,vn]
            ·rcases ugX (w) (20) with hh7|hh7
             ·linarith only[an,ay,bn,cn,en,a7,h0,hh6,hh7,ii,loD,od,we]
             ·rcases uh2 erd (by decide) (5) with hh8|hh8
              ·rcases ugX (w) (21) with hh9|hh9
               ·linarith only[an,ay,bn,cn,a7,h0,hh6,hh8,hh9,ii,loD,od,we]
               ·rcases uh2 cd (by decide) (0) with hh10|hh10
                ·rcases uh2 erd (by decide) (4) with hh11|hh11
                 ·linarith only[an,eu,a7,hh11,iv,vn,we,wu]
                 ·rcases ugX (D) (-1) with hh12|hh12
                  ·rcases ugX (k) (12) with hh13|hh13
                   ·linarith only[hh10,hh13,hh6,hh8,iv,ng,od,vn,wp,wu]
                   ·rcases ugX (i) (0) with hh14|hh14
                    ·linarith only[eu,hh10,hh14,hh8,hh9,ng,wp]
                    ·linarith only[ay,bn,cn,eu,h0,hh13,hh14,hh5,hh8,loD,ng,od,ub]
                  ·linarith only[ay,bn,hh10,hh12,hh6,hh8,hh9,ng,od,vn,wp,wu]
                ·linarith only[an,ay,bn,eu,hh10,hh8,iv,loD,so,vn,we,wu]
              ·rcases ugX (w) (21) with hh9|hh9
               ·linarith only[ay,bn,cn,en,h0,hh6,hh8,hh9,ii,loD,ng,od]
               ·rcases uh2 hd (by decide) (0) with hh10|hh10
                ·rcases uh2 cd (by decide) (0) with hh11|hh11
                 ·linarith only[ax,en,hh10,hh11,hh8,hh9,ng,we]
                 ·linarith only[an,ay,bn,eu,hh11,hh3,iv,loD,so,vn,we,wu]
                ·rcases ugX (w) (22) with hh11|hh11
                 ·linarith only[bn,cn,en,h0,hh10,hh11,hh6,hh8,ii,loD,ng,od]
                 ·rcases uh2 cd (by decide) (0) with hh12|hh12
                  ·rcases ugX (D) (-1) with hh13|hh13
                   ·rcases ugX (k) (13) with hh14|hh14
                    ·rcases ugX (i) (0) with hh15|hh15
                     ·linarith only[hh11,hh12,hh14,hh15,hh3,hh6,ng,od,wp]
                     ·rcases ugX (k) (12) with hh16|hh16
                      ·linarith only[en,hh12,hh16,hh6,hh8,iv,ng,od,vn,wp]
                      ·linarith only[ax,bn,en,h0,hh12,hh15,hh16,hh5,hh8,loD,ng,od,ub,we]
                    ·linarith only[ax,bn,h0,hh11,hh12,hh14,hh3,hh5,ii,loD,ng,od,ub,we]
                   ·linarith only[bn,en,h0,hh10,hh11,hh12,hh13,hh6,hh8,ng,od,wp]
                  ·linarith only[an,bn,eu,hh10,hh12,hh3,iv,loD,so,vn,we,wu]
           ·linarith only[an,ay,bn,cn,eu,hh3,hh5,iv,lo,od,ua,vn,we,wu]
         ·rcases uh2 hd (by decide) (0) with hh4|hh4
          ·rcases uh2 cd (by decide) (0) with hh5|hh5
           ·linarith only[ax,bn,en,h0,hh2,hh3,hh4,hh5,ii,lo,ng,od,so,we]
           ·rcases uh2 ud (by decide) (2) with hh6|hh6
            ·linarith only[an,ay,bn,en,hh5,hh6,iv,loD,od,so,ub,vn,we,wu]
            ·rcases uh2 gd (by decide) (2) with hh7|hh7
             ·linarith only[an,ay,bn,en,hh5,hh7,iv,loD,so,vn,we,wu]
             ·rcases uh2 ud (by decide) (3) with hh8|hh8
              ·linarith only[an,ay,bn,en,hh5,hh7,hh8,iv,loD,od,so,ub,vn,we]
              ·rcases uh2 cd (by decide) (1) with hh9|hh9
               ·rcases ugX (u) (8) with hh10|hh10
                ·linarith only[an,ay,bn,en,hh10,hh5,hh8,lo,ng,od,so,vn,we,wu]
                ·linarith only[ax,bn,en,hh10,hh4,hh9,ii,loD,ng,od,vn,we,wu]
               ·linarith only[an,ay,bn,en,hh9,iv,loD,ng,so,vn,we,wu]
          ·rcases ugX (u) (2) with hh5|hh5
           ·linarith only[bn,cn,en,hh2,hh3,hh4,hh5,ii,lo,ng,od,so,vn]
           ·rcases uh2 hd (by decide) (2) with hh6|hh6
            ·rcases uh2 cd (by decide) (0) with hh7|hh7
             ·linarith only[ax,bn,en,h0,hh3,hh5,hh6,hh7,ii,loD,ng,od,we]
             ·rcases uh2 ud (by decide) (3) with hh8|hh8
              ·rcases uh2 gd (by decide) (2) with hh9|hh9
               ·linarith only[an,bn,en,hh4,hh7,hh9,iv,loD,so,vn,we,wu]
               ·linarith only[an,bn,en,hh4,hh7,hh8,hh9,iv,loD,od,so,ub,vn,we]
              ·rcases uh2 cd (by decide) (1) with hh9|hh9
               ·linarith only[ax,bn,en,hh4,hh8,hh9,ii,lo,ng,od,so,vn,we,wu]
               ·linarith only[an,bn,en,hh4,hh9,iv,loD,ng,so,vn,we,wu]
            ·rcases ugX (w) (24) with hh7|hh7
             ·linarith only[bn,cn,en,h0,hh3,hh5,hh6,hh7,ii,loD,ng,od]
             ·rcases uh2 ud (by decide) (1) with hh8|hh8
              ·rcases uh2 cd (by decide) (0) with hh9|hh9
               ·rcases uh2 erd (by decide) (7) with hh10|hh10
                ·rcases ugX (i) (0) with hh11|hh11
                 ·linarith only[eu,hh10,hh11,hh7,hh9,ng,wp]
                 ·rcases ugX (w) (25) with hh12|hh12
                  ·linarith only[bn,cn,en,h0,hh11,hh12,hh3,hh5,hh6,loD,ng,od]
                  ·linarith only[bn,hh10,hh12,hh5,hh6,hh9,iv,loD,ng,od,vn,wp]
                ·linarith only[ax,bn,en,h0,hh10,hh5,hh9,ii,loD,ng,od,we,wp]
               ·linarith only[an,bn,en,hh6,hh8,hh9,iv,loD,od,so,ub,vn,we,wu]
              ·rcases uh2 cd (by decide) (0) with hh9|hh9
               ·linarith only[bn,en,h0,hh5,hh6,hh7,hh8,hh9,lo,ng,od,rn,wp]
               ·rcases uh2 ud (by decide) (3) with hh10|hh10
                ·linarith only[an,bn,en,hh10,hh6,hh9,iv,loD,od,so,ub,vn,we,wu]
                ·rcases uh2 cd (by decide) (1) with hh11|hh11
                 ·linarith only[ax,bn,en,hh10,hh11,hh6,ii,lo,ng,od,so,vn,we,wu]
                 ·linarith only[an,bn,en,hh11,hh6,iv,loD,ng,so,vn,we,wu]
      ·linarith only[an,ay,bn,cn,en,hh0,ng,rn,so,vn,we,wu]
    ·rcases ugX (D) (1) with hh0|hh0
     ·rcases ugX (w) (16) with hh1|hh1
      ·linarith only[an,ay,bn,cn,en,a7,hh1,ii,loD,so,vn,we]
      ·rcases uh2 ud (by decide) (0) with hh2|hh2
       ·linarith only[ay,bn,en,a7,hh1,hh2,iv,loD,ng,od,so,ub,vn]
       ·rcases uh2 erd (by decide) (6) with hh3|hh3
        ·rcases ugX (w) (19) with hh4|hh4
         ·linarith only[an,ay,bn,cn,a7,h0,hh2,hh3,hh4,ii,lo,od,ua,we]
         ·rcases uh2 ud (by decide) (1) with hh5|hh5
          ·rcases ugX (u) (2) with hh6|hh6
           ·rcases ugX (D) (0) with hh7|hh7
            ·rcases ugX (i) (0) with hh8|hh8
             ·linarith only[bn,eu,hh3,hh4,hh6,hh8,od,so,vn]
             ·rcases ugX (k) (8) with hh9|hh9
              ·linarith only[bn,hh4,hh9,iv,so,vn]
              ·linarith only[ay,bn,cn,eu,h0,hh2,hh3,hh6,hh8,hh9,lo,ng,od]
            ·linarith only[ay,bn,cn,en,hh4,hh6,hh7,iv,ng,od,so,vn]
           ·rcases ugX (w) (20) with hh7|hh7
            ·linarith only[an,ay,bn,cn,en,a7,h0,hh6,hh7,ii,loD,od,we]
            ·rcases uh2 erd (by decide) (5) with hh8|hh8
             ·rcases ugX (w) (21) with hh9|hh9
              ·linarith only[an,ay,bn,cn,a7,h0,hh6,hh8,hh9,ii,loD,od,we]
              ·rcases uh2 cd (by decide) (0) with hh10|hh10
               ·rcases uh2 erd (by decide) (4) with hh11|hh11
                ·linarith only[an,eu,a7,hh11,iv,vn,we,wu]
                ·rcases ugX (D) (-1) with hh12|hh12
                 ·rcases ugX (k) (12) with hh13|hh13
                  ·linarith only[hh10,hh13,hh6,hh8,iv,ng,od,vn,wp,wu]
                  ·rcases ugX (i) (0) with hh14|hh14
                   ·linarith only[eu,hh10,hh14,hh8,hh9,ng,wp]
                   ·linarith only[ay,bn,cn,eu,h0,hh13,hh14,hh5,hh8,loD,ng,od,ub]
                 ·linarith only[ay,bn,hh10,hh12,hh6,hh8,hh9,ng,od,vn,wp,wu]
               ·linarith only[an,ay,bn,eu,hh10,hh8,iv,loD,so,vn,we,wu]
             ·rcases ugX (w) (21) with hh9|hh9
              ·linarith only[ay,bn,cn,en,h0,hh6,hh8,hh9,ii,loD,ng,od]
              ·rcases uh2 hd (by decide) (0) with hh10|hh10
               ·rcases uh2 cd (by decide) (0) with hh11|hh11
                ·linarith only[ax,en,hh10,hh11,hh8,hh9,ng,we]
                ·linarith only[an,ay,bn,eu,hh11,hh3,iv,loD,so,vn,we,wu]
               ·rcases ugX (w) (22) with hh11|hh11
                ·linarith only[bn,cn,en,h0,hh10,hh11,hh6,hh8,ii,loD,ng,od]
                ·rcases uh2 cd (by decide) (0) with hh12|hh12
                 ·rcases ugX (D) (-1) with hh13|hh13
                  ·rcases ugX (k) (13) with hh14|hh14
                   ·rcases ugX (i) (0) with hh15|hh15
                    ·linarith only[hh11,hh12,hh14,hh15,hh3,hh6,ng,od,wp]
                    ·rcases ugX (k) (12) with hh16|hh16
                     ·linarith only[en,hh12,hh16,hh6,hh8,iv,ng,od,vn,wp]
                     ·linarith only[ax,bn,en,h0,hh12,hh15,hh16,hh5,hh8,loD,ng,od,ub,we]
                   ·linarith only[ax,bn,h0,hh11,hh12,hh14,hh3,hh5,ii,loD,ng,od,ub,we]
                  ·linarith only[bn,en,h0,hh10,hh11,hh12,hh13,hh6,hh8,ng,od,wp]
                 ·linarith only[an,bn,eu,hh10,hh12,hh3,iv,loD,so,vn,we,wu]
          ·linarith only[an,ay,bn,cn,eu,hh3,hh5,iv,lo,od,ua,vn,we,wu]
        ·rcases uh2 hd (by decide) (0) with hh4|hh4
         ·rcases uh2 cd (by decide) (0) with hh5|hh5
          ·linarith only[ax,bn,en,h0,hh2,hh3,hh4,hh5,ii,lo,ng,od,so,we]
          ·rcases uh2 ud (by decide) (2) with hh6|hh6
           ·linarith only[an,ay,bn,en,hh5,hh6,iv,loD,od,so,ub,vn,we,wu]
           ·rcases uh2 gd (by decide) (2) with hh7|hh7
            ·linarith only[an,ay,bn,en,hh5,hh7,iv,loD,so,vn,we,wu]
            ·rcases uh2 ud (by decide) (3) with hh8|hh8
             ·linarith only[an,ay,bn,en,hh5,hh7,hh8,iv,loD,od,so,ub,vn,we]
             ·rcases uh2 cd (by decide) (1) with hh9|hh9
              ·rcases ugX (u) (8) with hh10|hh10
               ·linarith only[an,ay,bn,en,hh10,hh5,hh8,lo,ng,od,so,vn,we,wu]
               ·linarith only[ax,bn,en,hh10,hh4,hh9,ii,loD,ng,od,vn,we,wu]
              ·linarith only[an,ay,bn,en,hh9,iv,loD,ng,so,vn,we,wu]
         ·rcases ugX (u) (2) with hh5|hh5
          ·linarith only[bn,cn,en,hh2,hh3,hh4,hh5,ii,lo,ng,od,so,vn]
          ·rcases uh2 hd (by decide) (2) with hh6|hh6
           ·rcases uh2 cd (by decide) (0) with hh7|hh7
            ·linarith only[ax,bn,en,h0,hh3,hh5,hh6,hh7,ii,loD,ng,od,we]
            ·rcases uh2 ud (by decide) (3) with hh8|hh8
             ·rcases uh2 gd (by decide) (2) with hh9|hh9
              ·linarith only[an,bn,en,hh4,hh7,hh9,iv,loD,so,vn,we,wu]
              ·linarith only[an,bn,en,hh4,hh7,hh8,hh9,iv,loD,od,so,ub,vn,we]
             ·rcases uh2 cd (by decide) (1) with hh9|hh9
              ·linarith only[ax,bn,en,hh4,hh8,hh9,ii,lo,ng,od,so,vn,we,wu]
              ·linarith only[an,bn,en,hh4,hh9,iv,loD,ng,so,vn,we,wu]
           ·rcases ugX (w) (24) with hh7|hh7
            ·linarith only[bn,cn,en,h0,hh3,hh5,hh6,hh7,ii,loD,ng,od]
            ·rcases uh2 ud (by decide) (1) with hh8|hh8
             ·rcases uh2 cd (by decide) (0) with hh9|hh9
              ·rcases uh2 erd (by decide) (7) with hh10|hh10
               ·rcases ugX (i) (0) with hh11|hh11
                ·linarith only[eu,hh10,hh11,hh7,hh9,ng,wp]
                ·rcases ugX (w) (25) with hh12|hh12
                 ·linarith only[bn,cn,en,h0,hh11,hh12,hh3,hh5,hh6,loD,ng,od]
                 ·linarith only[bn,hh10,hh12,hh5,hh6,hh9,iv,loD,ng,od,vn,wp]
               ·linarith only[ax,bn,en,h0,hh10,hh5,hh9,ii,loD,ng,od,we,wp]
              ·linarith only[an,bn,en,hh6,hh8,hh9,iv,loD,od,so,ub,vn,we,wu]
             ·rcases uh2 cd (by decide) (0) with hh9|hh9
              ·linarith only[bn,en,h0,hh5,hh6,hh7,hh8,hh9,lo,ng,od,rn,wp]
              ·rcases uh2 ud (by decide) (3) with hh10|hh10
               ·linarith only[an,bn,en,hh10,hh6,hh9,iv,loD,od,so,ub,vn,we,wu]
               ·rcases uh2 cd (by decide) (1) with hh11|hh11
                ·linarith only[ax,bn,en,hh10,hh11,hh6,ii,lo,ng,od,so,vn,we,wu]
                ·linarith only[an,bn,en,hh11,hh6,iv,loD,ng,so,vn,we,wu]
     ·linarith only[an,ay,bn,cn,en,hh0,ng,rn,so,vn,we,wu]
   ·rcases cs with hw|⟨we,wu,wp,hg⟩
    ·rcases pp with ⟨gr,f1,f2,hc2,hc3⟩|⟨kh,lg,vr,un,np,nv0⟩|⟨we,wu,wp,va2⟩
     ·rcases f1 with hh|hh
      ·linarith only[ay,bn,cn,a7,gr,hv,hw,ii,loD,so,ve]
      ·linarith only[ay,bn,cn,a7,gr,hv,hw,ii,loD,so,ve]
     ·have ma:0<=n%2:=by omega
      have mb:n%2<=1:=by omega
      have nd:2∣n-n%2:=by omega
      have nr:0<=D:=by clear * - np lg;omega
      specialize vr hv
      rcases nv0 with mv|mv
      ·linarith only[ay,bn,cn,a7,hv,iv,lg,mb,mv,od,so,un,va,ve,vr]
      ·rcases uh2 nd (by decide) (0) with hh0|hh0
       ·linarith only[ay,bn,cn,a7,hh0,hv,iv,lg,mb,mv,od,so,un,ve]
       ·linarith only[ay,bn,cn,hh0,hv,ii,lg,ng,od,so,un,ve,vr]
     ·rcases uh2 ud (by decide) (0) with hh0|hh0
      ·linarith only[ay,bn,cn,a7,hh0,hv,iv,loD,od,so,ub,va,ve,we]
      ·rcases uh2 erd (by decide) (5) with hh1|hh1
       ·linarith only[eu,a7,hh1,hv,iv,va,we,wu]
       ·rcases ugX (u) (2) with hh2|hh2
        ·linarith only[ay,bn,cn,a7,hh0,hh2,hv,iv,lo,od,so,va,ve,we]
        ·rcases uh2 cd (by decide) (0) with hh3|hh3
         ·linarith only[ay,bn,hh1,hh2,hh3,hv,ii,loD,ng,od,va,ve,we]
         ·rcases uh2 ud (by decide) (3) with hh4|hh4
          ·linarith only[ay,bn,hh3,hh4,hv,iv,loD,od,so,ub,va,ve,we,wu]
          ·linarith only[ay,bn,hh4,hv,ii,lo,loD,ng,od,so,va,ve,we,wu]
    ·rcases uh2 ud (by decide) (0) with hh0|hh0
     ·linarith only[ay,bn,cn,a7,hh0,hv,iv,loD,od,so,ub,va,ve,we]
     ·rcases uh2 erd (by decide) (5) with hh1|hh1
      ·linarith only[eu,a7,hh1,hv,iv,va,we,wu]
      ·rcases ugX (u) (2) with hh2|hh2
       ·linarith only[ay,bn,cn,a7,hh0,hh2,hv,iv,lo,od,so,va,ve,we]
       ·rcases uh2 cd (by decide) (0) with hh3|hh3
        ·linarith only[ay,bn,hh1,hh2,hh3,hv,ii,loD,ng,od,va,ve,we]
        ·rcases uh2 ud (by decide) (3) with hh4|hh4
         ·linarith only[ay,bn,hh3,hh4,hv,iv,loD,od,so,ub,va,ve,we,wu]
         ·linarith only[ay,bn,hh4,hv,ii,lo,loD,ng,od,so,va,ve,we,wu]
end ProximityPrize.SubmissionBinaryLower.ucl
end ProofsEvenMid72
namespace ProximityPrize.SubmissionBinaryLower.ucl
open Polynomial ubl ubY ucB ubQ
open ufC ube BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 4000000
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
theorem kU9 {kind:TerminalSiteKind} {n:TerminalPointNumbers} {b c P:ℤ}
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
  exact ⟨cn,hg'.imp_right <| Or.imp_right fun h=> ⟨h,(hg'' h).1⟩⟩
 refine ⟨s,pr.leading_nonneg,fun h=> (h3 h).2.1,split.1,hp,hg,?_⟩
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
def uwR (A0 A1 V D0 U F W AA C0 GG:ℤ) (x:ℕ->ℚ) (z cost:ℚ):Prop:=
 V*x 6-A0*(x 4+x 5)+A1*x 5<=D0*(x 10/2)+U*x_C x-W*(x_B x-x 14)-
  F*xKB x+AA*(x 8-z)+C0*((x_B x-524288)+xKB x/4)+cost-GG*x_B x
abbrev u9W (x:ℕ->ℚ) (z db pole back dt:ℚ):Prop:=
 uwR 202568 113359 84205 16375 54000 25000 44250 0 18125 0 x z 0\/
 (∃j:ℚ,ucG.kNA (xKB x) j/\
  uwR 9178672 4589904 4415204 2397478 1215826 2613304 1715826 386696 517087 465826 x z (2886696*j)/\
  uwR 100010 (-11276) 105306 58367 29540 87902 41633 8879 12454 11387 x z (93565*j)/\
  uwR 100000 0 117443 57927 29656 87583 42073 11752 13110 11031 x z (98671*j+0*back+(-14463)*db+(-22176)*dt+(0)*(pole-2*dt))/\
  uwR 100000 0 99350 53033 28176 55683 38118 7184 11602 11049 x z (60107*j+354*back+(-43908)*db+(0)*dt+(-16189)*(pole-2*dt))/\xKB x<=15232)\/
 (15232<=xKB x/\uwR 100010 (-11276) 105306 58367 29540 87902 41633 8879 12454 11387 x z
   (93565*((2097152+133*xKB x)/320)))\/
 (31600<=xKB x/\uwR 3205167044 1602654522 1526070290 882150250 374611750 1063414000 471285750 48337000 90631875 229600750 x z 0)
def kUf (data:A.TerminalData B r) (j:ℕ):Prop:=
 ∀ (x:L) (m:ℤ) {kind:TerminalSiteKind},TerminalPointRows kind (data.pointNumbers x m) →
  let n:=data.pointNumbers x m
  ((2^j:ℕ):ℤ)∣2*(n.secondDenominator+n.determinantRoot-
   (2*n.terminalDenominator+n.finalSource)+(n.secondNumerator-n.firstDirection))
theorem z5Y {db dt d b cash:ℤ} {kind:TerminalSiteKind} {n:TerminalPointNumbers}
 (mv:ukf db dt d kind n) (pr:TerminalPointRows kind n)
 (bi:b<=kind.lowAllowance) (bcz:kind=.zero->b=0)
 (so:4*kind.threeCredit-3*kind.lowAllowance+b<=n.resultantDirection)
 (dn:0<=db) (pn:0<=cash) (pay:up7 kind n db dt cash):
 kUm kind.lowAllowance b kind.threeCredit n.determinantRoot
 (2*n.terminalDenominator+n.finalSource) n.finalSource (n.secondNumerator-n.firstDirection)
 n.leading n.secondNumerator cash db d (dt-2*d):=by
 refine ⟨pn,?_⟩
 rcases mv with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,raw⟩|⟨rfl,rfl,B,m,raw⟩
 ·right
  have pl:=klD pr so pay
  have aa:=pl.lead
  have vv:=pl.low.2.1
  refine ⟨rfl,by omega,le_rfl,by omega,by have:=pl.so;omega,by have:=pl.basic.2.1;omega,?_⟩
  intro gp wr we _
  have h:=(pl.pay.litH gp wr we rfl).1
  unfold uct.HighLimit at h
  split at h <;> linarith only[h]
 ·left
  obtain ⟨hk,hr,hw,he⟩:=raw.paid pr
  exact ⟨raw.noG,rfl,by omega,raw.low,raw.three,by omega,by omega,by omega,he,dn⟩
 ·right
  have aa:=raw.a
  have tt:=raw.det
  have pp:=raw.pos
  have ss:=raw.so pr b bi bcz
  have vv:=raw.three
  exact ⟨rfl,by omega,by omega,by omega,by omega,by omega,by intro _ _ _ hh;omega⟩
theorem kUh (data:A.TerminalData B r) (input:NativeInputs A r)
  (cut pole T₀:K[X]) (cn:cut≠0) (pn:pole≠0) (tn:T₀≠0) (moved:um0 data cut pole T₀)
  (level:((2^4:ℕ):ℤ)=8\/16<=((2^4:ℕ):ℤ))
  (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gPow:A.secondG B=J^(2^4)) (dPow:B.den=e^(2^4))
  (a9:kUf data 4)
  (f:EL) (fn:f≠0) (hf:rho data=f^8) (active:Bool) (flag:active=true ↔ xmE f≠0)
  (A0 A1 V D0 U F W AA C0 GG DD:ℤ) (hD:0<=DD) (off:active=false->DD=0)
  (hA:0<=A0) (hC:0<=C0)
  (M:ℤ) (cost:ℚ)
  (mb:∀sites:Finset L,(M:ℚ)*ucG.kz0 (A.secondG B) (k3t (C A.eta) B.num B.den) sites<=cost)
  (Ca Db Dt Du:ℤ) (ab:0<=Ca)
  (pay: ∀ {i b v k t y w a G c Ld cash db dt du:ℤ},
    kqs active i b v k t y w a G c Ld->(G=0->2*w-2*i<=a) →
     kUm i b v k t y w a G cash db dt du →
     V*v-A0*i+A1*b<=D0*k+U*t-W*w-F*y+AA*(a-a%2)+C0*c+M*(if 0<G then y else 0)-GG*G+DD*Ld+Ca*cash+Db*db+Dt*dt+Du*du):
  uwR A0 A1 V D0 U F W AA C0 GG (yR2 A B r)
   ((uby.denominator (D.gj 2)).natDegree:ℚ)
   (cost+Ca*(ujD D cut pole:ℚ)+Db*cut.natDegree+Dt*T₀.natDegree+Du*((pole.natDegree:ℚ)-2*T₀.natDegree)):=by
 let H:=((2^4:ℕ):ℤ)
 let g:=ext (planeMap (A.secondG B))
 let rv:=ext R
 let k:=ext A.terminalK
 let d:=ext (A.terminalD B)
 let y:=ext (A.terminalY B)
 let lead:=planeMap (D.gj 2)
 let logf:=xmE f/f
 let db:=ext (planeMap cut)
 let dt:=ext (planeMap pole)
 let ds:=ext (planeMap T₀)
 let sites:Finset L:=YKJ logf ∪ ((YKJ db ∪ YKJ dt ∪ YKJ ds) ∪ (
  ((((YKJ g ∪ YKJ rv) ∪ (YKJ k ∪ YKJ d)) ∪
   (YKJ y ∪ (uil D ∪ ui8 D))) ∪ YKJ (ext lead)) ∪
   ((D.gj 2).map jK).roots.toFinset))
 have sds:YKJ ds ⊆ sites:=by intro x hx;simp[sites,hx]
 have dgds:xdc ds=T₀.natDegree:=by rw[uec jK _ (plane_ne tn)];exact spatialDegree_algebraMap _
 have sdb:YKJ db ⊆ sites:=by intro x hx;simp[sites,hx]
 have sdt:YKJ dt ⊆ sites:=by intro x hx;simp[sites,hx]
 have dgdb:xdc db=cut.natDegree:=by rw[uec jK _ (plane_ne cn)];exact spatialDegree_algebraMap _
 have dgdt:xdc dt=pole.natDegree:=by rw[uec jK _ (plane_ne pn)];exact spatialDegree_algebraMap _
 have sg:YKJ g ⊆ sites:=by intro x hx;simp[sites,hx]
 have sr:YKJ rv ⊆ sites:=by intro x hx;simp[sites,hx]
 have sk:YKJ k ⊆ sites:=by intro x hx;simp[sites,hx]
 have sd:YKJ d ⊆ sites:=by intro x hx;simp[sites,hx]
 have sy:YKJ y ⊆ sites:=by intro x hx;simp[sites,hx]
 have sv:uil D ⊆ sites:=by intro x hx;simp[sites,hx]
 have sb:ui8 D ⊆ sites:=by intro x hx;simp[sites,hx]
 have sa:YKJ (ext lead) ⊆ sites:=by intro x hx;simp[sites,hx]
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
    AA*(ord x (ext lead)-odd x)+C0*uf0 4 J x+M*(if 0<ord x g then ord x y else 0)-GG*ord x g+DD*ord x logf+
    Ca*(uhB D cut pole x:ℤ)+Db*ord x db+Dt*ord x ds+Du*(ord x dt-2*ord x ds):=by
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
  have a8:H∣n.secondNumerator:=Int.dvd_iff_emod_eq_zero.mpr hg.2.1
  have a7:H∣n.secondDenominator:=Int.dvd_iff_emod_eq_zero.mpr hz.2.1
  have hc:uf0 4 J x=n.secondNumerator-H*((n.secondNumerator/H)%2):=by
   change uf0 4 J x =
    ord x (ext (planeMap (A.secondG B)))-H*(ord x (ext (planeMap (A.secondG B)))/H % 2)
   have hd':((2^4:ℕ):ℤ)∣ord x (ext (planeMap (A.secondG B))):=a8
   dsimp only[H]
   rw[hg.2.2.1,mul_sub,Int.mul_ediv_cancel' hd']
  have km:H∣2*(n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
    (n.secondNumerator-n.firstDirection)):=by
   have h:=a9 x m pr
   dsimp only at h
   rw[show 2*(n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
    (n.secondNumerator-n.firstDirection)) =
    2*(n.secondDenominator+n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
    (n.secondNumerator-n.firstDirection))-2*n.secondDenominator by ring]
   exact dvd_sub h (dvd_mul_of_dvd_right a7 2)
  rw[ai,av]
  have es:=kU9 pr (u6G data input atSite pr) level a8 hc km
  have hs:=data.S_order_lower A B input.p0 input.bn input.qn input.p2 input.q2 input.r2
    input.Tn input.norm input.cap input.primitive x
  rw[ai,av] at hs
  have direct:=data.uso input.p0 input.bn input.qn input.p2 input.q2 input.r2 input.Tn
    input.norm input.width input.cap input.primitive x atSite 1 1 pr
  have ticket:=data.utH input.p2 input.q2 input.r2 1 1 x atSite pr input.bn input.qn direct
  rw[map_one,map_one,ord_one] at ticket
  have pl:=klD pr hs ticket
  have bcz:kind=.zero->uem D x=0:=by intro h;subst kind;exact up1 atSite
  have one:=VSQ (D:=D) x
  rw[ai] at one
  have dn:0<=ord x db:=by unfold db;rw[ucj];positivity
  have md:=data.uso input.p0 input.bn input.qn input.p2 input.q2 input.r2 input.Tn
    input.norm input.width input.cap input.primitive x atSite cut pole pr
  have mt:=data.utH input.p2 input.q2 input.r2 cut pole x atSite pr input.bn input.qn md
  refine pay ⟨es,pr.second_numerator_nonneg,hc,?_⟩ (fun h=>(pl.pay.tight h).1)
    (z5Y (moved x m kind atSite pr) pr one bcz hs dn (Int.natCast_nonneg _) mt)
  split
  ·rename_i act
   rw[←ai,←av]
   exact ⟨_,_,_,T60.flex_frame false data input 4 3 (by decide) (by decide) (by simp)
    J e Jn en gPow dPow f (flag.mp act) hf x⟩
  ·rename_i inactive
   have aj:xmE f=0:=by by_contra ne;exact inactive (flag.mpr ne)
   have fe:=(utr f fn).2.2.2.2.2.1 aj x
   have hr:=rho_order data x m pr
   dsimp only at hr
   rw[hf,ord_pow x fn] at hr
   push_cast at hr
   change 16 ∣ n.secondDenominator at a7
   change 8*ord x f=n.secondDenominator+n.determinantRoot-
    (2*n.terminalDenominator+n.finalSource)+(n.secondNumerator-n.firstDirection) at hr
   change 16 ∣ n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+(n.secondNumerator-n.firstDirection)
   clear * - a7 hr fe
   omega
 have logs:DD*(∑ x∈sites,ord x logf)<=0:=by
  by_cases act:active=true
  ·rw[ucW logf sites Finset.subset_union_left]
   exact mul_nonpos_of_nonneg_of_nonpos hD ((utG fn (flag.mp act)).trans (by decide))
  rw[off (Bool.eq_false_iff.mpr act)]
  simp
 have sum:=Finset.sum_le_sum hpoint
 simp only[Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
  ucW g sites sg,ucW rv sites sr,ucW k sites sk,
  ucW d sites sd,ucW y sites sy,uo9 D input.cap sites sv,
  urE D sites sb,osum,asum,ucW db sites sdb,ucW dt sites sdt,
  ucW ds sites sds,dgdb,dgdt,dgds] at sum
 have bd:(∑x∈sites,(uhB D cut pole x:ℤ))<=(ujD D cut pole:ℤ):=by exact_mod_cast usT D cut pole sites
 have cashle:=mul_le_mul_of_nonneg_left bd ab
 have low:=mul_le_mul_of_nonneg_left (umP D sites) hA
 have charge:=mul_le_mul_of_nonneg_left (u09 A B 4 J e Jn en df gPow dPow sites) hC
 obtain ⟨hg,hk,hy,hr,hd⟩:=utx data input.bn input.qn input.q2 input.width
 change xdc g=_ at hg
 change 2*xdc k=_ at hk
 change xdc y=_ at hy
 change xdc rv=_ at hr
 change 2*xdc d=_ at hd
 rw[hg,hy,hr] at sum
 let hits:ℤ:=∑x∈sites,if 0<ord x g then ord x y else 0
 have paid:(M:ℚ)*hits<=cost:=mb sites
 have row:
   4*(V*(D.n3:ℤ)-A0*((D.n0+D.n1:ℕ):ℤ)+A1*(D.n1:ℤ))<=
   2*D0*xdc (udG p q r)+
   4*U*(xdc A.P+xdc B.next+(k3t (C A.eta) B.num B.den).natDegree)-
   4*W*(524288+(B.den.natDegree:ℤ)-xdc R)-
   4*F*(k3t (C A.eta) B.num B.den).natDegree+
   4*AA*(((D.gj 2).natDegree:ℤ)-((uby.denominator (D.gj 2)).natDegree:ℤ))+
   C0*(4*(B.den.natDegree:ℤ)+(k3t (C A.eta) B.num B.den).natDegree)+4*M*hits-4*GG*(524288+(B.den.natDegree:ℤ))+
   4*Ca*(ujD D cut pole:ℤ)+4*Db*cut.natDegree+4*Dt*T₀.natDegree+4*Du*((pole.natDegree:ℤ)-2*T₀.natDegree):=by
  unfold hits
  linarith only[sum,cashle,low,charge,logs,congrArg (D0*·) hk,congrArg (U*·) hd]
 have qRow:=Int.cast_le (R:=ℚ).mpr row
 push_cast at qRow
 rw[uqq (A:=A) (B:=B) (r:=r),
  umx (A:=A) (B:=B) (r:=r),
  u5t (A:=A) (B:=B) (r:=r)] at qRow
 unfold uwR x_B
 simp only[yR2] at qRow ⊢
 push_cast
 linarith only[qRow,paid]
end
end ProximityPrize.SubmissionBinaryLower.ucl
