import ProximityPrize.SubmissionBinaryLower.EvenMid72
import ProximityPrize.SubmissionBinaryLower.TZH4New66
import ProximityPrize.SubmissionBinaryLower.Root67
import ProximityPrize.SubmissionBinaryLower.PayD53
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 8000000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.ucl
variable {i b v k r e w a g c D:ℤ}
def kUm (i b v k r e w a g cash db dt du:ℤ):Prop:=
 0<=cash/\((g=0/\dt=0/\du=a/\i=0/\v=0/\k=a+2*db/\r=a+db/\w= -db/\e=0/\0<=db)\/
 (db=0/\du=0/\0<=dt/\4*dt<=a-a%2/\3*dt-3*i+b<=2*k-w/\2*dt<=k+i/\
  (0<g->r<w->w=2*g+a-r->dt=0->5*(8*k-4*w+a+e)+15*e-42*i-31-15*a-20*max (2*r-w+1+e-a) (3*e+v-2*i)<=2*cash)))
theorem kUn {cash db dt du:ℤ} (h:kqs true i b v k r e w a g c D) (pol:g=0->2*w-2*i<=a)
 (mv:kUm i b v k r e w a g cash db dt du):
  117443*v-100000*i+0*b<=57927*k+29656*r-42073*w-87583*e+11752*(a-a%2)+13110*c+98671*(if 0<g then e else 0)-11031*g+88248*D+0*cash+(-14463)*db+(-22176)*dt+(0)*du:=by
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
  obtain ⟨non,raw|⟨rfl,rfl,tn,ak,sk,tk,lit⟩⟩:=mv
  ·obtain ⟨gz,dt0,du0,ii0,vv0,ke,re,we,ez,dn⟩:=raw
   have bp:b=0:=by omega
   have pos:0<=D:=by clear * - lo zd ord ke re we;omega
   simp only[if_neg (show ¬0<g by omega)]
   omega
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
      ·linarith only[ak,aw,ay,bn,cn,eu,gz,h0,hh0,kn,od,so,ub]
      ·rcases uh2 hd (by decide) (0) with hh1|hh1
       ·linarith only[ak,aw,cn,gz,h0,hh0,hh1,hsq,od,re0,ua]
       ·rcases uh2 erd (by decide) (0) with hh2|hh2
        ·rcases ugX ((u-z/8)) (0) with hh3|hh3
         ·rcases ugX (w) (0) with hh4|hh4
          ·linarith only[aw,cn,eu,gz,h0,hh0,hh1,hh4,ii,od,re0,tk,ua]
          ·rcases ugX (i) (0) with hh5|hh5
           ·linarith only[bn,eu,hh2,hh3,hh4,hh5,od,so,vn]
           ·rcases ugX (w) (1) with hh6|hh6
            ·linarith only[ak,aw,cn,gz,h0,hh0,hh1,hh5,hh6,od,re0,ua]
            ·linarith only[bn,eu,hh2,hh3,hh6,iv,od,so,vn]
         ·linarith only[aw,bn,cn,eu,gz,h0,hh1,hh2,hh3,hw,od,sk]
        ·linarith only[aw,bn,cn,eu,gz,h0,hh2,hsq,hw,sk,tn]
     ·rcases uh2 ud (by decide) (-1) with hh0|hh0
      ·linarith only[ak,aw,ay,bn,cn,eu,gz,h0,hh0,kn,od,so,ub]
      ·rcases uh2 hd (by decide) (0) with hh1|hh1
       ·linarith only[ak,cn,gz,h0,hh0,hh1,hsq,l0,od,re0,ua]
       ·rcases uh2 ud (by decide) (0) with hh2|hh2
        ·rcases ugX ((u-z/8)) (0) with hh3|hh3
         ·rcases ugX (w) (0) with hh4|hh4
          ·linarith only[bn,cn,eu,gz,h0,hh0,hh1,hh4,ii,l0,od,re0,sk,ua]
          ·rcases uh2 erd (by decide) (0) with hh5|hh5
           ·rcases ugX (i) (0) with hh6|hh6
            ·linarith only[bn,eu,hh3,hh4,hh5,hh6,od,sk,tn]
            ·rcases ugX (w) (1) with hh7|hh7
             ·linarith only[ak,cn,gz,h0,hh0,hh1,hh6,hh7,l0,od,re0,ua]
             ·linarith only[bn,eu,hh3,hh5,hh7,iv,od,so,vn]
           ·linarith only[bn,cn,eu,gz,h0,hh0,hh3,hh5,hsq,l0,od,sk,so]
         ·linarith only[bn,cn,eu,gz,h0,hh3,hsq,hw,loD,od,rn,sk]
        ·linarith only[bn,cn,eu,gz,h0,hh1,hh2,hw,loD,od,sk,tn,ua]
    ·have wn:w<= -1:=by omega
     have neg:=neg (by omega)
     rcases away with aw|aw
     ·linarith only[ak,aw,ay,cn,eu,gz,h0,ii,neg,re0,wn]
     ·linarith only[ak,aw,ay,cn,eu,gz,h0,ii,neg,rn,wn]
   ·have va:=av hv
    have vr:=(three hv).1
    have vl:=(three hv).2.1
    rcases le_or_gt 0 w with wp|hwneg
    ·rcases away with aw|aw
     ·rcases uh2 erd (by decide) (0) with hh0|hh0
      ·linarith only[eu,hh0,vr]
      ·linarith only[ak,aw,ay,bn,cn,eu,gz,hh0,hv,ii,so,vl]
     ·rcases uh2 erd (by decide) (0) with hh0|hh0
      ·linarith only[eu,hh0,vr]
      ·rcases uh2 ud (by decide) (-1) with hh1|hh1
       ·linarith only[ak,aw,ay,bn,cn,eu,gz,hh1,hv,iv,od,so,ub,wp]
       ·linarith only[ak,ay,cn,gz,hh0,hh1,hv,ii,l0,od,ua,vl]
    ·have wn:w<= -1:=by omega
     have neg:=neg (by omega)
     have tr:1<=k+w:=(three hv).2.2 (by omega)
     rcases away with aw|aw
     ·linarith only[ak,aw,ay,cn,eu,gz,hv,ii,tr,vr,wn]
     ·linarith only[ak,aw,ay,cn,eu,gz,hv,ii,tr,vr,wn]
  ·have a7:16<=g:=by clear * - gp gd;omega
   have pos:0<g:=by omega
   have od:8*u=k-r+w:=by clear * - ord zz;omega
   have ua:0<=u%2:=by omega
   have ub:u%2<=1:=by omega
   have ud:2∣u-u%2:=by omega
   have vc:v=0\/v=1/\a=1/\e=1:=vc0.imp_right fun hv=>⟨hv,av hv,ve0 hv⟩
   simp only[if_pos pos]
   rcases vc with h0|⟨hv,va,ve⟩
   ·have hi75 (we:w=2*g+a-r) (wu:w<=2*r+i-4*v) (wp:5*w<=4*g+4*r-2*e+5*i+2):117443*v-100000*i+0*b<=57927*k+29656*r-42073*w-87583*e+11752*(a-a%2)+13110*c+98671*e-11031*g+88248*D+0*cash+(-14463)*0+(-22176)*dt+(0)*0:=by
     rcases ugX (w) (16) with hh0|hh0
     ·linarith only[ak,an,ay,bn,cn,en,a7,h0,hh0,ii,loD,so,we]
     ·rcases uh2 ud (by decide) (0) with hh1|hh1
      ·linarith only[ak,ay,bn,cn,en,hh0,hh1,iv,loD,ng,od,so,ub,vn]
      ·rcases ugX (k) (8) with hh2|hh2
       ·linarith only[an,bn,a7,hh1,hh2,iv,od,so,ua,vn,we]
       ·rcases uh2 cd (by decide) (0) with hh3|hh3
        ·rcases uh2 hd (by decide) (3) with hh4|hh4
         ·rcases uh2 erd (by decide) (7) with hh5|hh5
          ·rcases ugX (u) (2) with hh6|hh6
           ·rcases ugX (w) (20) with hh7|hh7
            ·rcases uh2 hd (by decide) (0) with hh8|hh8
             ·rcases uh2 erd (by decide) (6) with hh9|hh9
              ·rcases ugX (D) (0) with hh10|hh10
               ·rcases ugX (i) (0) with hh11|hh11
                ·rcases ugX (w) (19) with hh12|hh12
                 ·linarith only[ak,an,ay,cn,a7,h0,hh1,hh10,hh12,hh9,ii,lo,od,we]
                 ·linarith only[bn,eu,hh11,hh12,hh6,hh9,od,so,vn]
                ·linarith only[ak,ay,cn,h0,hh1,hh11,hh2,hh6,hh7,hh9,lo,ng,od]
               ·linarith only[ak,an,ay,bn,cn,h0,hh10,hh2,hh6,hh9,ii,od,so,we]
              ·linarith only[ak,ax,bn,en,h0,hh1,hh3,hh8,hh9,ii,lo,ng,od,so,we]
             ·rcases uh2 erd (by decide) (6) with hh9|hh9
              ·rcases ugX (i) (0) with hh10|hh10
               ·rcases ugX (w) (19) with hh11|hh11
                ·linarith only[ak,an,cn,a7,h0,hh1,hh11,hh8,hh9,ii,lo,od,ua,we]
                ·linarith only[bn,eu,hh10,hh11,hh6,hh9,od,so,vn]
               ·linarith only[bn,cn,en,h0,hh1,hh10,hh2,hh6,hh8,hh9,lo,ng,od,sk]
              ·linarith only[bn,cn,en,h0,hh1,hh6,hh8,hh9,lo,ng,od,sk,tn]
            ·linarith only[ax,bn,en,h0,hh1,hh2,hh3,hh6,hh7,lo,ng,od,sk,tn,we]
           ·rcases ugX (k) (14) with hh7|hh7
            ·rcases uh2 ud (by decide) (1) with hh8|hh8
             ·rcases uh2 erd (by decide) (5) with hh9|hh9
              ·rcases ugX (i) (0) with hh10|hh10
               ·rcases ugX (w) (21) with hh11|hh11
                ·linarith only[ak,an,ay,cn,a7,h0,hh11,hh6,hh9,ii,loD,od,we]
                ·linarith only[eu,hh10,hh11,hh3,hh9,ng,wp]
               ·rcases ugX (k) (12) with hh11|hh11
                ·linarith only[hh11,hh3,hh6,hh9,iv,ng,od,vn,wp,wu]
                ·linarith only[ak,ax,cn,h0,hh10,hh11,hh8,hh9,loD,ng,od,tn,ub,we]
              ·rcases ugX (dt) (0) with hh10|hh10
               ·rcases uh2 hd (by decide) (0) with hh11|hh11
                ·linarith only[ax,en,hh11,hh3,hh6,hh7,hh9,ng,od,we]
                ·rcases ugX (w) (22) with hh12|hh12
                 ·linarith only[cn,en,h0,hh10,hh11,hh12,hh6,hh9,ii,loD,ng,od]
                 ·rcases ugX (i) (0) with hh13|hh13
                  ·rcases uh2 hd (by decide) (1) with hh14|hh14
                   ·linarith only[ax,en,hh12,hh13,hh14,hh3,ng,we,wp]
                   ·rcases ugX (k) (13) with hh15|hh15
                    ·linarith only[en,hh12,hh13,hh15,hh3,hh6,ng,od,wp]
                    ·linarith only[ax,en,h0,hh10,hh14,hh15,hh3,hh8,ii,loD,ng,od,ub,we]
                  ·rcases ugX (k) (12) with hh14|hh14
                   ·linarith only[en,hh14,hh3,hh6,hh9,iv,ng,od,vn,wp]
                   ·linarith only[ax,en,h0,hh10,hh13,hh14,hh3,hh8,hh9,loD,ng,od,ub,we]
               ·rcases ugX (i) (0) with hh11|hh11
                ·rcases ugX (w) (22) with hh12|hh12
                 ·linarith only[ak,cn,en,h0,hh10,hh12,hh6,hh9,ii,loD,ng,od]
                 ·rcases ugX (k) (13) with hh13|hh13
                  ·linarith only[en,hh11,hh12,hh13,hh3,hh6,ng,od,wp]
                  ·rcases uh2 erd (by decide) (6) with hh14|hh14
                   ·linarith only[ak,cn,eu,h0,hh10,hh13,hh14,hh8,ii,loD,ng,od,ub]
                   ·rcases ugX (w) (24) with hh15|hh15
                    ·rcases uh2 hd (by decide) (2) with hh16|hh16
                     ·linarith only[ax,en,hh14,hh16,hh3,hh6,hh7,ng,od,we]
                     ·rcases ugX (dt) (1) with hh17|hh17
                      ·linarith only[cn,en,h0,hh13,hh14,hh15,hh16,hh17,ii,loD,ng]
                      ·linarith only[ak,hh17,hh4]
                    ·linarith only[ax,hh13,hh15,hh3,hh4,hh8,ng,od,ub,we]
                ·rcases ugX (k) (13) with hh12|hh12
                 ·rcases ugX (D) (-1) with hh13|hh13
                  ·rcases ugX (dt) (1) with hh14|hh14
                   ·rcases uh2 erd (by decide) (6) with hh15|hh15
                    ·rcases ugX (k) (12) with hh16|hh16
                     ·linarith only[en,hh16,hh3,hh6,hh9,iv,ng,od,vn,wp]
                     ·linarith only[ak,ax,cn,h0,hh10,hh11,hh15,hh16,hh8,loD,ng,od,ub,we]
                    ·linarith only[ax,en,h0,hh11,hh14,hh15,hh3,hh4,hh6,loD,ng,od,we]
                   ·linarith only[ak,hh14,hh4]
                  ·linarith only[ak,en,h0,hh10,hh13,hh3,hh6,hh9,ng,od,wp]
                 ·linarith only[ak,ax,en,h0,hh11,hh12,hh3,hh4,hh8,loD,ng,od,ub,we]
             ·linarith only[ak,en,h0,hh3,hh8,loD,ng,od,rn,tn,ua,wp]
            ·linarith only[ak,ax,en,h0,hh3,hh7,ii,loD,ng,tn,we,wp]
          ·linarith only[ax,bn,en,h0,hh1,hh3,hh4,hh5,ii,lo,ng,od,sk,tn,we]
         ·rcases ugX (u) (2) with hh5|hh5
          ·linarith only[bn,cn,en,h0,hh1,hh2,hh4,hh5,ii,lo,ng,od,sk,tn]
          ·rcases ugX (w) (21) with hh6|hh6
           ·linarith only[ak,an,cn,en,a7,h0,hh4,hh5,hh6,ii,loD,od,we]
           ·rcases ugX (a) (0) with hh7|hh7
            ·linarith only[hh3,hh6,hh7,iv,ng,vn,we,wu]
            ·rcases uh2 erd (by decide) (5) with hh8|hh8
             ·rcases ugX (i) (0) with hh9|hh9
              ·linarith only[eu,hh6,hh7,hh8,hh9,we,wp]
              ·rcases ugX (w) (22) with hh10|hh10
               ·linarith only[bn,cn,a7,h0,hh10,hh4,hh5,hh7,hh8,hh9,loD,od,sk,we]
               ·linarith only[eu,hh10,hh3,hh8,iv,ng,vn,wp]
             ·rcases uh2 ud (by decide) (1) with hh9|hh9
              ·rcases ugX (w) (22) with hh10|hh10
               ·linarith only[bn,cn,en,h0,hh10,hh4,hh5,hh8,ii,loD,ng,od,sk]
               ·rcases ugX (i) (0) with hh11|hh11
                ·rcases ugX (k) (13) with hh12|hh12
                 ·linarith only[en,hh10,hh11,hh12,hh3,hh5,ng,od,wp]
                 ·linarith only[bn,en,h0,hh12,hh3,hh4,hh9,ii,loD,ng,od,sk,ub,wp]
                ·rcases ugX (k) (12) with hh12|hh12
                 ·linarith only[en,hh12,hh3,hh5,hh8,iv,ng,od,vn,wp]
                 ·linarith only[ax,bn,en,h0,hh11,hh12,hh3,hh4,hh9,loD,ng,od,sk,ub,we]
              ·linarith only[ax,bn,en,hh3,hh9,ii,lo,ng,od,sk,tn,ua,vn,we,wu]
        ·rcases uh2 ud (by decide) (2) with hh4|hh4
         ·linarith only[ak,an,ay,bn,en,hh3,hh4,iv,loD,od,so,ub,vn,we,wu]
         ·rcases uh2 gd (by decide) (2) with hh5|hh5
          ·linarith only[ak,ay,bn,en,hh3,hh4,hh5,lo,od,so,ub,vn,wu]
          ·rcases uh2 ud (by decide) (3) with hh6|hh6
           ·linarith only[ak,an,ay,bn,en,hh3,hh5,hh6,iv,loD,od,so,ub,vn,we]
           ·rcases uh2 cd (by decide) (1) with hh7|hh7
            ·rcases ugX (u) (8) with hh8|hh8
             ·linarith only[ay,bn,en,h0,hh3,hh6,hh8,lo,ng,od,sk,tn,wu]
             ·linarith only[ax,bn,en,hh6,hh7,hh8,ii,lo,ng,od,sk,tn,vn,we,wu]
            ·linarith only[an,ay,bn,en,h0,hh7,iv,loD,ng,sk,tn,we,wu]
    rcases cs with hw|⟨we,wu,wp,hg⟩
    ·rcases pp with ⟨gr,f1,f2,hc2,hc3⟩|⟨kh,lg,vr,un,np,nv0⟩|⟨we,wu,wp,va2⟩
     ·rcases f1 with hh|hh
      ·linarith only[ak,ay,bn,cn,en,a7,gr,h0,hw,loD,so]
      ·linarith only[ak,ay,bn,cn,en,a7,gr,h0,hw,loD,so]
     ·have ma:0<=n%2:=by omega
      have mb:n%2<=1:=by omega
      have nd:2∣n-n%2:=by omega
      have nr:0<=D:=by clear * - np lg;omega
      rcases nv0 with mv|mv
      ·linarith only[ak,an,ay,bn,cn,en,a7,iv,lg,mb,mv,od,rn,so,un,vn]
      ·rcases uh2 nd (by decide) (0) with hh0|hh0
       ·linarith only[ak,ay,bn,cn,en,a7,hh0,iv,lg,mb,mv,od,so,un,vn]
       ·linarith only[ak,ay,bn,cn,en,hh0,lg,ng,od,rn,so,un,vn]
     ·exact hi75 we wu wp
    ·exact hi75 we wu wp
   ·have hi75 (we:w=2*g+a-r) (wu:w<=2*r+i-4*v) (wp:5*w<=4*g+4*r-2*e+5*i+2):117443*v-100000*i+0*b<=57927*k+29656*r-42073*w-87583*e+11752*(a-a%2)+13110*c+98671*e-11031*g+88248*D+0*cash+(-14463)*0+(-22176)*dt+(0)*0:=by
     rcases uh2 ud (by decide) (0) with hh0|hh0
     ·linarith only[ak,ay,bn,a7,hh0,hv,iv,loD,ng,od,so,ub,va,ve,we]
     ·rcases ugX (u) (2) with hh1|hh1
      ·linarith only[ak,ay,bn,a7,hh0,hh1,hv,iv,lo,ng,od,so,va,ve,we]
      ·rcases uh2 cd (by decide) (0) with hh2|hh2
       ·linarith only[ak,ay,hh1,hh2,hv,ii,loD,ng,od,va,ve,we,wu]
       ·rcases uh2 ud (by decide) (3) with hh3|hh3
        ·linarith only[ak,ay,bn,hh2,hh3,hv,iv,loD,od,so,ub,va,ve,we,wu]
        ·linarith only[ak,ay,bn,hh3,hv,ii,lo,loD,ng,od,so,va,ve,we,wu]
    rcases cs with hw|⟨we,wu,wp,hg⟩
    ·rcases pp with ⟨gr,f1,f2,hc2,hc3⟩|⟨kh,lg,vr,un,np,nv0⟩|⟨we,wu,wp,va2⟩
     ·rcases f1 with hh|hh
      ·linarith only[ak,ay,bn,cn,a7,gr,hv,hw,loD,so,ve]
      ·linarith only[ak,ay,bn,cn,a7,gr,hv,hw,loD,so,ve]
     ·have ma:0<=n%2:=by omega
      have mb:n%2<=1:=by omega
      have nd:2∣n-n%2:=by omega
      have nr:0<=D:=by clear * - np lg;omega
      specialize vr hv
      rcases nv0 with mv|mv
      ·linarith only[ak,ay,bn,cn,a7,hv,iv,lg,mb,mv,od,so,un,va,ve,vr]
      ·rcases uh2 nd (by decide) (0) with hh0|hh0
       ·linarith only[ak,ay,bn,cn,a7,hh0,hv,iv,mb,mv,nr,od,so,un,ve]
       ·linarith only[ak,ay,bn,cn,hh0,hv,lg,ng,od,so,un,ve,vr]
     ·exact hi75 we wu wp
    ·exact hi75 we wu wp
theorem kUo {cash db dt du:ℤ} (h:kqs true i b v k r e w a g c D) (pol:g=0->2*w-2*i<=a)
 (mv:kUm i b v k r e w a g cash db dt du):
  99350*v-100000*i+0*b<=53033*k+28176*r-38118*w-55683*e+7184*(a-a%2)+11602*c+60107*(if 0<g then e else 0)-11049*g+88392*D+354*cash+(-43908)*db+(0)*dt+(-16189)*du:=by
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
  obtain ⟨non,raw|⟨rfl,rfl,tn,ak,sk,tk,lit⟩⟩:=mv
  ·obtain ⟨gz,dt0,du0,ii0,vv0,ke,re,we,ez,dn⟩:=raw
   have bp:b=0:=by omega
   have pos:0<=D:=by clear * - lo zd ord ke re we;omega
   simp only[if_neg (show ¬0<g by omega)]
   omega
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
      ·linarith only[ay,bn,cn,eu,gz,hh0,iv,loD,non,od,so,ub,vn,wp]
      ·rcases uh2 hd (by decide) (0) with hh1|hh1
       ·linarith only[aw,cn,gz,h0,hh0,hh1,hsq,ii,non,od,re0,rn,ua]
       ·rcases ugX ((u-z/8)) (0) with hh2|hh2
        ·rcases ugX (w) (0) with hh3|hh3
         ·linarith only[aw,bn,cn,gz,h0,hh0,hh1,hh3,ii,non,od,re0,so,ua]
         ·rcases uh2 erd (by decide) (0) with hh4|hh4
          ·rcases uh2 hd (by decide) (2) with hh5|hh5
           ·rcases ugX (w) (1) with hh6|hh6
            ·rcases ugX (i) (0) with hh7|hh7
             ·linarith only[bn,eu,hh2,hh3,hh4,hh7,od,so,vn]
             ·linarith only[aw,bn,cn,eu,gz,h0,hh1,hh6,hh7,non,re0,so]
            ·linarith only[bn,eu,hh2,hh4,hh6,iv,od,so,vn]
           ·linarith only[aw,bn,cn,eu,gz,hh2,hh5,ii,non,od,re0,so,vn]
          ·linarith only[aw,bn,cn,eu,gz,hh1,hh2,hh4,ii,non,od,so,vn]
        ·linarith only[aw,bn,cn,eu,gz,h0,hh1,hh2,hw,ii,non,od,so]
     ·rcases uh2 ud (by decide) (-1) with hh0|hh0
      ·linarith only[aw,ay,bn,cn,eu,gz,h0,hh0,ii,kn,non,od,so,ub]
      ·rcases uh2 hd (by decide) (0) with hh1|hh1
       ·linarith only[cn,gz,h0,hh0,hh1,hsq,ii,l0,non,od,re0,rn,ua]
       ·rcases uh2 erd (by decide) (0) with hh2|hh2
        ·rcases ugX (w) (0) with hh3|hh3
         ·linarith only[cn,gz,h0,hh0,hh1,hh3,ii,l0,non,od,re0,rn,ua]
         ·rcases uh2 ud (by decide) (0) with hh4|hh4
          ·rcases ugX ((u-z/8)) (0) with hh5|hh5
           ·rcases ugX (D) (0) with hh6|hh6
            ·rcases ugX (w) (1) with hh7|hh7
             ·rcases ugX (i) (0) with hh8|hh8
              ·linarith only[bn,eu,hh2,hh3,hh5,hh8,od,so,vn]
              ·linarith only[cn,gz,h0,hh0,hh1,hh6,hh7,hh8,l0,non,od,re0,rn]
             ·linarith only[bn,eu,hh2,hh5,hh7,iv,od,so,vn]
            ·linarith only[bn,cn,eu,gz,hh1,hh5,hh6,ii,non,od,re0,so,vn]
           ·linarith only[cn,eu,gz,h0,hh1,hh2,hh5,hw,ii,loD,non,od]
          ·linarith only[cn,eu,gz,h0,hh1,hh2,hh4,hw,ii,loD,non,od,ua]
        ·linarith only[aw,bn,cn,eu,gz,hh1,hh2,ii,kn,non,so,vn]
    ·have wn:w<= -1:=by omega
     have neg:=neg (by omega)
     rcases away with aw|aw
     ·linarith only[aw,ay,cn,eu,gz,h0,ii,neg,non,re0,wn]
     ·linarith only[aw,ay,cn,eu,gz,h0,ii,neg,non,rn,wn]
   ·have va:=av hv
    have vr:=(three hv).1
    have vl:=(three hv).2.1
    rcases le_or_gt 0 w with wp|hwneg
    ·rcases away with aw|aw
     ·linarith only[aw,ay,bn,cn,eu,gz,hv,ii,non,so,vl,vr]
     ·linarith only[aw,ay,bn,cn,eu,gz,hv,ii,non,so,vr,wp]
    ·have wn:w<= -1:=by omega
     have neg:=neg (by omega)
     have tr:1<=k+w:=(three hv).2.2 (by omega)
     rcases away with aw|aw
     ·linarith only[aw,ay,cn,eu,gz,hv,ii,non,tr,vr,wn]
     ·linarith only[aw,ay,cn,eu,gz,hv,ii,non,tr,vr,wn]
  ·have a7:16<=g:=by clear * - gp gd;omega
   have pos:0<g:=by omega
   have od:8*u=k-r+w:=by clear * - ord zz;omega
   have ua:0<=u%2:=by omega
   have ub:u%2<=1:=by omega
   have ud:2∣u-u%2:=by omega
   have vc:v=0\/v=1/\a=1/\e=1:=vc0.imp_right fun hv=>⟨hv,av hv,ve0 hv⟩
   simp only[if_pos pos]
   rcases vc with h0|⟨hv,va,ve⟩
   ·have hi75 (we:w=2*g+a-r) (wu:w<=2*r+i-4*v) (wp:5*w<=4*g+4*r-2*e+5*i+2):99350*v-100000*i+0*b<=53033*k+28176*r-38118*w-55683*e+7184*(a-a%2)+11602*c+60107*e-11049*g+88392*D+354*cash+(-43908)*0+(0)*dt+(-16189)*0:=by
     rcases le_or_gt w r with hw|hwr
     ·linarith only[an,ay,bn,cn,en,a7,hw,ii,loD,non,so,vn,we]
     ·have gt:r+1<=w:=by omega
      rcases eq_or_lt_of_le tn with dz|dh
      ·have dz:dt=0:=dz.symm
       have hp:=lit pos hwr we dz
       rcases le_total (3*e+v-2*i) (2*r-w+1+e-a) with hh|hh
       ·rw[max_eq_left hh] at hp
        rcases ugX (r) (10) with hh0|hh0
        ·linarith only[an,a7,hh0,iv,vn,we,wu]
        ·rcases uh2 ud (by decide) (1) with hh1|hh1
         ·rcases uh2 erd (by decide) (5) with hh2|hh2
          ·rcases uh2 cd (by decide) (0) with hh3|hh3
           ·rcases uh2 ud (by decide) (0) with hh4|hh4
            ·linarith only[an,bn,eu,a7,hh2,hh4,iv,od,so,ub,vn,we]
            ·rcases ugX (w) (22) with hh5|hh5
             ·rcases ugX (u) (2) with hh6|hh6
              ·linarith only[an,bn,eu,a7,hh2,hh6,iv,od,so,vn,we]
              ·rcases ugX (w) (21) with hh7|hh7
               ·linarith only[ay,h0,hh0,hh2,hh3,hh6,hh7,hp,ii,loD,ng,od,we]
               ·rcases ugX (i) (0) with hh8|hh8
                ·linarith only[eu,hh2,hh3,hh7,hh8,ng,wp]
                ·linarith only[ay,cn,h0,hh0,hh2,hh5,hh6,hh8,loD,ng,non,od]
             ·linarith only[eu,hh2,hh3,hh5,iv,ng,vn,wp]
           ·linarith only[an,ay,bn,hh0,hh1,hh2,hh3,ii,loD,non,od,so,ub,vn,we]
          ·rcases uh2 cd (by decide) (0) with hh3|hh3
           ·rcases uh2 ud (by decide) (0) with hh4|hh4
            ·rcases uh2 erd (by decide) (7) with hh5|hh5
             ·linarith only[an,ay,bn,cn,a7,hh4,hh5,iv,loD,non,od,so,ub,vn,we]
             ·linarith only[an,ay,bn,cn,en,gt,hh4,hh5,loD,non,od,so,ub,vn,we]
            ·rcases uh2 hd (by decide) (4) with hh5|hh5
             ·rcases uh2 hd (by decide) (1) with hh6|hh6
              ·rcases ugX (i) (0) with hh7|hh7
               ·rcases ugX (w) (22) with hh8|hh8
                ·rcases uh2 erd (by decide) (6) with hh9|hh9
                 ·rcases ugX (cash) (24) with hh10|hh10
                  ·rcases ugX (u) (2) with hh11|hh11
                   ·rcases ugX (w) (19) with hh12|hh12
                    ·linarith only[an,ay,cn,a7,h0,hh12,hh4,hh9,ii,lo,non,od,ua,we]
                    ·linarith only[bn,eu,hh11,hh12,hh7,hh9,od,so,vn]
                   ·linarith only[en,hh10,hh11,hh2,hh3,hh7,hh8,hp,ng,od,we]
                  ·rcases uh2 hd (by decide) (0) with hh11|hh11
                   ·rcases ugX (u) (2) with hh12|hh12
                    ·rcases ugX (w) (19) with hh13|hh13
                     ·linarith only[an,ay,cn,a7,h0,hh10,hh13,hh4,hh9,ii,lo,od,ua,we]
                     ·linarith only[bn,eu,hh12,hh13,hh7,hh9,od,so,vn]
                    ·linarith only[ax,en,h0,hh10,hh11,hh12,hh2,hh3,hh4,ii,lo,ng,od,we]
                   ·rcases ugX (u) (2) with hh12|hh12
                    ·rcases ugX (w) (19) with hh13|hh13
                     ·linarith only[an,bn,cn,a7,h0,hh10,hh11,hh13,hh4,hh9,ii,lo,od,so,we]
                     ·linarith only[bn,eu,hh12,hh13,hh7,hh9,od,so,vn]
                    ·linarith only[cn,en,h0,hh10,hh11,hh12,hh2,hh4,hh8,ii,lo,ng,od]
                 ·rcases ugX (u) (2) with hh10|hh10
                  ·rcases uh2 hd (by decide) (0) with hh11|hh11
                   ·linarith only[ax,bn,en,h0,hh11,hh3,hh4,hh9,ii,lo,ng,non,od,so,we]
                   ·linarith only[bn,cn,en,hh10,hh11,hh4,hh9,ii,lo,ng,non,od,so,vn]
                  ·linarith only[an,ay,cn,en,h0,hh10,hh4,hh8,hh9,ii,lo,non,od,we]
                ·linarith only[ax,en,hh3,hh6,hh7,hh8,ng,we,wp]
               ·rcases ugX (u) (2) with hh8|hh8
                ·rcases ugX (k) (8) with hh9|hh9
                 ·linarith only[an,ay,bn,cn,en,a7,hh4,hh9,iv,lo,non,od,so,vn,we]
                 ·linarith only[ax,ay,en,h0,hh3,hh4,hh7,hh8,hh9,lo,ng,non,od,we]
                ·linarith only[ax,en,h0,hh2,hh3,hh4,hh6,hh7,hh8,lo,ng,non,od,we]
              ·rcases ugX (w) (23) with hh7|hh7
               ·rcases ugX (k) (13) with hh8|hh8
                ·rcases ugX (u) (2) with hh9|hh9
                 ·rcases ugX (D) (0) with hh10|hh10
                  ·rcases uh2 erd (by decide) (6) with hh11|hh11
                   ·rcases ugX (w) (19) with hh12|hh12
                    ·linarith only[an,cn,a7,h0,hh10,hh11,hh12,hh4,hh6,ii,lo,non,od,we]
                    ·rcases ugX (k) (8) with hh13|hh13
                     ·linarith only[bn,hh12,hh13,iv,so,vn]
                     ·linarith only[bn,cn,hh11,hh12,hh13,hh4,hh6,hh9,lo,ng,non,od,so,vn]
                   ·linarith only[bn,cn,en,hh11,hh4,hh6,hh9,ii,lo,ng,non,od,so,vn]
                  ·linarith only[bn,cn,en,hh0,hh10,hh6,hh9,ii,ng,non,od,so,vn]
                 ·rcases ugX (i) (0) with hh10|hh10
                  ·linarith only[en,hh10,hh2,hh3,hh8,hh9,ng,od,wp]
                  ·linarith only[cn,en,h0,hh10,hh2,hh6,hh7,hh9,loD,ng,non,od]
                ·linarith only[en,h0,hh1,hh3,hh6,hh7,hh8,hp,ii,loD,ng,od,ub,we]
               ·rcases uh2 hd (by decide) (2) with hh8|hh8
                ·rcases uh2 erd (by decide) (6) with hh9|hh9
                 ·rcases ugX (u) (2) with hh10|hh10
                  ·linarith only[bn,cn,hh10,hh4,hh6,hh7,hh9,iv,lo,ng,non,od,so,vn]
                  ·rcases ugX (k) (12) with hh11|hh11
                   ·linarith only[hh10,hh11,hh3,hh7,hh9,iv,ng,od,vn,wp]
                   ·rcases ugX (i) (0) with hh12|hh12
                    ·linarith only[eu,hh12,hh3,hh7,hh9,ng,wp]
                    ·linarith only[cn,eu,h0,hh1,hh11,hh12,hh6,hh9,loD,ng,non,od,ub]
                 ·linarith only[ax,en,hh3,hh7,hh8,hh9,ng,we]
                ·rcases ugX (u) (2) with hh9|hh9
                 ·linarith only[bn,cn,en,hh0,hh4,hh7,hh8,hh9,lo,ng,non,od,so,vn]
                 ·rcases ugX (k) (12) with hh10|hh10
                  ·linarith only[en,hh10,hh3,hh7,hh9,iv,ng,od,vn,wp]
                  ·rcases uh2 erd (by decide) (6) with hh11|hh11
                   ·linarith only[eu,h0,hh10,hh11,hh3,hh7,hh8,loD,ng,non,wp]
                   ·rcases ugX (i) (0) with hh12|hh12
                    ·rcases ugX (w) (24) with hh13|hh13
                     ·linarith only[cn,en,h0,hh11,hh13,hh8,hh9,ii,loD,ng,non,od]
                     ·rcases uh2 erd (by decide) (7) with hh14|hh14
                      ·linarith only[ax,h0,hh12,hh13,hh14,hh3,hh9,loD,ng,non,od,we,wp]
                      ·linarith only[ax,en,h0,hh14,hh3,hh5,hh9,ii,loD,ng,non,od,we]
                    ·linarith only[ax,en,h0,hh1,hh10,hh11,hh12,hh3,loD,ng,non,od,ub,we]
             ·rcases ugX (u) (2) with hh6|hh6
              ·linarith only[bn,cn,en,hh2,hh4,hh5,hh6,ii,lo,ng,non,od,so,vn]
              ·rcases ugX (w) (22) with hh7|hh7
               ·linarith only[cn,en,h0,hh2,hh4,hh5,hh6,hh7,ii,lo,ng,non,od]
               ·rcases ugX (cash) (63) with hh8|hh8
                ·rcases ugX (k) (12) with hh9|hh9
                 ·linarith only[en,hh2,hh3,hh6,hh9,iv,ng,od,vn,wp]
                 ·rcases uh2 erd (by decide) (7) with hh10|hh10
                  ·rcases ugX (k) (13) with hh11|hh11
                   ·rcases ugX (i) (0) with hh12|hh12
                    ·linarith only[en,hh11,hh12,hh3,hh6,hh7,ng,od,wp]
                    ·linarith only[cn,eu,h0,hh1,hh10,hh12,hh5,hh9,loD,ng,non,od,ub]
                   ·linarith only[cn,eu,h0,hh1,hh10,hh11,hh5,ii,loD,ng,non,od,ub]
                  ·linarith only[en,h0,hh10,hh3,hh5,hh6,ii,loD,ng,non,od,wp]
                ·linarith only[en,h0,hh2,hh3,hh5,hh6,hh7,hh8,loD,ng,od,wp]
           ·linarith only[an,ay,bn,en,hh1,hh2,hh3,ii,loD,non,od,so,ub,vn,we]
         ·rcases uh2 cd (by decide) (0) with hh2|hh2
          ·linarith only[ax,bn,en,hh1,hh2,ii,lo,ng,non,od,so,ua,vn,we,wu]
          ·rcases ugX (D) (-1) with hh3|hh3
           ·rcases uh2 ud (by decide) (3) with hh4|hh4
            ·rcases uh2 gd (by decide) (2) with hh5|hh5
             ·linarith only[an,ay,bn,en,hh2,hh5,ii,loD,non,so,vn,we,wu]
             ·linarith only[an,ay,bn,en,hh2,hh4,hh5,iv,loD,non,od,so,ub,vn,we]
            ·rcases uh2 cd (by decide) (1) with hh5|hh5
             ·linarith only[ax,bn,en,hh3,hh4,hh5,ii,lo,ng,non,od,so,vn,we,wu]
             ·linarith only[an,ay,bn,en,hh5,ii,loD,ng,non,so,vn,we,wu]
           ·linarith only[an,ay,bn,en,hh2,hh3,ii,ng,non,so,vn,we,wu]
       ·rw[max_eq_right hh] at hp
        rcases ugX (w) (16) with hh0|hh0
        ·linarith only[an,ay,bn,cn,en,a7,hh0,ii,loD,non,so,vn,we]
        ·rcases uh2 ud (by decide) (0) with hh1|hh1
         ·linarith only[ax,ay,bn,en,hh0,hh1,iv,loD,ng,non,od,so,ub,vn,we]
         ·rcases uh2 erd (by decide) (6) with hh2|hh2
          ·rcases ugX (u) (2) with hh3|hh3
           ·rcases uh2 erd (by decide) (5) with hh4|hh4
            ·linarith only[an,bn,eu,a7,hh3,hh4,iv,od,so,vn,we]
            ·rcases ugX (w) (19) with hh5|hh5
             ·linarith only[an,ay,a7,h0,hh1,hh2,hh5,ii,lo,ng,non,od,ua,we]
             ·rcases ugX (i) (0) with hh6|hh6
              ·linarith only[bn,eu,hh2,hh3,hh5,hh6,od,so,vn]
              ·rcases ugX (k) (8) with hh7|hh7
               ·linarith only[bn,hh5,hh7,iv,so,vn]
               ·linarith only[ay,eu,a7,h0,hh1,hh2,hh3,hh6,hh7,lo,ng,non,od]
           ·rcases uh2 cd (by decide) (0) with hh4|hh4
            ·rcases uh2 erd (by decide) (4) with hh5|hh5
             ·linarith only[an,eu,a7,hh5,iv,vn,we,wu]
             ·rcases ugX (w) (21) with hh6|hh6
              ·linarith only[an,ay,cn,eu,a7,h0,hh3,hh6,hp,ii,loD,od,we]
              ·rcases uh2 erd (by decide) (5) with hh7|hh7
               ·rcases uh2 hd (by decide) (4) with hh8|hh8
                ·rcases ugX (k) (12) with hh9|hh9
                 ·linarith only[hh3,hh4,hh7,hh9,iv,ng,od,vn,wp,wu]
                 ·rcases ugX (i) (0) with hh10|hh10
                  ·linarith only[eu,hh10,hh4,hh6,hh7,ng,wp]
                  ·rcases uh2 ud (by decide) (1) with hh11|hh11
                   ·linarith only[ax,h0,hh10,hh11,hh4,hh6,hh7,hh9,loD,ng,non,od,ub,we]
                   ·linarith only[ay,cn,eu,hh10,hh11,hh7,hh9,lo,ng,non,od,vn,wu]
                ·linarith only[hh3,hh4,hh6,hh7,hh8,loD,ng,non,od,vn,wp,wu]
               ·rcases ugX (k) (12) with hh8|hh8
                ·linarith only[en,hh3,hh4,hh7,hh8,iv,ng,od,vn,wp]
                ·rcases ugX (i) (0) with hh9|hh9
                 ·rcases uh2 hd (by decide) (0) with hh10|hh10
                  ·linarith only[ax,en,hh10,hh4,hh6,hh7,ng,we]
                  ·rcases ugX (w) (22) with hh11|hh11
                   ·linarith only[cn,en,h0,hh10,hh11,hh3,hh7,hp,ii,loD,ng,od,we]
                   ·rcases uh2 hd (by decide) (1) with hh12|hh12
                    ·linarith only[ax,hh11,hh12,hh2,hh4,hh9,ng,we,wp]
                    ·rcases ugX (k) (13) with hh13|hh13
                     ·linarith only[en,hh13,hh3,hh4,hh7,hh9,ng,od,wp]
                     ·rcases uh2 ud (by decide) (1) with hh14|hh14
                      ·linarith only[cn,eu,h0,hh12,hh13,hh14,hh2,ii,loD,ng,non,od,ub]
                      ·linarith only[an,cn,eu,hh12,hh14,hh2,ii,lo,non,od,ua,vn,we,wu]
                 ·rcases uh2 ud (by decide) (1) with hh10|hh10
                  ·linarith only[ax,en,h0,hh10,hh4,hh7,hh8,hh9,loD,ng,non,od,ub,we]
                  ·linarith only[ax,eu,hh10,hh2,hh4,hh9,loD,ng,non,od,ua,vn,we,wu]
            ·linarith only[an,ay,bn,eu,hh2,hh4,ii,loD,non,so,vn,we,wu]
          ·rcases uh2 ud (by decide) (1) with hh3|hh3
           ·rcases uh2 cd (by decide) (0) with hh4|hh4
            ·rcases uh2 hd (by decide) (0) with hh5|hh5
             ·linarith only[ax,en,h0,hh1,hh2,hh4,hh5,ii,lo,ng,non,od,ua,we]
             ·rcases ugX (u) (2) with hh6|hh6
              ·linarith only[bn,cn,en,hh1,hh2,hh5,hh6,ii,lo,ng,non,od,so,vn]
              ·rcases uh2 hd (by decide) (2) with hh7|hh7
               ·linarith only[ax,en,h0,hh2,hh4,hh6,hh7,ii,loD,ng,non,od,we]
               ·rcases ugX (i) (0) with hh8|hh8
                ·rcases ugX (w) (24) with hh9|hh9
                 ·linarith only[cn,en,h0,hh2,hh6,hh7,hh9,ii,loD,ng,non,od]
                 ·rcases uh2 erd (by decide) (7) with hh10|hh10
                  ·linarith only[eu,hh10,hh4,hh8,hh9,ng,wp]
                  ·linarith only[ax,en,h0,hh10,hh4,hh6,ii,loD,ng,non,od,we,wp]
                ·rcases ugX (k) (12) with hh9|hh9
                 ·linarith only[en,hh2,hh4,hh6,hh9,iv,ng,od,vn,wp]
                 ·linarith only[ax,en,h0,hh2,hh3,hh4,hh8,hh9,loD,ng,non,od,ub,we]
            ·linarith only[an,ay,bn,en,hh2,hh3,hh4,ii,loD,non,od,so,ub,vn,we]
           ·rcases uh2 cd (by decide) (0) with hh4|hh4
            ·linarith only[ax,bn,en,hh3,hh4,ii,lo,ng,non,od,so,ua,vn,we,wu]
            ·rcases ugX (D) (-1) with hh5|hh5
             ·rcases uh2 ud (by decide) (3) with hh6|hh6
              ·rcases uh2 gd (by decide) (2) with hh7|hh7
               ·linarith only[an,ay,bn,en,hh4,hh7,ii,lo,non,so,ub,vn,we,wu]
               ·linarith only[an,ay,bn,en,hh4,hh6,hh7,iv,lo,non,od,so,ub,vn,we]
              ·rcases uh2 cd (by decide) (1) with hh7|hh7
               ·linarith only[ax,bn,en,hh5,hh6,hh7,ii,lo,ng,non,od,so,vn,we,wu]
               ·linarith only[an,ay,bn,en,hh7,ii,loD,ng,non,so,vn,we,wu]
             ·linarith only[an,ay,bn,en,hh4,hh5,ii,ng,non,so,vn,we,wu]
      ·have dp:1<=dt:=by omega
       rcases uh2 ud (by decide) (0) with hh0|hh0
       ·linarith only[ak,an,bn,dp,en,a7,h0,hh0,loD,ng,non,od,rn,sk,ub,we]
       ·rcases ugX (u) (2) with hh1|hh1
        ·linarith only[ak,an,bn,dp,en,a7,h0,hh0,hh1,iv,lo,ng,non,od,sk,we]
        ·rcases uh2 cd (by decide) (0) with hh2|hh2
         ·rcases ugX (cash) (213) with hh3|hh3
          ·rcases uh2 erd (by decide) (5) with hh4|hh4
           ·rcases uh2 ud (by decide) (1) with hh5|hh5
            ·rcases uh2 erd (by decide) (4) with hh6|hh6
             ·linarith only[an,bn,dp,eu,a7,hh5,hh6,iv,od,sk,ub,vn,we]
             ·rcases ugX (w) (22) with hh7|hh7
              ·rcases ugX (w) (21) with hh8|hh8
               ·linarith only[ak,an,cn,dp,a7,h0,hh1,hh4,hh8,ii,loD,non,od,we]
               ·rcases ugX (i) (0) with hh9|hh9
                ·linarith only[eu,hh2,hh4,hh8,hh9,ng,wp]
                ·rcases ugX (k) (12) with hh10|hh10
                 ·linarith only[hh1,hh10,hh7,iv,od,vn,wu]
                 ·linarith only[ak,cn,dp,h0,hh10,hh4,hh5,hh7,hh9,loD,ng,non,od,ub]
              ·linarith only[eu,hh2,hh4,hh7,iv,ng,vn,wp]
            ·linarith only[ax,eu,hh2,hh4,hh5,ii,lo,ng,non,od,ua,vn,we,wu]
           ·rcases uh2 ud (by decide) (1) with hh5|hh5
            ·rcases ugX (k) (12) with hh6|hh6
             ·linarith only[en,hh1,hh2,hh4,hh6,iv,ng,od,vn,wp]
             ·rcases ugX (i) (0) with hh7|hh7
              ·rcases ugX (w) (22) with hh8|hh8
               ·linarith only[ak,cn,dp,en,h0,hh1,hh4,hh8,ii,loD,ng,non,od]
               ·rcases ugX (k) (13) with hh9|hh9
                ·linarith only[en,hh1,hh2,hh7,hh8,hh9,ng,od,wp]
                ·rcases uh2 erd (by decide) (6) with hh10|hh10
                 ·linarith only[ak,cn,dp,eu,h0,hh10,hh5,hh9,ii,loD,ng,non,od,ub]
                 ·rcases uh2 erd (by decide) (7) with hh11|hh11
                  ·rcases uh2 hd (by decide) (3) with hh12|hh12
                   ·rcases ugX (w) (24) with hh13|hh13
                    ·rcases uh2 hd (by decide) (2) with hh14|hh14
                     ·linarith only[ax,en,h0,hh10,hh14,hh2,hh9,ii,loD,ng,non,we]
                     ·linarith only[cn,en,h0,hh10,hh13,hh14,hh9,ii,loD,ng,non]
                    ·linarith only[ax,hh12,hh13,hh2,hh5,hh9,ng,od,ub,we]
                   ·linarith only[cn,eu,h0,hh11,hh12,hh5,hh9,ii,loD,ng,non,od,ub]
                  ·linarith only[ax,en,h0,hh11,hh2,hh5,hh9,ii,loD,ng,non,od,ub,we]
              ·linarith only[ax,en,h0,hh2,hh4,hh5,hh6,hh7,loD,ng,non,od,ub,we]
            ·linarith only[ax,bn,en,hh2,hh5,ii,lo,ng,non,od,so,ua,vn,we,wu]
          ·linarith only[ak,dp,en,h0,hh1,hh2,hh3,ii,loD,ng,od,wp,wu]
         ·linarith only[ak,an,bn,dp,en,h0,hh2,ii,loD,ng,non,sk,we,wu]
    rcases cs with hw|⟨we,wu,wp,hg⟩
    ·rcases pp with ⟨gr,f1,f2,hc2,hc3⟩|⟨kh,lg,vr,un,np,nv0⟩|⟨we,wu,wp,va2⟩
     ·rcases f1 with hh|hh
      ·linarith only[ay,bn,cn,en,a7,gr,hw,ii,loD,non,so,vn]
      ·linarith only[ay,bn,cn,en,a7,gr,hw,ii,loD,non,so,vn]
     ·have ma:0<=n%2:=by omega
      have mb:n%2<=1:=by omega
      have nd:2∣n-n%2:=by omega
      have nr:0<=D:=by clear * - np lg;omega
      rcases nv0 with mv|mv
      ·linarith only[an,ay,bn,cn,en,a7,lg,mb,mv,non,nr,od,rn,so,un,vn]
      ·rcases uh2 nd (by decide) (0) with hh0|hh0
       ·linarith only[ay,bn,en,a7,hh0,iv,lg,mb,mv,ng,non,od,so,un,vn]
       ·linarith only[ay,bn,en,a7,hh0,ii,lg,ng,non,od,rn,so,un,vn]
     ·exact hi75 we wu wp
    ·exact hi75 we wu wp
   ·have hi75 (we:w=2*g+a-r) (wu:w<=2*r+i-4*v) (wp:5*w<=4*g+4*r-2*e+5*i+2):99350*v-100000*i+0*b<=53033*k+28176*r-38118*w-55683*e+7184*(a-a%2)+11602*c+60107*e-11049*g+88392*D+354*cash+(-43908)*0+(0)*dt+(-16189)*0:=by
     rcases le_or_gt w r with hw|hwr
     ·linarith only[ay,bn,cn,a7,hv,hw,ii,loD,non,so,va,ve,we]
     ·have gt:r+1<=w:=by omega
      rcases eq_or_lt_of_le tn with dz|dh
      ·have dz:dt=0:=dz.symm
       have hp:=lit pos hwr we dz
       rcases le_total (3*e+v-2*i) (2*r-w+1+e-a) with hh|hh
       ·rw[max_eq_left hh] at hp
        rcases uh2 ud (by decide) (0) with hh0|hh0
        ·linarith only[ay,bn,a7,hh0,hv,iv,loD,ng,non,od,so,ub,va,ve,we]
        ·rcases ugX (u) (2) with hh1|hh1
         ·linarith only[ay,bn,a7,hh0,hh1,hv,iv,lo,ng,non,od,so,va,ve,we]
         ·rcases uh2 cd (by decide) (0) with hh2|hh2
          ·linarith only[ay,hh1,hh2,hv,ii,loD,ng,non,od,va,ve,we,wu]
          ·rcases uh2 ud (by decide) (3) with hh3|hh3
           ·linarith only[ay,bn,hh2,hh3,hv,ii,loD,non,od,so,ub,va,ve,we,wu]
           ·linarith only[ay,bn,hh3,hv,ii,lo,loD,ng,non,od,so,va,ve,we,wu]
       ·rw[max_eq_right hh] at hp
        rcases uh2 ud (by decide) (0) with hh0|hh0
        ·linarith only[ay,bn,a7,hh0,hv,iv,loD,ng,non,od,so,ub,va,ve,we]
        ·rcases ugX (u) (2) with hh1|hh1
         ·linarith only[ay,bn,a7,hh0,hh1,hv,iv,lo,ng,non,od,so,va,ve,we]
         ·rcases uh2 cd (by decide) (0) with hh2|hh2
          ·linarith only[ay,hh1,hh2,hv,ii,loD,ng,non,od,va,ve,we,wu]
          ·rcases uh2 ud (by decide) (3) with hh3|hh3
           ·linarith only[ay,bn,hh2,hh3,hv,ii,loD,non,od,so,ub,va,ve,we,wu]
           ·linarith only[ay,bn,hh3,hv,ii,lo,loD,ng,non,od,so,va,ve,we,wu]
      ·have dp:1<=dt:=by omega
       rcases uh2 ud (by decide) (0) with hh0|hh0
       ·linarith only[ak,bn,dp,a7,hh0,hv,iv,loD,ng,non,od,so,ub,va,ve,we]
       ·rcases ugX (u) (2) with hh1|hh1
        ·linarith only[ak,bn,dp,a7,hh0,hh1,hv,iv,lo,ng,non,od,so,va,ve,we]
        ·rcases uh2 cd (by decide) (0) with hh2|hh2
         ·linarith only[ak,dp,hh1,hh2,hv,ii,loD,ng,non,od,va,ve,we,wu]
         ·linarith only[ak,bn,dp,hh2,hv,ii,loD,ng,non,so,va,ve,we,wu]
    rcases cs with hw|⟨we,wu,wp,hg⟩
    ·rcases pp with ⟨gr,f1,f2,hc2,hc3⟩|⟨kh,lg,vr,un,np,nv0⟩|⟨we,wu,wp,va2⟩
     ·rcases f1 with hh|hh
      ·linarith only[ay,bn,cn,a7,gr,hv,hw,ii,loD,non,so,ve]
      ·linarith only[ay,bn,cn,a7,gr,hv,hw,ii,loD,non,so,ve]
     ·have ma:0<=n%2:=by omega
      have mb:n%2<=1:=by omega
      have nd:2∣n-n%2:=by omega
      have nr:0<=D:=by clear * - np lg;omega
      specialize vr hv
      rcases nv0 with mv|mv
      ·linarith only[ay,bn,cn,a7,hv,lg,mb,mv,non,nr,od,so,un,va,ve,vr]
      ·rcases uh2 nd (by decide) (0) with hh0|hh0
       ·linarith only[ay,bn,cn,a7,hh0,hv,lg,mb,mv,non,od,so,un,ve,vr]
       ·linarith only[ay,bn,cn,hh0,hv,ii,lg,ng,non,od,so,un,ve,vr]
     ·exact hi75 we wu wp
    ·exact hi75 we wu wp
end ProximityPrize.SubmissionBinaryLower.ucl
