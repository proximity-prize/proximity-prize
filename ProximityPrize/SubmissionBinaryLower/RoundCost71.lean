import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Round71
import ProximityPrize.SubmissionBinaryLower.TMiddle69
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.T60
set_option maxHeartbeats 9000000
set_option maxRecDepth 9000
variable {i b v k r e w g a z u n D c y zh:ℤ}
theorem K9O (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%4<=1) (yl: -2*((e+u)%2)<=y)
 (ny:u=0->0<n->0<g->n-n%2<=D/\D-8<=y/\(g-2*e<=y\/2*D-g+2*e<=y))
 (no:0<g->i<=e) (ca:4*c+c%2<=a) (cn:0<=c) (ck:2*c+c%2<=k+i) (cw:3*c+c%2<=2*k-w+3*i-b-4*v)
 (cr:3*c<=r) (cv:c=0\/v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g->r+i<2*g+3*c->w+r<a+2*g->u=0/\0<n/\
   (a+2*g-w-r<=n\/2*g+3*c-r-i<=2*n))
 (site:g=0->i+v>0->e=0)
 (zr:Z5.usl false (e+u) (zh+(e+u)))
 (sn:u=0->0<n->0<g->Z5.usl false (e+n) (zh+e)) :
 75*c<=38*k+24*r-10*e-6*w-32*g+75*i-75*v+13*D+5*y+15*zh:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord cs gd zd
 have shift:=mid.shift
 have three:=mid.three
 have large:=mid.large
 simp [Z5.usl] at zr
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz0,ve,ht⟩
 ·have h0:0<=i:=by clear * - ii;omega
  have h2:0<=b:=by clear * - bn;omega
  have h3:0<=v:=by clear * - vn;omega
  have h4:0<=1-i-v:=by clear * - iv;omega
  have h5:0<=e:=by clear * - en;omega
  have h6:0<=1-e:=by clear * - eu;omega
  have h8:0<=k+i:=by clear * - ki;omega
  have h9:0<=2*k-w-4*v+3*i-b:=by clear * - so;omega
  have h10:0<=a:=by clear * - an;omega
  have h12:0<=a-4*c:=by clear * - ca;omega
  have h13:0<=k+i-2*c:=by clear * - ck;omega
  have h14:0<=r-3*c:=by clear * - cr;omega
  have h15:0<=2*k-w-4*v+3*i-b-3*c:=by clear * - cw;omega
  have h16:0<=r-e-2*((r-e)/2)/\0<= -(r-e-2*((r-e)/2)):=by clear * - er;omega
  have h17:0<=r-e:=by clear * - er rn en eu;omega
  have h18:0<=c-2*(c/2)/\0<=1-c+2*(c/2):=by clear * - cn;omega
  have h19:0<=k+i-3*c+2*(c/2):=by clear * - ck;omega
  have h21:0<=2*k-w-4*v+3*i-b-4*c+2*(c/2):=by clear * - cw;omega
  have h22:0<= -c\/0<= -v:=by clear * - cv;omega
  have h23:0<= -c\/0<=k+i-3\/0<=c-2:=by clear * - ck;omega
  have h25:0<=(k-r+w+e)-4*((k-r+w+e)/4)/\0<=1-(k-r+w+e)+4*((k-r+w+e)/4):=by clear * - tw ord zd;omega
  have h26:0<=(k-r+w+e)-8*((k-r+w+e)/8)/\0<=5-(k-r+w+e)+8*((k-r+w+e)/8):=by clear * - tw ord zd;omega
  have h28:0<=D+(k-r+w+e)-4*((k-r+w+e)/4)+e/\0<=D+2-(k-r+w+e)+4*((k-r+w+e)/4)-e:=by clear * - lo tw ord zd en eu;omega
  have h29:0<=y+2*(k-r+w+e)-8*((k-r+w+e)/4):=by clear * - yl tw ord zd;omega
  have h30:0<=y+2:=by clear * - yl;omega
  have h31:0<=zh+(k-r+w+e)-8*((k-r+w+e)/8):=by clear * - zr ord zd;omega
  have h32:0<=zh+5:=by clear * - zr tw ord zd;omega
  have h33:0<=zh+(k-r+w+e)-4*((k-r+w+e)/4)+4:=by clear * - zr tw ord zd;omega
  have aq:0<=k-a-2*g+2*w\/0<=2*k-r+2*w:=by clear * - shift;omega
  have a7:0<=g/\0<= -(g):=by clear * - g0;omega
  have ai:0<=r+i-w:=by clear * - wi;omega
  have a8:0<= -v\/0<=r-2/\0<= -w:=by clear * - z3 vn iv ii;omega
  have a9:0<=D+k-r+w\/0<=D-k+r-w:=by clear * - zl;omega
  have aj:0<= -v\/0<=k-1+2*w/\0<=1-k-2*w\/0<=2*k-2-r+2*w:=by clear * - three g0 vn iv ii;omega
  by_contra! bad71
  have bad:0<= -1-(38*k+24*r-10*e-6*w-32*g+75*i-75*v+13*D+5*y-75*c+15*zh):=by clear * - bad71;omega
  obtain hh0|hh0:=lt_or_ge ((k-r+w+e)/8) 0
  ·obtain hh1|hh1:=lt_or_ge w 1
   ·obtain hh2|hh2:=lt_or_ge ((r-e)/2) 2
    ·obtain aq|aq:=aq
     ·exfalso;linarith only[h10,h16.2,h26.2,aq,a7.1,hh0,hh1,hh2]
     ·exfalso;linarith only[h16.2,h26.2,aq,h5,hh0,hh2]
    ·obtain hh3|hh3:=lt_or_ge ((k-r+w+e)/4) (-1)
     ·obtain aq|aq:=aq
      ·exfalso;linarith only[bad,h0,h10,h12,h15,h2,h25.2,h28.1,h30,h32,aq,a7.1,h5,h8,hh3]
      ·exfalso;linarith only[bad,h0,h14,h15,h2,h25.2,h28.1,h30,h32,aq,a7.2,h4,h5,hh3]
     ·obtain hh4|hh4:=lt_or_ge v 1
      ·obtain h23|h23|h23:=h23
       ·exfalso;linarith only[bad,h0,h16.1,h23,h28.1,h29,h33,a7.2,h5,hh1,hh2,hh3,hh4]
       ·exfalso;linarith only[bad,h0,h13,h14,h23,h26.2,h28.1,h28.2,h29,h30,h32,a7.2,hh0,hh4]
       ·exfalso;linarith only[bad,h0,h13,h14,h23,h26.2,h28.1,h28.2,h29,h30,h32,a7.2,hh0,hh4]
      ·obtain aj|aj|aj:=aj
       ·exfalso;linarith only[aj,hh4]
       ·obtain h22|h22:=h22
        ·exfalso;linarith only[bad,h0,h15,h2,h22,h26.2,h28.1,h28.2,h30,h32,a7.2,aj.1,h5,hh0,hh4]
        ·exfalso;linarith only[h22,hh4]
       ·exfalso;linarith only[bad,h0,h14,h15,h2,h26.2,h28.1,h28.2,h30,h32,a7.2,h4,aj,h5,hh0]
   ·exfalso;linarith only[bad,h13,h15,h2,h25.2,h26.2,h28.1,h30,h32,a7.2,h4,h5,h8,hh0,hh1]
  ·obtain a9|a9:=a9
   ·obtain hh2|hh2:=lt_or_ge y 0
    ·obtain h23|h23|h23:=h23
     ·obtain a8|a8:=a8
      ·obtain hh5|hh5:=lt_or_ge k 1
       ·obtain hh6|hh6:=lt_or_ge r 1
        ·obtain hh7|hh7:=lt_or_ge ((k-r+w+e)/4) 0
         ·exfalso;linarith only[h25.2,h26.1,hh0,hh7]
         ·exfalso;linarith only[bad,h14,h17,h29,h31,a7.2,ai,a8,a9,hh0,hh2,hh5,hh6,hh7]
        ·exfalso;linarith only[bad,h15,h17,h2,h28.2,h29,h3,h30,h31,a7.2,a9,hh0,hh5,hh6]
       ·exfalso;linarith only[bad,h0,h14,h17,h23,h28.2,h29,h31,a7.2,ai,a8,a9,hh0,hh5]
      ·exfalso;linarith only[bad,h0,h15,h2,h23,h28.2,h29,h31,a7.2,a8.1,a8.2,h4,a9,h6,hh0]
     ·obtain h22|h22:=h22
      ·obtain a8|a8:=a8
       ·exfalso;linarith only[bad,h0,h14,h17,h22,h23,h28.1,h28.2,h29,h31,a7.2,ai,a8,hh0]
       ·exfalso;linarith only[bad,h0,h22,h23,h28.2,h29,h31,a7.2,a8.1,a8.2,h4,h6,hh0,hh2]
      ·exfalso;linarith only[bad,h0,h14,h15,h2,h22,h23,h28.2,h29,h31,a7.2,ai,h6,hh0,hh2]
     ·exfalso;linarith only[bad,h0,h14,h15,h2,h23,h28.2,h29,h31,h32,h33,a7.2,h4,h6,hh0]
    ·obtain hh3|hh3:=lt_or_ge (c/2) 1
     ·obtain hh5|hh5:=lt_or_ge k 1
      ·exfalso;linarith only[bad,h0,h14,h15,h17,h2,h31,a7.2,ai,a9,h9,hh0,hh2,hh5]
      ·obtain a8|a8:=a8
       ·obtain h23|h23|h23:=h23
        ·exfalso;linarith only[bad,h0,h17,h23,h28.2,h29,h31,a7.2,ai,a8,a9,hh0,hh2,hh5]
        ·exfalso;linarith only[bad,h0,h14,h2,h21,h23,h28.1,h28.2,h31,h33,a7.2,ai,a8,hh0,hh2,hh3]
        ·exfalso;linarith only[bad,h0,h14,h19,h2,h21,h23,h28.2,h31,h33,a7.2,a8,a9,hh0,hh2,hh3]
       ·obtain h22|h22:=h22
        ·exfalso;linarith only[bad,h0,h15,h2,h22,h31,a7.2,a8.1,a8.2,h4,a9,h6,hh0,hh2]
        ·exfalso;linarith only[bad,h0,h14,h19,h22,h31,a7.2,a8.1,a8.2,a9,h6,hh0,hh2,hh3]
     ·exfalso;linarith only[bad,h0,h14,h15,h18.1,h2,h28.2,h29,h31,h33,a7.2,h4,h6,hh0,hh2,hh3]
   ·obtain hh2|hh2:=lt_or_ge k 1
    ·obtain hh4|hh4:=lt_or_ge ((k-r+w+e)/4) 0
     ·exfalso;linarith only[h25.2,h26.1,hh0,hh4]
     ·exfalso;linarith only[bad,h0,h13,h14,h15,h17,h2,h28.1,h29,h31,a7.2,a9,hh0,hh2,hh4]
    ·obtain hh4|hh4:=lt_or_ge ((k-r+w+e)/4) 1
     ·obtain a8|a8:=a8
      ·obtain h23|h23|h23:=h23
       ·exfalso;linarith only[bad,h0,h17,h23,h25.2,h30,h31,a7.2,ai,a8,a9,hh0,hh2,hh4]
       ·exfalso;linarith only[bad,h0,h14,h15,h2,h23,h25.2,h30,h31,a7.2,a8,a9,h6,hh0,hh4]
       ·exfalso;linarith only[bad,h0,h14,h15,h2,h23,h28.2,h29,h30,h31,a7.2,a8,a9,h6,hh0]
      ·obtain h22|h22:=h22
       ·exfalso;linarith only[bad,h0,h15,h2,h22,h28.2,h29,h30,h31,a7.2,a8.1,h4,a9,h6,hh0]
       ·exfalso;linarith only[bad,h0,h13,h14,h22,h28.2,h29,h31,a7.2,a8.1,a8.2,a9,h6,hh0]
     ·exfalso;linarith only[bad,h0,h14,h15,h17,h2,h29,h33,a7.2,ai,h4,a9,h6,hh4]
 have gp:0<g:=by omega
 have payT (kn:k=r-w) (lg:g-D<=r+i) (vr:v=1->2<=r) (un:u=0) (np:0<n) :
     75*c<=38*k+24*r-10*e-6*w-32*g+75*i-75*v+13*D+5*y+15*zh:=by
  have near:=ny un np gp
  have sn:=sn un np gp
  simp [Z5.usl] at sn
  have ch:a+2*g-w-r<=n\/2*g+3*c-r-i<=2*n:=by
   by_cases h:2*g+3*c<=r+i
   ·right;omega
   by_cases hp:a+2*g<=w+r
   ·left;omega
   exact (strong gp (by omega) (by omega)).2.2
  have h0:0<=i:=by clear * - ii;omega
  have h2:0<=b:=by clear * - bn;omega
  have h3:0<=v:=by clear * - vn;omega
  have h4:0<=1-i-v:=by clear * - iv;omega
  have h5:0<=e:=by clear * - en;omega
  have h6:0<=1-e:=by clear * - eu;omega
  have h9:0<=2*k-w-4*v+3*i-b:=by clear * - so;omega
  have h10:0<=a:=by clear * - an;omega
  have h11:0<=c:=by clear * - cn;omega
  have h12:0<=a-4*c:=by clear * - ca;omega
  have h15:0<=2*k-w-4*v+3*i-b-3*c:=by clear * - cw;omega
  have h17:0<=r-e:=by clear * - er rn en eu;omega
  have h18:0<=c-2*(c/2)/\0<=1-c+2*(c/2):=by clear * - cn;omega
  have h19:0<=k+i-3*c+2*(c/2):=by clear * - ck;omega
  have h21:0<=2*k-w-4*v+3*i-b-4*c+2*(c/2):=by clear * - cw;omega
  have h24:0<=r-3*c+c-2*(c/2)-e:=by clear * - cr er en eu;omega
  have h26:0<=k+i-2*c-1\/0<=2*c-k-i:=by clear * - ki;omega
  have a7:0<=y+2:=by clear * - yl;omega
  have aj:0<=g-32:=by clear * - ge gd;omega
  have aC:0<= -v\/0<=e-1:=by clear * - ve vn iv ii;omega
  have aK:0<=e-i:=by clear * - no ge;omega
  have am:0<=k-r+w/\0<= -(k-r+w):=by clear * - kn;omega
  have aB:0<=r+i-g+D:=by clear * - lg;omega
  have aF:0<=3*k-r+3*i-4*v-b-3*c:=by clear * - kn cw;omega
  have aH:0<=k+i-e:=by clear * - kn so bn vn ki er eu en rn;omega
  have aA:0<=k+i-3*v:=by clear * - kn so bn vn ki er eu en rn vr ii iv ve;omega
  have aD:0<=3*k-r+3*i-4*v-b-4*c+2*(c/2):=by clear * - kn cw;omega
  have ak:0<=y-g+2*e\/0<=y-2*D+g-2*e:=by clear * - near;omega
  have aw:0<=D+1-n:=by clear * - near;omega
  have ao:0<=n-a-2*g+w+r\/0<=2*n-2*g-3*c+r+i:=by clear * - ch;omega
  have aJ:0<=zh+e:=by clear * - zr un en eu;omega
  have aG:0<=zh+5-n:=by clear * - sn;omega
  have al:0<=g-n-e-1\/0<=zh+e-g+0:=by clear * - sn gd;omega
  have av:0<=g-n-e-3\/0<=zh+e-g+4:=by clear * - sn gd;omega
  by_contra! bad71
  have bad:0<= -1-(38*k+24*r-10*e-6*w-32*g+75*i-75*v+13*D+5*y-75*c+15*zh):=by clear * - bad71;omega
  obtain ao|ao:=ao
  ·exfalso;linarith only[bad,h0,h10,h12,h15,h2,h3,a7,aj,am.2,h6,aw,ao,aJ,aG]
  ·obtain h26|h26:=h26
   ·obtain av|av:=av
    ·obtain ak|ak:=ak
     ·exfalso;linarith only[bad,h0,h11,h2,aj,am.1,h5,aA,ak,aw,ao,aG,av,h9]
     ·exfalso;linarith only[bad,h0,h11,h2,h4,aj,am.1,h5,ak,aw,ao,aG,av,h9]
    ·obtain ak|ak:=ak
     ·obtain al|al:=al
      ·exfalso;linarith only[bad,h0,h15,h2,aj,aB,aF,aA,ak,aw,ao,al,av,h9]
      ·exfalso;linarith only[bad,h0,h17,h18.2,h2,h21,h24,aj,aB,aA,aD,h6,ak,al]
     ·obtain al|al:=al
      ·obtain aC|aC:=aC
       ·exfalso;linarith only[bad,h0,h11,h2,h26,aj,aC,am.2,ak,aw,ao,al,av,h9]
       ·exfalso;linarith only[bad,h0,h11,h2,aj,aC,am.1,aA,ak,aw,ao,al,av,h9]
      ·exfalso;linarith only[bad,h0,h2,h21,h24,aj,aB,aF,aA,aD,h6,ak,aw,ao,al]
   ·obtain al|al:=al
    ·exfalso;linarith only[h2,h26,h3,aK,aF,h5,ao,al]
    ·obtain ak|ak:=ak
     ·exfalso;linarith only[bad,h0,h17,h19,h2,h21,h24,h26,aj,aB,aH,aD,ak,al]
     ·exfalso;linarith only[bad,h0,h15,h2,h21,h24,h26,aj,aB,aH,aD,ak,aw,ao,al]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·by_cases away:2*g+3*c<=r+i\/a+2*g<=w+r
  case neg =>
   obtain ⟨un,np,_⟩:=strong gp (by omega) (by omega)
   have aI:=ny un np gp
   exact payT (by clear * - un ord zz0;omega) (by clear * - gr ii aI np;omega) (by clear * - ge gr;omega) un np
  have ne:=away
  have h0:0<=i:=by clear * - ii;omega
  have h2:0<=b:=by clear * - bn;omega
  have h3:0<=v:=by clear * - vn;omega
  have h4:0<=1-i-v:=by clear * - iv;omega
  have h6:0<=1-e:=by clear * - eu;omega
  have h9:0<=2*k-w-4*v+3*i-b:=by clear * - so;omega
  have h12:0<=a-4*c:=by clear * - ca;omega
  have h13:0<=k+i-2*c:=by clear * - ck;omega
  have h14:0<=r-3*c:=by clear * - cr;omega
  have h15:0<=2*k-w-4*v+3*i-b-3*c:=by clear * - cw;omega
  have h27:0<=D+1:=by clear * - lo;omega
  have h28:0<=D+(k-r+w+e)-4*((k-r+w+e)/4)+e/\0<=D+2-(k-r+w+e)+4*((k-r+w+e)/4)-e:=by clear * - lo tw ord zd en eu;omega
  have h29:0<=y+2*(k-r+w+e)-8*((k-r+w+e)/4):=by clear * - yl tw ord zd;omega
  have h30:0<=y+2:=by clear * - yl;omega
  have h32:0<=zh+5:=by clear * - zr tw ord zd;omega
  have a7:0<=g-32:=by clear * - ge gd;omega
  have ab:0<=r-g:=by clear * - gr;omega
  have a9:0<=w+r-2*g\/0<=r+i-2*g:=by clear * - far;omega
  have am:0<=r+i-2*g-3*c\/0<=w+r-a-2*g\/0<=D+1-a-2*g+w+r\/0<=2*D+2-2*g+r+i-3*c:=by clear * - ne;omega
  by_contra! bad71
  have bad:0<= -1-(38*k+24*r-10*e-6*w-32*g+75*i-75*v+13*D+5*y-75*c+15*zh):=by clear * - bad71;omega
  obtain a9|a9:=a9
  ·obtain am|am|am|am:=am
   ·exfalso;linarith only[bad,h0,h13,h15,h2,h28.1,h28.2,h29,h32,a7,a9,am,h9]
   ·exfalso;linarith only[bad,h0,h12,h15,h2,h27,h28.2,h29,h3,h32,a7,ab,a9,am]
   ·exfalso;linarith only[bad,h0,h12,h15,h2,h28.2,h29,h3,h30,h32,a7,ab,a9,am,h6]
   ·exfalso;linarith only[bad,h0,h15,h2,h3,h30,h32,a7,ab,a9,am,h6,h9]
  ·exfalso;linarith only[bad,h0,h13,h14,h15,h2,h28.1,h28.2,h29,h32,a7,h4,a9]
 ·exact payT kn (by clear * - lg;omega) vr un np
 ·have h0:0<=i:=by clear * - ii;omega
  have h2:0<=b:=by clear * - bn;omega
  have h3:0<=v:=by clear * - vn;omega
  have h4:0<=1-i-v:=by clear * - iv;omega
  have h5:0<=e:=by clear * - en;omega
  have h6:0<=1-e:=by clear * - eu;omega
  have h9:0<=2*k-w-4*v+3*i-b:=by clear * - so;omega
  have h10:0<=a:=by clear * - an;omega
  have h12:0<=a-4*c:=by clear * - ca;omega
  have h15:0<=2*k-w-4*v+3*i-b-3*c:=by clear * - cw;omega
  have h16:0<=r-e-2*((r-e)/2)/\0<= -(r-e-2*((r-e)/2)):=by clear * - er;omega
  have h22:0<= -c\/0<= -v:=by clear * - cv;omega
  have h25:0<=(k-r+w+e)-4*((k-r+w+e)/4)/\0<=1-(k-r+w+e)+4*((k-r+w+e)/4):=by clear * - tw ord zd;omega
  have h26:0<=(k-r+w+e)-8*((k-r+w+e)/8)/\0<=5-(k-r+w+e)+8*((k-r+w+e)/8):=by clear * - tw ord zd;omega
  have h27:0<=D+1:=by clear * - lo;omega
  have h28:0<=D+(k-r+w+e)-4*((k-r+w+e)/4)+e/\0<=D+2-(k-r+w+e)+4*((k-r+w+e)/4)-e:=by clear * - lo tw ord zd en eu;omega
  have h29:0<=y+2*(k-r+w+e)-8*((k-r+w+e)/4):=by clear * - yl tw ord zd;omega
  have h30:0<=y+2:=by clear * - yl;omega
  have h31:0<=zh+(k-r+w+e)-8*((k-r+w+e)/8):=by clear * - zr ord zd;omega
  have h32:0<=zh+5:=by clear * - zr tw ord zd;omega
  have h33:0<=zh+(k-r+w+e)-4*((k-r+w+e)/4)+4:=by clear * - zr tw ord zd;omega
  have a7:0<=g-32:=by clear * - ge gd;omega
  have ai:0<=g-32*(g/32)/\0<= -(g-32*(g/32)):=by clear * - gd;omega
  have ap:0<= -v\/0<=e-1:=by clear * - ve vn iv ii;omega
  have a8:0<=e-i:=by clear * - no ge;omega
  have ab:0<=w-2*g-a+r/\0<= -(w-2*g-a+r):=by clear * - wm;omega
  have a9:0<=2*r+i-4*v-w:=by clear * - wv;omega
  have aj:0<=4*g+4*r-2*e+5*i+2-5*w:=by clear * - wp;omega
  by_contra! bad71
  have bad:0<= -1-(38*k+24*r-10*e-6*w-32*g+75*i-75*v+13*D+5*y-75*c+15*zh):=by clear * - bad71;omega
  obtain hh0|hh0:=lt_or_ge ((k-r+w+e)/4) 8
  ·exfalso;linarith only[bad,h0,h10,h12,h2,h27,h28.2,h29,h3,h30,h32,a7,ab.1,h9,hh0]
  ·obtain hh1|hh1:=lt_or_ge ((k-r+w+e)/8) 4
   ·exfalso;linarith only[h25.1,h26.2,hh0,hh1]
   ·obtain hh2|hh2:=lt_or_ge ((r-e)/2) 12
    ·obtain hh3|hh3:=lt_or_ge ((k-r+w+e)/8) 5
     ·exfalso;linarith only[h10,h16.2,h2,h26.2,h3,a7,h4,ab.1,h6,h9,hh2,hh3]
     ·obtain hh4|hh4:=lt_or_ge g 34
      ·obtain hh5|hh5:=lt_or_ge (g/32) 2
       ·obtain hh6|hh6:=lt_or_ge c 1
        ·obtain hh7|hh7:=lt_or_ge w 44
         ·obtain hh8|hh8:=lt_or_ge ((k-r+w+e)/4) 11
          ·exfalso;linarith only[bad,h0,h10,h12,h15,h2,h25.2,h27,h28.2,h3,h30,h31,a7,ab.1,hh3,hh8]
          ·obtain hh9|hh9:=lt_or_ge ((r-e)/2) 11
           ·exfalso;linarith only[bad,h10,h12,h16.2,h25.1,h27,h29,h3,h33,a7,ab.1,a9,h6,hh8,hh9]
           ·exfalso;linarith only[bad,h0,h15,h16.1,h2,h27,h28.2,h29,h33,ai.2,a9,hh5,hh6,hh7,hh8,hh9]
         ·exfalso;linarith only[bad,h15,h16.2,h2,h28.1,h28.2,h29,h31,h33,ai.2,a9,aj,hh2,hh3,hh5,hh6,hh7]
        ·exfalso;linarith only[bad,h12,h15,h16.2,h2,h28.2,h29,h3,h32,h33,a7,ab.1,aj,h6,hh2,hh6]
       ·exfalso;linarith only[ai.1,hh4,hh5]
      ·obtain hh6|hh6:=lt_or_ge (g/32) 2
       ·exfalso;linarith only[ai.2,hh4,hh6]
       ·exfalso;linarith only[h10,h16.2,h3,ai.1,h4,ab.1,aj,h6,hh2,hh6]
    ·obtain hh3|hh3:=lt_or_ge w 41
     ·obtain hh4|hh4:=lt_or_ge ((k-r+w+e)/4) 9
      ·exfalso;linarith only[bad,h0,h10,h12,h15,h2,h25.2,h28.1,h28.2,h3,h30,h31,a7,ab.1,hh1,hh4]
      ·obtain ap|ap:=ap
       ·obtain hh6|hh6:=lt_or_ge y 0
        ·exfalso;linarith only[bad,h0,h12,h16.1,h28.1,h28.2,h29,h33,a7,ap,ab.1,hh2,hh3,hh4,hh6]
        ·obtain hh7|hh7:=lt_or_ge g 33
         ·exfalso;linarith only[bad,h0,h12,h15,h16.1,h2,h28.1,h28.2,h33,ap,ab.1,hh2,hh3,hh4,hh6,hh7]
         ·exfalso;linarith only[bad,h0,h10,h12,h28.1,h29,h33,ap,ab.1,h6,hh3,hh4,hh7]
       ·obtain hh6|hh6:=lt_or_ge y 0
        ·obtain hh7|hh7:=lt_or_ge D 0
         ·exfalso;linarith only[h28.2,h29,ap,hh6,hh7]
         ·obtain hh8|hh8:=lt_or_ge v 1
          ·exfalso;linarith only[bad,h0,h12,h15,h16.1,h2,h29,h33,ab.1,h6,hh2,hh3,hh4,hh6,hh7,hh8]
          ·obtain hh9|hh9:=lt_or_ge k 22
           ·exfalso;linarith only[h16.1,h2,h29,h4,h9,hh2,hh4,hh6,hh8,hh9]
           ·obtain h22|h22:=h22
            ·obtain hh11|hh11:=lt_or_ge (g/32) 2
             ·exfalso;linarith only[bad,h0,h15,h16.1,h2,h22,h30,h32,ai.2,ap,h4,hh11,hh2,hh7,hh9]
             ·exfalso;linarith only[bad,h0,h10,h12,h2,h29,h33,ai.1,h4,ab.1,h6,h9,hh11,hh3,hh4,hh7]
            ·exfalso;linarith only[h22,hh8]
        ·obtain hh7|hh7:=lt_or_ge g 33
         ·exfalso;linarith only[bad,h0,h10,h12,h15,h16.1,h2,h28.2,h33,ap,h4,ab.1,hh2,hh4,hh6,hh7]
         ·exfalso;linarith only[bad,h0,h10,h12,h15,h2,h28.2,h32,h33,ap,ab.1,hh3,hh4,hh6,hh7]
     ·obtain hh4|hh4:=lt_or_ge k 21
      ·obtain hh5|hh5:=lt_or_ge i 1
       ·exfalso;linarith only[h2,h3,h9,hh3,hh4,hh5]
       ·obtain hh6|hh6:=lt_or_ge (g/32) 2
        ·exfalso;linarith only[bad,h12,h15,h16.1,h2,h28.2,h29,h31,h32,h33,ai.2,a8,h4,ab.1,hh1,hh2,hh5,hh6]
        ·exfalso;linarith only[bad,h10,h15,h2,h28.2,h29,h3,h32,h33,ai.1,a8,h4,ab.1,h9,hh4,hh6]
      ·obtain hh5|hh5:=lt_or_ge ((k-r+w+e)/4) 9
       ·exfalso;linarith only[bad,h0,h12,h15,h2,h25.2,h27,h28.2,h30,h31,ab.1,h9,hh1,hh3,hh4,hh5]
       ·obtain hh6|hh6:=lt_or_ge ((r-e)/2) 13
        ·obtain hh7|hh7:=lt_or_ge ((k-r+w+e)/4) 10
         ·exfalso;linarith only[h16.2,h25.2,hh3,hh4,hh6,hh7]
         ·obtain hh8|hh8:=lt_or_ge ((k-r+w+e)/8) 5
          ·exfalso;linarith only[h25.1,h26.2,hh7,hh8]
          ·obtain hh9|hh9:=lt_or_ge (g/32) 2
           ·exfalso;linarith only[bad,h0,h12,h15,h16.1,h2,h27,h30,h31,h32,ai.2,h4,ab.1,h5,hh2,hh8,hh9]
           ·exfalso;linarith only[h10,h16.2,h3,ai.1,h4,ab.1,aj,h6,hh6,hh9]
        ·obtain hh7|hh7:=lt_or_ge g 34
         ·exfalso;linarith only[bad,h0,h12,h15,h16.1,h2,h27,h28.1,h30,h32,ab.1,h5,hh3,hh5,hh6,hh7]
         ·obtain hh8|hh8:=lt_or_ge (g/32) 2
          ·exfalso;linarith only[ai.2,hh7,hh8]
          ·obtain hh9|hh9:=lt_or_ge w 85
           ·exfalso;linarith only[bad,h0,h10,h12,h15,h2,h27,h28.2,h29,h3,h32,ai.1,ab.1,hh8,hh9]
           ·obtain hh10|hh10:=lt_or_ge ((k-r+w+e)/4) 21
            ·exfalso;linarith only[bad,h0,h12,h15,h2,h25.2,h27,h28.2,h3,h30,h32,ab.1,h9,hh10,hh9]
            ·obtain hh11|hh11:=lt_or_ge r 43
             ·exfalso;linarith only[bad,h12,h15,h2,h28.2,h29,h3,h32,h33,a8,ab.1,a9,h9,hh11,hh9]
             ·obtain hh12|hh12:=lt_or_ge k 43
              ·exfalso;linarith only[bad,h12,h15,h2,h28.2,h29,h3,h32,h33,ab.1,h9,hh10,hh11,hh12]
              ·obtain hh13|hh13:=lt_or_ge (g/32) 3
               ·obtain hh14|hh14:=lt_or_ge w 86
                ·obtain hh15|hh15:=lt_or_ge v 1
                 ·exfalso;linarith only[bad,h0,h12,h15,h2,h27,h28.2,h29,h32,ab.1,hh11,hh12,hh14,hh15]
                 ·exfalso;linarith only[bad,h0,h12,h15,h2,h27,h28.2,h29,h32,ab.1,a9,h9,hh15,hh9]
                ·exfalso;linarith only[bad,h0,h12,h15,h2,h27,h28.2,h29,h3,h32,ai.2,ab.1,hh11,hh13,hh14]
               ·exfalso;linarith only[bad,h0,h10,h12,h15,h2,h27,h28.2,h29,h3,h30,h32,ai.1,ab.1,aj,hh13]
theorem K9P (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%4<=1) (yl: -2*((e+u)%2)<=y)
 (ny:u=0->0<n->0<g->n-n%2<=D/\D-8<=y/\(g-2*e<=y\/2*D-g+2*e<=y))
 (no:0<g->i<=e) (ca:4*c+c%2<=a) (cn:0<=c) (ck:2*c+c%2<=k+i) (cw:3*c+c%2<=2*k-w+3*i-b-4*v)
 (cr:3*c<=r) (cv:c=0\/v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g->r+i<2*g+3*c->w+r<a+2*g->u=0/\0<n/\
   (a+2*g-w-r<=n\/2*g+3*c-r-i<=2*n))
 (site:g=0->i+v>0->e=0)
 (zr:Z5.usl true (e+u) (zh+(e+u)))
 (sn:u=0->0<n->0<g->Z5.usl true (e+n) (zh+e)) :
 1003*c<=359*k+122*r-43*e-68*w-219*g+662*i-160*b-578*v+79*D+140*y:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord cs gd zd
 have shift:=mid.shift
 have three:=mid.three
 have large:=mid.large
 simp [Z5.usl] at zr
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz0,ve,ht⟩
 ·have h0:0<=i:=by clear * - ii;omega
  have h1:0<=i-b:=by clear * - bi;omega
  have h2:0<=b:=by clear * - bn;omega
  have h3:0<=v:=by clear * - vn;omega
  have h4:0<=1-i-v:=by clear * - iv;omega
  have h5:0<=e:=by clear * - en;omega
  have h6:0<=1-e:=by clear * - eu;omega
  have h10:0<=a:=by clear * - an;omega
  have h12:0<=a-4*c:=by clear * - ca;omega
  have h13:0<=k+i-2*c:=by clear * - ck;omega
  have h14:0<=r-3*c:=by clear * - cr;omega
  have h15:0<=2*k-w-4*v+3*i-b-3*c:=by clear * - cw;omega
  have h17:0<=r-e:=by clear * - er rn en eu;omega
  have h18:0<=c-2*(c/2)/\0<=1-c+2*(c/2):=by clear * - cn;omega
  have h19:0<=k+i-3*c+2*(c/2):=by clear * - ck;omega
  have h21:0<=2*k-w-4*v+3*i-b-4*c+2*(c/2):=by clear * - cw;omega
  have h22:0<=2*(c/2)-c\/0<=c-2*(c/2)-1:=by clear * - cn;omega
  have h24:0<=r-3*c+c-2*(c/2)-e:=by clear * - cr er en eu;omega
  have h25:0<=r-3*c+e-c+2*(c/2):=by clear * - cr er en eu;omega
  have h26:0<=k+i-2*c-1\/0<=2*c-k-i:=by clear * - ki;omega
  have h28:0<= -c\/0<= -v:=by clear * - cv;omega
  have h30:0<= -c\/0<=r-4\/0<=e-1:=by clear * - cr er en eu;omega
  have h31:0<=(k-r+w+e)-4*((k-r+w+e)/4)/\0<=1-(k-r+w+e)+4*((k-r+w+e)/4):=by clear * - tw ord zd;omega
  have h33:0<=D+1:=by clear * - lo;omega
  have ak:0<=D+(k-r+w+e)-4*((k-r+w+e)/4)+e/\0<=D+2-(k-r+w+e)+4*((k-r+w+e)/4)-e:=by clear * - lo tw ord zd en eu;omega
  have h35:0<=y+2*(k-r+w+e)-8*((k-r+w+e)/4):=by clear * - yl tw ord zd;omega
  have aq:0<=y+2:=by clear * - yl;omega
  have aP:0<= -(k-r+w+e)+4*((k-r+w+e)/4)\/0<=1-(k-r+w+e)+8*((k-r+w+e)/8):=by clear * - zr tw ord zd;omega
  have aT:0<=4*((k-r+w+e)/4)-8*((k-r+w+e)/8)/\0<=4-4*((k-r+w+e)/4)+8*((k-r+w+e)/8):=by clear * - tw ord zd;omega
  have aF:0<=k-a-2*g+2*w\/0<=2*k-r+2*w:=by clear * - shift;omega
  have a8:0<=g/\0<= -(g):=by clear * - g0;omega
  have aO:0<=r+i-w:=by clear * - wi;omega
  have aj:0<= -v\/0<=r-2/\0<= -w:=by clear * - z3 vn iv ii;omega
  have aw:0<=D+k-r+w\/0<=D-k+r-w:=by clear * - zl;omega
  have av:0<= -v\/0<=k-1+2*w/\0<=1-k-2*w\/0<=2*k-2-r+2*w:=by clear * - three g0 vn iv ii;omega
  have aC:0<= -i-v\/0<= -e:=by clear * - site g0 ii vn;omega
  by_contra! bad71
  have bad:0<= -1-(359*k+122*r-43*e-68*w-219*g+662*i-160*b-578*v+79*D+140*y-1003*c):=by clear * - bad71;omega
  obtain h26|h26:=h26
  ·obtain aj|aj:=aj
   ·obtain hh3|hh3:=lt_or_ge (r) 1
    ·exfalso;linarith only[bad,h0,h1,h14,h26,ak.1,ak.2,h35,aq,a8.2,aO,aj,hh3]
    ·obtain hh4|hh4:=lt_or_ge (w) 1
     ·exfalso;linarith only[bad,h0,h1,h14,h26,ak.1,ak.2,h35,aq,a8.2,aj,hh3,hh4]
     ·obtain h22|h22:=h22
      ·obtain h30|h30|h30:=h30
       ·exfalso;linarith only[bad,h0,h1,h26,h30,h33,ak.2,h35,aq,a8.2,aO,aj,hh3]
       ·obtain hh7|hh7:=lt_or_ge (((k-r+w+e)/4)) 1
        ·exfalso;linarith only[bad,h0,h1,h18.1,h25,h26,h30,h31.2,h33,ak.2,aq,a8.2,aj,hh7]
        ·exfalso;linarith only[bad,h0,h1,h21,h24,h25,h33,ak.1,h35,aq,a8.2,aO,aj,hh7]
       ·exfalso;linarith only[bad,h0,h1,h21,h22,h24,h26,h30,ak.2,h35,aq,a8.2,aO,aj]
      ·obtain hh6|hh6:=lt_or_ge (((k-r+w+e)/4)) 1
       ·exfalso;linarith only[bad,h0,h1,h21,h22,h25,h26,ak.2,h35,aq,a8.2,aj,hh4,hh6]
       ·exfalso;linarith only[bad,h0,h1,h21,h22,h24,h25,ak.2,h35,aq,a8.2,aO,aj,hh6]
   ·obtain h28|h28:=h28
    ·obtain hh3|hh3:=lt_or_ge (v) 1
     ·exfalso;linarith only[bad,h0,h1,h26,h28,ak.1,ak.2,h35,aq,a8.2,aj.1,aj.2,hh3]
     ·obtain aw|aw:=aw
      ·exfalso;linarith only[bad,h0,h1,h15,h28,ak.2,h35,aq,h4,a8.2,aj.1,aw,h6]
      ·obtain aC|aC:=aC
       ·exfalso;linarith only[h0,aC,hh3]
       ·obtain av|av|av:=av
        ·exfalso;linarith only[av,hh3]
        ·exfalso;linarith only[bad,h0,h15,h2,h28,aq,a8.2,aj.1,aw,av.1,aC,hh3]
        ·exfalso;linarith only[bad,h0,h1,h15,h28,aq,h4,a8.2,aj.1,aw,av,aC]
    ·exfalso;linarith only[bad,h0,h1,h14,h26,h28,ak.1,ak.2,h35,aq,a8.2,aj.1,aj.2]
  ·obtain hh1|hh1:=lt_or_ge (((k-r+w+e)/4)) 0
   ·obtain aF|aF:=aF
    ·exfalso;linarith only[bad,h0,h1,h10,h12,h13,h15,h31.2,ak.1,aq,aF,a8.2,hh1]
    ·obtain h28|h28:=h28
     ·exfalso;linarith only[bad,h0,h1,h15,h26,h28,h31.2,ak.1,aq,aF,a8.2,h5,hh1]
     ·obtain hh4|hh4:=lt_or_ge (((k-r+w+e)/8)) 0
      ·obtain aP|aP:=aP
       ·exfalso;linarith only[bad,h0,h1,h13,h14,h19,h24,h28,ak.1,h35,aP,aF,a8.2,hh1]
       ·exfalso;linarith only[bad,h0,h1,h13,h14,h18.1,h25,h28,ak.1,ak.2,aq,aP,aF,a8.2,hh4]
      ·exfalso;linarith only[aT.1,hh1,hh4]
   ·exfalso;linarith only[bad,h0,h17,h19,h2,h21,h24,h26,h3,ak.1,h35,a8.2,hh1]
 have gp:0<g:=by omega
 have payT (kn:k=r-w) (lg:g-D<=r+i) (vr:v=1->2<=r) (un:u=0) (np:0<n) :
     1003*c<=359*k+122*r-43*e-68*w-219*g+662*i-160*b-578*v+79*D+140*y:=by
  have near:=ny un np gp
  have sn:=sn un np gp
  simp [Z5.usl] at sn
  have ch:a+2*g-w-r<=n\/2*g+3*c-r-i<=2*n:=by
   by_cases h:2*g+3*c<=r+i
   ·right;omega
   by_cases hp:a+2*g<=w+r
   ·left;omega
   exact (strong gp (by omega) (by omega)).2.2
  have aI:g=32*(g/32):=by clear * - gd;omega
  have h0:0<=i:=by clear * - ii;omega
  have h1:0<=i-b:=by clear * - bi;omega
  have h2:0<=b:=by clear * - bn;omega
  have h3:0<=v:=by clear * - vn;omega
  have h4:0<=1-i-v:=by clear * - iv;omega
  have h5:0<=e:=by clear * - en;omega
  have h6:0<=1-e:=by clear * - eu;omega
  have h9:0<=2*k-w-4*v+3*i-b:=by clear * - so;omega
  have h10:0<=a:=by clear * - an;omega
  have h11:0<=c:=by clear * - cn;omega
  have h12:0<=a-4*c:=by clear * - ca;omega
  have h15:0<=2*k-w-4*v+3*i-b-3*c:=by clear * - cw;omega
  have h16:0<=r-e-2*((r-e)/2)/\0<= -(r-e-2*((r-e)/2)):=by clear * - er;omega
  have h18:0<=c-2*(c/2)/\0<=1-c+2*(c/2):=by clear * - cn;omega
  have h19:0<=k+i-3*c+2*(c/2):=by clear * - ck;omega
  have h21:0<=2*k-w-4*v+3*i-b-4*c+2*(c/2):=by clear * - cw;omega
  have h22:0<=2*(c/2)-c\/0<=c-2*(c/2)-1:=by clear * - cn;omega
  have h24:0<=r-3*c+c-2*(c/2)-e:=by clear * - cr er en eu;omega
  have h25:0<=r-3*c+e-c+2*(c/2):=by clear * - cr er en eu;omega
  have h26:0<=k+i-2*c-1\/0<=2*c-k-i:=by clear * - ki;omega
  have h28:0<= -c\/0<= -v:=by clear * - cv;omega
  have aq:0<=y+2:=by clear * - yl;omega
  have a8:0<=g-32:=by clear * - ge gd;omega
  have aO:0<=g-32*(g/32)/\0<= -(g-32*(g/32)):=by clear * - gd;omega
  have aA:0<= -v\/0<=e-1:=by clear * - ve vn iv ii;omega
  have aj:0<=e-i:=by clear * - no ge;omega
  have am:0<=k-r+w/\0<= -(k-r+w):=by clear * - kn;omega
  have aw:0<=r+i-g+D:=by clear * - lg;omega
  have av:0<= -v\/0<=r-2:=by clear * - vr vn iv ii;omega
  have al:0<=3*k-r+3*i-4*v-b-3*c:=by clear * - kn cw;omega
  have aC:0<=k+i-e:=by clear * - kn so bn vn ki er eu en rn;omega
  have aK:0<=k+i-3*v:=by clear * - kn so bn vn ki er eu en rn vr ii iv ve;omega
  have aS:0<=y+2*e:=by clear * - yl un en eu;omega
  have aL:0<= -v\/0<=v-1:=by clear * - vn;omega
  have a9:0<= -e\/0<=e-1:=by clear * - en;omega
  have aH:0<= -i\/0<=i-1:=by clear * - ii;omega
  have aG:0<=3*k-r+3*i-4*v-b-4*c+2*(c/2):=by clear * - kn cw;omega
  have ai:0<=r+i-3*c-2\/0<=D-g\/0<=D+1-2*g+w+r-4*c:=by clear * - ch ca near gd;omega
  have ap:0<=y-D+8:=by clear * - near;omega
  have a7:0<=y-g+2*e\/0<=y-2*D+g-2*e:=by clear * - near;omega
  have ab:0<=D+1-n:=by clear * - near;omega
  have aR:0<=D-2*(n/2):=by clear * - near;omega
  have aV:0<=n-2*(n/2)/\0<=1-n+2*(n/2):=by clear * - np;omega
  have h64:0<=n-a-2*g+w+r\/0<=2*n-2*g-3*c+r+i:=by clear * - ch;omega
  have aJ:0<=D+1-2*g+w+r-4*c\/0<=2*D+2-2*g+r+i-3*c:=by clear * - ch ca near;omega
  have ao:0<=D+1-2*g+w+r-4*c\/0<=r+i-3*c-6\/0<=D-g+2:=by clear * - ch ca near gd;omega
  have aN:0<=D+1-2*g+w+r-4*c\/0<=r+i-3*c-10\/0<=D-g+4:=by clear * - ch ca near gd;omega
  have aM:0<=D+1-2*g+w+r-4*c\/0<=r+i-3*c-18\/0<=D-g+8:=by clear * - ch ca near gd;omega
  have aQ:0<=n+e-8*((n+e)/8)/\0<=7-n-e+8*((n+e)/8):=by clear * - np;omega
  have aD:0<=e-1\/0<=2*(n/2)-n\/0<=1-n-e+8*((n+e)/8):=by clear * - sn en eu;omega
  have aB:0<=D-g\/0<=g-n-2\/0<=e-1:=by clear * - sn gd near en eu;omega
  by_contra! bad71
  have bad:0<= -1-(359*k+122*r-43*e-68*w-219*g+662*i-160*b-578*v+79*D+140*y-1003*c):=by clear * - bad71;omega
  obtain a7|a7:=a7
  ·obtain h22|h22:=h22
   ·obtain h26|h26:=h26
    ·obtain av|av:=av
     ·obtain h64|h64:=h64
      ·exfalso;linarith only[bad,h0,h12,h15,h2,h3,a8,am.2,aC,ap,a7,h6,ab,h64]
      ·exfalso;linarith only[bad,h0,h1,h22,h24,h26,am.2,aw,av,a7,h6,ab,h64]
     ·obtain hh4|hh4:=lt_or_ge (((r-e)/2)) 1
      ·exfalso;linarith only[h16.2,av,h6,hh4]
      ·obtain h28|h28:=h28
       ·exfalso;linarith only[bad,h0,h1,h15,h16.1,h28,aw,al,aK,a7,h6,hh4]
       ·obtain h64|h64:=h64
        ·exfalso;linarith only[bad,h0,h12,h15,h2,h3,a8,am.2,aC,ap,a7,h6,ab,h64]
        ·exfalso;linarith only[bad,h0,h1,h16.1,h22,h24,h26,h28,am.2,a7,h6,ab,h64,hh4]
    ·obtain ai|ai|ai:=ai
     ·exfalso;linarith only[h2,h24,h26,h3,aj,al,aG,ai]
     ·exfalso;linarith only[bad,h0,h2,h21,h22,h24,h26,h3,aC,aG,ai,a7]
     ·exfalso;linarith only[bad,h0,h15,h2,h3,a8,am.2,aC,ai,ap,a7,h6]
   ·obtain h64|h64:=h64
    ·exfalso;linarith only[bad,h0,h12,h15,h2,h3,a8,am.2,aC,ap,a7,h6,ab,h64]
    ·obtain h28|h28:=h28
     ·obtain av|av:=av
      ·exfalso;linarith only[bad,h0,h1,h19,h21,h22,h28,am.2,aw,av,aC,a7]
      ·exfalso;linarith only[bad,h0,h1,h21,h22,h28,aw,av,aK,aG,a7,h6]
     ·exfalso;linarith only[bad,h0,h1,h19,h22,h24,h28,am.2,aw,a7,h6,ab,h64]
  ·obtain h22|h22:=h22
   ·obtain h26|h26:=h26
    ·obtain h64|h64:=h64
     ·obtain hh4|hh4:=lt_or_ge (r-3*c) 34
      ·exfalso;linarith only[bad,h0,h10,h12,h15,h2,h3,a8,am.2,ap,h6,ab,h64,hh4]
      ·obtain a9|a9:=a9
       ·exfalso;linarith only[bad,h0,h10,h12,h15,h2,h3,al,aS,a9,ap,ab,h64,hh4]
       ·obtain hh6|hh6:=lt_or_ge (((r-e)/2)) 17
        ·exfalso;linarith only[h11,h16.2,h6,hh4,hh6]
        ·obtain hh7|hh7:=lt_or_ge (k+i-2*c) 12
         ·exfalso;linarith only[h2,h3,al,hh4,hh7]
         ·obtain hh8|hh8:=lt_or_ge (2*k-w-3*c+3*i-b-4*v) 1
          ·obtain aL|aL:=aL
           ·obtain hh11|hh11:=lt_or_ge ((D-g)) (-26)
            ·obtain hh12|hh12:=lt_or_ge (((n/2)-(16*(g/32)))) (-13)
             ·obtain hh13|hh13:=lt_or_ge ((((n+e)/8)-(4*(g/32)))) (-4)
              ·exfalso;linarith only[aI,bad,h0,h12,h15,h2,h3,aq,am.2,ap,h6,ab,h64,aQ.2,h9,hh13]
              ·obtain hh14|hh14:=lt_or_ge (((r-e)/2)) 18
               ·exfalso;linarith only[aI,bad,h1,h10,h12,h16.2,aq,am.2,aL,h6,ab,aV.2,h64,h9,hh12,hh14,hh7]
               ·obtain hh15|hh15:=lt_or_ge (w) 25
                ·exfalso;linarith only[h0,h1,h16.1,am.1,aL,a9,hh14,hh15,hh7,hh8]
                ·obtain hh17|hh17:=lt_or_ge (k+i-2*c) 13
                 ·obtain aH|aH:=aH
                  ·obtain hh19|hh19:=lt_or_ge ((c/2)) 1
                   ·exfalso;linarith only[h2,h21,h3,aH,hh15,hh17,hh19]
                   ·obtain hh20|hh20:=lt_or_ge ((g/32)) 2
                    ·exfalso;linarith only[aI,bad,h0,h1,h12,h15,h18.1,aq,am.2,aL,h6,ab,h64,hh19,hh20,hh7]
                    ·exfalso;linarith only[aI,bad,h0,h12,h15,h18.1,h2,h3,al,ap,h6,ab,h64,hh17,hh19,hh20]
                  ·exfalso;linarith only[bad,h12,h15,h16.1,h2,h3,aq,am.2,aH,ap,h6,ab,h64,hh14,hh7]
                 ·obtain hh18|hh18:=lt_or_ge ((g/32)) 2
                  ·exfalso;linarith only[aI,bad,h0,h1,h12,h15,aq,am.2,aL,h6,ab,h64,h9,hh17,hh18]
                  ·exfalso;linarith only[aI,bad,h0,h12,h15,h2,h3,am.2,ap,h6,ab,h64,aQ.1,h9,hh13,hh18]
             ·exfalso;linarith only[aI,aR,hh11,hh12]
            ·exfalso;linarith only[bad,h0,h1,am.2,aL,ap,h6,h9,hh11,hh7,hh8]
           ·exfalso;linarith only[bad,h0,h12,h15,h16.1,h2,aq,a8,am.2,aL,ap,h6,ab,h64,hh6]
          ·exfalso;linarith only[bad,h0,h10,h12,h2,h3,aq,am.2,ap,h6,ab,h64,hh7,hh8]
     ·obtain ai|ai|ai:=ai
      ·obtain a9|a9:=a9
       ·obtain aB|aB|aB:=aB
        ·exfalso;linarith only[bad,h0,h1,h15,al,h5,aK,ai,a7,aB,h9]
        ·obtain aD|aD|aD:=aD
         ·exfalso;linarith only[a9,aD]
         ·exfalso;linarith only[bad,h0,h1,h15,al,h5,aK,a7,aR,h64,aD,aB,h9]
         ·obtain ao|ao|ao:=ao
          ·exfalso;linarith only[bad,h0,h15,h2,h3,a8,al,a9,ap,ab,h64,ao,h9]
          ·obtain hh9|hh9:=lt_or_ge ((D-g)) (-3)
           ·obtain hh10|hh10:=lt_or_ge ((((n+e)/8)-(4*(g/32)))) 0
            ·obtain hh11|hh11:=lt_or_ge (k+i-2*c) 5
             ·exfalso;linarith only[aI,h2,h3,aj,al,h5,h64,aD,hh10,hh11]
             ·obtain aA|aA:=aA
              ·obtain aM|aM|aM:=aM
               ·exfalso;linarith only[bad,h0,h15,h2,h3,a8,al,a9,ap,ab,h64,aM,h9]
               ·exfalso;linarith only[bad,h0,h1,h15,aA,al,a9,ap,ab,h64,aM,h9]
               ·exfalso;linarith only[bad,h0,h1,h11,aA,am.2,ap,a7,ab,h64,aM,hh11]
              ·exfalso;linarith only[aA,a9]
            ·exfalso;linarith only[aI,a9,ab,aQ.1,hh10,hh9]
           ·exfalso;linarith only[bad,h0,h1,h15,h4,al,h5,a7,ao,h9,hh9]
          ·exfalso;linarith only[bad,h0,h1,h15,al,h5,aK,a7,h64,ao,aB,h9]
        ·exfalso;linarith only[a9,aB]
       ·obtain hh6|hh6:=lt_or_ge (((r-e)/2)) 1
        ·exfalso;linarith only[bad,h1,h16.2,h26,h4,am.2,aw,aC,a9,ai,a7,hh6]
        ·obtain ao|ao|ao:=ao
         ·exfalso;linarith only[bad,h0,h15,h2,h3,a8,al,ap,h6,ab,h64,ao,h9]
         ·obtain aH|aH:=aH
          ·obtain hh9|hh9:=lt_or_ge (((r-e)/2)) 3
           ·exfalso;linarith only[h11,h16.2,aH,h6,ao,hh9]
           ·obtain hh10|hh10:=lt_or_ge (k) 3
            ·exfalso;linarith only[h16.1,h2,h3,am.1,a9,aH,h9,hh10,hh9]
            ·obtain hh13|hh13:=lt_or_ge (2*k-w-3*c+3*i-b-4*v) 1
             ·obtain hh14|hh14:=lt_or_ge (w-c) 5
              ·obtain hh16|hh16:=lt_or_ge (r) 8
               ·obtain h28|h28:=h28
                ·obtain aN|aN|aN:=aN
                 ·exfalso;linarith only[bad,h0,h1,a8,am.1,a9,ap,a7,aN,h9,hh14,hh16]
                 ·exfalso;linarith only[aH,aN,h9,hh13,hh16]
                 ·exfalso;linarith only[bad,h0,h1,h15,h16.1,h28,h4,al,a9,a7,aN,hh9]
                ·exfalso;linarith only[h0,h1,h28,am.2,ao,hh10,hh13,hh16]
               ·obtain hh17|hh17:=lt_or_ge (((r-e)/2)) 4
                ·exfalso;linarith only[h16.2,h6,hh16,hh17]
                ·obtain hh18|hh18:=lt_or_ge ((c/2)) 1
                 ·exfalso;linarith only[h0,h1,h16.1,h22,h4,a9,aG,hh13,hh14,hh17,hh18]
                 ·obtain h28|h28:=h28
                  ·exfalso;linarith only[h18.1,h28,hh18]
                  ·exfalso;linarith only[bad,h0,h1,h15,h18.1,h28,al,a9,a7,ab,h64,ao,hh18]
              ·exfalso;linarith only[bad,h0,h1,h15,h3,al,a9,a7,ab,h64,hh10,hh14]
             ·exfalso;linarith only[bad,h0,h1,h16.1,h4,am.1,a9,a7,ab,h64,ao,hh13,hh9]
          ·exfalso;linarith only[bad,h1,h15,h4,al,a9,aH,a7,ab,h64,ao,h9]
         ·obtain h28|h28:=h28
          ·exfalso;linarith only[bad,h0,h1,h15,h16.1,h28,al,aK,a9,a7,ao,hh6]
          ·exfalso;linarith only[bad,h0,h1,h16.1,h26,h28,am.2,a9,a7,ab,h64,ao,hh6]
      ·exfalso;linarith only[bad,h0,h1,h15,h18.1,h25,h26,al,h5,aK,ai,a7]
      ·exfalso;linarith only[bad,h0,h15,h2,h3,a8,al,ai,ap,h6,ab,h64,h9]
    ·obtain ai|ai|ai:=ai
     ·exfalso;linarith only[h2,h24,h26,h3,aj,al,aG,ai]
     ·exfalso;linarith only[bad,h0,h1,h15,h18.1,h25,aw,al,h5,aK,ai,a7]
     ·exfalso;linarith only[bad,h15,h2,h26,h3,a8,al,ai,ap,a7,h6,h9]
   ·obtain aJ|aJ:=aJ
    ·exfalso;linarith only[bad,h0,h11,h2,h21,h22,h3,aq,a8,am.2,ap,h6,aJ]
    ·obtain ai|ai|ai:=ai
     ·obtain aA|aA:=aA
      ·obtain a9|a9:=a9
       ·obtain aB|aB|aB:=aB
        ·exfalso;linarith only[bad,h0,h1,h21,h22,aA,h5,aG,ai,a7,aB,h9]
        ·obtain h64|h64:=h64
         ·exfalso;linarith only[bad,h0,h12,h15,h2,h3,a8,al,a9,ap,ab,h64,aJ,h9]
         ·obtain aD|aD|aD:=aD
          ·exfalso;linarith only[a9,aD]
          ·exfalso;linarith only[bad,h0,h1,h11,h21,h22,aA,h5,aG,a7,aR,h64,aD,aB]
          ·obtain ao|ao|ao:=ao
           ·exfalso;linarith only[bad,h0,h15,h2,h3,a8,al,a9,ap,aJ,ao,h9]
           ·obtain hh10|hh10:=lt_or_ge ((((n+e)/8)-(4*(g/32)))) 0
            ·exfalso;linarith only[aI,bad,h0,h1,h11,h21,h22,aA,h5,aG,a7,h64,aJ,aD,hh10]
            ·exfalso;linarith only[aI,bad,h0,h1,h11,h21,h22,aA,a9,aG,a7,ab,ao,aQ.1,hh10]
           ·exfalso;linarith only[bad,h0,h1,h11,h21,h22,aA,h5,aG,a7,h64,ao,aB]
        ·exfalso;linarith only[a9,aB]
       ·exfalso;linarith only[bad,h0,h1,h21,h22,aA,aw,a9,aG,ai,a7,aJ]
      ·exfalso;linarith only[bad,h0,h1,h21,h22,aA,aw,aK,aG,ai,a7,aJ]
     ·exfalso;linarith only[bad,h0,h1,h21,h22,h25,aw,h5,aK,aG,ai,a7]
     ·exfalso;linarith only[bad,h0,h15,h2,h3,a8,al,ai,ap,h6,aJ,h9]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·by_cases away:2*g+3*c<=r+i\/a+2*g<=w+r
  case neg =>
   obtain ⟨un,np,_⟩:=strong gp (by omega) (by omega)
   have aU:=ny un np gp
   exact payT (by clear * - un ord zz0;omega) (by clear * - gr ii aU np;omega) (by clear * - ge gr;omega) un np
  have ne:=away
  have h0:0<=i:=by clear * - ii;omega
  have h1:0<=i-b:=by clear * - bi;omega
  have h2:0<=b:=by clear * - bn;omega
  have h3:0<=v:=by clear * - vn;omega
  have h4:0<=1-i-v:=by clear * - iv;omega
  have h9:0<=2*k-w-4*v+3*i-b:=by clear * - so;omega
  have h12:0<=a-4*c:=by clear * - ca;omega
  have h13:0<=k+i-2*c:=by clear * - ck;omega
  have h15:0<=2*k-w-4*v+3*i-b-3*c:=by clear * - cw;omega
  have h28:0<=D+(k-r+w+e)-4*((k-r+w+e)/4)+e/\0<=D+2-(k-r+w+e)+4*((k-r+w+e)/4)-e:=by clear * - lo tw ord zd en eu;omega
  have h29:0<=y+2*(k-r+w+e)-8*((k-r+w+e)/4):=by clear * - yl tw ord zd;omega
  have h30:0<=y+2:=by clear * - yl;omega
  have ak:0<=r+i-w\/0<=r+2*g+2*i-2*w-e\/0<=8*r+8*g+10*i+4-10*w-4*e:=by clear * - large;omega
  have h35:0<=g-32:=by clear * - ge gd;omega
  have aF:0<=r-g:=by clear * - gr;omega
  have aj:0<=r+i-2*g-3*c\/0<=w+r-a-2*g:=by clear * - away;omega
  by_contra! bad71
  have bad:0<= -1-(359*k+122*r-43*e-68*w-219*g+662*i-160*b-578*v+79*D+140*y-1003*c):=by clear * - bad71;omega
  obtain aj|aj:=aj
  ·exfalso;linarith only[bad,h0,h1,h13,h15,h28.1,h28.2,h29,h30,h35,h4,aj,h9]
  ·obtain ak|ak|ak:=ak
   ·exfalso;linarith only[bad,h0,h12,h15,h2,h28.1,h28.2,h29,h3,h30,ak,h35,aj,h9]
   ·exfalso;linarith only[bad,h0,h12,h15,h2,h28.1,h28.2,h29,h3,h30,ak,h35,aF,aj]
   ·exfalso;linarith only[bad,h0,h12,h15,h2,h28.1,h28.2,h29,h3,h30,ak,h35,aF,aj]
 ·exact payT kn (by clear * - lg;omega) vr un np
 ·have h0:0<=i:=by clear * - ii;omega
  have h2:0<=b:=by clear * - bn;omega
  have h3:0<=v:=by clear * - vn;omega
  have h9:0<=2*k-w-4*v+3*i-b:=by clear * - so;omega
  have h10:0<=a:=by clear * - an;omega
  have h12:0<=a-4*c:=by clear * - ca;omega
  have h15:0<=2*k-w-4*v+3*i-b-3*c:=by clear * - cw;omega
  have h27:0<=D+1:=by clear * - lo;omega
  have h28:0<=D+(k-r+w+e)-4*((k-r+w+e)/4)+e/\0<=D+2-(k-r+w+e)+4*((k-r+w+e)/4)-e:=by clear * - lo tw ord zd en eu;omega
  have h29:0<=y+2*(k-r+w+e)-8*((k-r+w+e)/4):=by clear * - yl tw ord zd;omega
  have h30:0<=y+2:=by clear * - yl;omega
  have h31:0<= -(k-r+w+e)+4*((k-r+w+e)/4)\/0<=1-(k-r+w+e)+8*((k-r+w+e)/8):=by clear * - zr tw ord zd;omega
  have h32:0<=4*((k-r+w+e)/4)-8*((k-r+w+e)/8)/\0<=4-4*((k-r+w+e)/4)+8*((k-r+w+e)/8):=by clear * - tw ord zd;omega
  have h35:0<=g-32:=by clear * - ge gd;omega
  have aF:0<=w-2*g-a+r/\0<= -(w-2*g-a+r):=by clear * - wm;omega
  have a8:0<=4*g+4*r-2*e+5*i+2-5*w:=by clear * - wp;omega
  by_contra! bad71
  have bad:0<= -1-(359*k+122*r-43*e-68*w-219*g+662*i-160*b-578*v+79*D+140*y-1003*c):=by clear * - bad71;omega
  obtain h31|h31:=h31
  ·exfalso;linarith only[bad,h0,h12,h15,h2,h28.1,h28.2,h29,h3,h31,h35,aF.1,a8,h9]
  ·obtain hh1|hh1:=lt_or_ge ((k-r+w+e)/8) 6
   ·exfalso;linarith only[bad,h0,h10,h12,h15,h2,h27,h28.2,h29,h3,h30,h31,h35,aF.1,hh1]
   ·exfalso;linarith only[bad,h0,h12,h15,h2,h27,h28.2,h29,h3,h30,h32.1,h35,aF.1,a8,hh1]
end ProximityPrize.SubmissionBinaryLower.T60
