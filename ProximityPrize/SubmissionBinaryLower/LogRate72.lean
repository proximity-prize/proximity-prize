import ProximityPrize.SubmissionBinaryLower.ContactFee72
import ProximityPrize.SubmissionBinaryLower.TMiddle69
import ProximityPrize.SubmissionBinaryLower.RatioStep70
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2800000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh ube ubQ
structure LogFee72 (i k r e w g a u h : ℤ) : Prop where
 low : -i-((-i-w)%2) <= h
 one : g=0 -> r=1 -> k=0 -> w=0 -> i=0 -> 2<=h
 high : 0<u -> r+i<2*g -> min (u-1-i) (min (g-(r+i)/2-1-i) (2*r-e-a))<=h
lemma uCTy {i b v k r e w g a z u n D h:ℤ}(c:Frame 5 0 i b v k r e w g a z u n D)(aa:Middle69 i v k r e w g a)(nd:u=0 -> 0<n -> n-n%2<=D)(fee:LogFee72 i k r e w g a u h) :
 0 <= 9*k+7*r-2*e-2*w-9*g+17*i-22*v+9*D+2*h:=by
 have ii:=c.st.ii;have iv:=c.st.iv;have vn:=c.st.vn;have en:=c.st.en;have eu:=c.st.eu;have er:=c.st.er;have ki:=c.st.k;have rn:=c.st.rn
 have so:4*v-3*i<=2*k-w:=by
   have p:=c.st.so;have q:=c.st.bn;omega
 have an:=c.an;have lo:=c.lo;have l:=fee.low;have sh:=aa.shift;have t:=c.ord;have gd:=c.gd;have d:=c.cases;norm_num at d t gd;rcases d with ⟨gz,wr,_,vr,dd⟩|⟨gp,zz,ve,d⟩
 .have sp:=fee.one gz
  clear*-ii vn iv en eu er rn so an lo sh l sp gz wr vr dd
  by_cases q:v=1
  .obtain ⟨r2,wn,ww⟩:=vr q
   by_cases ab:w<0
   .specialize ww ab;omega
   omega
  by_cases m:r=1 /\ k=0 /\ w=0 /\ i=0
  .have p:=sp m.1 m.2.1 m.2.2.1 m.2.2.2
   omega
  have vv:v=0:=by omega
  rcases (show i=0 \/ i=1 by omega) with j|j
  .by_cases k0:k=0
   .by_cases o:w=0 <;> omega
   have kn:0<k:=by omega
   by_cases o:w<=0 <;> omega
  by_cases k0:k= -1
  .by_cases o:w<=0 <;> omega
  omega
 have s:32<=g:=by omega
 rcases d with ⟨gr,_,alt,_,_⟩|⟨kr,dg₀,_,uz,nn,alt⟩|⟨o,w1,w2,_⟩
 .clear*-ii vn iv en eu so an s lo sh l gr alt
  omega
 .have ge:g%2=0:=by omega
  have dn:=nd uz nn;have y:0<=D:=by omega
  have dg:g-D<=r+i:=by omega
  clear*-ii vn iv en eu er ki so an s dn y dg sh l ge ve kr alt;have wc:w=r-k:=by omega
  by_cases ac:r<=5
  .have rr:r=0 \/ r=1 \/ r=2 \/ r=3 \/ r=4 \/ r=5:=by omega
   rcases rr with r0|r0|r0|r0|r0|r0 <;> (by_cases v1:v=1 <;> first | omega | (specialize ve v1;omega))
  omega
 .have up:=fee.high
  have gl:g=32 \/ 64<=g:=by omega
  clear*-ii vn iv en eu so an s lo l up t zz o w1 w2 gl
  by_cases x:0<u /\ r+i<2*g
  .specialize up x.1 x.2
   rw[min_le_iff,min_le_iff] at up;rcases up with f|f|f
   .omega
   .have h2:2*g-r-3*i-2<=2*h:=by omega
    have d0: -1<=D:=by omega
    have ae:r+7*a-4*e-i-22<=2*(9*k+7*r-2*e-2*w-9*g+17*i-22*v+9*D+2*h):=by omega
    by_cases ad:0<=r+7*a-4*e-i-22
    .omega
    have az:a=0:=by omega
    have gx:g=32:=by omega
    have rx:r=21 \/ r=22 \/ r=23 \/ r=24 \/ r=25 \/ r=26:=by omega
    have ux:42<=u -> 42<=D+u:=by omega
    rcases rx with r0|r0|r0|r0|r0|r0 <;> rcases (show i=0 \/ i=1 by omega) with ic|ic <;> omega
   omega
  omega
set_option maxHeartbeats 3200000 in
lemma logarithmic_price {i b v k r e w g a z u n D middle fd cross y₀ h χ:ℤ}(ft:Frame 5 0 i b v k r e w g a z u n D)(ag:Middle69 i v k r e w g a)(ax:-i<=middle)(af:-i-((-i-w)%2)<=h)(ao:middle-(middle-w)%2<=h)(aM:g=0 -> r=1 -> k=0 -> w=0 -> i=0 -> 2<=h)(aL:0<u -> r+i<2*g -> min (min (middle+u-1) (middle+g-(r+i)/2-1)) (2*r-e-a)<=h)(tw:(e+u)%8<=1)(aE:u=0 -> 0<n -> 0<g -> n-n%2<=D /\ (D+e<=0 \/ 8∣D+2*e))(aJ:u=0 -> 0<n -> 0<g -> (n+e)%8<=1)(aI:0<g -> r+i<2*g -> w+r<a+2*g -> u=0 /\ 0<n /\
   (a+2*g-w-r<=n \/ 2*g-r-i<=2*n))(source:g=0 -> e=1 -> i+v=0)(aK:g = 0 -> (w <= 0 \/ 1 <= i \/ 2 <= a))(aF:0<g -> i<=e)(three:v=1 -> a=1 /\ 2<=middle)(aj:0<=fd)(cn:0<=cross)(cl:2*cross<=r+i)(ar:middle+a-y₀+4*cross=2*r)(yn:0<=y₀)(yl:y₀<=1)(ay:LogContactZero72 r e w g a z middle fd cross u n D h \/
    LogContact72 r e w g a z middle fd cross u n D χ h) :
 0<=7*k+7*r-6*e-3*w-7*g+48*i-8*b-20*v+7*D+3*h+35*z:=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,dl,cf⟩:=ft;norm_num at cf ord gd zd;let P:=7*k+7*r-6*e-3*w-7*g+48*i-8*b-20*v+7*D+3*h+35*z;change 0<=P;have t:-i-1<=h:=by clear*-af;omega
 have mh:middle-1<=h:=by clear*-ao;omega
 have ae:-1<=D:=by clear*-dl;omega
 have vb:v=0\/v=1:=by clear*-ii vn iv;omega
 have ac:-i-1+2*v<=h:=by
  rcases vb with vz|vo
  .clear*-t vz;omega
  have m2:=(three vo).2;clear*-ii mh m2 vo;omega
 rcases cf with ⟨gz,wi,zero,v3,zl⟩|⟨gp,zz,ve,caseG⟩
 .have aw:=ag.three gz
  have sm:=ag.small gz;have ss:=source gz;have sh:=ag.shift
  have hw (rr:r=1) : w<=0:=by
   have s:e=1:=by clear*-rr er en eu;omega
   have f:i=0:=by have p:=ss s;clear*-p ii vn;omega
   have sw:w≠1:=sm rr;clear*-wi rr sw f;omega
  have vv (im:0 < i+v) : e=0:=by
   by_contra! h
   have s:e=1:=by clear*-en eu h;omega
   have p:=ss s;clear*-p im;omega
  have aG (ee:e=1) (kk:k=0) (ww:w=0):2<=h:=by
   have aa:a=0:=by clear*-en eu er rn ee kk ww gz sh an;omega
   have f:i=0:=by have j:=ss ee;clear*-j ii vn;omega
   have mm:2<=middle:=by clear*-er ee cl ar aa yn f;omega
   clear*-ao mm ww;omega
  have h0 (ii0:i=0) (ww:w=0):0<=h:=by clear*-af ii0 ww;omega
  have am(d:-k+r-w<=D):14*r-6*e-10*w+48*i-8*b-20*v+3*h<=P:=by
   dsimp only[P];clear*-d gz zn;omega
  have ak(d:k-r+w<=D):14*k+4*w-6*e+48*i-8*b-20*v+3*h<=P:=by
   dsimp only[P];clear*-d gz zn;omega
  rcases vb with v0|v1
  .have is:i=0\/i=1:=by clear*-ii iv v0;omega
   rcases is with f|i1
   .have m:b=0:=by clear*-bn bi f;omega
    rcases zl with d|d
    .have l:=am (by clear*-d;omega)
     by_cases ww:w=0
     .have hh:=h0 f ww
      clear*-l en eu er rn m v0 f ww hh;omega
     by_cases rr:r=1
     .have wz:=hw rr
      clear*-l t en eu rr wz m v0 f;omega
     clear*-l t en eu er rn wi rr ww m v0 f;omega
    have l:=ak d
    by_cases ww:w<0
    .have wz:=zero ww
     clear*-l t en eu ww wz m v0 f;omega
    by_cases kk:k=0
    .have w0:w=0:=by clear*-ww kk so v0 f m;omega
     by_cases ee:e=1
     .have hh:=aG ee kk w0
      clear*-l ee kk w0 hh m v0 f;omega
     have hh:=h0 f w0;clear*-l en eu ee kk w0 hh m v0 f;omega
    clear*-l t en eu ww kk ki m v0 f;omega
   have y:=vv (by omega)
   rcases zl with d|d
   .have l:=am (by clear*-d;omega)
    clear*-l t rn wi bi y v0 i1;omega
   have l:=ak d
   by_cases ww:w<0
   .have wz:=zero ww
    clear*-l t ww wz bi y v0 i1;omega
   clear*-l t ww ki bi y v0 i1;omega
  have f:i=0:=by clear*-ii iv v1;omega
  have m:b=0:=by clear*-bn bi f;omega
  have y:=vv (by omega)
  have ⟨r2,wz,wextra⟩:=v3 v1;have m2:=(three v1).2;rcases zl with d|d
  .have l:=am (by clear*-d;omega)
   clear*-l v1 f m y r2 wz mh m2;omega
  have l:=ak d
  by_cases ww:w<0
  .have extra:=wextra ww
   clear*-l aw v1 f m y ww extra r2 mh m2;omega
  have hh:2<=h:=by
   have eq:w=0:=by clear*-ww wz;omega
   clear*-eq m2 ao;omega
  clear*-l aw v1 f m y ww wz r2 hh;omega
 have x:32<=g:=by clear*-gp gd;omega
 rcases caseG with ⟨gr,fb,gc,wl,wr⟩|⟨ke,dg,vr,u0,np,nl⟩|⟨we,wb,wf,va⟩
 .have bound:14*(r-g)+w-32<=2*P:=by
   dsimp only[P];clear*-ii so bi eu ac ae zz;omega
  rcases fb with tight|wide
  .clear*-bound tight gr x
   omega
  by_cases wh:0<=w
  .clear*-bound wide wh x ii iv vn
   omega
  have sh:=ag.shift;dsimp only[P];clear*-sh wh wide gr x ii iv vn bi so ac ae en eu zz an;omega
 .have nd:=aE u0 np (by omega:0<g)
  have de:n-1<=D:=by clear*-nd;omega
  have dn:0<=D:=by clear*-nd np;omega
  have ws:3*w<=2*r+3*i-b-4*v:=by clear*-ke so;omega
  have aC:r>=29 -> 0<=P:=by
   intro rr;dsimp only[P];clear*-rr ke dg ws en eu ii bi vn iv ac zz;omega
  by_cases rr:r>=29
  .exact aC rr
  rcases nl with lhs|rhs
  .have dd:a+2*g-w-r-1<=D:=by clear*-lhs de;omega
   dsimp only[P];clear*-rr ke dd ws x en eu ii bi vn iv ac zz an;omega
  have dd:2*g-r-i-2<=2*D:=by clear*-rhs de;omega
  by_cases r5:5<=r
  .dsimp only[P]
   clear*-r5 ke dd ws en eu ii bi vn iv ac zz;omega
  have aH:v=1→e=1:=ve;have ah:r<=4:=by omega
  have au:8∣D+2*e:=nd.2.resolve_left (by clear*-x dg ah ii iv vn en;omega)
  have av:8∣g:=by clear*-gd;omega
  have ab:g-2*e<=D:=by
   obtain ⟨p,hp⟩:=au;obtain ⟨q,hq⟩:=av;clear*-hp hq dg ah ii vn iv en;omega
  have ip:=aF (by omega:0<g)
  have aB:i=0\/i=1:=by clear*-ii vn iv;omega
  rcases aB with f|i1
  .have m:b=0:=by clear*-bn bi f;omega
   rcases vb with v0|v1
   .by_cases y:e=0
    .by_cases k0:k=0
     .have w0:w=0:=by clear*-ke k0 ws f m v0 rn;omega
      have h0:0<=h:=by clear*-af w0 f;omega
      dsimp only[P];clear*-h0 k0 w0 f m v0 y rn zz ab;omega
     dsimp only[P];clear*-k0 ke ws rn y f m v0 t zz ab;omega
    have s:e=1:=by clear*-en eu y;omega
    have rs:r=1\/r=3:=by clear*-s er rn ah;omega
    rcases rs with r1|r3
    .have d1:g<=D:=by
      obtain ⟨p,hp⟩:=au;obtain ⟨q,hq⟩:=av;clear*-hp hq dd f r1 s;omega
     dsimp only[P];clear*-r1 s f m v0 ws ke t zz d1;omega
    by_cases w2:w=2
    .have h0:0<=h:=by clear*-w2 f af;omega
     dsimp only[P];clear*-r3 s f m v0 w2 ke h0 zz ab;omega
    dsimp only[P];clear*-r3 s f m v0 w2 ws ke t zz ab;omega
   have s:=aH v1;have rs:r=3:=by have r2:=vr v1;clear*-s r2 er ah;omega
   dsimp only[P];clear*-rs s f m v1 ws ke ac zz ab;omega
  have s:e=1:=by clear*-ip eu i1;omega
  have v0:v=0:=by clear*-vn iv i1;omega
  dsimp only[P];clear*-rn s i1 v0 ws ke bi t zz ab;omega
 have cut:2*r-e-a<=h \/ D+u<=h-middle \/ g+fd-cross-1<=h-middle:=by
  by_cases hh:2*r-e-a<=h
  .exact .inl hh
  have ap (j:ℤ) (o:ContactOrder72 h (2*r-e-a) j) : j=h:=by
   unfold ContactOrder72 at o;clear*-hh o;omega
  have aq:z+a+2*g-w-r=0:=by clear*-zz we;omega
  rcases ay with c|c
  .have eq:=ap _ c.derivative.1
   exact .inr (.inl (by clear*-eq aq;omega))
  have aD:=c.chi_lower.1;rcases c.derivative with ⟨he,_⟩|⟨j,jo,_,_,fj⟩
  .exact False.elim (hh (le_of_eq he.symm))
  rw[ap _ jo,aq,zero_add] at fj;unfold ContactOrder72 at fj;clear*-fj aD;omega
 have ai:w+14*r-12*e-14*g+66*i-12*v-14+6*h<=2*P:=by
  dsimp only[P];clear*-so bi ae zz;omega
 have gr:3*r>=2*g+a-i+4*v:=by clear*-we wb;omega
 have ad:6*g+5*a+2*e<=9*r+5*i+2:=by clear*-we wf;omega
 rcases cut with hi|ju|hcross
 .have l:25*r-12*g-18*e-5*a+66*i-12*v-14<=2*P:=by
   clear*-ai we hi;omega
  clear*-l ad gr x eu ii iv vn an;omega
 .have az:13*r-12*g+a-12*e+66*i-12*v-20+6*middle<=2*P:=by
   clear*-ai we mh;omega
  have aA:6*g-2*r+10*a-12*e+60*i-20+6*middle<=2*P:=by
   dsimp only[P];clear*-zz so bi ju ord ae we;omega
  clear*-az aA x eu ii iv vn an ax;omega
 have l:25*r-6*g-5*a-12*e+66*i-12*v-20-30*cross+6*y₀+6*fd<=2*P:=by
  clear*-ai hcross ar we;omega
 by_cases iz:i=0
 .by_cases ez:e=0
  .have v0:v=0:=by clear*-ez ve vb;omega
   clear*-l ad gr x an cl aj yn iz ez v0;omega
  have s:e=1:=by clear*-en eu ez;omega
  have tight:2*cross<=r-1:=by clear*-cl er iz s;omega
  have al:10*r-6*g-5*a-12*v-17<=2*P:=by
   clear*-l tight iz s aj yn;omega
  rcases vb with v0|v1
  .clear*-al ad gr iz s v0 x an
   omega
  have a1:=va v1
  by_cases rr:29<=r
  .clear*-al ad rr iz s v1
   omega
  have g0:g=32:=by clear*-gd x gr rr iz a1 v1;omega
  clear*-al gr iz g0 a1 v1;omega
 have i1:i=1:=by clear*-ii iv vn iz;omega
 have v0:v=0:=by clear*-i1 iv vn;omega
 clear*-l cl ad gr x an yn eu aj i1 v0;omega
