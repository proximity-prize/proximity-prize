import ProximityPrize.SubmissionBinaryLower.IntSum73
import ProximityPrize.SubmissionBinaryLower.F3Parity73
import ProximityPrize.SubmissionBinaryLower.F3Contact73
import ProximityPrize.SubmissionBinaryLower.TMiddle69
set_option Elab.async false
set_option linter.all false
section ProofsHPayNo73
set_option maxHeartbeats 18500000
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
open ProximityPrize.SubmissionBinaryLower.ugQ
set_option maxRecDepth 22000
set_option maxHeartbeats 125000000 in
private lemma uDx3{i b v k r e w g a z u n D m t xx0 yn remG remU:ℤ}(q0:0<=i)(q2:0<=b)(q4:0<=1-i-v)(q6:0<=1-e)(q7:0<=r)(q8:0<=k+i)(q9:0<=2*k-w-4*v+3*i-b)(d:0<=a)(f:u<=z+k-r+w/\z+k-r+w<=u)(h:0<=D+remU)(j:0<=1-remU)(l:0<=k-a-2*g+2*w\/0<=2*k-r+2*w)(o:g<=0/\0<=g)(p:0<=r+i-w)(q:0 <=-v\/0<=r-2)(s:0 <=-v\/0<=w\/0<=k+w-1)(x:0<=D+k-r+w\/0<=D-k+r-w)(y:0<=D+u-z-a-2*g+w+r+e+1)(aa:0 <=-1-(800*i-1452*v+400*k+800*r-400*e-775*g+400*D))(c:0<=(-2)-(r-e)\/0<=(r-e)-(0)):False:=by
 exact ugQ.peelFalse
  (jYH i b v k r e w g a z u n D m t xx0 yn remG remU)
  jNU
  (pC 20821 5 0x6f000420864a624ec28c8e4965f204fd264a624ec33ca3238001082119949615e929892384f084001992841cec28d6280fe38978840006532d903b0b313909615073b000194cb240b31390961563b084000cd2cc70138e9616070a321049e166)
  ⟨⟨⟨⟨q0,q2⟩,⟨q4,⟨q6,q7⟩⟩⟩,⟨⟨q8,q9⟩,⟨d,⟨f,h⟩⟩⟩⟩,⟨⟨⟨j,l⟩,⟨o,⟨p,q⟩⟩⟩,⟨⟨s,x⟩,⟨y,⟨aa,c⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 125000000 in
private lemma uDx4{i b v k r e w g a z u n D m t xx0 yn remG remU:ℤ}(q:0<=i)(s:0<=b)(x:0<=1-i-v)(y:0<=1-e)(q9:0<=2*k-w-4*v+3*i-b)(c:0<=a)(d:u<=z+k-r+w/\z+k-r+w<=u)(f:0<=D+remU)(h:0<=1-remU)(j:0<=g-16)(l:0<=r-g)(o:0<=D+u-z-a-2*g+w+r+e+1)(p:0 <=-1-(800*i-1452*v+400*k+800*r-400*e-775*g+400*D)):False:=by
 exact ugQ.peelFalse
  (jYH i b v k r e w g a z u n D m t xx0 yn remG remU)
  jNV
  (pC 20801 1 0x9431cf24a0008822344b214a6b1407f789)
  ⟨⟨⟨q,⟨s,x⟩⟩,⟨y,⟨q9,c⟩⟩⟩,⟨⟨d,⟨f,h⟩⟩,⟨⟨j,l⟩,⟨o,p⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 125000000 in
private lemma uDx5{i b v k r e w g a z u n D m t xx0 yn remG remU:ℤ}(q0:0<=i)(q1:0<=i-b)(q2:0<=b)(q3:0<=v)(q4:0<=1-i-v)(q6:0<=1-e)(q7:0<=r)(q9:0<=2*k-w-4*v+3*i-b)(ad:0<=a)(ae:0<=z)(af:0<=m+i)(ag:0<=t+i)(ah:0<=xx0)(ai:0<=yn)(aj:0<=1-yn)(ak:r<=t+2*xx0/\t+2*xx0<=r)(al:a+m<=2*t+yn/\2*t+yn<=a+m)(am:u<=z+k-r+w/\z+k-r+w<=u)(an:0<=g-16)(ao:k<=r-w/\r-w<=k)(ap:u<=0/\0<=u)(aq:0 <=-v\/0<=r-2)(ar:0<=D+u-z-a-2*g+w+r+e+1)(au:0 <=-1-(800*i-1452*v+400*k+800*r-400*e-775*g+400*D))(c:0<=(0)-(r-e)\/0<=(r-e)-(2))(d:0<=(-2)-(m-w)\/0<=(m-w)-(0))(f:0<=(0)-(xx0)\/0<=(xx0)-(1))(h:0<=(-2)-(r-e)\/0<=(r-e)-(0))(j:0<=(-4)-(m-w)\/0<=(m-w)-(-2))(l:0<=(0)-(m)\/0<=(m)-(1))(o:0<=(0)-(t)\/0<=(t)-(1))(p:0<=(0)-(m-w)\/0<=(m-w)-(2))(q:0<=(-1)-(k)\/0<=(k)-(0))(s:0<=(0)-(i)\/0<=(i)-(1))(x:0<=(0)-(w)\/0<=(w)-(1))(y:0<=(0)-(2*k-w)\/0<=(2*k-w)-(1))(aa:0<=(-1)-(k-w)\/0<=(k-w)-(0))(ab:0<=(0)-(v)\/0<=(v)-(1))(ac:0<=(2)-(r-e)\/0<=(r-e)-(4)):False:=by
 exact ugQ.peelBPEFalse
  (jYH i b v k r e w g a z u n D m t xx0 yn remG remU)
  jNW 0x104c084a0c48101f0c400c23000e143018380c0e102614363c18102a343a082a381f3420401a20211844183e8001401c20100008100c80048003000080020c263c340806004208081c24383c8000140a302c0404 0x908d0089c25000000001414a4130000000012168c230000000010089c25000000000a059031
  (pC 18022 8 0xd47301c11cabf9015c7c4919680007b3824157f202b8f89d0a9195458400281d87d068aa61c473fc310bb0f12619778261c18f204f4fc994ba04d3de1047d1433c7eabf9085f93641a9c101c43f3c849f1e55f131a1049a9894148542367316bb0e2a6a400e307c2c2314912c5354068a9166c5384aec3aa883a8d1955a3fbf719509cc62ec38ea3432a112400e4148f89abb0f08d50b2aad3f8000503b0f01f04c8c4a5a0a64187920c463f0a128052150893d629c2cbe1554905ba1147ba8813434e44caddc842f918b27846f0ad9f34786292258a5a1accf46fd8a7072f85544f08de15b3a0991894148548b605bb16bb0f001d2ba29a80387c2b81d940002827bcf7dcbcc5c65472272ec393c237856cd1930)
  ⟨⟨⟨⟨⟨q0,q1⟩,⟨q2,q3⟩⟩,⟨⟨q4,q6⟩,⟨q7,⟨q9,ad⟩⟩⟩⟩,⟨⟨⟨ae,af⟩,⟨ag,⟨ah,ai⟩⟩⟩,⟨⟨aj,ak⟩,⟨al,⟨am,an⟩⟩⟩⟩⟩,⟨⟨⟨⟨ao,ap⟩,⟨aq,⟨ar,au⟩⟩⟩,⟨⟨c,d⟩,⟨f,⟨h,j⟩⟩⟩⟩,⟨⟨⟨l,o⟩,⟨p,⟨q,s⟩⟩⟩,⟨⟨x,y⟩,⟨aa,⟨ab,ac⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 125000000 in
private lemma uDx6{i b v k r e w g a z u n D m t xx0 yn remG remU:ℤ}(q0:0<=i)(q2:0<=b)(q3:0<=v)(q4:0<=1-i-v)(q6:0<=1-e)(q9:0<=2*k-w-4*v+3*i-b)(s:0<=a)(x:0<=D+remU)(y:0<=1-remU)(aa:0<=g-16)(ab:w<=2*g+a-r/\2*g+a-r<=w)(ac:0<=2*r+i-4*v-w)(ad:0<=4*g+4*r-2*e+5*i+2-5*w)(ae:0 <=-v\/0<=a-1)(af:0 <=-1-(800*i-1452*v+400*k+800*r-400*e-775*g+400*D))(c:0<=(1)-(r-k)\/0<=(r-k)-(2))(d:0<=(0)-(e)\/0<=(e)-(1))(f:0<=(-1)-(2*k-w)\/0<=(2*k-w)-(0))(h:0<=(0)-(i)\/0<=(i)-(1))(j:0<=(8)-(r-e)\/0<=(r-e)-(10))(l:0<=(16)-(g)\/0<=(g)-(32))(o:0<=(0)-(r-k)\/0<=(r-k)-(1))(p:0<=(0)-(2*k-w)\/0<=(2*k-w)-(1))(q:0<=(-1)-(r-k)\/0<=(r-k)-(0)):False:=by
 exact ugQ.peelBPEFalse
  (jYH i b v k r e w g a z u n D m t xx0 yn remG remU)
  jNX 0x6102a201a0c2e0c2a182c1815080600160000081a08161c280c1e00180c22002414201c12101508040c0a1c15102604021408200c8000 0x2408b00f
  (pC 13893 9 0x4e316b23dd40224e67b4b1662d61294a804444857b573d791d2f3c582950080a6057495ce58fd2c5b44b22402403a0282b6db1e580444108ca8142521730e2804d63808414fc2479b8b9ce257231f70bd0306b08044a1fd5cadb6c79e0f5103a33a01437b0b458d0052220571a014b5cc3cd509d68b75009c41ee8ce62c1ea2396113bb0b40052220579a114b5cc3cd871ac458b244014a907183589398781e)
  ⟨⟨⟨⟨q0,⟨q2,q3⟩⟩,⟨q4,⟨q6,q9⟩⟩⟩,⟨⟨s,⟨x,y⟩⟩,⟨aa,⟨ab,ac⟩⟩⟩⟩,⟨⟨⟨ad,⟨ae,af⟩⟩,⟨c,⟨d,f⟩⟩⟩,⟨⟨h,⟨j,l⟩⟩,⟨o,⟨p,q⟩⟩⟩⟩⟩
  (by decide +kernel)
lemma uBRq{j:ℕ}{i b v k r e w g a z u n D m t xx0 yn:ℤ}(o:Frame j 0 i b v k r e w g a z u n D)(p:4<=j)(l:Middle69 i v k r e w g a)(q: -i<=m)(x: -i<=t)(s:t+2*xx0=r)(y:0<=xx0)(f:0<=yn)(h:yn<=1)(d:a+m=2*t+yn)(aa:0<g->e=0->a=0->r<2*g->k<r->(r-k)%2=1->2<=m)(c:(m-w)%2=0)(pay:z+a+2*g-w-r-e-1<=D+u) :
 0<=800*i-1452*v+400*k+800*r-400*e-775*g+400*D:=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=o;have gd:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ p) gd;have zd:8∣z:=dvd_trans (show (2:ℤ)^3∣2^j from pow_dvd_pow _ (by omega)) zd
 obtain ⟨ms,mt,mz,ma⟩:=l;norm_num at ord cs
 by_contra! bd73
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 .refine uDx3 (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  .clear*-ii;omega
  .clear*-bn;omega
  .clear*-iv;omega
  .clear*-eu;omega
  .clear*-rn;omega
  .clear*-ki;omega
  .clear*-so;omega
  .clear*-an;omega
  .clear*-ord;omega
  .clear*-lo;omega
  .clear*-;omega
  .clear*-ms;omega
  .clear*-g0;omega
  .clear*-wi;omega
  .clear*-z3 vn iv ii;omega
  .clear*-z3 vn iv ii;omega
  .clear*-zl;omega
  .clear*-pay;omega
  .clear*-bd73;omega
  .clear*-er gd zd c;omega
 .refine uDx4 (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  .clear*-ii;omega
  .clear*-bn;omega
  .clear*-iv;omega
  .clear*-eu;omega
  .clear*-so;omega
  .clear*-an;omega
  .clear*-ord;omega
  .clear*-lo;omega
  .clear*-;omega
  .clear*-ge gd;omega
  .clear*-far;omega
  .clear*-pay;omega
  .clear*-bd73;omega
 .refine uDx5 (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  .clear*-ii;omega
  .clear*-bi;omega
  .clear*-bn;omega
  .clear*-vn;omega
  .clear*-iv;omega
  .clear*-eu;omega
  .clear*-rn;omega
  .clear*-so;omega
  .clear*-an;omega
  .clear*-zn;omega
  .clear*-q;omega
  .clear*-x;omega
  .clear*-y;omega
  .clear*-f;omega
  .clear*-h;omega
  .clear*-s;omega
  .clear*-d;omega
  .clear*-ord;omega
  .clear*-ge gd;omega
  .clear*-near;omega
  .clear*-near;omega
  .clear*-near iv ii;omega
  .clear*-pay;omega
  .clear*-bd73;omega
  .clear*-er gd zd c;omega
  .clear*-er gd zd c;omega
  .clear*-er gd zd c;omega
  .clear*-er gd zd c;omega
  .clear*-er gd zd c;omega
  .clear*-er gd zd c;omega
  .clear*-er gd zd c;omega
  .clear*-er gd zd c;omega
  .clear*-er gd zd c;omega
  .clear*-er gd zd c;omega
  .clear*-er gd zd c;omega
  .clear*-er gd zd c;omega
  .clear*-er gd zd c;omega
  .clear*-er gd zd c;omega
  .clear*-er gd zd c;omega
 .refine uDx6 (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  .clear*-ii;omega
  .clear*-bn;omega
  .clear*-vn;omega
  .clear*-iv;omega
  .clear*-eu;omega
  .clear*-so;omega
  .clear*-an;omega
  .clear*-lo;omega
  .clear*-;omega
  .clear*-ge gd;omega
  .clear*-high;omega
  .clear*-high;omega
  .clear*-high;omega
  .clear*-high iv ii;omega
  .clear*-bd73;omega
  .clear*-er gd zd c;omega
  .clear*-er gd zd c;omega
  .clear*-er gd zd c;omega
  .clear*-er gd zd c;omega
  .clear*-er gd zd c;omega
  .clear*-er gd zd c;omega
  .clear*-er gd zd c;omega
  .clear*-er gd zd c;omega
  .clear*-er gd zd c;omega
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsHPayNo73
section ProofsZ5PayYes73
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 1500000 in
lemma uZ5low76{i b v k r e w g a z u n D m t xx0 yn H feeY:ℤ}(ft:Frame 5 0 i b v k r e w g a z u n D)(aJ:Middle69 i v k r e w g a)(ml: -i<=m)(tl: -i<=t)(rt:t+2*xx0=r)(xx:0<=xx0)(ax:0<=yn)(ab:yn<=1)(au:a+m=2*t+yn)(aQ:0<g->e=0->a=0->r<2*g->k<r->(r-k)%2=1->2<=m)(aC:(m-w)%2=0)(pay:u55 i r e w g a z u D H xx0 yn)(tw:(e+u)%4<=1)(yl:(if 8<=(e+u)%16 then (-8:ℤ) else if 4<=(e+u)%16 then -4 else 0)<=feeY)(aN:u=0->n%2=1->D=n-1)(aF:u=0->n-n%2<=D)(ny:u=0->0<n->0<g->(D+2*e)%16=0/\max (n+e-(n+e)%16) (n+e+2-(n+e+2)%16-4)<=feeY)(j:-4<=feeY) :
 0<=28*i-54*v+14*k+32*r-16*e-28*g+14*D-m+14*feeY:=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft;obtain ⟨ms,_,mz,_⟩:=aJ;norm_num at gd zd ord cs;unfold u55 at pay;obtain ⟨_,_,_,_,_,qlo,qodd,qrel⟩:=pay;dsimp only at qrel;have c:-1<=D:=by clear*-lo;omega
 have f:m<=2*r+1:=by clear*-an rt au xx ab;omega
 have aa:a+4*xx0-yn=2*r-m:=by clear*-rt au;omega
 have ah :
    (D+u=z+2*g+r-w-e-m/\D+u<=H+g) \/
    (H+g=D+u/\D+u<=z+2*g+r-w-e-m) \/
    (H+g=z+2*g+r-w-e-m/\z+2*g+r-w-e-m<=D+u):=by
  rwa[show z+a+2*g-w-r+4*xx0-e-yn=z+2*g+r-w-e-m by linarith only[aa]] at qrel
 have aE:(e+u)%16<4->0<=feeY:=by
  intro h;have aL : ¬8<=(e+u)%16:=by clear*-h;omega
  simpa only[ite_eq_right aL,ite_eq_right (not_le_of_gt h)] using yl
 by_contra! bad
 rcases cs with ⟨g0,wi,_,z3,_⟩|⟨ge,zz,ve,far|near|high⟩
 .have aq:0<=k+w:=by clear*-ms g0 so iv rn vn bn an;omega
  let B:=e+k-r+w
  have ao:B%4<=1:=by
   clear*-tw zd ord B;unfold B at *;omega
  have av:B%16<4->0<=feeY:=by
   intro h;apply aE;clear*-h zd ord B;unfold B at *;omega
  have am:-((B-e)%2)<=D:=by
   clear*-lo zd ord B;unfold B at *;omega
  by_cases o:v=0
  .have r2:r<=2:=by clear*-o g0 ii ki en eu c f j bad;omega
   have k5:k<=5:=by clear*-o g0 ii rn en eu er c f j bad;omega
   have ad:-2<=B/\B<=7:=by
    clear*-o iv en eu wi aq r2 k5 B;unfold B;omega
   have aA:B=0\/B=1\/B=4\/B=5:=by clear*-ao ad;omega
   have rf:r=0\/r=1\/r=2:=by clear*-rn r2;omega
   have aM:r≠1\/w≠1:=by
    by_cases hr:r=1
    .exact Or.inr (mz g0 hr)
    .exact Or.inl hr
   have ay:B<=1->0<=feeY:=by
    intro h;exact av (by clear*-h ad ao;omega)
   clear*-B g0 o ii iv er en eu ki wi aC f bad am c j ay aM rf aA;have ed:e=r%2:=by clear*-er en eu;omega
   rcases rf with rr|rr|rr <;> rcases aA with bb|bb|bb|bb <;>
     rw[rr] at ed <;> norm_num at ed <;>
     rw[bb,ed] at am <;> norm_num at am
   all_goals
    try have f0:=ay (by clear*-bb;omega)
    omega
  have h1:v=1:=by clear*-o vn ii iv;omega
  obtain ⟨rv,wv,_⟩:=z3 h1;have i0:i=0:=by clear*-ii iv h1;omega
  have k2:2<=k:=by clear*-h1 i0 aq so bn;omega
  have rb:r<=3:=by clear*-g0 h1 i0 rv k2 eu c f j bad;omega
  have kb:k<=4:=by clear*-g0 h1 i0 rv rb er en eu c f j bad;omega
  have ad:-2<=B/\B<=2:=by
   clear*-rv rb er en eu aq wv kb B;unfold B;omega
  have f0:=av (by clear*-ad ao;omega)
  clear*-g0 h1 i0 rv rb k2 en eu c f bad f0;omega
 .obtain ⟨rg,wb,_,_,_⟩:=far
  have big:32<=g:=by clear*-gd ge;omega
  rcases wb with gw|gr
  .clear*-ii bn vn iv eu so c f j bad rg gw big
   omega
  .clear*-ii vn iv eu ki c f j bad gr big
   omega
 .obtain ⟨kr,lg,vr,uz,np,opts⟩:=near
  have d:32<=g:=by clear*-ge gd;omega
  obtain ⟨nc,nf⟩:=ny uz np (by clear*-ge;omega)
  have fl:=le_trans (le_max_left _ _) nf;have fr:=le_trans (le_max_right _ _) nf;have aj:n+e-13<=feeY:=by clear*-fl fr;omega
  have dn:n<=D+1:=by have h:=aF uz;clear*-h;omega
  have l:3*k>=r+4*v-3*i+b:=by clear*-kr so;omega
  have me:m<=2*r+1-a:=by clear*-aa xx ab;omega
  have p:28*i-54*v+14*k+30*r-16*e-28*g+14*D+14*feeY+a-1<0:=by
   clear*-me bad;omega
  have rg:r<=11/\2*g-r-i<=2*n:=by
   rcases opts with na|na
   .have aK:a+2*g+k-2*r<=n:=by clear*-na kr;omega
    exfalso
    by_cases hr:r<=g
    .linarith only[ii,iv,vn,eu,en,an,bn,d,p,l,aj,dn,aK,hr]
    .linarith only[ii,iv,vn,eu,en,an,bn,d,p,l,aj,dn,np,hr]
   refine ⟨?_,by clear*-na;omega⟩
   by_contra! hr
   linarith only[ii,iv,vn,eu,en,an,bn,p,l,aj,dn,na,
     show 12<=r by omega]
  have s:g<=D+2*e:=by clear*-gd nc dn rg ii iv vn en;omega
  have gf:g-16<=feeY:=by clear*-gd fl rg ii iv vn en;omega
  have f0:g<=n+e->g<=feeY:=by
   intro h;clear*-h gd fl;omega
  have f4:g-2<=n+e->g-4<=feeY:=by
   intro h;clear*-h gd fr;omega
  have ev:v<=e:=by
   by_cases o:v=1
   .have he:=ve o
    clear*-o he;omega
   clear*-o ii iv vn en;omega
  by_cases ac:r<=1
  .have fp:=f0 (by clear*-ac rg ii iv vn er en eu rn;omega)
   have vv:v=0:=by
    by_contra! o
    have h1:v=1:=by clear*-o ii iv vn;omega
    have aI:=vr h1;clear*-aI ac;omega
   by_cases hh:D>=g
   .clear*-ac fp hh l kr ii bn vv iv rn en eu er f aC bad
    omega
   have de:D=g-2*e:=by clear*-hh s nc gd en eu;omega
   have y:r=0\/r=1:=by clear*-ac rn;omega
   rcases y with y|y
   .clear*-y de hh en eu er
    omega
   have ai:D+u<z+2*g+r-w-e-m:=by clear*-y de d zz uz kr l ii iv vn en eu bn f;omega
   have aG:1<=xx0:=by
    clear*-ah ai qlo s de uz y er eu en;omega
   have ak:m<=-1:=by clear*-aG y aa an ab;omega
   clear*-y ak de fp l ii bn vn iv vr rn en eu ev er bad;omega
  by_cases low:r<=5
  .have fp:=f4 (by clear*-low rg ii iv vn er en eu;omega)
   by_cases ap:r=3/\v=1
   .have aH:=f0 (by clear*-ap rg ii iv vn ev eu;omega)
    clear*-ap aH s l ii bn vn iv ev en eu an p;omega
   clear*-low ac ap fp s l ii bn iv vn ev en eu er an p;omega
  by_cases ag:r=6
  .have e0:e=0:=by clear*-ag er en eu;omega
   have ne:g-2<=n:=by
    by_contra! h
    have nn:n=g-3:=by clear*-h ag rg ii iv vn;omega
    have dv:=aN uz (by clear*-nn gd;omega)
    clear*-dv nn s e0;omega
   have f6:=f4 (by clear*-ne e0;omega)
   clear*-ag e0 f6 s l ii bn vn ev an p;omega
  by_cases x:r=7
  .by_cases i0:i=0
   .have f7:=f4 (by clear*-i0 x rg er en eu;omega)
    clear*-x i0 f7 s l ii bn vn iv ev en eu an p;omega
   have unit:i=1/\v=0/\e=1:=by clear*-i0 x ii iv vn er en eu;omega
   by_cases de:D=g-2
   .have ai:D+u<z+2*g+r-w-e-m:=by clear*-x de unit d zz uz kr l bn f;omega
    have qx:1<=xx0:=by clear*-ah ai qlo de uz;omega
    have ak:m<=11:=by clear*-qx x aa an ab;omega
    clear*-x de ak unit gf l bn bad;omega
   have aD:g+14<=D:=by clear*-de s nc gd unit;omega
   clear*-x gf aD unit l bn an p;omega
  clear*-x ag low gf s l ii bn vn iv ev en eu er an p;omega
 .obtain ⟨wm,wv,wp,va⟩:=high
  have big:32<=g:=by clear*-ge gd;omega
  by_cases az:64<=g
  .by_cases large:96<=g
   .clear*-large wm wv wp so an bn ii vn iv eu c f j bad
    omega
   have af:g=64:=by clear*-az large gd;omega
   have aP:43<=r:=by clear*-af wm wv an ii iv vn;omega
   by_cases ar:r=43
   .have v0:v=0:=by clear*-ar af wm wv an ii iv vn;omega
    clear*-ar af wm wv so an bn ii iv v0 eu c f j bad;omega
   have aO:44<=r:=by clear*-aP ar;omega
   linarith only[af,wm,wv,so,an,bn,ii,vn,iv,eu,c,f,j,bad,aO]
  have d:g=32:=by clear*-big az gd;omega
  have rb:r<=24:=by clear*-d wm wv so an bn ii vn iv eu c f j bad;omega
  have rl:21<=r:=by clear*-wm wv d an ii iv vn;omega
  have u35:35<=u:=by
   clear*-d wm ord zz rb so bn ii vn iv an;omega
  have aw:D+u<=z+2*g+r-w-e-m->8<=xx0:=by
   intro h;have de:D+u<=4*xx0-yn-e:=by clear*-h wm aa zz;omega
   clear*-de u35 c ax en;omega
  have xc:8<=xx0:=by
   rcases ah with ⟨heq,_⟩|⟨_,hb⟩|⟨heq,_⟩
   .exact aw heq.le
   .exact aw hb
   have hh:H=4*xx0-yn-e-32:=by clear*-heq d wm aa zz;omega
   have x7:7<=xx0:=by clear*-hh qlo ax en;omega
   by_contra! h
   have al:xx0=7:=by clear*-x7 h;omega
   have q:=qodd (by rw[al];decide) (by rw[al,d];decide) (by rw[al];decide)
   clear*-q hh x7 h ab eu;omega
  have mm:m<=2*r-31:=by clear*-aa xc an ab;omega
  by_cases ae:r=21
  .have z1:i=1/\v=0/\e=1/\a=0/\w=43:=by clear*-ae d wm wv ii iv vn en eu er an;omega
   have kl:21<=k:=by clear*-z1 d zz ae ord so bn tw;omega
   clear*-ae d z1 kl mm c j bad;omega
  by_cases aB:r=22
  .clear*-aB d wm wv ii iv vn en eu er ve an so bn mm c j bad
   omega
  clear*-ae aB rl rb d wm wv ii iv vn en eu er an so bn mm c j bad;omega
set_option maxRecDepth 6600 in
set_option maxHeartbeats 4000000 in
lemma uZ5high76{i b v k r e w g a z u n D m t xx0 yn H feeY:ℤ}(p:Frame 5 0 i b v k r e w g a z u n D)(al:Middle69 i v k r e w g a)(ml: -i<=m)(tl: -i<=t)(rt:t+2*xx0=r)(xx:0<=xx0)(ad:0<=yn)(aa:yn<=1)(ac:a+m=2*t+yn)(ao:0<g->e=0->a=0->r<2*g->k<r->(r-k)%2=1->2<=m)(ah:(m-w)%2=0)(pay:u55 i r e w g a z u D H xx0 yn)(tw:(e+u)%4<=1)(yl:(if 8<=(e+u)%16 then (-8:ℤ) else if 4<=(e+u)%16 then -4 else 0)<=feeY)(ar:u=0->n%2=1->D=n-1)(ai:u=0->n-n%2<=D)(ny:u=0->0<n->0<g->(D+2*e)%16=0/\max (n+e-(n+e)%16) (n+e+2-(n+e+2)%16-4)<=feeY)(y:(e+u)%8<=1) :
 0<=14*i-33*v+7*k+24*r-11*e-4*w-13*g+7*D-3*m+6*feeY:=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=p;obtain ⟨ms,mt,mz,ma⟩:=al;norm_num at gd zd ord cs;unfold u55 at pay;obtain ⟨_,_,_,_,qh,qlo,qodd,qrel⟩:=pay;dsimp only at qrel;have fy:-8<=feeY:=by clear*-yl;split_ifs at yl<;>omega
 have j:-1<=D:=by clear*-lo;omega
 have me:m<=2*r+1-a:=by clear*-ac rt aa xx;omega
 have cap:g=0\/32<=g:=by clear*-gd cs;rcases cs with h|h <;> omega
 by_contra! bd73
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 .have mx:=mz g0
  have af:(e+k-r+w<=-7\/8<=e+k-r+w)\/(0<=e+k-r+w/\e+k-r+w<=1/\0<=feeY):=by
   clear*-y yl zd ord;split_ifs at yl <;>omega
  have am:0<=k+w:=by clear*-ms g0 so iv rn vn bn an;omega
  have ab:v=0\/(v=1/\2<=r/\w<=0):=by
   clear*-ii iv vn z3
   by_cases h:v=1
   .exact .inr ⟨h,(z3 h).1,(z3 h).2.1⟩
   left;omega
  have d0:k+w=0->r=0->0<=D:=by clear*-lo ord zd;omega
  clear*-d0 ii vn iv en eu er rn so bn an ah g0 wi ab mx me j fy af am bd73;have ep:e<=r/\(2<=r->e<=r-2):=by omega
  have wm:w<=i->11*w+3*m<=6*r+14*i:=by
   intro he
   by_cases h:w=0
   .have ht:m<=2*r:=by omega
    omega
   omega
  rcases af with (neg|big)|⟨d00,d1,yp⟩
  .omega
  .by_cases hr:r=0
   .have h:=wm (by omega)
    omega
   by_cases ho:r=1
   .by_cases hi:w<=i
    .omega
    have we:w=2:=by have h:w≠1:=mx ho;omega
    have aq:m<=2:=by omega
    omega
   rcases ab with v0|vv <;>omega
  .rcases ab with v0|vv
   .by_cases hr:2<=r
    .omega
    by_cases ak:r=1
    .have h:w≠1:=mx ak
     have he:=wm (by omega)
     omega
    have aj:r=0:=by omega
    have he:=wm (by omega)
    have dx:k+w=0->0<=D:=fun q=>d0 q aj
    by_cases h0:k+w=0
    .have:=dx h0;omega
    omega
   .omega
 .obtain ⟨gr,_,_,_,wr⟩:=far
  clear*-ge cap gr wr ii bn iv so eu an me j fy bd73;omega
 .obtain ⟨kw,gd0,vr,uu,np,alt⟩:=near
  obtain ⟨dy,hfy⟩:=ny uu np (by clear*-ge;omega)
  have dn:=ai uu;have fl:=le_trans (le_max_left _ _) hfy;have fr:=le_trans (le_max_right _ _) hfy;have ag:32<=g:=by clear*-cap ge;omega
  have cp:n+e-13<=feeY:=by clear*-fl fr;omega
  have sn:n<=D+1:=by clear*-dn;omega
  have bw:3*w<=2*r+3*i-4*v:=by clear*-kw so bn;omega
  have sh:14*i-33*v+25*r-11*w-11*e-13*g+7*D-3+6*feeY<0:=by clear*-kw an me bd73;omega
  have s:r<=11/\2*g-r-i<=2*n:=by
   clear*-ii iv vn eu en rn ag cp sn bw sh alt an np;rcases alt with ha|hb <;>omega
  have d:g<=D+2*e:=by clear*-gd dy sn s ii iv vn en;omega
  have gf:g-16<=feeY:=by clear*-gd fl s ii iv vn en;omega
  have gm:r=7->v=1->g-4<=feeY:=by clear*-gd fr s ii iv vn en er;omega
  have fs:2<=r->r<=5->g-4<=feeY:=by clear*-gd fr s ii iv vn en er;omega
  have p:r<=1\/r=3/\v=1->g<=feeY:=by clear*-gd fl s ii iv vn en er;omega
  have ev:v=0\/(2<=r/\e=1):=by
   clear*-vr ve ii iv vn
   by_cases h:v=1
   .exact .inr ⟨vr h,ve h⟩
   left;omega
  clear*-ii vn iv en eu rn er ah an kw me bw sh d gf gm fs p ev bd73
  by_cases hr:r<=1
  .have wm:11*w+3*m<=6*r+14*i:=by
    have wi:w<=i:=by omega
    by_cases h:w=0
    .have ht:m<=2*r:=by omega
     omega
    omega
   have he:=p (.inl hr);omega
  by_cases h5:r<=5
  .have he:=fs (by omega) h5
   by_cases h3:r=3/\v=1
   .have ap:=p (.inr h3)
    omega
   omega
  by_cases h7:r=7/\v=1
  .have he:=gm h7.1 h7.2
   omega
  omega
 .obtain ⟨hw,wr,w5,av⟩:=high
  have ae:32<=g:=by clear*-cap ge;omega
  have f:2*g+a-i+4*v<=3*r:=by clear*-wr hw;omega
  have cw:6*g+5*a+2*e-5*i-2<=9*r:=by clear*-w5 hw;omega
  have o:6*g+3*a-5*r+4*v-3*i<=2*u:=by clear*-hw so bn ord zz;omega
  have l:14*i-33*v+7*(D+u)+36*r-11*e-35*g-8*a+12*xx0-3*yn-48<0:=by
   clear*-bd73 ord zz hw rt ac fy;omega
  have qt:4*xx0-e-yn<D+u:=by
   linarith only[ii,iv,vn,eu,en,an,ae,f,o,l,j,ad,aa]
  have q:H+g=4*xx0-e-yn:=by clear*-qrel hw zz qt;omega
  have ye:yn=e:=by clear*-q qh gd ad aa eu en;omega
  have xl:g+2*e-1<=5*xx0:=by clear*-qlo q ye;omega
  have x8:g=32->8<=xx0:=by
   clear*-q qodd xl ye eu en;intro h
   by_contra! bad
   have he:=qodd (by omega) (by omega) (by omega)
   omega
  have ls:7*i-38*v+37*r-28*g+5*a+24*xx0-28*e-110<0:=by clear*-o l j ye;omega
  have la: -16*i+34*v-10*g+52*a+72*xx0-84*e-330<0:=by clear*-f ls;omega
  have cap:g=32\/g=64:=by
   clear*-ii vn iv an en eu gd ae la xl
   by_cases h:g<=96
   .by_cases he:e=1 <;>omega
   omega
  have vl:v<=e:=by
   clear*-ii iv vn en ve
   by_cases hv:v=1
   .have:=ve hv;omega
   omega
  rw[ye] at l;clear*-ii vn iv en eu er an f cw o l j xl x8 ls cap vl y;rcases cap with d|d
  .have lw:e+u<=41\/48<=e+u:=by clear*-y;omega
   have x:=x8 d;have c:r=21\/r=22\/r=23\/r=24:=by clear*-d ii vn iv an f ls x eu;omega
   clear*-d c ii iv vn en eu er an f cw o l j x vl lw;rcases c with c|c|c|c <;>omega
  .have lw:e+u<=81\/88<=e+u:=by clear*-y;omega
   have x:13<=xx0:=by clear*-d en xl;omega
   have c:r=43\/r=44:=by clear*-d ii vn iv an f ls x eu;omega
   clear*-d c ii iv vn en eu er an f cw o l j x vl lw;rcases c with c|c <;>omega
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsZ5PayYes73
