import ProximityPrize.SubmissionBinaryLower.BoostArithmeticR62
import ProximityPrize.SubmissionBinaryLower.BoostArithmeticK62
import ProximityPrize.SubmissionBinaryLower.CpBonus61
set_option Elab.async false
set_option linter.all false
private abbrev _zz4{a b c d:Prop}(x:a)(y:b)(z:c)(w:d):=And.intro (And.intro x y) (And.intro z w)
private abbrev _zz6{a b c d e f:Prop}(x:a)(y:b)(z:c)(w:d)(u:e)(v:f):=And.intro (And.intro x (And.intro y z)) (And.intro w (And.intro u v))
private abbrev _zz7{a b c d e f g:Prop}(x:a)(y:b)(z:c)(w:d)(u:e)(v:f)(q:g):=And.intro (And.intro x (And.intro y z)) (And.intro (And.intro w u) (And.intro v q))
private abbrev _zz8{a b c d e f g h:Prop}(x:a)(y:b)(z:c)(w:d)(u:e)(v:f)(q:g)(r:h):=And.intro (And.intro (And.intro x y) (And.intro z w)) (And.intro (And.intro u v) (And.intro q r))
open ProximityPrize.SubmissionBinaryLower.IntSum67.Hdr74
open ProximityPrize.SubmissionBinaryLower.IntSum67.ubO
open ProximityPrize.SubmissionBinaryLower.IntSum67
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 12500
set_option maxHeartbeats 145000000
private lemma uDjl{k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz rA rB rC:ℤ}(A:0<=-g\/0<=-yy)(B:0<=-a-2*d+3*o+i)(C:0<=-1-d\/0<=d)(D:0<=yr-uu\/0<=yr-zz)(J:0<=-d+o-z+i)(K:0<=a-o+2*R-T-2*g+uu)(L:0<=yy)(M:0<=a)(N:0<=2*o+4*g-m)(Q:0<=2+2*w)(V:0<=-4-yy+g\/0<=yy-g)(r:0<=l+2*a-o+4*R-2*g+2*yr)(a1:0<=1-z)(a2:0<=-2*d+o)(a6:0<=1+2*d-o)(a7:0<=-l+2*i\/0<=-l-o+2*i-2*g+2*m)(b0:0<=g)(b2:0<=k-2*a-4*R+4*H\/0<=k+l-o+4*H-2*g)(b3:0<=-xr\/0<=-yr)(b5:0<=a-o-yy+R-g+zz)(b6:0<=2*w+rA)(c0:0<=2*o+4*g-3*m\/0<=a-o+i+2*R-2*g+m/\0<=-a+o-i-2*R+2*g-m)(c2:0<=-z\/0<=-1+z)(c4:0<=k+2*i-m)(c5:0<=-a+o+yy-R+g-zz)(d0:0<=2*a+2*i+4*R+m)(d2:0<=-d\/0<=-1+d)(d3:0<=1-i-H)(d6:0<=-i\/0<=-1+i)(d7:0<=-H\/0<=-1+H)(e1:0<=-4-yy+g-yr+rA\/0<=yy-g+yr-rA)(e3:0<=-k+l-o-2*g\/0<=-4+k-l+o+2*g)(e5:0<=-4-k+2*a+2*zz\/0<=k-2*a-2*zz)(f5:0<=2-rA)(f6:0<=b)(f8:0<=m)(c:0<=2*k-2*l+a-z+10*i-b+2*w)(h:0<=-l+2*s-o)(j:0<=-l-2*a+o-4*R+2*g-2*yr)(n:0<=-k+2*a+4*R-4*H+2*xr)(p:0<=H)(q:0<=a-z)(t:0<=-1-R\/0<=R)(u:0<=2+2*w-xr+yr)(v:0<=i)(x:0<=15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)(y:0<=k+3*i+T):0<=k-l+2*a+2*d-4*z+7*i+w:=by
 by_contra! bad
 have f:k-l+2*a+2*d-4*z+7*i+w<=-1:=by clear*-bad;omega
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (bR 12 (bR 6 (bR 3 (bR 1 (lR k) (bR 2 (lR l) (lR s))) (bR 4 (lR a) (bR 5 (lR d) (lR o)))) (bR 9 (bR 7 (lR z) (bR 8 (lR i) (lR b))) (bR 10 (lR yy) (bR 11 (lR R) (lR H))))) (bR 18 (bR 15 (bR 13 (lR T) (bR 14 (lR w) (lR g))) (bR 16 (lR e) (bR 17 (lR m) (lR π₀)))) (bR 21 (bR 19 (lR xr) (bR 20 (lR yr) (lR uu))) (bR 23 (bR 22 (lR zz) (lR rA)) (bR 24 (lR rB) (lR rC))))))
   jFGh
  (jP 2 (jD 529799 0x8ad20127761cff7ee2) (jP 22 (wT4 0xbd50220bf813fa) (jP 28 (jP 31 (jP 15 (wP2 0x163561e4f0a546302) (jD 935052 0x14223219381058067c9cfc793cecbdf259e2)) (jP 0 (wP8 0x87b16d20e103d3f5ec0) (jP 10 (jP 15 (jP 3 (wUA 0x8c653a00cf5428403e9c9684a) (jP 18 (jP 42 (wRO 0x78f0d704160e440c56e787f7dcb7be2) (jP 17 (jP 29 (wMx 0x23b93ca025e7908e31d9fbe3da4b4e0b2) (jP 30 (wSn 0x11aeb21ea7baf214e299d9f1ecf792d5c1b2) (wNu 0x399c922403932d84305a45ce353cbe309d2796012))) (wJ3 0x8ee5b5fc8816147cbd0e4ceb2))) (wMx 0x46758ab8ded1057159f1f3b9d9e132))) (jP 21 (wSs 0x28e325c08fd4902e484c7c3c96919df2) (jP 32 (wJ3 0x5aa520c97868c3f3d7fab012fc2f0) (wUO 0x31eb0a1b21c1010097e9d40d3192f1fe4cd00964cb24)))) (wGm 0x87b16d20e103d3f54c9c0)))) (wCM 0x4d10095cf7ffce2))))
  (_zz8 (_zz6 A B C D J K) (_zz6 L M N Q V r) (_zz6 a1 a2 a6 a7 b0 b2) (_zz6 b3 b5 b6 c0 c2 c4) (_zz6 c5 d0 d2 d3 d6 d7) (_zz6 e1 e3 e5 f5 f6 f8) (_zz6 c h j n p q) (_zz7 t u v x y bad f))
  (by decide +kernel)
section
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w:ℤ}
lemma row62h(r:Cell .tilt o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)(x:Prior .tilt k l s a d o i b yy P R H T v):
 0<=k-l+2*a+2*d-4*(a%2)+7*i+w:=by
 have q:=row_h r x;have r0:=r.data.site;have r3:=r.bs;have p:=r.data.leading;have r6:=r.data.middle;have r7:=r.data.factor;have c:=r.data.wronskian;have r9:=r.data.plane;have t:=r.data.plane_upper;have aa:=r.data.determinant;have ab:=r.data.companion;have ac:=r.data.source;have n:=r.data.second_source;have ad:=r.data.denominator;have j:=r.data.second_factor;have ak:=r.data.second_wronskian;have ae:=r.data.polar;have af:=r.data.polar_lower;have al:=r.data.leading_odd;have am:=r.data.quartic;have an:=r.data.fourth;have ao:=r.data.second_companion;have ap:=r.data.parity37;have ag:=r.g0;have aq:=r.g1;have ar:=r.node;have au:=r.par;have av:=r.s0;have aw:=r.ke;have ax:=r.boost;have ah:=r.h0;have ai:=r.hc;have aj:=r.tp;have ay:=r.ro;have az:=r.one;have aA:=r.sharp;have aB:=r.sharper;have tr:=r.tr;have red:=r.red;have aC:=r.yr;have hh:=r.hh;have la:=r.large;obtain ⟨r43,r44,r45,r46,r47,dy⟩:=r.ze rfl;obtain ⟨J,W,je,we,op⟩:=loc_old r.raw rfl;simp only[Tag.route,Route.point] at op;obtain ⟨previous,Ext,old₁,old₂⟩:=x.2 rfl;obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace;have he:=spec.new;simp only[Tag.extra] at he;obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,ng,nh,ni,nj,nk⟩:=he;subst zd;refine uDjl (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((yr)%4)) (rB:=((xr)%4)) (rC:=((uu)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 .clear*-red;omega
 .clear*-j r44 r6 r7;omega
 .clear*-;omega
 .clear*-tw;omega
 .clear*-r0 ac n j r44 p r6 r7;omega
 .clear*-eu;omega
 .clear*-ad;omega
 .clear*-p;omega
 .clear*-t c;omega
 .clear*-na nb nc nd ne nf ni;omega
 .clear*-na nb nc nd ne nf ng;omega
 .clear*-ey;omega
 .clear*-;omega
 .clear*-n j;omega
 .clear*-n j;omega
 .clear*-ab c;omega
 .clear*-ag;omega
 .clear*-c tr;omega
 .clear*-tz;omega
 .clear*-ez;omega
 .clear*-na nb nc nd ne nf ni;omega
 .clear*-ae c;omega
 .clear*-;omega
 .clear*-aa;omega
 .clear*-ez;omega
 .clear*-t af c r9;omega
 .clear*-;omega
 .clear*-ai;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-na nb nc nd ne nf ng;omega
 .clear*-ex ey nc nd;omega
 .clear*-ex nc nf;omega
 .clear*-na nb nc nd ne nf;omega
 .clear*-r3;omega
 .clear*-r9;omega
 .simp only[grade] at q;linarith only[q]
 .clear*-r45;omega
 .clear*-ey;omega
 .clear*-ex;omega
 .clear*-ah;omega
 .clear*-p;omega
 .clear*-;omega
 .clear*-na nb nc nd ne nf nj;omega
 .clear*-r0;omega
 .clear*-previous;omega
 .clear*-aj;omega
end
private lemma uDjk{k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}(G:0<=2*a+2*i+4*R+m)(J:0<=H)(K:0<=-s\/0<=l-2*s+o)(N:0<=i)(P:0<=b)(Q:0<=2-rA)(V:0<=2*o+4*g-m)(q:0<=a+d-o+R+g\/0<=2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)(x:0<=1-z)(a1:0<=-e\/0<=-g/\0<=2*d-o\/0<=-1+g/\0<=-1-2*d+o)(a3:0<=-4-3*yy-R+T+3*g+rA\/0<=3*yy+R-T-3*g-rA)(a5:0<=-g\/0<=-yy)(a7:0<=-i+e)(b1:0<=15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)(b2:0<=6*k-3*s+2*a+d+22*i-4*b+5*v)(b4:0<=uu-zz\/0<=-yr+uu)(c2:0<=l+2*a-o+4*R-2*g+2*yr)(d1:0<=27*k-l-6*s+9*a+6*d-3*o-5*z+86*i+28*v)(d2:0<=-a+o-2*R+T+2*g-uu)(d3:0<=m)(d5:0<=-2*l+4*i+3*m)(d7:0<=1-e)(d8:0<=a)(e0:0<=-2*d+o)(e2:0<=a-o-yy+R-g+zz)(n:0<=z)(j:0<=253*k-254*s+260*a-180*d+234*o+180*z+660*i-240*b+50*yy-100*H+100*v)(c:0<=2*k-s+a+d-z+7*i+yy+2*v)(h:0<=2-R-T+2*v)(p:0<=yy)(r:0<=k+3*i+T)(t:0<=-R-T+2*v+rA)(w:0<=k+2*i-m)(y:0<=-a-2*d+3*o+i):0<=2*k-s+a-d+o+6*i+2*v:=by
 by_contra! bad
 have f:2*k-s+a-d+o+6*i+2*v<=-1:=by clear*-bad;omega
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (bR 11 (bR 5 (bR 2 (bR 1 (lR k) (lR l)) (bR 3 (lR s) (bR 4 (lR a) (lR d)))) (bR 8 (bR 6 (lR o) (bR 7 (lR z) (lR i))) (bR 9 (lR b) (bR 10 (lR yy) (lR R))))) (bR 17 (bR 14 (bR 12 (lR H) (bR 13 (lR T) (lR v))) (bR 15 (lR g) (bR 16 (lR e) (lR m)))) (bR 20 (bR 18 (lR π₀) (bR 19 (lR xr) (lR yr))) (bR 21 (lR uu) (bR 22 (lR zz) (lR rA))))))
   jFGi
  (jP 2 (jP 9 (wZU 0x16e3001c3f0fc8a20b2f70f8bdf99c7dbfc5a62) (jP 9 (jP 10 (wUG 0xc9eae344da033818e48fafc3fb2) (jP 15 (jD 918417 0x76a382689b7610806a0076c3807e309f64cf87770986791a) (wNw 0xfd26f24cd61708be3041354da0f87d7fd3a))) (jP 11 (wA 0x812816) jGAj9))) (jP 11 (jP 7 (wZt 0x85e5635914e5af04384fc1c4798609fdb0471f8edfbad2d2) (jP 15 (jD 2012052 0x4041d0d613a440b036a09d20a2d605c014c9850a33a41f5219b3da382563e847dcf8f9d26b416d3a208f6a) (jD 1475474 0xca7db6485e697c1f587cf09e3b60c60da44611576e051c7d3ed9d77b364952))) (jP 9 (jD 1159 0x388d200f19) (jP 9 (jP 7 (wZt 0x85e5635914e5af04384fc1c4798609fdb0471faedf9ad2d2) (jD 1876882 0x7fff46e89ce72739c8365369c9e27160964a8b26dfe23e50b47f4577cfaf15de6c139e7108a9a)) jGAj9))))
  (_zz4 (_zz8 G J K N P Q V ⟨q,x⟩) (_zz8 a1 a3 a5 a7 b1 b2 b4 ⟨c2,d1⟩) (_zz8 d2 d3 d5 d7 d8 e0 e2 ⟨n,j⟩) (_zz8 c h p r t w y ⟨bad,f⟩))
  (by decide +kernel)
section
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w:ℤ}
lemma row62g(r:Cell .eb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)(q:Prior .eb k l s a d o i b yy P R H T v):
 0<=2*k-s+a-d+o+6*i+2*v:=by
 have aa:=row_g r q;have x:=uAD4 r q;have j:=r.data.site;have r3:=r.bs;have r5:=r.data.leading;have r6:=r.data.middle;have r7:=r.data.factor;have n:=r.data.wronskian;have t:=r.data.plane;have p:=r.data.plane_upper;have ab:=r.data.determinant;have ac:=r.data.companion;have am:=r.data.source;have ad:=r.data.second_source;have ae:=r.data.denominator;have c:=r.data.second_factor;have af:=r.data.second_wronskian;have an:=r.data.polar;have ag:=r.data.polar_lower;have ao:=r.data.leading_odd;have ap:=r.data.quartic;have aq:=r.data.fourth;have ar:=r.data.second_companion;have au:=r.data.parity37;have ah:=r.g0;have av:=r.g1;have ai:=r.node;have aw:=r.par;have ax:=r.s0;have ay:=r.ke;have az:=r.boost;have aj:=r.h0;have aA:=r.hc;have ak:=r.tp;have aB:=r.ro;have aC:=r.one;have al:=r.sharp;have aD:=r.sharper;have tr:=r.tr;have red:=r.red;have aE:=r.yr;have hh:=r.hh;have la:=r.large;obtain ⟨r43,r44,r45,r46,r47,dy⟩:=r.ze rfl;obtain ⟨J,W,je,we,op⟩:=loc_old r.raw rfl;simp only[Tag.route,Route.point] at op;obtain ⟨previous,Ext,old₁,old₂⟩:=q.2 rfl;obtain ⟨pa,pc⟩:=old₁ true;obtain ⟨pb,pd⟩:=old₁ false;simp only[Tag.route,score,ufZ,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd;have pe:=old₂ (by simp[Tag.route])
 simp only[Tag.route,uey] at pe;obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace;have he:=spec.new;simp only[Tag.extra] at he;obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,ng,nh,ni⟩:=he;subst zd;refine uDjk (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 .clear*-p ag n t;omega
 .clear*-aj;omega
 .clear*-r47;omega
 .clear*-j;omega
 .clear*-r3;omega
 .clear*-na nb nc nd ne nf;omega
 .clear*-p n;omega
 .clear*-c af al r43 n;omega
 .clear*-;omega
 .clear*-j c ah ai r43 r44 r7;omega
 .clear*-ex ey je na nb nc nd ne nf ng nh op we;omega
 .clear*-red;omega
 .clear*-j;omega
 .clear*-previous;omega
 .clear*-pd;omega
 .clear*-tu;omega
 .clear*-ey;omega
 .clear*-pe;omega
 .clear*-eu;omega
 .clear*-t;omega
 .clear*-p ac n t;omega
 .clear*-j;omega
 .clear*-r5;omega
 .clear*-ad c;omega
 .clear*-ez;omega
 .clear*-;omega
 .simp only[ue7] at x;linarith only[x]
 .simp only[grade] at aa;linarith only[aa]
 .clear*-ex ey je op we;omega
 .clear*-ae;omega
 .clear*-ak;omega
 .clear*-ex ey je op we;omega
 .clear*-ab;omega
 .clear*-c r44 r6 r7;omega
end
section
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w:ℤ}
lemma row62k(r:Cell .four o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)(pr:Prior .four k l s a d o i b yy P R H T v):
 0<=3*k-2*s+a+d+(a%2)+8*i+v:=by
 have n:=r.data.site;have r3:=r.bs;have r5:=r.data.leading;have r6:=r.data.middle;have p:=r.data.factor;have j:=r.data.wronskian;have q:=r.data.plane;have t:=r.data.plane_upper;have ad:=r.data.determinant;have aa:=r.data.companion;have ae:=r.data.source;have x:=r.data.second_source;have af:=r.data.denominator;have c:=r.data.second_factor;have ag:=r.data.second_wronskian;have ah:=r.data.polar;have ai:=r.data.polar_lower;have au:=r.data.leading_odd;have ab:=r.data.quartic;have aj:=r.data.fourth;have av:=r.data.second_companion;have aw:=r.data.parity37;have ac:=r.g0;have ax:=r.g1;have ak:=r.node;have ay:=r.par;have al:=r.s0;have am:=r.ke;have az:=r.boost;have an:=r.h0;have ao:=r.hc;have ap:=r.tp;have aq:=r.ro;have aA:=r.one;have ar:=r.sharp;have aB:=r.sharper;have tr:=r.tr;have red:=r.red;have aC:=r.yr;have hh:=r.hh;have la:=r.large;obtain ⟨r43,r44,r45,r46,r47,dy⟩:=r.ze rfl;obtain ⟨J,W,je,we,op⟩:=loc_old r.raw rfl;simp only[Tag.route,Route.point] at op;obtain ⟨previous,Ext,old₁,old₂⟩:=pr.2 rfl;obtain ⟨pa,pc⟩:=old₁ true;obtain ⟨pb,pd⟩:=old₁ false;simp only[Tag.route,score,ufZ,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd;have pe:=old₂ (by simp[Tag.route])
 simp only[Tag.route,uey] at pe;obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace;have he:=spec.new;simp only[Tag.extra] at he;have na:=he;subst zd;refine uDjo (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%8)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 .clear*-ey;omega
 .clear*-ad;omega
 .clear*-n;omega
 .clear*-c ab r44 p;omega
 .clear*-ex;omega
 .clear*-r45;omega
 .clear*-ex ey je op we;omega
 .clear*-eu;omega
 .clear*-ey;omega
 .clear*-tz;omega
 .clear*-c ab r44 r6 p q;omega
 .clear*-c ag ar r43 j;omega
 .clear*-ex;omega
 .clear*-aa j;omega
 .clear*-ex ey je op we;omega
 .clear*-am;omega
 .clear*-;omega
 .clear*-pa;omega
 .clear*-ex ey je op we;omega
 .clear*-ah j;omega
 .clear*-ex ey je op we;omega
 .clear*-aj;omega
 .clear*-la;omega
 .clear*-hh;omega
 .clear*-ex ey je op we;omega
 .clear*-c r44 r6 p;omega
 .clear*-aq;omega
 .clear*-t ai j q;omega
 .clear*-;omega
 .clear*-ex ey je op we;omega
 .clear*-ao;omega
 .clear*-tu;omega
 .clear*-ex ey je op we;omega
 .clear*-pb;omega
 .clear*-pc;omega
 .clear*-ex ey je op we;omega
 .clear*-x c;omega
 .clear*-;omega
 .clear*-r5;omega
 .clear*-ex ey je op we;omega
 .clear*-ex ey je op we;omega
 .clear*-af;omega
 .clear*-t j;omega
 .clear*-pd;omega
 .clear*-;omega
 .clear*-ex ey je op we;omega
 .clear*-red;omega
 .clear*-n;omega
 .clear*-pe;omega
 .clear*-t aa j q;omega
 .clear*-tx;omega
 .clear*-ex ey je op we;omega
 .clear*-an;omega
 .clear*-ez;omega
 .clear*-r3;omega
 .clear*-ex ey je op we;omega
 .clear*-r47;omega
 .clear*-previous;omega
 .clear*-n ae x c r44 r5 r6 p;omega
 .clear*-q;omega
 .clear*-n c ac ak r43 r44 p;omega
 .clear*-al;omega
 .clear*-x c;omega
 .clear*-;omega
 .clear*-ap;omega
 .clear*-n;omega
 .clear*-ac;omega
 .clear*-r5;omega
end
private lemma uDjp{k l s a d o z i b yy R H T g e m π₀ xr yr uu zz:ℤ}(A:0<=-2*d+o)(B:0<=1-z)(C:0<=-b\/0<=-1+b)(D:0<=2*a+2*i+4*R+m)(E:0<=k-2*a-4*R+4*H-2*xr)(G:0<=a-z)(I:0<=-R+T\/0<=-8+R-T)(L:0<=1+4*R-e+π₀)(P:0<=k-2*a-4*R+4*H\/0<=k+l-o+4*H-2*g)(S:0<=-s\/0<=-s-yy-R\/0<=-s-T-g)(U:0<=-l+2*i\/0<=-l-o+2*i-2*g+2*m)(W:0<=k+3*i+T)(ad:0<=7*k-2*l-5*s+2*a-2*z+24*i-8*b+R)(a0:0<=1-e)(a1:0<=a)(a2:0<=-g\/0<=-yy)(a3:0<=-b\/0<=-a\/0<=-2+a\/0<=1+k\/0<=R)(a4:0<=-k+2*a+4*R-4*H+2*xr)(a5:0<=-d\/0<=-1+d)(a6:0<=yy-g\/0<=-4-yy+g)(a7:0<=-a-2*d+3*o+i)(a9:0<=yy)(b1:0<=-2*l+4*i+3*m)(b2:0<=9*k-l-10*s+2*a+4*d-o-3*z+31*i+3*H)(b4:0<=g)(b5:0<=-1-d\/0<=d)(b6:0<=2*o+4*g-m)(b8:0<=1+2*d-o)(c:0<=-b\/0<=-m\/0<=-1+k+2*i-m)(c1:0<=-H+e)(c4:0<=l+o+2*T+2*g\/0<=-2*yy-2*R+2*T+2*g)(c5:0<=-4+k+2*z-xr\/0<=-k-2*z+xr)(d0:0<=l+2*a-o+4*R-2*g+2*yr)(d2:0<=m)(d4:0<=b)(d7:0<=17*k-22*s+5*a+6*d-5*z+58*i-8*b+yy+2*R+5*H)(t:0<=i)(q:0<=s)(f:0<=7*k-l-7*s+2*a+3*d-o-z+23*i-8*b+R+H)(h:0<=i-b)(j:0<=-e\/0<=-g/\0<=2*d-o\/0<=-1+g/\0<=-1-2*d+o)(n:0<=-i+e)(aa:0<=-s\/0<=-1+s)(ab:0<=-z\/0<=-1+z)(ac:0<=-o\/0<=-1+o)(ae:0<=-xr\/0<=-yr)(r:0<=1-i-H)(u:0<=a+3*i-π₀\/0<=4*i-e+4*m-π₀\/0<=2*a+2*d-3*o+2*i+2*m-π₀)(v:0<=-l+2*s-o)(w:0<=H)(x:0<=-4-xr\/0<=xr)(y:0<=k+2*i-m):0<=10*k-6*l+3*a+4*d-6*o-11*z+49*i-21*b+2*R+9*H:=by
 by_contra! bad
 have p:10*k-6*l+3*a+4*d-6*o-11*z+49*i-21*b+2*R+9*H<=-1:=by clear*-bad;omega
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (bR 10 (bR 5 (bR 2 (bR 1 (lR k) (lR l)) (bR 3 (lR s) (bR 4 (lR a) (lR d)))) (bR 7 (bR 6 (lR o) (lR z)) (bR 8 (lR i) (bR 9 (lR b) (lR yy))))) (bR 15 (bR 12 (bR 11 (lR R) (lR H)) (bR 13 (lR T) (bR 14 (lR g) (lR e)))) (bR 18 (bR 16 (lR m) (bR 17 (lR π₀) (lR xr))) (bR 19 (lR yr) (bR 20 (lR uu) (lR zz))))))
   jFGj
  (jP 43 (jD 1468042 0x24c1f409f780596449181784904ca4d81d7fd45eb) (jP 31 (jP 9 (jP 25 jGHR (jP 8 (jD 1070476 0x30cae0b9187237e1408e63fcf0fca6579e5f0488) (jP 44 (wZu 0x24783a9a974a336c8059c6763e4702bec12b8e03ffd0248) (jP 50 (wGq 0x60f8245453898c5e22a304b3868e73be316a93cf8b0288) (jD 939404 0x10ea02c8c3237c0010cc7f39df925414e7dc9))))) (jP 25 jGHR (jP 9 (jP 8 (jP 18 (jD 1074318 0xc6b705d16745fb5e5bc0789a00ff979e1fd597a2f0188) (jP 10 (jP 47 (wI8 0x30d5c03e6e0d38a7d1c53f194a78bfe747fcf53a700fc04a8) (jP 47 (wBB 0xc1f05dc1e33834e26f438a7e3e24c5cf3a3f33cee8e01f8208) (wGa 0x2c2f84e705cc7873744ff2f1d893cb379d1f3c03fcb353dd782f0548))) (wND 0x309f8bb83a31d3d27e5e3600ff8f3c3facf3f83c008))) (jP 42 (wIq 0xe2620478d75919b4e50b180842387b2e75bf84a722e33f180c88) (jP 18 (jD 787598 0x3c00587d0a6c9650408901ff91d6f6693cfe259) (jP 10 (jP 50 (jD 787343 0x1142f6c2379454aa4248a01fca39dd504fc514850047) (jD 1340814 0xc86c488862c241f0bf802451859f0dcd9cefdc4bb284fc2fc8)) (wFx 0x5098c5560b447d2293395c6800ff65804783e2cd9f00b8008))))) (jP 6 (jP 8 (jP 18 (jD 1074319 0x635b82e8b3a2fdaf15e33c4d007fcbcf0feacbd1780c0de6) (wKt 0xc6ee05f18e9e95f6629fcc79e1fd67a17c003e6)) (jP 44 (wLe 0x36102a281cb12cf624ad434f3a9f4f932bb80ff4b24b6) (jP 18 (jP 42 (wB6 0x3064113513b224c1220b6629e873a9fe827b52c579ef01c0bc6) (wY5 0xf00161f429b2294d022407fe475bd9a4f3f894a56)) (wZv 0x58d57025624749d29b982248a61cb3e787e566684ac020e66)))) (jP 2 (jP 45 (jD 930700 0x86860c40478f01fe285aa8d24e9f204de9a0a) (jP 30 (jP 15 (wRo 0x3434c412b8c258c510ba000087986c781474bdae63ae8c8d632) (jP 19 (jD 795790 0xc6cc16c790440050023e0e09e2f558c4c66) (wFx 0x286ab041b1c37d32360310820386a96b9e1f295a5aa6a9))) (wZa 0x386ad04fc6e5951e1b4a9406e70b1d2fb72904e04bc466bb2))) (jD 796042 0x41ad01b46106d2281b73f5f43462)))))) (jP 16 (jP 45 (jD 787851 0x143b07103691c9b3c03c7fcc34af177b0) (jP 28 (jP 47 jGAkA (jP 25 jGHR (jP 47 jGAkB jGAkC))) (jP 25 jGHR (jP 28 jGAkD jGAkE)))) (jP 16 (wC 0xc0a820856) (jP 28 (jP 47 jGAkA (jP 25 jGHR (jP 47 (jP 45 (jD 529035 0x7574c027021c603a9895b80bd207f) jGAkB) jGAkC))) (jP 28 (jP 25 jGHR (jP 45 (jP 16 (jP 47 (wA7 0x1320732083a9f07ad710) (jP 47 (wAu 0x26230810753f03cb428b50) (wBn 0x990a0c041d4f83d688590))) (jP 16 (jD 132484 0x6b390) (wGQ 0x223b2dc00eb7c0fad5cf0))) jGAkD)) jGAkE))))))
  (_zz8 (_zz6 A B C D E G) (_zz7 I L P S U W ad) (_zz7 a0 a1 a2 a3 a4 a5 a6) (_zz7 a7 a9 b1 b2 b4 b5 b6) (_zz6 b8 c c1 c4 c5 d0) (_zz7 d2 d4 d7 t q f h) (_zz7 j n aa ab ac ae r) (_zz7 u v w x y bad p))
  (by decide +kernel)
section
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w:ℤ}
lemma row62l(r:Cell .eight o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)(pr:Prior .eight k l s a d o i b yy P R H T v):
 0<=10*k-6*l+3*a+4*d-6*o-11*(a%2)+49*i-21*b+2*R+9*H:=by
 have aa:=row_l r pr;have j:=r.data.site;have p:=r.bs;have r5:=r.data.leading;have r6:=r.data.middle;have x:=r.data.factor;have n:=r.data.wronskian;have q:=r.data.plane;have t:=r.data.plane_upper;have ab:=r.data.determinant;have ac:=r.data.companion;have ar:=r.data.source;have ad:=r.data.second_source;have af:=r.data.denominator;have c:=r.data.second_factor;have au:=r.data.second_wronskian;have av:=r.data.polar;have ag:=r.data.polar_lower;have aw:=r.data.leading_odd;have ah:=r.data.quartic;have ax:=r.data.fourth;have ai:=r.data.second_companion;have ay:=r.data.parity37;have ae:=r.g0;have az:=r.g1;have aj:=r.node;have aA:=r.par;have ak:=r.s0;have aB:=r.ke;have al:=r.boost;have am:=r.h0;have an:=r.hc;have ao:=r.tp;have ap:=r.ro;have aq:=r.one;have aC:=r.sharp;have aD:=r.sharper;have tr:=r.tr;have red:=r.red;have aE:=r.yr;have hh:=r.hh;have la:=r.large;obtain ⟨r43,r44,r45,r46,r47,dy⟩:=r.ze rfl;obtain ⟨J,W,je,we,op⟩:=loc_old r.raw rfl;simp only[Tag.route,Route.point] at op;obtain ⟨previous,Ext,old₁,old₂⟩:=pr.2 rfl;obtain ⟨pa,pc⟩:=old₁ true;obtain ⟨pb,pd⟩:=old₁ false;simp only[Tag.route,score,ufZ,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd;have pe:=old₂ (by simp[Tag.route])
 simp only[Tag.route,uey] at pe;obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace;have he:=spec.new;simp only[Tag.extra] at he;have na:=he;subst zd;refine uDjp (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 .clear*-ad c;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-t ag n q;omega
 .clear*-ex;omega
 .clear*-r5;omega
 .clear*-ex ey je op we;omega
 .clear*-ap;omega
 .clear*-n tr;omega
 .clear*-c ai r43;omega
 .clear*-ac n;omega
 .clear*-ao;omega
 .clear*-pc;omega
 .clear*-j;omega
 .clear*-r5;omega
 .clear*-red;omega
 .clear*-j ab p aq q;omega
 .clear*-ex;omega
 .clear*-;omega
 .clear*-ex ey je op we;omega
 .clear*-c r44 r6 x;omega
 .clear*-af;omega
 .clear*-t ac n q;omega
 .clear*-pa;omega
 .clear*-ae;omega
 .clear*-;omega
 .clear*-t n;omega
 .clear*-ad c;omega
 .clear*-j p al;omega
 .clear*-hh;omega
 .clear*-la;omega
 .clear*-ex ey je op we;omega
 .clear*-ey;omega
 .clear*-q;omega
 .clear*-p;omega
 .clear*-pd;omega
 .clear*-j;omega
 .clear*-ak;omega
 .simp only[grade] at aa;linarith only[aa]
 .clear*-p;omega
 .clear*-j c ae aj r43 r44 x;omega
 .clear*-j;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-tx ty tz;omega
 .clear*-an;omega
 .clear*-c ah r44 x;omega
 .clear*-r45;omega
 .clear*-am;omega
 .clear*-ex ey je op we;omega
 .clear*-ab;omega
end
section
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w:ℤ}
lemma row62i(r:Cell .ha o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)(pr:Prior .ha k l s a d o i b yy P R H T v):
 0<=12*k-17*s+6*a-d+7*o-11*(a%2)+49*i-2*b+22*yy-R+2*H+2*T+11*v+2*w:=by
 have ab:=row_i r pr;have aa:=uAD4 r pr;have j:=r.data.site;have r3:=r.bs;have q:=r.data.leading;have r6:=r.data.middle;have t:=r.data.factor;have n:=r.data.wronskian;have r9:=r.data.plane;have x:=r.data.plane_upper;have af:=r.data.determinant;have ac:=r.data.companion;have ad:=r.data.source;have p:=r.data.second_source;have ag:=r.data.denominator;have c:=r.data.second_factor;have ah:=r.data.second_wronskian;have ar:=r.data.polar;have ai:=r.data.polar_lower;have au:=r.data.leading_odd;have av:=r.data.quartic;have aw:=r.data.fourth;have aj:=r.data.second_companion;have ax:=r.data.parity37;have ae:=r.g0;have ay:=r.g1;have ak:=r.node;have az:=r.par;have al:=r.s0;have am:=r.ke;have aA:=r.boost;have an:=r.h0;have ao:=r.hc;have ap:=r.tp;have aB:=r.ro;have aC:=r.one;have aq:=r.sharp;have aD:=r.sharper;have tr:=r.tr;have red:=r.red;have aE:=r.yr;have hh:=r.hh;have la:=r.large;obtain ⟨r43,r44,r45,r46,r47,dy⟩:=r.ze rfl;obtain ⟨J,W,je,we,op⟩:=loc_old r.raw rfl;simp only[Tag.route,Route.point] at op;obtain ⟨previous,Ext,old₁,old₂⟩:=pr.2 rfl;obtain ⟨pa,pc⟩:=old₁ true;obtain ⟨pb,pd⟩:=old₁ false;simp only[Tag.route,score,ufZ,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd;have pe:=old₂ (by simp[Tag.route])
 simp only[Tag.route,uey] at pe;obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace;have he:=spec.new;simp only[Tag.extra] at he;obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,⟨ng,nh,ni,nj,nk⟩,nl⟩:=he;subst zd;refine uDjm (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%4)) (rB:=((xr+uu)%4)) (rD:=((R-T+xr+uu)%4)) (rE:=((xr)%4)) (rF:=((yr)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 .clear*-;omega
 .clear*-an;omega
 .clear*-;omega
 .clear*-af;omega
 .clear*-ex nc;omega
 .clear*-eu ex ey ez je na nb nc nd ne nf op we;omega
 .clear*-ae;omega
 .clear*-ez;omega
 .clear*-r3;omega
 .clear*-pc;omega
 .clear*-q;omega
 .clear*-ex ey je op we;omega
 .clear*-ap;omega
 .clear*-ex;omega
 .clear*-ao;omega
 .clear*-;omega
 .clear*-eu;omega
 .clear*-na nb nc nd ne nf;omega
 .clear*-ex ey je op we;omega
 .clear*-c ah aq r43 n;omega
 .clear*-c aj r43;omega
 .clear*-ac n;omega
 .clear*-c r44 r6 t;omega
 .clear*-na nb nc nd ne nf;omega
 .clear*-eu;omega
 .clear*-pe;omega
 .clear*-na nb nc nd ne nf;omega
 .clear*-eu ex ey ez je na nb nc nd ne nf op we;omega
 .clear*-am;omega
 .clear*-;omega
 .clear*-j;omega
 .clear*-red;omega
 .clear*-q;omega
 .clear*-;omega
 .clear*-la;omega
 .clear*-na nb nc nd ne nf nl;omega
 .clear*-ex;omega
 .clear*-tz;omega
 .clear*-ey;omega
 .clear*-na nb nc nd ne nf;omega
 .clear*-ez;omega
 .clear*-r47;omega
 .clear*-na nb nc nd ne nf nl;omega
 .clear*-tu;omega
 .clear*-;omega
 .clear*-nd;omega
 .clear*-j;omega
 .clear*-ty;omega
 .clear*-x n;omega
 .clear*-;omega
 .clear*-hh;omega
 .clear*-nf;omega
 .clear*-;omega
 .clear*-al;omega
 .clear*-r9;omega
 .clear*-x ac n r9;omega
 .clear*-;omega
 .clear*-j c ae ak r43 r44 t;omega
 .clear*-na nb nc nd ne nf;omega
 .clear*-tx;omega
 .clear*-x ai n r9;omega
 .clear*-ex ey je op we;omega
 .clear*-j ad p c r44 q r6 t;omega
 .clear*-pa;omega
 .clear*-;omega
 .clear*-pb;omega
 .clear*-ex ey je na nb nc nd ne nf op we;omega
 .clear*-p c;omega
 .clear*-previous;omega
 .clear*-;omega
 .simp only[ue7] at aa;linarith only[aa]
 .simp only[grade] at ab;linarith only[ab]
 .clear*-ey;omega
 .clear*-j ad p c r44 q r6 t;omega
 .clear*-;omega
 .clear*-na nb nc nd ne nf;omega
 .clear*-r3;omega
 .clear*-pd;omega
 .clear*-na nb nc nd ne nf;omega
 .clear*-na nb nc nd ne nf;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-ex ey je na nb nc nd ne nf op we;omega
 .clear*-eu ex ey ez je na nb nc nd ne nf op we;omega
 .clear*-;omega
 .clear*-ex ey je op we;omega
 .clear*-na nb nc nd ne nf;omega
 .clear*-na nb nc nd ne nf;omega
 .clear*-ex ey je na nb nc nd ne nf op we;omega
 .clear*-;omega
 .clear*-p c;omega
 .clear*-ex ey je na nb nc nd ne nf op we;omega
 .clear*-r45;omega
 .clear*-na nb nc nd ne nf nh;omega
 .clear*-ex ey je na nb nc nd ne nf op we;omega
 .clear*-ex ey je na nb nc nd ne nf op we;omega
 .clear*-na nb nc nd ne nf;omega
 .clear*-ag;omega
 .clear*-ex ey je na nb nc nd ne nf op we;omega
 .clear*-ex ey je na nb nc nd ne nf op we;omega
 .clear*-ex ey je na nb nc nd ne nf op we;omega
 .clear*-ex ey je na nb nc nd ne nf op we;omega
 .clear*-eu ex ey ez je na nb nc nd ne nf op we;omega
 .clear*-ex ey je na nb nc nd ne nf op we;omega
 .clear*-eu ex ey ez je na nb nc nd ne nf op we;omega
 .clear*-j;omega
 .clear*-tw;omega
end
private lemma uDjn{k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA rB rC:ℤ}(F:0<=3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v)(J:0<=1-z)(j:0<=-2*d+o)(n:0<=15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)(c:0<=2*k-l-s+a+2*d-o-z+7*i-3*b+2*yy+v)(h:0<=i-b)(p:0<=a-z)(t:0<=-l+2*s-o):0<=2*k-l-s+a-2*z+8*i-2*b+2*yy+v:=by
 by_contra! bad
 have f:2*k-l-s+a-2*z+8*i-2*b+2*yy+v<=-1:=by clear*-bad;omega
 linarith only[F,J,j,n,c,h,p,t,f]
section
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w:ℤ}
lemma row62j(r:Cell .hb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)(j:Prior .hb k l s a d o i b yy P R H T v):
 0<=2*k-l-s+a-2*(a%2)+8*i-2*b+2*yy+v:=by
 have c:=row_j r j;have r0:=r.data.site;have q:=r.bs;have t:=r.data.leading;have r6:=r.data.middle;have r7:=r.data.factor;have r8:=r.data.wronskian;have r9:=r.data.plane;have x:=r.data.plane_upper;have aa:=r.data.determinant;have ab:=r.data.companion;have ac:=r.data.source;have n:=r.data.second_source;have ad:=r.data.denominator;have p:=r.data.second_factor;have ae:=r.data.second_wronskian;have af:=r.data.polar;have ag:=r.data.polar_lower;have ah:=r.data.leading_odd;have ai:=r.data.quartic;have aj:=r.data.fourth;have ak:=r.data.second_companion;have al:=r.data.parity37;have am:=r.g0;have an:=r.g1;have ao:=r.node;have ap:=r.par;have aq:=r.s0;have ar:=r.ke;have au:=r.boost;have av:=r.h0;have aw:=r.hc;have ax:=r.tp;have ay:=r.ro;have az:=r.one;have aA:=r.sharp;have aB:=r.sharper;have tr:=r.tr;have red:=r.red;have aC:=r.yr;have hh:=r.hh;have la:=r.large;obtain ⟨r43,r44,r45,r46,r47,dy⟩:=r.ze rfl;obtain ⟨J,W,je,we,op⟩:=loc_old r.raw rfl;simp only[Tag.route,Route.point] at op;obtain ⟨previous,Ext,old₁,old₂⟩:=j.2 rfl;obtain ⟨pa,pc⟩:=old₁ true;obtain ⟨pb,pd⟩:=old₁ false;simp only[Tag.route,score,ufZ,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd;have pe:=old₂ (by simp[Tag.route])
 simp only[Tag.route,uey] at pe;obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace;have he:=spec.new;simp only[Tag.extra] at he;obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,ng,⟨nh,ni⟩⟩:=he;subst zd;refine uDjn (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%4)) (rB:=((xr)%4)) (rC:=((yr)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 .clear*-pc;omega
 .clear*-;omega
 .clear*-n p;omega
 .clear*-previous;omega
 .simp only[grade] at c;linarith only[c]
 .clear*-q;omega
 .clear*-t;omega
 .clear*-r45;omega
end
private lemma uDjj{k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz rA rB rC rD:ℤ}(F:0<=k+3*i+T)(I:0<=-i+e)(S:0<=1+4*R-e+π₀)(y:0<=1+2*d-o)(a5:0<=a+3*i-π₀\/0<=4*i-e+4*m-π₀\/0<=2*a+2*d-3*o+2*i+2*m-π₀)(a9:0<=-2*l+4*i+3*m)(c5:0<=1-i-H)(c6:0<=z)(d6:0<=a)(d7:0<=1+2*d+i)(e3:0<=-i\/0<=-1+i)(j:0<=i-b)(f:0<= π₀+4*T+1)(f0:0<=2*o+4*g-m)(f2:0<=-2-k\/0<=k)(g9:0<=1-e)(h:0<=-a-2*d+3*o+i)(h0:0<=m)(n:0<=-e\/0<=-g/\0<=2*d-o\/0<=-1+g/\0<=-1-2*d+o)(q:0<=-b\/0<=a-1\/0<=k+2*i-1)(t:0<=-b\/0<=-m\/0<=k+2*i-m-1)(x:0<=a-z-2\/0<=z-a)(p:0<=k-2*a-4*R+4*H\/0<=k+l-o+4*H-2*g)(r:0<=k+2*i-m)(v:0<=i):0<=2*k+d+z+7*i-2*b+2*T:=by
 by_contra! bad
 have c:2*k+d+z+7*i-2*b+2*T<=-1:=by clear*-bad;omega
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (bR 13 (bR 6 (bR 3 (bR 1 (lR k) (bR 2 (lR l) (lR s))) (bR 4 (lR a) (bR 5 (lR d) (lR o)))) (bR 9 (bR 7 (lR z) (bR 8 (lR i) (lR b))) (bR 11 (bR 10 (lR yy) (lR R)) (bR 12 (lR H) (lR T))))) (bR 19 (bR 16 (bR 14 (lR w) (bR 15 (lR g) (lR e))) (bR 17 (lR m) (bR 18 (lR π₀) (lR xr)))) (bR 22 (bR 20 (lR yr) (bR 21 (lR uu) (lR zz))) (bR 24 (bR 23 (lR rA) (lR rB)) (bR 25 (lR rC) (lR rD))))))
   jFGk
  (jP 19 (wE1 0xb40814d9ecfd3) (jP 20 (wE1 0xb80814d9ebfd4) (jP 18 (wCM 0x5b840a5819edfd2) (jP 19 (jP 21 (jP 10 (wVx 0x3909cd9a2e7b3c44a) (jP 18 (jD 394761 0x698060fc785c07bd5fc08a5) (jP 4 (jP 22 (wQE 0x34819071aa1f9207071eafe0cae5534) (jD 787342 0x4d2f8c6489dac3f03958f673c049f00fe8a4c)) (jP 4 (jP 20 (jP 22 (wQJ 0x690320e3520fc9038119eafe04213e5ca934) (wIX 0xd30641c6887e0c38247abf8202717df1524)) jGAkF) (jP 20 (jP 22 (wMO 0x34aa641c6a87e481c1c7abf830279e5534) (wMO 0x34e19071e07e0c387b3f8101f17df1524)) (jP 22 (wWJ 0xb961942e6c0792006033d5e30004e4ca94) (wWJ 0xb949902e6b0780454433d3e31789dc6a44))))))) (wHL 0x348041f3a0c073d5f6193)) (jP 14 (wJ 0xa01207283c826) (jP 4 (jD 930954 0x23c889c0479302399a9339f1f27984) (jP 4 (jP 20 (wRB 0x3a0620aa1ecfc24244) jGAkF) (jP 20 (wDo 0x3cc6079b9a939ebf824a44) (wVy 0xe4980e6cd133d7e54c84)))))))))
  (_zz4 (_zz6 F I S y a5 a9) (_zz7 c5 c6 d6 d7 e3 j f) (_zz7 f0 f2 g9 h h0 n q) (_zz7 t x p r v bad c))
  (by decide +kernel)
section
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w:ℤ}
lemma row62c(r:Cell .qa o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)(pr:Prior .qa k l s a d o i b yy P R H T v):
 0<=2*k+d+(a%2)+7*i-2*b+2*T:=by
 have c:=r.data.site;have t:=r.bs;have n:=r.data.leading;have r6:=r.data.middle;have p:=r.data.factor;have x:=r.data.wronskian;have q:=r.data.plane;have aa:=r.data.plane_upper;have ad:=r.data.determinant;have ae:=r.data.companion;have af:=r.data.source;have ab:=r.data.second_source;have ao:=r.data.denominator;have j:=r.data.second_factor;have ap:=r.data.second_wronskian;have aq:=r.data.polar;have ar:=r.data.polar_lower;have au:=r.data.leading_odd;have ag:=r.data.quartic;have ah:=r.data.fourth;have av:=r.data.second_companion;have aw:=r.data.parity37;have ai:=r.g0;have ax:=r.g1;have aj:=r.node;have ay:=r.par;have az:=r.s0;have ak:=r.ke;have ac:=r.boost;have aA:=r.h0;have al:=r.hc;have am:=r.tp;have an:=r.ro;have aB:=r.one;have aC:=r.sharp;have aD:=r.sharper;have tr:=r.tr;have red:=r.red;have aE:=r.yr;have hh:=r.hh;have la:=r.large;obtain ⟨r43,r44,r45,r46,r47,dy⟩:=r.ze rfl;obtain ⟨J,W,je,we,op⟩:=loc_old r.raw rfl;simp only[Tag.route,Route.point] at op;obtain ⟨previous,Ext,old₁,old₂⟩:=pr.2 rfl;obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace;have he:=spec.new;simp only[Tag.extra] at he;obtain ⟨na,nb,⟨nc,nd,ne,nf,ng⟩⟩:=he;subst zd;refine uDjj (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%2)) (rB:=((xr+uu)%2)) (rC:=((xr)%2)) (rD:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 .clear*-am;omega
 .clear*-c;omega
 .clear*-an;omega
 .clear*-ab j;omega
 .clear*-j ag r44 p;omega
 .clear*-aa ae x q;omega
 .clear*-al;omega
 .clear*-;omega
 .clear*-n;omega
 .clear*-c af ab j r44 n r6 p;omega
 .clear*-;omega
 .clear*-t;omega
 .clear*-ah;omega
 .clear*-aa x;omega
 .clear*-ak;omega
 .clear*-c;omega
 .clear*-j r44 r6 p;omega
 .clear*-q;omega
 .clear*-c j ai aj r43 r44 p;omega
 .clear*-ac q t c n;omega
 .clear*-ac q t c n;omega
 .clear*-;omega
 .clear*-x tr;omega
 .clear*-ad;omega
 .clear*-c;omega
end
section
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w:ℤ}
lemma row62q(r:Cell .nq o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)(pr:Prior .nq k l s a d o i b yy P R H T v):
 0<=12*k-4*l-10*s+a+4*d-(a%2)+49*i-8*b+4*P-2*R+T+2*w:=by
 have aa:=row_q r pr;have n:=r.data.site;have r3:=r.bs;have r5:=r.data.leading;have r6:=r.data.middle;have x:=r.data.factor;have j:=r.data.wronskian;have q:=r.data.plane;have t:=r.data.plane_upper;have al:=r.data.determinant;have ab:=r.data.companion;have ac:=r.data.source;have ad:=r.data.second_source;have am:=r.data.denominator;have c:=r.data.second_factor;have ae:=r.data.second_wronskian;have an:=r.data.polar;have ao:=r.data.polar_lower;have az:=r.data.leading_odd;have ap:=r.data.quartic;have aq:=r.data.fourth;have af:=r.data.second_companion;have aA:=r.data.parity37;have ag:=r.g0;have ah:=r.g1;have ai:=r.node;have aj:=r.par;have aB:=r.s0;have p:=r.ke;have aC:=r.boost;have aD:=r.h0;have ar:=r.hc;have au:=r.tp;have av:=r.ro;have aE:=r.one;have aw:=r.sharp;have ax:=r.sharper;have tr:=r.tr;have red:=r.red;have ay:=r.yr;have hh:=r.hh;have la:=r.large;obtain ⟨r43,r44,r45,r46⟩:=r.nz rfl;have ak:=pr.1 rfl;obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace;have he:=spec.new;simp only[Tag.extra] at he;obtain ⟨na,nb,⟨nc,nd,ne,nf,ng⟩⟩:=he;refine uDjq (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (y:=y) (g₁:=g₁) (zd:=zd) (P:=P) (rA:=((xr+uu)%2)) (rB:=((xr)%2)) (rC:=((-yy+g)%2)) (rD:=((yr)%2)) (rE:=((-yy+g+xr+yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 .clear*-r6 x;omega
 .clear*-c aj r45;omega
 .clear*-n c ah ai;omega
 .clear*-tw;omega
 .clear*-c ae ax;omega
 .clear*-ez;omega
 .clear*-r3;omega
 .clear*-n;omega
 .clear*-ay;omega
 .clear*-ac;omega
 .clear*-p;omega
 .clear*-ab j;omega
 .clear*-c aj;omega
 .clear*-n;omega
 .clear*-;omega
 .clear*-nb;omega
 .clear*-c af;omega
 .clear*-na p;omega
 .clear*-;omega
 .clear*-ex r45;omega
 .clear*-an j;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-ak;omega
 .clear*-;omega
 .clear*-am;omega
 .clear*-j tr;omega
 .clear*-ah;omega
 .clear*-ex;omega
 .clear*-ap r6 x q;omega
 .clear*-t j;omega
 .clear*-r46 x j;omega
 .clear*-ex;omega
 .clear*-r5;omega
 .clear*-eu;omega
 .clear*-aq;omega
 .clear*-ty;omega
 .clear*-c af;omega
 .clear*-c ae aw j;omega
 .clear*-t ao j q;omega
 .clear*-n;omega
 .clear*-ar;omega
 .clear*-nb;omega
 .clear*-;omega
 .clear*-ag;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-av;omega
 .clear*-hh;omega
 .clear*-;omega
 .clear*-r5;omega
 .clear*-q;omega
 .clear*-;omega
 .clear*-ad c;omega
 .clear*-;omega
 .clear*-r45;omega
 .clear*-;omega
 .clear*-;omega
 .simp only[grade] at aa;linarith only[aa]
 .clear*-al;omega
 .clear*-;omega
 .clear*-ac;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-p;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-na p;omega
 .clear*-eu ex na;omega
 .clear*-ey;omega
 .clear*-ad c;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-r43;omega
 .clear*-;omega
 .clear*-au;omega
 .clear*-t ab j q;omega
 .clear*-;omega
 .clear*-n c ag ai;omega
 .clear*-r45;omega
 .clear*-nd;omega
 .clear*-r45;omega
 .clear*-r44;omega
end
section
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w:ℤ}
lemma row62r(r:Cell .nr o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)(pr:Prior .nr k l s a d o i b yy P R H T v):
 0<=83*k-15*l-93*s+22*a+27*d+13*o-22*(a%2)+299*i-48*b+48*yy+5*P-8*R+T+24*v:=by
 have ab:=row_r r pr;have aa:=uAD4 r pr;have c:=r.data.site;have q:=r.bs;have r5:=r.data.leading;have r6:=r.data.middle;have r7:=r.data.factor;have j:=r.data.wronskian;have p:=r.data.plane;have t:=r.data.plane_upper;have x:=r.data.determinant;have ad:=r.data.companion;have ae:=r.data.source;have af:=r.data.second_source;have an:=r.data.denominator;have n:=r.data.second_factor;have ag:=r.data.second_wronskian;have ao:=r.data.polar;have ap:=r.data.polar_lower;have aE:=r.data.leading_odd;have aq:=r.data.quartic;have ar:=r.data.fourth;have au:=r.data.second_companion;have aF:=r.data.parity37;have ah:=r.g0;have ai:=r.g1;have aj:=r.node;have aG:=r.par;have av:=r.s0;have ak:=r.ke;have al:=r.boost;have aw:=r.h0;have ax:=r.hc;have ay:=r.tp;have az:=r.ro;have aA:=r.one;have aB:=r.sharp;have aC:=r.sharper;have tr:=r.tr;have red:=r.red;have aD:=r.yr;have hh:=r.hh;have la:=r.large;obtain ⟨r43,r44,r45,r46⟩:=r.nz rfl;have am:=pr.1 rfl;obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace;have ac:=spec.quo rfl;have he:=spec.new;simp only[Tag.extra] at he;obtain ⟨na,nb,⟨nc,nd⟩⟩:=he;refine uDjr (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (y:=y) (g₁:=g₁) (zd:=zd) (P:=P) (rA:=((-yy+g)%2)) (rB:=((xr)%2)) (rC:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 .clear*-n ag aC;omega
 .clear*-ey;omega
 .clear*-tw;omega
 .clear*-c n ai aj;omega
 .clear*-am;omega
 .clear*-c q al;omega
 .clear*-eu;omega
 .clear*-nc;omega
 .clear*-ar;omega
 .clear*-c;omega
 .clear*-;omega
 .clear*-x;omega
 .clear*-c n ah aj;omega
 .clear*-c;omega
 .clear*-ad j;omega
 .clear*-ax;omega
 .clear*-r44;omega
 .clear*-r5;omega
 .clear*-an;omega
 .clear*-tu;omega
 .clear*-t ad j p;omega
 .clear*-aw;omega
 .clear*-c x q aA p;omega
 .clear*-x p;omega
 .clear*-eu;omega
 .clear*-t j;omega
 .clear*-ai;omega
 .clear*-r6 r7;omega
 .clear*-ey;omega
 .clear*-ah;omega
 .clear*-n ag aB j;omega
 .clear*-ex;omega
 .clear*-t ap j p;omega
 .clear*-ae;omega
 .clear*-n au;omega
 .clear*-nd;omega
 .clear*-c q al r5;omega
 .clear*-;omega
 .clear*-red;omega
 .clear*-ty;omega
 .clear*-r46 r7 j;omega
 .clear*-tz;omega
 .clear*-ex;omega
 .clear*-ez;omega
 .clear*-nc;omega
 .clear*-c;omega
 .clear*-;omega
 .clear*-ac;omega
 .clear*-p;omega
 .clear*-r45;omega
 .clear*-aq r6 r7 p;omega
 .clear*-;omega
 .clear*-hh;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-af n;omega
 .clear*-;omega
 .clear*-ak;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-ae;omega
 .clear*-nb;omega
 .clear*-;omega
 .clear*-ak;omega
 .clear*-;omega
 .clear*-tv;omega
 .clear*-eu ex na nb;omega
 .simp only[ue7] at aa;linarith only[aa]
 .simp only[grade] at ab;linarith only[ab]
 .clear*-q;omega
 .clear*-nd;omega
 .clear*-;omega
 .clear*-eu ex na nb;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-r5;omega
 .clear*-;omega
 .clear*-q;omega
 .clear*-;omega
 .clear*-ex;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-j tr;omega
 .clear*-eu ex nb;omega
 .clear*-ex;omega
 .clear*-aD;omega
 .clear*-eu ex na nb;omega
 .clear*-tx;omega
 .clear*-ex;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-ay;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-ac;omega
 .clear*-eu ex na nb;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-ez;omega
 .clear*-eu ex nb;omega
 .clear*-na nb r45;omega
 .clear*-r45;omega
 .clear*-av;omega
 .clear*-az;omega
 .clear*-;omega
 .clear*-eu ex na nb;omega
 .clear*-ao j;omega
 .clear*-af n;omega
 .clear*-r43;omega
end
