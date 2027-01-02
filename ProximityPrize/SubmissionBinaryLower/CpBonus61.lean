import ProximityPrize.SubmissionBinaryLower.BonusArithmeticG61
import ProximityPrize.SubmissionBinaryLower.CpTotal60
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.KV
section
set_option maxRecDepth 9200
set_option maxHeartbeats 1800000
def ue7(c:Tag)(k l s a d o z i b yy P R H T v w:ℤ):ℤ:=match c with
 | .eb=>253*k-254*s+260*a-180*d+234*o+180*z+660*i-240*b+50*yy-100*H+100*v
 | .ha=>46*k-28*l-20*s+20*a+40*d-20*o-8*z+148*i+74*yy-8*R+16*H+37*v+16*w
 | .nr=>4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy)
 | _=>grade c k l s a d o z i b yy P R H T v w
end
section
set_option maxRecDepth 9200
set_option maxHeartbeats 1800000
open O5
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w:ℤ}
lemma hDk(r:Cell .eb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)
  (pr:aaj .eb k l s a d o i b yy P R H T v):
  0<=ue7 .eb k l s a d o (a%2) i b yy P R H T v w:=by
 have n:=r.data.site;have r3:=r.bs;have C:=r.data.leading;have r6:=r.data.middle
 have D:=r.data.factor;have t:=r.data.wronskian;have r9:=r.data.plane;have p:=r.data.plane_upper
 have I:=r.data.determinant;have u:=r.data.OU;have x:=r.data.source;have j:=r.data.second_source
 have M:=r.data.denominator;have c:=r.data.second_factor;have A:=r.data.second_wronskian;have N:=r.data.polar
 have O:=r.data.polar_lower;have S:=r.data.quartic;have U:=r.data.GW;have V:=r.data.second_companion
 have B:=r.g0;have F:=r.node;have wa:=r.s0;have wi:=r.ke
 have wb:=r.lI;have wc:=r.h0;have wd:=r.hc;have wf:=r.tp
 have wj:=r.ro;have wk:=r.one;have wg:=r.sharp;have wh:=r.sharper
 have red:=r.red;have wl:=r.yr;have hh:=r.hh;have q:=r.large
 obtain⟨r43,r44,r45,r46,r47,dy⟩:=r.ze rfl
 obtain⟨J,W,je,we,op⟩:=ahE r.raw rfl
 simp only[Tag.FL,VG.DJ] at op
 obtain⟨previous,Ext,old₁,old₂⟩:=pr.2 rfl
 obtain⟨pa,pc⟩:=old₁ true
 obtain⟨pb,pd⟩:=old₁ false
 simp only[Tag.FL,score,ufZ,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 have pe:=old₂ (by simp[Tag.FL])
 simp only[Tag.FL,uey] at pe
 obtain⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain⟨⟨na,nb,nc,nd,ne,nf⟩,ng,nh,ni⟩:=he
 subst zd
 change 0<=253*k-254*s+260*a-180*d+234*o+180*(a%2)+660*i-240*b+50*yy-100*H+100*v
 refine m0P (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear*-n;omega
 ·clear*-n;omega
 ·clear*-wc;omega
 ·clear*-wd;omega
 ·clear*-hh;omega
 ·clear*-C;omega
 ·clear*-C;omega
 ·clear*-r9;omega
 ·clear*-p t;omega
 ·clear*-I;omega
 ·clear*-j c;omega
 ·clear*-j c;omega
 ·clear*-c r44 r6 D;omega
 ·clear*-B;omega
 ·clear*-wa;omega
 ·clear*-M;omega
 ·clear*-red;omega
 ·clear*-r45;omega
 ·clear*-r47;omega
 ·clear*-n x j c r44 C r6 D;omega
 ·clear*-n x j c r44 C r6 D;omega
 ·clear*-wf;omega
 ·clear*-U;omega
 ·clear*-c S r44 D;omega
 ·clear*-u t;omega
 ·clear*-p u t r9;omega
 ·clear*-p O t r9;omega
 ·clear*-N t;omega
 ·clear*-n c B F r43 r44 D;omega
 ·clear*-c V r43;omega
 ·clear*-c A wg r43 t;omega
 ·clear*-c A wh r43;omega
 ·clear*-ex;omega
 ·clear*-ex;omega
 ·clear*-ey;omega
 ·clear*-eu;omega
 ·clear*-ez;omega
 ·clear*-tz;omega
 ·clear*-tv;omega
 ·clear*-ex ey je op we;omega
 ·clear*-previous;omega
 ·clear*-pc;omega
 ·clear*-pd;omega
 ·clear*-pe;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-ex ey je op we;omega
 ·clear*-;omega
 ·clear*-ex ey je na nb nc nd ne nf ng nh op we;omega
 ·clear*-ex ey je na nb nc nd ne nf ng nh op we;omega
 ·clear*-ex ey je na nb nc nd ne nf ng nh op we;omega
 ·clear*-ex ey je na nb nc nd ne nf ng nh op we;omega
 ·clear*-ex ey je na nb nc nd ne nf ng nh op we;omega
 ·clear*-ex ey je na nb nc nd ne nf ng nh op we;omega
 ·clear*-;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-ex ey je na nb nc nd ne nf ng nh op we;omega
 ·clear*-ex ey je na nb nc nd ne nf ng nh op we;omega
 ·clear*-ex ey je na nb nc nd ne nf ng nh op we;omega
 ·clear*-ex ey je na nb nc nd ne nf ng nh op we;omega
 ·clear*-;omega
 ·clear*-r3;omega
 ·clear*-n;omega
 ·clear*-;omega
 ·clear*-n r3 wb C;omega
 ·clear*-q;obtain h|h:=le_total (yy+R) (g+T);{left;rw[min_eq_left h] at q;omega};{right;rw[min_eq_right h] at q;omega}
 ·clear*-q;obtain h|h:=le_total (yy+R) (g+T);{left;omega};{rw[min_eq_right h] at q;rcases q.2 with h'|h';{left;omega};{right;omega}}
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
lemma u2t(r:Cell .nr o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)
    (pr:aaj .nr k l s a d o i b yy P R H T v):
    0<=ue7 .nr k l s a d o (a%2) i b yy P R H T v w:=by
  by_cases F:b=0
  · have h:=bCc r pr
    simp only[grade,ue7] at h ⊢
    omega
  have p:=r.data.site;have O:=r.bs;have U:=r.h0;have wh:=r.hc
  have B:b=1:=by clear*-p O F;omega
  have q:i=1:=by clear*-p O B;omega
  have wa:e=1:=by clear*-p q;omega
  have W:H=0:=by clear*-U wh q;omega
  have r5:=r.data.leading;have r6:=r.data.middle;have r7:=r.data.factor;have V:=r.data.wronskian
  have A:=r.data.plane;have t:=r.data.plane_upper;have u:=r.data.determinant;have wb:=r.data.OU
  have C:=r.data.source;have D:=r.data.second_source;have wc:=r.data.denominator;have c:=r.data.second_factor
  have I:=r.data.second_wronskian;have wo:=r.data.polar;have wd:=r.data.polar_lower;have we:=r.data.quartic
  have wf:=r.data.GW;have wg:=r.data.second_companion;have wp:=r.data.parity37;have J:=r.g0
  have M:=r.g1;have N:=r.node;have wq:=r.par;have wr:=r.s0
  have x:=r.ke;have S:=r.lI;have wi:=r.tp;have wj:=r.ro
  have wk:=r.one;have wl:=r.sharp;have wm:=r.sharper;have tr:=r.tr
  have red:=r.red;have wn:=r.yr;have hh:=r.hh
  obtain⟨r43,r44,r45,r46⟩:=r.nz rfl
  have n:=pr.1 rfl
  obtain⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
  have j:=spec.quo rfl;have he:=spec.new
  simp only[Tag.extra] at he
  obtain⟨na,nb,⟨nc,nd⟩⟩:=he
  change 0<=4*k-l-5*s+a+d+2*o-(a%2)+16*i-4*b+P-R+2*(v+2*yy)
  refine m0R (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (zz:=zz) (y:=y) (g₁:=g₁) (zd:=zd) (P:=P) (rA:=((-yy+g)%2)) (rB:=((xr)%2)) (rC:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear*-p;omega
  ·clear*-U;omega
  ·clear*-r5;omega
  ·clear*-r5;omega
  ·clear*-;omega
  ·clear*-;omega
  ·clear*-A;omega
  ·clear*-t V;omega
  ·clear*-u;omega
  ·clear*-u A;omega
  ·clear*-D c;omega
  ·clear*-D c;omega
  ·clear*-C;omega
  ·clear*-C;omega
  ·clear*-M;omega
  ·clear*-r6 r7;omega
  ·clear*-J;omega
  ·clear*-wc;omega
  ·clear*-wn;omega
  ·clear*-r43;omega
  ·clear*-r44;omega
  ·clear*-r46 r7 V;omega
  ·clear*-wi;omega
  ·clear*-wj;omega
  ·clear*-wf;omega
  ·clear*-we r6 r7 A;omega
  ·clear*-t wb V A;omega
  ·clear*-t wd V A;omega
  ·clear*-p c J N;omega
  ·clear*-p c M N;omega
  ·clear*-p O S r5;omega
  ·clear*-p O S;omega
  ·clear*-p u O wk A;omega
  ·clear*-c wg;omega
  ·clear*-c I wl V;omega
  ·clear*-c I wm;omega
  ·clear*-ex;omega
  ·clear*-ex;omega
  ·clear*-ey;omega
  ·clear*-ey;omega
  ·clear*-ez;omega
  ·clear*-ty;omega
  ·clear*-j;omega
  ·clear*-nc;omega
  ·clear*-nd;omega
  ·clear*-n;omega
  ·clear*-;omega
  ·clear*-j;omega
  ·clear*-;omega
  ·clear*-nc;omega
  ·clear*-;omega
  ·clear*-nd;omega
  ·clear*-;omega
  ·clear*-;omega
  ·clear*-eu ex na nb;omega
  ·clear*-;omega
  ·clear*-x;omega
  ·clear*-x;omega
  ·clear*-;omega
  ·clear*-;omega
  ·clear*-na;omega
  ·clear*-;omega
  ·clear*-x;omega
  ·exact B
  ·exact q
  ·exact wa
  ·exact W
lemma hCw(r:Cell .ha o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)
  (pr:aaj .ha k l s a d o i b yy P R H T v):
  0<=ue7 .ha k l s a d o (a%2) i b yy P R H T v w:=by
 have p:=r.data.site;have r3:=r.bs;have C:=r.data.leading;have r6:=r.data.middle
 have D:=r.data.factor;have B:=r.data.wronskian;have r9:=r.data.plane;have n:=r.data.plane_upper
 have I:=r.data.determinant;have q:=r.data.OU;have t:=r.data.source;have j:=r.data.second_source
 have M:=r.data.denominator;have c:=r.data.second_factor;have u:=r.data.second_wronskian;have wc:=r.data.polar
 have N:=r.data.polar_lower;have wd:=r.data.quartic;have wf:=r.data.GW;have wg:=r.data.second_companion
 have wh:=r.data.parity37;have x:=r.g0;have O:=r.node;have wi:=r.par
 have S:=r.s0;have A:=r.ke;have U:=r.h0;have V:=r.hc
 have F:=r.tp;have wj:=r.ro;have wa:=r.sharp;have wb:=r.sharper
 have tr:=r.tr;have red:=r.red;have wk:=r.yr;have hh:=r.hh
 have la:=r.large
 obtain⟨r43,r44,r45,r46,r47,dy⟩:=r.ze rfl
 obtain⟨J,W,je,we,op⟩:=ahE r.raw rfl
 simp only[Tag.FL,VG.DJ] at op
 obtain⟨previous,Ext,old₁,old₂⟩:=pr.2 rfl
 obtain⟨pa,pc⟩:=old₁ true
 obtain⟨pb,pd⟩:=old₁ false
 simp only[Tag.FL,score,ufZ,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 have pe:=old₂ (by simp[Tag.FL])
 simp only[Tag.FL,uey] at pe
 obtain⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain⟨⟨na,nb,nc,nd,ne,nf⟩,⟨ng,nh,ni,nj,nk⟩,nl⟩:=he
 subst zd
 change 0<=46*k-28*l-20*s+20*a+40*d-20*o-8*(a%2)+148*i+74*yy-8*R+16*H+37*v+16*w
 refine m0Q (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%4)) (rB:=((xr+uu)%4)) (rE:=((xr)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear*-p;omega
 ·clear*-r3;omega
 ·clear*-p;omega
 ·clear*-p;omega
 ·clear*-U;omega
 ·clear*-V;omega
 ·clear*-hh;omega
 ·clear*-C;omega
 ·clear*-C;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-r9;omega
 ·clear*-n B;omega
 ·clear*-I;omega
 ·clear*-j c;omega
 ·clear*-j c;omega
 ·clear*-c r44 r6 D;omega
 ·clear*-x;omega
 ·clear*-S;omega
 ·clear*-M;omega
 ·clear*-red;omega
 ·clear*-r45;omega
 ·clear*-r47;omega
 ·clear*-p t j c r44 C r6 D;omega
 ·clear*-p t j c r44 C r6 D;omega
 ·clear*-F;omega
 ·clear*-q B;omega
 ·clear*-n q B r9;omega
 ·clear*-n N B r9;omega
 ·clear*-p c x O r43 r44 D;omega
 ·clear*-c u wa r43 B;omega
 ·clear*-c u wb r43;omega
 ·clear*-ex;omega
 ·clear*-ex;omega
 ·clear*-ey;omega
 ·clear*-ey;omega
 ·clear*-eu;omega
 ·clear*-eu;omega
 ·clear*-ez;omega
 ·clear*-ez;omega
 ·clear*-tx;omega
 ·clear*-ty;omega
 ·clear*-tz;omega
 ·clear*-tu;omega
 ·clear*-tw;omega
 ·clear*-ex ey je op we;omega
 ·clear*-na nb nc nd ne nf nl;omega
 ·clear*-previous;omega
 ·clear*-pa;omega
 ·clear*-pc;omega
 ·clear*-pd;omega
 ·clear*-pe;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-ex ey je op we;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf nl;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf nh;omega
 ·clear*-nd;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-A;omega
 ·clear*-eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear*-;omega
 ·clear*-eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear*-;omega
 ·clear*-ex ey je op we;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-ex ey je op we;omega
 ·clear*-;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-A;omega
 ·clear*-eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-;omega
 ·clear*-eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear*-eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear*-nd;omega
 ·clear*-;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-;omega
 ·clear*-eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
lemma dg4{c:Tag}(r:Cell c o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)
  (p:aaj c k l s a d o i b yy P R H T v):
  0<=ue7 c k l s a d o (a%2) i b yy P R H T v w:=by
 cases c with
 | eb=>exact hDk r p
 | ha=>exact hCw r p
 | nr=>exact u2t r p
 | _=>exact charge r p
end
section
open scoped Classical BigOperators
open Polynomial ubl lY Fl Hv O5
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 1800000
set_option maxRecDepth 6400
lemma lV3{F:Type}(c:Tag)(set:Finset F)(k l s a d o z i b yy P R H T v w:F->ℤ):
  (∑ x∈set,ue7 c (k x) (l x) (s x) (a x) (d x) (o x) (z x) (i x) (b x) (yy x) (P x) (R x) (H x) (T x) (v x) (w x))=
  ue7 c (∑ x∈set,k x) (∑ x∈set,l x) (∑ x∈set,s x) (∑ x∈set,a x) (∑ x∈set,d x) (∑ x∈set,o x) (∑ x∈set,z x)
   (∑ x∈set,i x) (∑ x∈set,b x) (∑ x∈set,yy x) (∑ x∈set,P x) (∑ x∈set,R x) (∑ x∈set,H x) (∑ x∈set,T x)
   (∑ x∈set,v x) (∑ x∈set,w x):=by
 cases c<;>simp only[ue7,grade,Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum]
lemma lV2(c:Tag)(k l s a d o z i b yy P R H T v w j e f:ℤ)
  (r:0<=ue7 c k l s a d o z i b yy P R H T v w)(g:i<=j)(h:v<=e)(m:w<=f):
  0<=ue7 c k l s a d o z j b yy P R H T e f:=by
 cases c<;>simp only[ue7,grade] at *<;>omega
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
attribute [local irreducible] jF
private lemma hxN(p:K[X])(a:p≠0):ji p≠0:=
 fun z=>a ((IsFractionRing.injective K[X] E) (by simpa [ji] using z))
private noncomputable def uoa (u:G):Finset L:=
 (ratModel u).num.roots.toFinset∪(ratModel u).denom.roots.toFinset
private lemma u3F(u:E)(a:u≠0)(s:Finset L)(h:uoa (ext u)⊆s):
  (∑ x∈s,ord x (ext u))=jO u:=by
 rw[ujp _ _ (Finset.subset_union_left.trans h) (Finset.subset_union_right.trans h)]
 exact uec jK u a
lemma lqO{D:kA}{s:pX D}
    {p q:K[X]}{R T:E}(A:CQ s p q R T)
    (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
    (p0:s.P0≠0)(bn:D.gj 1≠0)(qn:q≠0)(r:K[X])
    (p2:p^2=(D.gj 2*D.gj 0).derivative)
    (q2:q^2=(D.gj 2*D.gj 1).derivative)(r2:r^2=(D.gj 1*D.gj 0).derivative)
    (Rn:R≠0)(Tn:T≠0)(Φn:A.ag5 B≠0)
    (norm:(D.f1.map ji).eval (Ec s)/ji (D.gj 2)=
     (ji jF)^3*R^4+(ji jF)^4*T^4)
    (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<537681)
    (cap: ∀ i,D.k i<=3)
    (g: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
     D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    {c:Tag}{v w:G}(j:Pass A r c v w):
    let k:=jO (PE p q r)-4*(D.n3:ℤ)
    let l:= -jO (Uy s q r)
    let f:ℤ:=A.aUw B
    let i:ℤ:=(D.n0+D.n1:ℕ)
    let a:ℤ:=(D.gj 2).natDegree
    let d:=jO B.next
    let o:=jO A.lU.next
    let b:ℤ:=D.n1
    let z:ℤ:=(sY.denominator (D.gj 2)).natDegree
    let y:ℤ:=A.lU.den.natDegree
    0<=ue7 c k l f a d o z i b y (jO A.P) (jO R) D.n3 (jO T)
     (c.FL.cap ((CQ.aea D s-2097152)/2+2*jO T) (height A) (jO R))
     (c.limit (CQ.aea D s) (distance A) (height A)):=by
  let k:=PE p q r
  let u:=Uy s q r
  let a:=ji (D.gj 2)
  let Φ:=ext (A.ag5 B)
  let we:=(ratModel Φ).denom.roots.toFinset
  let F:=uoa (ext k)∪uoa (ext u)
  let wa:=uoa (ext B.next)∪(uoa (ext A.P)∪uoa (ext a))
  let U:=((D.gj 2).map jK).roots.toFinset
  let N:=(we∪uil D)∪((ui8 D∪U)∪uoa (ext A.lU.next))
  let den:=ji A.lU.den
  let O:=uoa (ext den)∪(uoa v∪((uoa (ext R)∪uoa (ext T))∪uoa w))
  let set:=(F∪wa)∪(N∪O)
  have ck:uoa (ext k)⊆set:=
   Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  have cu:uoa (ext u)⊆set:=
   Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  have cf:uoa (ext B.next)⊆set:=
   Finset.subset_union_left.trans (Finset.subset_union_right.trans Finset.subset_union_left)
  have cp:uoa (ext A.P)⊆set:=Finset.subset_union_left.trans
   (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_left))
  have ca:uoa (ext a)⊆set:=Finset.subset_union_right.trans
   (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_left))
  have n:N⊆set:=Finset.subset_union_left.trans Finset.subset_union_right;have t:O⊆set:=Finset.subset_union_right.trans Finset.subset_union_right;have cd:uoa (ext den)⊆set:=Finset.subset_union_left.trans t;have cv:uoa v⊆set:=Finset.subset_union_left.trans (Finset.subset_union_right.trans t)
  have wb:uoa (ext R)∪uoa (ext T)⊆set:=
   Finset.subset_union_left.trans (Finset.subset_union_right.trans (Finset.subset_union_right.trans t))
  have cw:uoa w⊆set:=
   Finset.subset_union_right.trans (Finset.subset_union_right.trans (Finset.subset_union_right.trans t))
  have cr:uoa (ext R)⊆set:=Finset.subset_union_left.trans wb;have wg:=u3F T Tn set (Finset.subset_union_right.trans wb);have rs:=u3F R Rn set cr;have ct:we⊆set:=Finset.subset_union_left.trans (Finset.subset_union_left.trans n)
  have cc:uil D⊆set:=Finset.subset_union_right.trans (Finset.subset_union_left.trans n);have co:ui8 D∪U⊆set:=Finset.subset_union_left.trans (Finset.subset_union_right.trans n);have cl:uoa (ext A.lU.next)⊆set:=Finset.subset_union_right.trans (Finset.subset_union_right.trans n);have ks:=u3F k (ukF s p q r p2 q2 r2) set ck
  have us:=u3F u (ukT s p0 q r q2 r2) set cu;have fs:=u3F B.next B.next_ne set cf;have ts:=uxK Φ set ct;have I:=uo9 D cap set cc
  have W:=umP D set;have H:=u3F a (hxN _ D.GV) set ca
  have V:(∑ x∈set,ord x (ext a))=((D.gj 2).natDegree:ℤ):=by
   dsimp only[a] at H
   rw[spatialDegree_algebraMap] at H
   exact H
  let z:ℤ:=(sY.denominator (D.gj 2)).natDegree
  let J (x:L):=ord x (ext a)%2
  have wd:(∑ x∈set,J x)=z:=by
   have h:=unq jK (D.gj 2) D.GV set
    (Finset.subset_union_right.trans co)
   unfold z
   rw[h,Nat.cast_sum]
   apply Finset.sum_congr rfl
   intro x _
   dsimp only[J,a]
   rw[LD];omega
  let b:=TN D
  have bs:(∑ x∈set,b x)=(D.n1:ℤ):=urE D set (Finset.subset_union_left.trans co);have ls:=u3F A.lU.next A.lU.next_ne _ cl
  let f (x:L):=((-ord x Φ).toNat:ℤ)
  have zs:(∑ x∈set,f x)=((A.aUw B):ℤ):=by
   dsimp only[f]
   rw[<- Nat.cast_sum,ts]
   rfl
  have pn (x:L):f x=max 0 (-ord x Φ):=by dsimp only[f];omega
  let M (x:L):=ord x (ext k)-4*PA D x
  have vs:(∑ x∈set,M x)=jO k-4*(D.n3:ℤ):=by
   dsimp only[M]
   rw[Finset.sum_sub_distrib,<- Finset.mul_sum,ks,I]
  have ds:(∑ x∈set,ord x (ext den))=(A.lU.den.natDegree:ℤ):=by
   have h:=u3F den (hxN _ A.lU.abU) set cd
   dsimp only[den] at h
   rwa [spatialDegree_algebraMap] at h
  have dv:(∑ x∈set,ord x v)=jO v:=
   ujp v set (Finset.subset_union_left.trans cv) (Finset.subset_union_right.trans cv)
  have dw:(∑ x∈set,ord x w)=jO w:=
   ujp w set (Finset.subset_union_left.trans cw) (Finset.subset_union_right.trans cw)
  have ps:(∑ x∈set,ord x (ext A.P))=jO A.P:=by
   by_cases h:A.P=0
   ·rw[ujp _ _ (Finset.subset_union_left.trans cp) (Finset.subset_union_right.trans cp),
      h,map_zero]
    simp[jO]
   exact u3F A.P h set cp
  have wf (x:L)(_:x∈set):
    0<=ue7 c (M x) (-ord x (ext u)) (f x) (ord x (ext a)) (ord x (ext B.next))
     (ord x (ext A.lU.next)) (J x) (Fb D x) (b x) (ord x (ext den))
     (ord x (ext A.P)) (ord x (ext R)) (PA D x) (ord x (ext T)) (ord x v) (ord x w):=by
   obtain⟨e,m,π₀,rw₀⟩:=site A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap g x j
   rw[pn]
   exact dg4 rw₀ (al9 A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap g x j)
  have S:=Finset.sum_nonneg wf;have wc:=lV3 c set M (fun x=> -ord x (ext u)) f (fun x=>ord x (ext a))
     (fun x=>ord x (ext B.next)) (fun x=>ord x (ext A.lU.next)) J (Fb D) b
     (fun x=>ord x (ext den)) (fun x=>ord x (ext A.P)) (fun x=>ord x (ext R)) (PA D)
     (fun x=>ord x (ext T)) (fun x=>ord x v) (fun x=>ord x w)
  rw[wc,vs,Finset.sum_neg_distrib,us,zs,V,fs,ls,wd,bs,ds,ps,rs,I,wg,dv,dw] at S
  exact lV2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S W j.vc j.lc
