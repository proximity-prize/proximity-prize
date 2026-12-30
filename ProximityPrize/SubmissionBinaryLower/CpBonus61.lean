import ProximityPrize.SubmissionBinaryLower.BonusArithmeticG61
import ProximityPrize.SubmissionBinaryLower.CpTotal60
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
section
set_option maxRecDepth 9200
set_option maxHeartbeats 1800000
def ue7 (c:Tag)(k l s a d o z i b yy P R H T v w:ℤ):ℤ:=match c with
 | .eb=>253*k-254*s+260*a-180*d+234*o+180*z+660*i-240*b+50*yy-100*H+100*v
 | .ha=>46*k-28*l-20*s+20*a+40*d-20*o-8*z+148*i+74*yy-8*R+16*H+37*v+16*w
 | .nr=>4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy)
 | _=>grade c k l s a d o z i b yy P R H T v w
end
section
set_option maxRecDepth 9200
set_option maxHeartbeats 1800000
open ucs
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w:ℤ}
lemma uAlU (r:Cell .eb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)(pr:Prior .eb k l s a d o i b yy P R H T v):
    0 <= ue7 .eb k l s a d o (a%2) i b yy P R H T v w:=by have j:=r.data.site;have r3:=r.bs;have p:=r.data.leading;have r6:=r.data.middle;have q:=r.data.factor;have n:=r.data.wronskian;have r9:=r.data.plane;have x:=r.data.plane_upper;have ae:=r.data.determinant;have aa:=r.data.companion;have ab:=r.data.source;have t:=r.data.second_source;have af:=r.data.denominator;have c:=r.data.second_factor;have ac:=r.data.second_wronskian;have ag:=r.data.polar;have ah:=r.data.polar_lower;have ai:=r.data.quartic;have aj:=r.data.fourth;have ak:=r.data.second_companion;have ad:=r.g0;have al:=r.node;have am:=r.s0;have av:=r.ke;have an:=r.boost;have ao:=r.h0;have ap:=r.hc;have aq:=r.tp;have aw:=r.ro;have ax:=r.one;have ar:=r.sharp;have au:=r.sharper;have red:=r.red;have ay:=r.yr;have hh:=r.hh;have la:=r.large;obtain ⟨r43,r44,r45,r46,r47,dy⟩:=r.ze rfl;obtain ⟨J,W,je,we,op⟩:=loc_old r.raw rfl;simp only[Tag.route,Route.point] at op;obtain ⟨previous,Ext,old₁,old₂⟩:=pr.2 rfl;obtain ⟨pa,pc⟩:=old₁ true;obtain ⟨pb,pd⟩:=old₁ false;simp only[Tag.route,score,ufZ,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd;have pe:=old₂ (by simp[Tag.route]);simp only[Tag.route,uey] at pe;obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace;have he:=spec.new;simp only[Tag.extra] at he;obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,ng,nh,ni⟩:=he;subst zd;change 0 <= 253*k-254*s+260*a-180*d+234*o+180*(a%2)+660*i-240*b+50*yy-100*H+100*v;refine uDye (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_;{clear*-j;omega};{clear*-j;omega};{clear*-ao;omega};{clear*-ap;omega};{clear*-hh;omega};{clear*-p;omega};{clear*-p;omega};{clear*-r9;omega};{clear*-x n;omega};{clear*-ae;omega};{clear*-t c;omega};{clear*-t c;omega};{clear*-c r44 r6 q;omega};{clear*-ad;omega};{clear*-am;omega};{clear*-af;omega};{clear*-red;omega};{clear*-r45;omega};{clear*-r47;omega};{clear*-j ab t c r44 p r6 q;omega};{clear*-j ab t c r44 p r6 q;omega};{clear*-aq;omega};{clear*-aj;omega};{clear*-c ai r44 q;omega};{clear*-aa n;omega};{clear*-x aa n r9;omega};{clear*-x ah n r9;omega};{clear*-ag n;omega};{clear*-j c ad al r43 r44 q;omega};{clear*-c ak r43;omega};{clear*-c ac ar r43 n;omega};{clear*-c ac au r43;omega};{clear*-ex;omega};{clear*-ex;omega};{clear*-ey;omega};{clear*-eu;omega};{clear*-ez;omega};{clear*-tz;omega};{clear*-tv;omega};{clear*-ex ey je op we;omega};{clear*-previous;omega};{clear*-pc;omega};{clear*-pd;omega};{clear*-pe;omega};{clear*-na nb nc nd ne nf;omega};{clear*-ex ey je op we;omega};{clear*-;omega};{clear*-ex ey je na nb nc nd ne nf ng nh op we;omega};{clear*-ex ey je na nb nc nd ne nf ng nh op we;omega};{clear*-ex ey je na nb nc nd ne nf ng nh op we;omega};{clear*-ex ey je na nb nc nd ne nf ng nh op we;omega};{clear*-ex ey je na nb nc nd ne nf ng nh op we;omega};{clear*-ex ey je na nb nc nd ne nf ng nh op we;omega};{clear*-;omega};{clear*-na nb nc nd ne nf;omega};{clear*-ex ey je na nb nc nd ne nf ng nh op we;omega};{clear*-ex ey je na nb nc nd ne nf ng nh op we;omega};{clear*-ex ey je na nb nc nd ne nf ng nh op we;omega};{clear*-ex ey je na nb nc nd ne nf ng nh op we;omega};{clear*-;omega};{clear*-r3;omega};{clear*-j;omega};{clear*-;omega};{clear*-j r3 an p;omega};{clear*-la;obtain h|h:=le_total (yy+R) (g+T);{ left;rw[min_eq_left h] at la;omega };{ right;rw[min_eq_right h] at la;omega }};{clear*-la;obtain h|h:=le_total (yy+R) (g+T);{ left;omega };{ rw[min_eq_right h] at la;rcases la.2 with h'|h';{ left;omega };{ right;omega } }};{clear*-;omega};{clear*-;omega};{clear*-;omega};{clear*-;omega};{clear*-;omega};{clear*-;omega};{clear*-;omega};{clear*-;omega};{clear*-;omega};{clear*-;omega};{clear*-;omega};{clear*-;omega};{clear*-;omega};{clear*-;omega}
lemma u2t (r:Cell .nr o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)(pr:Prior .nr k l s a d o i b yy P R H T v):
    0 <= ue7 .nr k l s a d o (a%2) i b yy P R H T v w:=by
  by_cases ao:b = 0
  . have h:=row_r r pr
    simp only[grade,ue7] at h ⊢;omega
  have c:=r.data.site;have p:=r.bs;have al:=r.h0;have ay:=r.hc
  have ad:b = 1:=by clear*-c p ao;omega
  have t:i = 1:=by clear*-c p ad;omega
  have ap:e = 1:=by clear*-c t;omega
  have an:H = 0:=by clear*-al ay t;omega
  have r5:=r.data.leading;have r6:=r.data.middle;have r7:=r.data.factor;have q:=r.data.wronskian
  have n:=r.data.plane;have x:=r.data.plane_upper;have aa:=r.data.determinant;have aq:=r.data.companion
  have ae:=r.data.source;have af:=r.data.second_source;have ar:=r.data.denominator;have j:=r.data.second_factor
  have ag:=r.data.second_wronskian;have aF:=r.data.polar;have au:=r.data.polar_lower;have av:=r.data.quartic
  have aw:=r.data.fourth;have ax:=r.data.second_companion;have aG:=r.data.parity37;have ah:=r.g0
  have ai:=r.g1;have aj:=r.node;have aH:=r.par;have aI:=r.s0
  have ab:=r.ke;have ak:=r.boost;have az:=r.tp;have aA:=r.ro
  have aB:=r.one;have aC:=r.sharp;have aD:=r.sharper;have tr:=r.tr
  have red:=r.red;have aE:=r.yr;have hh:=r.hh
  obtain ⟨r43,r44,r45,r46⟩:=r.nz rfl;have am:=pr.1 rfl;obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace;have ac:=spec.quo rfl;have he:=spec.new
  simp only[Tag.extra] at he;obtain ⟨na,nb,⟨nc,nd⟩⟩:=he;change 0 <= 4*k-l-5*s+a+d+2*o-(a%2)+16*i-4*b+P-R+2*(v+2*yy);refine uDyg (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (zz:=zz) (y:=y) (g₁:=g₁) (zd:=zd) (P:=P) (rA:=((-yy+g)%2)) (rB:=((xr)%2)) (rC:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  .clear*-c;omega
  .clear*-al;omega
  .clear*-r5;omega
  .clear*-r5;omega
  .clear*-;omega
  .clear*-;omega
  .clear*-n;omega
  .clear*-x q;omega
  .clear*-aa;omega
  .clear*-aa n;omega
  .clear*-af j;omega
  .clear*-af j;omega
  .clear*-ae;omega
  .clear*-ae;omega
  .clear*-ai;omega
  .clear*-r6 r7;omega
  .clear*-ah;omega
  .clear*-ar;omega
  .clear*-aE;omega
  .clear*-r43;omega
  .clear*-r44;omega
  .clear*-r46 r7 q;omega
  .clear*-az;omega
  .clear*-aA;omega
  .clear*-aw;omega
  .clear*-av r6 r7 n;omega
  .clear*-x aq q n;omega
  .clear*-x au q n;omega
  .clear*-c j ah aj;omega
  .clear*-c j ai aj;omega
  .clear*-c p ak r5;omega
  .clear*-c p ak;omega
  .clear*-c aa p aB n;omega
  .clear*-j ax;omega
  .clear*-j ag aC q;omega
  .clear*-j ag aD;omega
  .clear*-ex;omega
  .clear*-ex;omega
  .clear*-ey;omega
  .clear*-ey;omega
  .clear*-ez;omega
  .clear*-ty;omega
  .clear*-ac;omega
  .clear*-nc;omega
  .clear*-nd;omega
  .clear*-am;omega
  .clear*-;omega
  .clear*-ac;omega
  .clear*-;omega
  .clear*-nc;omega
  .clear*-;omega
  .clear*-nd;omega
  .clear*-;omega
  .clear*-;omega
  .clear*-eu ex na nb;omega
  .clear*-;omega
  .clear*-ab;omega
  .clear*-ab;omega
  .clear*-;omega
  .clear*-;omega
  .clear*-na;omega
  .clear*-;omega
  .clear*-ab;omega
  .exact ad
  .exact t
  .exact ap
  .exact an
lemma uAHr (r:Cell .ha o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)(pr:Prior .ha k l s a d o i b yy P R H T v):
    0 <= ue7 .ha k l s a d o (a%2) i b yy P R H T v w:=by have j:=r.data.site;have r3:=r.bs;have q:=r.data.leading;have r6:=r.data.middle;have t:=r.data.factor;have n:=r.data.wronskian;have r9:=r.data.plane;have x:=r.data.plane_upper;have af:=r.data.determinant;have aa:=r.data.companion;have ab:=r.data.source;have p:=r.data.second_source;have ag:=r.data.denominator;have c:=r.data.second_factor;have ac:=r.data.second_wronskian;have ap:=r.data.polar;have ah:=r.data.polar_lower;have aq:=r.data.quartic;have ar:=r.data.fourth;have au:=r.data.second_companion;have av:=r.data.parity37;have ad:=r.g0;have ai:=r.node;have aw:=r.par;have aj:=r.s0;have ae:=r.ke;have ak:=r.h0;have al:=r.hc;have am:=r.tp;have ax:=r.ro;have an:=r.sharp;have ao:=r.sharper;have tr:=r.tr;have red:=r.red;have ay:=r.yr;have hh:=r.hh;have la:=r.large;obtain ⟨r43,r44,r45,r46,r47,dy⟩:=r.ze rfl;obtain ⟨J,W,je,we,op⟩:=loc_old r.raw rfl;simp only[Tag.route,Route.point] at op;obtain ⟨previous,Ext,old₁,old₂⟩:=pr.2 rfl;obtain ⟨pa,pc⟩:=old₁ true;obtain ⟨pb,pd⟩:=old₁ false;simp only[Tag.route,score,ufZ,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd;have pe:=old₂ (by simp[Tag.route]);simp only[Tag.route,uey] at pe;obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace;have he:=spec.new;simp only[Tag.extra] at he;obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,⟨ng,nh,ni,nj,nk⟩,nl⟩:=he;subst zd;change 0 <= 46*k-28*l-20*s+20*a+40*d-20*o-8*(a%2)+148*i+74*yy-8*R+16*H+37*v+16*w;refine uDyf (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%4)) (rB:=((xr+uu)%4)) (rE:=((xr)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_;{clear*-j;omega};{clear*-r3;omega};{clear*-j;omega};{clear*-j;omega};{clear*-ak;omega};{clear*-al;omega};{clear*-hh;omega};{clear*-q;omega};{clear*-q;omega};{clear*-;omega};{clear*-;omega};{clear*-r9;omega};{clear*-x n;omega};{clear*-af;omega};{clear*-p c;omega};{clear*-p c;omega};{clear*-c r44 r6 t;omega};{clear*-ad;omega};{clear*-aj;omega};{clear*-ag;omega};{clear*-red;omega};{clear*-r45;omega};{clear*-r47;omega};{clear*-j ab p c r44 q r6 t;omega};{clear*-j ab p c r44 q r6 t;omega};{clear*-am;omega};{clear*-aa n;omega};{clear*-x aa n r9;omega};{clear*-x ah n r9;omega};{clear*-j c ad ai r43 r44 t;omega};{clear*-c ac an r43 n;omega};{clear*-c ac ao r43;omega};{clear*-ex;omega};{clear*-ex;omega};{clear*-ey;omega};{clear*-ey;omega};{clear*-eu;omega};{clear*-eu;omega};{clear*-ez;omega};{clear*-ez;omega};{clear*-tx;omega};{clear*-ty;omega};{clear*-tz;omega};{clear*-tu;omega};{clear*-tw;omega};{clear*-ex ey je op we;omega};{clear*-na nb nc nd ne nf nl;omega};{clear*-previous;omega};{clear*-pa;omega};{clear*-pc;omega};{clear*-pd;omega};{clear*-pe;omega};{clear*-na nb nc nd ne nf;omega};{clear*-na nb nc nd ne nf;omega};{clear*-ex ey je op we;omega};{clear*-na nb nc nd ne nf;omega};{clear*-na nb nc nd ne nf;omega};{clear*-na nb nc nd ne nf nl;omega};{clear*-na nb nc nd ne nf;omega};{clear*-na nb nc nd ne nf;omega};{clear*-na nb nc nd ne nf nh;omega};{clear*-nd;omega};{clear*-ex ey je na nb nc nd ne nf op we;omega};{clear*-ae;omega};{clear*-eu ex ey ez je na nb nc nd ne nf op we;omega};{clear*-;omega};{clear*-;omega};{clear*-eu ex ey ez je na nb nc nd ne nf op we;omega};{clear*-;omega};{clear*-eu ex ey ez je na nb nc nd ne nf op we;omega};{clear*-;omega};{clear*-ex ey je op we;omega};{clear*-;omega};{clear*-;omega};{clear*-eu ex ey ez je na nb nc nd ne nf op we;omega};{clear*-na nb nc nd ne nf;omega};{clear*-ex ey je op we;omega};{clear*-;omega};{clear*-na nb nc nd ne nf;omega};{clear*-ae;omega};{clear*-eu ex ey ez je na nb nc nd ne nf op we;omega};{clear*-na nb nc nd ne nf;omega};{clear*-;omega};{clear*-;omega};{clear*-na nb nc nd ne nf;omega};{clear*-;omega};{clear*-eu ex ey ez je na nb nc nd ne nf op we;omega};{clear*-eu ex ey ez je na nb nc nd ne nf op we;omega};{clear*-na nb nc nd ne nf;omega};{clear*-eu ex ey ez je na nb nc nd ne nf op we;omega};{clear*-nd;omega};{clear*-;omega};{clear*-ex ey je na nb nc nd ne nf op we;omega};{clear*-ex ey je na nb nc nd ne nf op we;omega};{clear*-na nb nc nd ne nf;omega};{clear*-ex ey je na nb nc nd ne nf op we;omega};{clear*-;omega};{clear*-eu ex ey ez je na nb nc nd ne nf op we;omega};{clear*-ex ey je na nb nc nd ne nf op we;omega};{clear*-eu ex ey ez je na nb nc nd ne nf op we;omega};{clear*-na nb nc nd ne nf;omega};{clear*-ex ey je na nb nc nd ne nf op we;omega};{clear*-ex ey je na nb nc nd ne nf op we;omega};{clear*-ex ey je na nb nc nd ne nf op we;omega};{clear*-ex ey je na nb nc nd ne nf op we;omega};{clear*-ex ey je na nb nc nd ne nf op we;omega};{clear*-ex ey je na nb nc nd ne nf op we;omega};{clear*-ex ey je na nb nc nd ne nf op we;omega};{clear*-ex ey je na nb nc nd ne nf op we;omega};{clear*-ex ey je na nb nc nd ne nf op we;omega};{clear*-ex ey je na nb nc nd ne nf op we;omega}
lemma uAD4 {c:Tag}(r:Cell c o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)(p:Prior c k l s a d o i b yy P R H T v):
    0 <= ue7 c k l s a d o (a%2) i b yy P R H T v w:=by
  cases c with
  | eb=>exact uAlU r p
  | ha=>exact uAHr r p
  | nr=>exact u2t r p
  | _=>exact charge r p
end
section
open scoped Classical BigOperators
open Polynomial ubl ubY ucB ucP ucs
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 1800000
set_option maxRecDepth 6400
lemma uCMM {F:Type}(c:Tag)(e:Finset F)(k l s a d o z i b yy P R H T v w:F->ℤ):
    (∑ x∈e,ue7 c (k x) (l x) (s x) (a x) (d x) (o x) (z x) (i x) (b x) (yy x) (P x) (R x) (H x) (T x) (v x) (w x))=
    ue7 c (∑ x∈e,k x) (∑ x∈e,l x) (∑ x∈e,s x) (∑ x∈e,a x) (∑ x∈e,d x) (∑ x∈e,o x) (∑ x∈e,z x)
     (∑ x∈e,i x) (∑ x∈e,b x) (∑ x∈e,yy x) (∑ x∈e,P x) (∑ x∈e,R x) (∑ x∈e,H x) (∑ x∈e,T x)
     (∑ x∈e,v x) (∑ x∈e,w x):=by
  cases c<;>simp only[ue7,grade,Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum]
lemma uCML (c:Tag)(k l s a d o z i b yy P R H T v w j e f:ℤ)(r:0<=ue7 c k l s a d o z i b yy P R H T v w)(g:i<=j)(h:v<=e)(m:w<=f):
    0<=ue7 c k l s a d o z j b yy P R H T e f:=by
  cases c<;>simp only[ue7,grade] at *<;>omega
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
attribute [local irreducible] Ndom
private lemma nz61 (p:K[X])(a:p≠0):planeMap p≠0:=
  fun z=> a ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
private noncomputable def uoa (u:G):Finset L:=
  (ratModel u).num.roots.toFinset∪(ratModel u).denom.roots.toFinset
private lemma u3F (u:E)(un:u≠0)(s:Finset L)(h:uoa (ext u)⊆s):
    (∑ x∈s,ord x (ext u))=spatialDegree u:=by rw[ujp _ _ (Finset.subset_union_left.trans h) (Finset.subset_union_right.trans h)];exact uec jK u un
lemma uBgK {D:ubN} {s:ubh D}
    {p q:K[X]} {R T:E}(A:NativeAlphaData s p q R T)(B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)(p0:s.P0≠0)(bn:D.gj 1≠0)(qn:q≠0)(r:K[X])(p2:p^2=(D.gj 2*D.gj 0).derivative)(q2:q^2=(D.gj 2*D.gj 1).derivative)(r2:r^2=(D.gj 1*D.gj 0).derivative)(Rn:R≠0)(Tn:T≠0)(Φn:A.secondPhi B≠0)(norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
     (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)(width:D.W_F+1-5*wY+2*(D.n0+D.n1)<531402)(cap: ∀ i,D.k i<=3)(ab: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
     D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    {c:Tag} {v w:G}(j:Pass A r c v w):
    let k:=spatialDegree (udG p q r)-4*(D.n3:ℤ);let l:=-spatialDegree (ud5 s q r);let f:ℤ:=A.secondPhiPoleDegree B;let i:ℤ:=(D.n0+D.n1:ℕ);let a:ℤ:=(D.gj 2).natDegree;let d:=spatialDegree B.next;let o:=spatialDegree A.layer.next;let b:ℤ:=D.n1;let z:ℤ:=(uby.denominator (D.gj 2)).natDegree;let y:ℤ:=A.layer.den.natDegree
    0<=ue7 c k l f a d o z i b y (spatialDegree A.P) (spatialDegree R) D.n3 (spatialDegree T)
     (c.route.cap ((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T) (height A) (spatialDegree R))
     (c.limit (NativeAlphaData.bound4 D s) (distance A) (height A)):=by
  let k:=udG p q r;let u:=ud5 s q r;let a:=planeMap (D.gj 2);let Φ:=ext (A.secondPhi B);let ai:=(ratModel Φ).denom.roots.toFinset;let al:=uoa (ext k)∪uoa (ext u);let am:=uoa (ext B.next)∪(uoa (ext A.P)∪uoa (ext a));let ag:=((D.gj 2).map jK).roots.toFinset;let ad:=(ai∪uil D)∪((ui8 D∪ag)∪uoa (ext A.layer.next));let den:=planeMap A.layer.den;let ae:=uoa (ext den)∪(uoa v∪((uoa (ext R)∪uoa (ext T))∪uoa w));let set:=(al∪am)∪(ad∪ae)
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
  have g:ad⊆set:=Finset.subset_union_left.trans Finset.subset_union_right;have n:ae⊆set:=Finset.subset_union_right.trans Finset.subset_union_right;have cd:uoa (ext den)⊆set:=Finset.subset_union_left.trans n;have cv:uoa v⊆set:=Finset.subset_union_left.trans (Finset.subset_union_right.trans n)
  have ah:uoa (ext R)∪uoa (ext T)⊆set:=
   Finset.subset_union_left.trans (Finset.subset_union_right.trans (Finset.subset_union_right.trans n))
  have cw:uoa w⊆set:=
   Finset.subset_union_right.trans (Finset.subset_union_right.trans (Finset.subset_union_right.trans n))
  have cr:uoa (ext R)⊆set:=Finset.subset_union_left.trans ah;have aq:=u3F T Tn set (Finset.subset_union_right.trans ah);have rs:=u3F R Rn set cr;have ct:ai⊆set:=Finset.subset_union_left.trans (Finset.subset_union_left.trans g)
  have cc:uil D⊆set:=Finset.subset_union_right.trans (Finset.subset_union_left.trans g);have co:ui8 D∪ag⊆set:=Finset.subset_union_left.trans (Finset.subset_union_right.trans g);have cl:uoa (ext A.layer.next)⊆set:=Finset.subset_union_right.trans (Finset.subset_union_right.trans g);have ks:=u3F k (ukF s p q r p2 q2 r2) set ck
  have us:=u3F u (ukT s p0 q r q2 r2) set cu;have fs:=u3F B.next B.next_ne set cf;have ts:=uxK Φ set ct;have ac:=uo9 D cap set cc
  have ak:=umP D set;have aa:=u3F a (nz61 _ D.ucc) set ca
  have aj:(∑ x∈set,ord x (ext a))=((D.gj 2).natDegree:ℤ):=by
   dsimp only[a] at aa;rw[spatialDegree_algebraMap] at aa;exact aa
  let z:ℤ:=(uby.denominator (D.gj 2)).natDegree;let t (x:L):=ord x (ext a)%2
  have ao:(∑ x∈set,t x)=z:=by
   have h:=unq jK (D.gj 2) D.ucc set
    (Finset.subset_union_right.trans co)
   unfold z;rw[h,Nat.cast_sum];apply Finset.sum_congr rfl;intro x _;dsimp only[t,a];rw[ucj];omega
  let b:=uem D;have bs:(∑ x∈set,b x)=(D.n1:ℤ):=urE D set (Finset.subset_union_left.trans co);have ls:=u3F A.layer.next A.layer.next_ne _ cl
  let f (x:L):=((-ord x Φ).toNat:ℤ)
  have zs:(∑ x∈set,f x)=((A.secondPhiPoleDegree B):ℤ):=by
   dsimp only[f];rw[<- Nat.cast_sum,ts]
   rfl
  have pn (x:L):f x=max 0 (-ord x Φ):=by dsimp only[f];omega
  let val (x:L):=ord x (ext k)-4*udQ D x
  have vs:(∑ x∈set,val x)=spatialDegree k-4*(D.n3:ℤ):=by
   dsimp only[val];rw[Finset.sum_sub_distrib,<- Finset.mul_sum,ks,ac]
  have ds:(∑ x∈set,ord x (ext den))=(A.layer.den.natDegree:ℤ):=by
   have h:=u3F den (nz61 _ A.layer.den_ne) set cd;dsimp only[den] at h;rwa[spatialDegree_algebraMap] at h
  have dv:(∑ x∈set,ord x v)=spatialDegree v:=
   ujp v set (Finset.subset_union_left.trans cv) (Finset.subset_union_right.trans cv)
  have dw:(∑ x∈set,ord x w)=spatialDegree w:=
   ujp w set (Finset.subset_union_left.trans cw) (Finset.subset_union_right.trans cw)
  have ps:(∑ x∈set,ord x (ext A.P))=spatialDegree A.P:=by
   by_cases h:A.P=0
   .rw[ujp _ _ (Finset.subset_union_left.trans cp) (Finset.subset_union_right.trans cp),
      h,map_zero]
    simp[spatialDegree]
   exact u3F A.P h set cp
  have ap (x:L) (_:x∈set):
    0<=ue7 c (val x) (-ord x (ext u)) (f x) (ord x (ext a)) (ord x (ext B.next))
     (ord x (ext A.layer.next)) (t x) (ucY D x) (b x) (ord x (ext den))
     (ord x (ext A.P)) (ord x (ext R)) (udQ D x) (ord x (ext T)) (ord x v) (ord x w):=by
   obtain ⟨e,m,π₀,rw₀⟩:=site A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap ab x j;rw[pn];exact uAD4 rw₀ (prior A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap ab x j)
  have af:=Finset.sum_nonneg ap;have an:=uCMM c set val (fun x=> -ord x (ext u)) f (fun x=> ord x (ext a))
     (fun x=>ord x (ext B.next)) (fun x=>ord x (ext A.layer.next)) t (ucY D) b
     (fun x=>ord x (ext den)) (fun x=>ord x (ext A.P)) (fun x=>ord x (ext R)) (udQ D)
     (fun x=>ord x (ext T)) (fun x=>ord x v) (fun x=>ord x w)
  rw[an,vs,Finset.sum_neg_distrib,us,zs,aj,fs,ls,ao,bs,ds,ps,rs,ac,aq,dv,dw] at af;exact uCML _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ af ak j.vc j.lc
end
