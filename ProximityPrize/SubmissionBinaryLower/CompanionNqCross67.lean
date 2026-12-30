import ProximityPrize.SubmissionBinaryLower.CrossArithmeticNq67
import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option Elab.async false
set_option linter.all false
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
lemma uBCl (r:Cell .nq o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)(pr:Prior .nq k l s a d o i b yy P R H T v)(exc:ℤ)(aI:0<=exc)(aJ:e=1→i=0->H=0->0<a->1<=exc)(aj:d+2*min g g₁<=P)(am:e=1→i=0→a=1->h=0→m<=1):
 0<=5*k-3*l-6*s+4*a+3*o-4*(a%2)+20*i-1*b+6*P-4*R+2*H+4*w:=by
 have ad:=row_q r pr;simp only[grade] at ad;have al:=row62q r pr;have c:=r.data.site;have p:=r.bs;have q:=r.data.leading;have r6:=r.data.middle;have t:=r.data.factor;have n:=r.data.wronskian;have x:=r.data.plane;have aa:=r.data.plane_upper;have ab:=r.data.determinant;have an:=r.data.companion;have ae:=r.data.source;have af:=r.data.second_source;have ao:=r.data.denominator;have j:=r.data.second_factor;have ag:=r.data.second_wronskian;have ap:=r.data.polar;have aq:=r.data.polar_lower;have aK:=r.data.leading_odd;have ar:=r.data.quartic;have au:=r.data.fourth;have av:=r.data.second_companion;have aw:=r.data.parity37;have ax:=r.g0;have ay:=r.g1;have ah:=r.node;have ai:=r.par;have az:=r.s0;have ac:=r.ke;have aA:=r.boost;have aB:=r.h0;have aC:=r.hc;have aD:=r.tp;have aE:=r.ro;have aL:=r.one;have aF:=r.sharp;have aG:=r.sharper;have tr:=r.tr;have red:=r.red;have aH:=r.yr;have hh:=r.hh;have la:=r.large;obtain ⟨r43,r44,r45,r46⟩:=r.nz rfl;have ak:=pr.1 rfl;obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace;have he:=spec.new;simp only[Tag.extra] at he;obtain ⟨na,nb,⟨nc,nd,ne,nf,ng⟩⟩:=he;refine uDkh (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (y:=y) (g₁:=g₁) (zd:=zd) (P:=P) (rA:=((xr+uu)%2)) (rB:=((xr)%2)) (rC:=((-yy+g)%2)) (rD:=((yr)%2)) (rE:=((-yy+g+xr+yr)%2)) (exc:=exc) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 .clear*-c;omega
 .clear*-p;omega
 .clear*-c;omega
 .clear*-c;omega
 .clear*-aB;omega
 .clear*-aC;omega
 .clear*-hh;omega
 .clear*-q;omega
 .clear*-q;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-x;omega
 .clear*-aa n;omega
 .clear*-ab;omega
 .clear*-af j;omega
 .clear*-af j;omega
 .clear*-ae;omega
 .clear*-ay;omega
 .clear*-r6 t;omega
 .clear*-ax;omega
 .clear*-az;omega
 .clear*-ao;omega
 .clear*-aH;omega
 .clear*-r43;omega
 .clear*-r44;omega
 .clear*-aD;omega
 .clear*-aE;omega
 .clear*-au;omega
 .clear*-ar r6 t x;omega
 .clear*-aa an n x;omega
 .clear*-aa aq n x;omega
 .clear*-j av;omega
 .clear*-j ag aF n;omega
 .clear*-j ag aG;omega
 .clear*-ex;omega
 .clear*-ex;omega
 .clear*-ey;omega
 .clear*-ey;omega
 .clear*-eu;omega
 .clear*-eu;omega
 .clear*-ez;omega
 .clear*-tx;omega
 .clear*-tw;omega
 .clear*-nb;omega
 .clear*-ak;omega
 .clear*-;omega
 .clear*-nb;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-nd;omega
 .clear*-j ai;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-eu ex na;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-ex r45;omega
 .clear*-r45;omega
 .clear*-ac;omega
 .clear*-ex;omega
 .clear*-ad;omega
 .clear*-al;omega
 .clear*-aw ac c ab;omega
 .clear*-c;omega
 .clear*-p c;omega
 .clear*-p c;omega
 .clear*-ah j c;omega
 .clear*-ah j c;omega
 .clear*-ac ai j r45 na nb nc nd ne nf ng;omega
 .clear*-c t r6 q ae;omega
 .clear*-aA c p q ab;omega
 .clear*-aj;omega
 .clear*-am c t;omega
 .clear*-ap n;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
