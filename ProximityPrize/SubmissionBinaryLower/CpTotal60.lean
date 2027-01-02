import ProximityPrize.SubmissionBinaryLower.P6Cross74x2
import ProximityPrize.SubmissionBinaryLower.CpCell60a
import ProximityPrize.SubmissionBinaryLower.CpCell60f
import ProximityPrize.SubmissionBinaryLower.CpCell60i
import ProximityPrize.SubmissionBinaryLower.CpCell60k
import ProximityPrize.SubmissionBinaryLower.CpCell60q
import ProximityPrize.SubmissionBinaryLower.CpCell60r
set_option Elab.async false
set_option linter.all false
section UnitCpCharge60
namespace ProximityPrize.SubmissionBinaryLower.ubQ.KV
set_option maxRecDepth 9200
section
set_option maxHeartbeats 5880000
open O5
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w:ℤ}
section
open ProximityPrize.SubmissionBinaryLower.ue5
variable {ct:Tag}(r:Cell ct o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)
include r
private lemma pc0:0<=i-b:=by
 have:=r.bs
 omega
private lemma pc1:0<=-i+e:=by
 have:=r.data.site
 omega
private lemma pc2:0<=1-e:=by
 have:=r.data.site
 omega
private lemma pc3:0<=H:=by
 have:=r.h0
 omega
private lemma pc4:0<=1-i-H:=by
 have:=r.hc
 omega
private lemma pc5:0<=-H+e:=by
 have:=r.hh
 omega
private lemma pc6:0<=a:=by
 have:=r.data.leading
 omega
private lemma pc7:0<=a-(a%2):=by
 have:=r.data.leading
 omega
private lemma pc8:0<=(a%2):=by
 omega
private lemma pc9:0<=1-(a%2):=by
 omega
private lemma fks:0<=m:=by
 have:=r.data.plane
 omega
private lemma fkt:sX o g m:=by
 have:=r.data.plane_upper
 have:=r.data.wronskian
 omega
private lemma fku:0<=k+2*i-m:=by
 have:=r.data.determinant
 omega
private lemma fkv:0<=k+2*i:=by
 have:=r.data.determinant
 have:=r.data.plane
 omega
private lemma fkw:0<=-2*d+o:=by
 have:=r.data.second_source
 have:=r.data.second_factor
 omega
private lemma fkx:0<=1+2*d-o:=by
 have:=r.data.second_source
 have:=r.data.second_factor
 omega
private lemma fky:0<=g:=by
 have:=r.g0
 omega
private lemma cqJ:0<=yy:=by
 have:=r.yr
 omega
private lemma fzJ:GB g yy:=by
 have:=r.red
 omega
private lemma fkz:0<=k+3*i+T:=by
 have:=r.tp
 omega
private lemma hyh:Go R e π₀:=by
 have:=r.ro
 omega
private lemma hyi:tZ T π₀:=by
 have:=r.data.GW
 omega
private lemma hyk:ajx l i o g m:=by
 have:=r.data.OU
 have:=r.data.wronskian
 omega
private lemma fkA:sR l i m:=by
 have:=r.data.plane_upper
 have:=r.data.OU
 have:=r.data.wronskian
 have:=r.data.plane
 omega
private lemma hZW:aKw a i R m o g:=by
 have:=r.data.polar_lower
 have:=r.data.wronskian
 omega
private lemma fkB:CJ a i R m:=by
 have:=r.data.plane_upper
 have:=r.data.polar_lower
 have:=r.data.wronskian
 have:=r.data.plane
 omega
private lemma fkC:aj4 o g m a i R:=by
 have:=r.data.polar
 have:=r.data.wronskian
 omega
private lemma k2v:aj6 b a k i m:=by
 have:=r.data.site
 have:=r.bs
 have:=r.lI
 have:=r.data.leading
 omega
private lemma hZX:NP b m k i:=by
 have:=r.data.site
 have:=r.bs
 have:=r.lI
 omega
private lemma k2w:bZu b a k R:=by
 have:=r.data.site
 have:=r.data.determinant
 have:=r.bs
 have:=r.one
 have:=r.data.plane
 omega
private lemma k2x:a61 a i e m:=by
 have:=r.data.site
 have:=r.data.parity37
 have:=r.data.leading
 omega
private lemma fzK:auw k a R H l o g:=by
 have:=r.data.wronskian
 have:=r.tr
 omega
private lemma nib:b6Y l o yy R T g:=by
 have:=r.large
 omega
private lemma hZY:aRV l o yy R T g:=by
 have:=r.large
 omega
private lemma nic:af3 a (a%2):=by
 omega
private lemma nid:oS (a%2):=by
 omega
private lemma hZZ:Ms R:=by
 omega
private lemma hyl:ajh k:=by
 have:=r.ke
 omega
private lemma k2y:oS s:=by
 omega
private lemma hym:oS d:=by
 omega
private lemma fzL:oS i:=by
 omega
private lemma nie:oS b:=by
 omega
private lemma fzM:oS H:=by
 omega
private lemma nif:oS e:=by
 omega
private lemma nig:oS m:=by
 omega
private lemma nih:oS v:=by
 omega
private lemma h6h:abz k:=by
 have:=r.ke
 omega
private lemma fkD:Ms d:=by
 omega
private lemma pc48:0<=i:=by
 have:=r.data.site
 omega
private lemma hyo:0<=b:=by
 have:=r.bs
 omega
private lemma hyq:0<=s:=by
 have:=r.s0
 omega
private lemma nii:Ms T:=by
 omega
private lemma k2z:oS g:=by
 omega
private lemma k2A:Ms l:=by
 omega
private lemma nij:oS o:=by
 omega
private lemma nik:bZAY a (a%2):=by
 omega
private lemma k2B:Ms o:=by
 omega
private lemma nim:oS R:=by
 omega
private lemma nin:akm s:=by
 omega
private lemma nio:Ms w:=by
 omega
private lemma nip:a3D l o T g yy R:=by
 have:=r.large
 omega
end
lemma dNX(r:Cell .hb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)(pr:aaj .hb k l s a d o i b yy P R H T v):
 0<=grade .hb k l s a d o (a%2) i b yy P R H T v w:=by
 have B:=r.data.site
 have r3:=r.bs
 have O:=r.data.leading
 have A:=r.data.middle
 have q:=r.data.factor
 have V:=r.data.wronskian
 have F:=r.data.plane
 have wa:=r.data.plane_upper
 have wb:=r.data.determinant
 have wc:=r.data.OU
 have n:=r.data.source
 have p:=r.data.second_source
 have wd:=r.data.denominator
 have c:=r.data.second_factor
 have t:=r.data.second_wronskian
 have wf:=r.data.polar
 have wg:=r.data.polar_lower
 have wh:=r.data.leading_odd
 have u:=r.data.quartic
 have wi:=r.data.GW
 have x:=r.data.second_companion
 have wj:=r.data.parity37
 have C:=r.g0
 have wk:=r.g1
 have D:=r.node
 have wl:=r.par
 have wm:=r.s0
 have j:=r.ke
 have wn:=r.lI
 have wo:=r.h0
 have wp:=r.hc
 have wq:=r.tp
 have wr:=r.ro
 have ws:=r.one
 have M:=r.sharp
 have N:=r.sharper
 have tr:=r.tr
 have red:=r.red
 have wt:=r.yr
 have hh:=r.hh
 have la:=r.large
 obtain⟨r43,r44,r45,r46,r47,dy⟩:=r.ze rfl
 obtain⟨J,W,je,we,op⟩:=ahE r.raw rfl
 simp only[Tag.FL,VG.DJ] at op
 obtain⟨previous,Ext,old₁,old₂⟩:=pr.2 rfl
 obtain⟨pa,pc⟩:=old₁ true
 obtain⟨pb,pd⟩:=old₁ false
 simp only[Tag.FL,score,ufZ,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 have S:=old₂ (by simp[Tag.FL])
 simp only[Tag.FL,uey] at S
 obtain⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have U:=spec.new
 simp only[Tag.extra] at U
 obtain⟨⟨na,nb,nc,nd,ne,nf⟩,ng,⟨nh,ni⟩⟩:=U
 subst zd
 clear*-r eu ex ey ez je na nb nc nd ne nf ng nh ni op pa pb pc pd S previous B n p c t u x C D j M N r43 r44 r45 r47 O A q V F tu tw ty tz we
 refine jdf (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%4)) (rB:=((xr)%4)) (rC:=((yr)%4)) (pc0 r) (pc1 r) (pc2 r) (pc3 r) (pc4 r) (pc5 r) (pc6 r) (pc7 r) (pc8 r) (pc9 r) (fks r) (fkt r) (fku r) (fkv r) (fkw r) (fkx r) ?_ (fky r) (cqJ r) (cqJ r) (fzJ r) ?_ ?_ ?_ ?_ ?_ (fkz r) (hyh r) (hyi r) ?_ ?_ (hyk r) (fkA r) (hZW r) (fkB r) (fkC r) ?_ (k2v r) (hZX r) (k2w r) (k2x r) ?_ ?_ ?_ ?_ (fzK r) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (nib r) (hZY r) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (nic r) (nid r) (hZZ r) ?_ ?_ ?_ ?_ ?_ (hyl r) (k2y r) (hym r) (fzL r) (nie r) ?_ (fzM r) (nif r) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (nig r) ?_ ?_ ?_ ?_ (nih r) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (h6h r) ?_ (fkD r) ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear*-c r44 A q;omega
 ·clear*-r45;omega
 ·clear*-r47;omega
 ·clear*-B n p c r44 O A q;omega
 ·clear*-B n p c r44 O A q;omega
 ·clear*-B n p c r44 O A q;omega
 ·clear*-c u r44 q;omega
 ·clear*-c u r44 A q F;omega
 ·clear*-B c C D r43 r44 q;omega
 ·clear*-c x r43;omega
 ·clear*-c x r43;omega
 ·clear*-c t M r43 V;omega
 ·clear*-c t N r43;omega
 ·clear*-ex;omega
 ·clear*-ex;omega
 ·clear*-ey;omega
 ·clear*-ey;omega
 ·clear*-eu;omega
 ·clear*-eu;omega
 ·clear*-ez;omega
 ·clear*-ez;omega
 ·clear*-ty;omega
 ·clear*-tz;omega
 ·clear*-tu;omega
 ·clear*-tw;omega
 ·clear*-ex ey je op we;omega
 ·clear*-na nb nc nd ne nf nh;omega
 ·clear*-na nb nc nd ne nf ni;omega
 ·clear*-previous;omega
 ·clear*-pa;omega
 ·clear*-pb;omega
 ·clear*-pc;omega
 ·clear*-pd;omega
 ·clear*-S;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-ex ey je op we;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf nh;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf ni;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ne nf;omega
 ·clear*-ex nc;omega
 ·clear*-ex ey je op we;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-ex nc;omega
 ·clear*-ne;omega
 ·clear*-nd;omega
 ·clear*-;omega
 ·clear*-nd ne;omega
 ·clear*-ex nc;omega
 ·clear*-na nb nc nd ne nf ng;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf ng;omega
 ·clear*-ex ey je na nb nc nd ne nf ng op we;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-nf;omega
 ·clear*-ex ey je na nb nc nd ne nf ng op we;omega
 ·clear*-ex nc nf;omega
 ·clear*-ex ey je op we;omega
 ·clear*-nf;omega
 ·clear*-nd;omega
 ·clear*-ex ey je op j we;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-ex ey je nf op we;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-ex ey je op j we;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf ng;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-nf j;omega
 ·clear*-nb;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je op j we;omega
 ·clear*-ex ey je nd op we;omega
 ·clear*-na nb nc nd ne nf ng;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-ex ey je op we;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-ex ey je nf op we;omega
 ·clear*-ex ey je nf op we;omega
 ·clear*-na nb nc nd ne nf ng;omega
 ·clear*-ex ey je na nb nc nd ne nf ng op we;omega
 ·clear*-ex na nb nc nd ne nf ng;omega
end
section
set_option maxHeartbeats 4830000
open O5
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w:ℤ}
lemma ch5(r:Cell .pb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)(V:aaj .pb k l s a d o i b yy P R H T v):
 0<=grade .pb k l s a d o (a%2) i b yy P R H T v w:=by
 have B:=r.data.site
 have r3:=r.bs
 have N:=r.data.leading
 have A:=r.data.middle
 have u:=r.data.factor
 have r8:=r.data.wronskian
 have U:=r.data.plane
 have F:=r.data.plane_upper
 have wa:=r.data.determinant
 have wb:=r.data.OU
 have q:=r.data.source
 have t:=r.data.second_source
 have wc:=r.data.denominator
 have c:=r.data.second_factor
 have wd:=r.data.second_wronskian
 have wf:=r.data.polar
 have wg:=r.data.polar_lower
 have wh:=r.data.leading_odd
 have x:=r.data.quartic
 have wi:=r.data.GW
 have C:=r.data.second_companion
 have wj:=r.data.parity37
 have D:=r.g0
 have wk:=r.g1
 have M:=r.node
 have n:=r.par
 have wl:=r.s0
 have p:=r.ke
 have wm:=r.lI
 have wn:=r.h0
 have wo:=r.hc
 have wp:=r.tp
 have wq:=r.ro
 have wr:=r.one
 have ws:=r.sharp
 have wt:=r.sharper
 have tr:=r.tr
 have red:=r.red
 have wu:=r.yr
 have hh:=r.hh
 have la:=r.large
 obtain⟨r43,r44,r45,r46,r47,dy⟩:=r.ze rfl
 obtain⟨J,W,je,we,op⟩:=ahE r.raw rfl
 simp only[Tag.FL,VG.DJ] at op
 obtain⟨previous,Ext,old₁,old₂⟩:=V.2 rfl
 obtain⟨pb,pc⟩:=old₁ true
 obtain⟨pa,pd⟩:=old₁ false
 simp only[Tag.FL,score,ufZ,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 have O:=old₂ (by simp[Tag.FL])
 simp only[Tag.FL,uey] at O
 obtain⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have S:=spec.new
 simp only[Tag.extra] at S
 have j:=S
 subst zd
 clear*-r eu ex ey ez je j op pa pb pc pd O previous B q t c x C D M n p r43 r44 r45 r47 N A u U tv tw tx ty tz we
 refine jc8 (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R+T)%2)) (pc48 r) (hyo r) (pc1 r) (pc2 r) (pc3 r) (pc4 r) (pc5 r) (pc6 r) (pc7 r) (pc8 r) (pc9 r) (fks r) (fkt r) (fku r) (fkv r) (fkw r) (fkx r) ?_ (fky r) (hyq r) (cqJ r) (cqJ r) (fzJ r) ?_ ?_ ?_ ?_ ?_ (fkz r) (hyh r) (hyi r) ?_ ?_ (fkA r) (fkB r) (fkC r) ?_ (k2x r) ?_ (fzK r) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (hZY r) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (hyl r) ?_ ?_ ?_ (hZZ r) (nii r) (k2z r) (nig r) (h6h r) ?_ ?_ ?_ ?_ (k2A r) (hym r) (nij r) ?_ (nik r) (nic r) ?_ (fkD r) (k2B r) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fzL r) (fzM r) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (nim r) ?_ ?_ ?_ ?_ ?_ ?_ (nin r) ?_
 ·clear*-c r44 A u;omega
 ·clear*-r45;omega
 ·clear*-r47;omega
 ·clear*-B q t c r44 N A u;omega
 ·clear*-B q t c r44 N A u;omega
 ·clear*-B q t c r44 N A u;omega
 ·clear*-c x r44 u;omega
 ·clear*-c x r44 A u U;omega
 ·clear*-B c D M r43 r44 u;omega
 ·clear*-c C r43;omega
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
 ·clear*-tv;omega
 ·clear*-tw;omega
 ·clear*-ex ey je op we;omega
 ·clear*-previous;omega
 ·clear*-pa;omega
 ·clear*-pb;omega
 ·clear*-pc;omega
 ·clear*-pd;omega
 ·clear*-O;omega
 ·clear*-;omega
 ·clear*-ex ey je op we;omega
 ·clear*-j;omega
 ·clear*-c n p;omega
 ·clear*-;omega
 ·clear*-j c n;omega
 ·clear*-j p;omega
 ·clear*-j p;omega
 ·clear*-eu j c n;omega
 ·clear*-eu j;omega
 ·clear*-c n;omega
 ·clear*-;omega
 ·clear*-p;omega
 ·clear*-j;omega
 ·clear*-c n p;omega
 ·clear*-eu j;omega
 ·clear*-eu j;omega
 ·clear*-;omega
 ·clear*-c n;omega
 ·clear*-eu j;omega
 ·clear*-eu j;omega
 ·clear*-j p;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-p;omega
 ·clear*-eu j;omega
 ·clear*-eu j;omega
 ·clear*-;omega
 ·clear*-eu j;omega
 ·clear*-eu j;omega
 ·clear*-eu j;omega
 ·clear*-j;omega
 ·clear*-j;omega
 ·clear*-eu j c n;omega
 ·clear*-;omega
 ·clear*-eu j;omega
end
section
set_option maxHeartbeats 4032000
open O5
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w:ℤ}
lemma eOR(r:Cell .ag3 o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)(V:aaj .ag3 k l s a d o i b yy P R H T v):
 0<=grade .ag3 k l s a d o (a%2) i b yy P R H T v w:=by
 have u:=r.data.site
 have r3:=r.bs
 have O:=r.data.leading
 have N:=r.data.middle
 have t:=r.data.factor
 have U:=r.data.wronskian
 have r9:=r.data.plane
 have F:=r.data.plane_upper
 have wa:=r.data.determinant
 have wb:=r.data.OU
 have j:=r.data.source
 have n:=r.data.second_source
 have wc:=r.data.denominator
 have c:=r.data.second_factor
 have p:=r.data.second_wronskian
 have wd:=r.data.polar
 have wf:=r.data.polar_lower
 have wg:=r.data.leading_odd
 have x:=r.data.quartic
 have wh:=r.data.GW
 have q:=r.data.second_companion
 have wi:=r.data.parity37
 have A:=r.g0
 have wj:=r.g1
 have B:=r.node
 have wk:=r.par
 have wl:=r.s0
 have C:=r.ke
 have wm:=r.lI
 have wn:=r.h0
 have wo:=r.hc
 have wp:=r.tp
 have wq:=r.ro
 have wr:=r.one
 have D:=r.sharp
 have M:=r.sharper
 have tr:=r.tr
 have red:=r.red
 have ws:=r.yr
 have hh:=r.hh
 have la:=r.large
 obtain⟨r43,r44,r45,r46,r47,dy⟩:=r.ze rfl
 obtain⟨J,W,je,we,op⟩:=ahE r.raw rfl
 simp only[Tag.FL,VG.DJ] at op
 obtain⟨previous,Ext,old₁,old₂⟩:=V.2 rfl
 obtain⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have S:=spec.new
 simp only[Tag.extra] at S
 obtain⟨⟨na,nb,nc,nd,ne,nf⟩,ng,nh,ni,nj,nk⟩:=S
 subst zd
 clear*-r eu ex ey ez na nb nc nd ne nf ng nh ni nj nk previous u j n c p x q A B C D M r43 r44 r45 O N t U tw ty tz
 refine jdd (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((yr)%4)) (rB:=((xr)%4)) (rC:=((uu)%4)) (pc48 r) (hyo r) (pc0 r) (pc1 r) (pc2 r) (pc3 r) (pc4 r) (pc5 r) (pc6 r) (pc7 r) (pc8 r) (pc9 r) (fks r) (fkt r) (fku r) (fkv r) (fkw r) (fkx r) ?_ (fky r) (hyq r) (cqJ r) (cqJ r) (fzJ r) ?_ ?_ ?_ ?_ (fkz r) ?_ (hyk r) (fkA r) (fkB r) (fkC r) ?_ (k2v r) (hZX r) (k2w r) (k2x r) ?_ ?_ ?_ ?_ (fzK r) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fkD r) (k2B r) (fzL r) (hZZ r) (nii r) (k2z r) ?_ ?_ ?_ (k2A r) (nij r) (nid r) (h6h r) (fzM r) ?_ ?_ (nio r) ?_ ?_ ?_ (hym r) ?_ ?_ ?_ ?_ ?_ ?_
 ·clear*-c r44 N t;omega
 ·clear*-r45;omega
 ·clear*-u j n c r44 O N t;omega
 ·clear*-u j n c r44 O N t;omega
 ·clear*-u j n c r44 O N t;omega
 ·clear*-c x r44 t;omega
 ·clear*-u c A B r43 r44 t;omega
 ·clear*-c q r43;omega
 ·clear*-c q r43;omega
 ·clear*-c p D r43 U;omega
 ·clear*-c p M r43;omega
 ·clear*-ex;omega
 ·clear*-ex;omega
 ·clear*-ey;omega
 ·clear*-ey;omega
 ·clear*-eu;omega
 ·clear*-eu;omega
 ·clear*-ez;omega
 ·clear*-ez;omega
 ·clear*-ty;omega
 ·clear*-tz;omega
 ·clear*-tw;omega
 ·clear*-na nb nc nd ne nf ni;omega
 ·clear*-na nb nc nd ne nf nj;omega
 ·clear*-na nb nc nd ne nf nk;omega
 ·clear*-previous;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf ni;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf nj;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf nk;omega
 ·clear*-ne;omega
 ·clear*-nd;omega
 ·clear*-na nb nc nd ne nf nh;omega
 ·clear*-na nb nc nd ne nf ng;omega
 ·clear*-nf;omega
 ·clear*-ne;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-ex nc;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-nc;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-nc C;omega
 ·clear*-ex ey nc nd;omega
 ·clear*-ex nc nf;omega
 ·clear*-na nb nc nd ne nf ng;omega
end
section
set_option maxHeartbeats 4494000
open O5
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w:ℤ}
lemma jUh(r:Cell .qa o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)(O:aaj .qa k l s a d o i b yy P R H T v):
 0<=grade .qa k l s a d o (a%2) i b yy P R H T v w:=by
 have C:=r.data.site
 have r3:=r.bs
 have D:=r.data.leading
 have B:=r.data.middle
 have u:=r.data.factor
 have r8:=r.data.wronskian
 have N:=r.data.plane
 have S:=r.data.plane_upper
 have U:=r.data.determinant
 have V:=r.data.OU
 have n:=r.data.source
 have p:=r.data.second_source
 have F:=r.data.denominator
 have c:=r.data.second_factor
 have wa:=r.data.second_wronskian
 have wb:=r.data.polar
 have wc:=r.data.polar_lower
 have wd:=r.data.leading_odd
 have q:=r.data.quartic
 have wf:=r.data.GW
 have t:=r.data.second_companion
 have wg:=r.data.parity37
 have x:=r.g0
 have wh:=r.g1
 have A:=r.node
 have wi:=r.par
 have wj:=r.s0
 have j:=r.ke
 have wk:=r.lI
 have wl:=r.h0
 have wm:=r.hc
 have wn:=r.tp
 have wo:=r.ro
 have wp:=r.one
 have wq:=r.sharp
 have wr:=r.sharper
 have tr:=r.tr
 have red:=r.red
 have ws:=r.yr
 have hh:=r.hh
 have la:=r.large
 obtain⟨r43,r44,r45,r46,r47,dy⟩:=r.ze rfl
 obtain⟨J,W,je,we,op⟩:=ahE r.raw rfl
 simp only[Tag.FL,VG.DJ] at op
 obtain⟨previous,Ext,old₁,old₂⟩:=O.2 rfl
 obtain⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have M:=spec.new
 simp only[Tag.extra] at M
 obtain⟨na,nb,⟨nc,nd,ne,nf,ng⟩⟩:=M
 subst zd
 clear*-r eu ex ey ez je nb nd ne op previous C n p c q t x A j r43 r44 r45 r47 D B u N tv tw tx ty tz we
 refine jc9 (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%2)) (rB:=((xr+uu)%2)) (rC:=((xr)%2)) (rD:=((yr)%2)) (pc48 r) (hyo r) (pc1 r) (pc2 r) (pc3 r) (pc4 r) (pc5 r) (pc6 r) (pc7 r) (pc8 r) (fks r) (fkt r) (fku r) (fkv r) (fkw r) (fkx r) ?_ (fky r) (hyq r) (cqJ r) (cqJ r) ?_ ?_ ?_ ?_ (fkz r) (hyh r) ?_ ?_ (hyk r) (fkA r) (hZW r) (fkB r) (fkC r) ?_ ?_ ?_ (fzK r) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (nip r) (nib r) (hZY r) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (hyl r) ?_ ?_ ?_ ?_ (k2y r) (fkD r) (k2B r) (fzL r) (hZZ r) (fzM r) (k2z r) ?_ ?_ ?_ ?_ ?_ ?_ (h6h r) ?_ (nio r) ?_ ?_ ?_ (k2A r) (hym r) ?_ ?_ (nim r) ?_ ?_ ?_ ?_ ?_ ?_ (nin r) ?_ ?_ ?_
 ·clear*-c r44 B u;omega
 ·clear*-r45;omega
 ·clear*-r47;omega
 ·clear*-C n p c r44 D B u;omega
 ·clear*-C n p c r44 D B u;omega
 ·clear*-c q r44 u;omega
 ·clear*-c q r44 B u N;omega
 ·clear*-C c x A r43 r44 u;omega
 ·clear*-c t r43;omega
 ·clear*-c t r43;omega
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
 ·clear*-tv;omega
 ·clear*-tw;omega
 ·clear*-nb;omega
 ·clear*-nd;omega
 ·clear*-previous;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-nb;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-nd;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-ne;omega
 ·clear*-ex ey je op we;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-ex;omega
 ·clear*-;omega
 ·clear*-j;omega
 ·clear*-;omega
 ·clear*-ex ey je op we;omega
 ·clear*-j;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-eu ex;omega
 ·clear*-eu ex ey je op we;omega
 ·clear*-eu ex ey je op we;omega
 ·clear*-;omega
 ·clear*-eu ex ey je op we;omega
 ·clear*-j;omega
 ·clear*-j;omega
 ·clear*-;omega
end
section
set_option maxHeartbeats 3600000
open O5
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w:ℤ}
section
lemma dNW(r:Cell .eb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)(V:aaj .eb k l s a d o i b yy P R H T v):
 0<=grade .eb k l s a d o (a%2) i b yy P R H T v w:=by
 have D:=r.data.site
 have r3:=r.bs
 have O:=r.data.leading
 have M:=r.data.middle
 have q:=r.data.factor
 have U:=r.data.wronskian
 have r9:=r.data.plane
 have F:=r.data.plane_upper
 have wa:=r.data.determinant
 have wb:=r.data.OU
 have j:=r.data.source
 have n:=r.data.second_source
 have wc:=r.data.denominator
 have c:=r.data.second_factor
 have p:=r.data.second_wronskian
 have wd:=r.data.polar
 have wf:=r.data.polar_lower
 have wg:=r.data.leading_odd
 have t:=r.data.quartic
 have wh:=r.data.GW
 have u:=r.data.second_companion
 have wi:=r.data.parity37
 have x:=r.g0
 have wj:=r.g1
 have A:=r.node
 have wk:=r.par
 have wl:=r.s0
 have wm:=r.ke
 have wn:=r.lI
 have wo:=r.h0
 have wp:=r.hc
 have wq:=r.tp
 have wr:=r.ro
 have ws:=r.one
 have B:=r.sharp
 have C:=r.sharper
 have tr:=r.tr
 have red:=r.red
 have wt:=r.yr
 have hh:=r.hh
 have la:=r.large
 obtain⟨r43,r44,r45,r46,r47,dy⟩:=r.ze rfl
 obtain⟨J,W,je,we,op⟩:=ahE r.raw rfl
 simp only[Tag.FL,VG.DJ] at op
 obtain⟨previous,Ext,old₁,old₂⟩:=V.2 rfl
 obtain⟨pa,pc⟩:=old₁ true
 obtain⟨pb,pd⟩:=old₁ false
 simp only[Tag.FL,score,ufZ,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 have N:=old₂ (by simp[Tag.FL])
 simp only[Tag.FL,uey] at N
 obtain⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have S:=spec.new
 simp only[Tag.extra] at S
 obtain⟨⟨na,nb,nc,nd,ne,nf⟩,ng,nh,ni⟩:=S
 subst zd
 clear*-r eu ex ey ez je na nb nc nd ne nf ng nh op pc pd N previous D j n c p t u x A B C r43 r44 r45 r47 O M q U tu tv tz we
 refine jdc (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%4)) (pc48 r) (hyo r) (pc1 r) (pc2 r) (pc3 r) (pc4 r) (pc5 r) (pc6 r) (pc7 r) (pc9 r) (fks r) (fkt r) (fku r) (fkv r) (fkw r) (fkx r) ?_ (fky r) (hyq r) (cqJ r) (cqJ r) (fzJ r) ?_ ?_ ?_ ?_ (fkz r) (hyh r) (hyi r) ?_ (hyk r) (fkA r) (hZW r) (fkB r) (fkC r) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fkD r) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fzM r) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear*-c r44 M q;omega
 ·clear*-r45;omega
 ·clear*-r47;omega
 ·clear*-D j n c r44 O M q;omega
 ·clear*-D j n c r44 O M q;omega
 ·clear*-c t r44 q;omega
 ·clear*-D c x A r43 r44 q;omega
 ·clear*-c u r43;omega
 ·clear*-c p B r43 U;omega
 ·clear*-c p C r43;omega
 ·clear*-ex;omega
 ·clear*-ex;omega
 ·clear*-ey;omega
 ·clear*-eu;omega
 ·clear*-eu;omega
 ·clear*-ez;omega
 ·clear*-ez;omega
 ·clear*-tz;omega
 ·clear*-tu;omega
 ·clear*-tv;omega
 ·clear*-ex ey je op we;omega
 ·clear*-previous;omega
 ·clear*-pc;omega
 ·clear*-pd;omega
 ·clear*-N;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je na nb nc nd ne nf ng nh op we;omega
 ·clear*-ex ey je na nb nc nd ne nf ng nh op we;omega
 ·clear*-ex ey je na nb nc nd ne nf ng nh op we;omega
 ·clear*-ex ey je na nb nc nd ne nf ng nh op we;omega
 ·clear*-ex ey je na nb nc nd ne nf ng nh op we;omega
 ·clear*-ex ey je na nb nc nd ne nf ng nh op we;omega
 ·clear*-ex ey je na nb nc nd ne nf ng nh op we;omega
 ·clear*-ex ey je na nb nc nd ne nf ng nh op we;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-ex ey je na nb nc nd ne nf ng nh op we;omega
 ·clear*-ex ey je na nb nc nd ne nf ng nh op we;omega
 ·clear*-ex ey je na nb nc nd ne nf ng nh op we;omega
 ·clear*-ex ey je na nb nc nd ne nf ng nh op we;omega
 ·clear*-ex ey je na nb nc nd ne nf ng nh op we;omega
 ·clear*-ex ey je na nb nc nd ne nf ng nh op we;omega
 ·clear*-ex ey je na nb nc nd ne nf ng nh op we;omega
 ·clear*-ex ey je na nb nc nd ne nf ng nh op we;omega
end
section
lemma bu0(r:Cell .aaD o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)(pr:aaj .aaD k l s a d o i b yy P R H T v):
 0<=grade .aaD k l s a d o (a%2) i b yy P R H T v w:=by
 have O:=r.data.site
 have r3:=r.bs
 have U:=r.data.leading
 have M:=r.data.middle
 have q:=r.data.factor
 have V:=r.data.wronskian
 have F:=r.data.plane
 have wa:=r.data.plane_upper
 have wb:=r.data.determinant
 have wc:=r.data.OU
 have u:=r.data.source
 have x:=r.data.second_source
 have wd:=r.data.denominator
 have c:=r.data.second_factor
 have A:=r.data.second_wronskian
 have wf:=r.data.polar
 have wg:=r.data.polar_lower
 have wh:=r.data.leading_odd
 have n:=r.data.quartic
 have wi:=r.data.GW
 have p:=r.data.second_companion
 have wj:=r.data.parity37
 have B:=r.g0
 have wk:=r.g1
 have C:=r.node
 have wl:=r.par
 have wm:=r.s0
 have j:=r.ke
 have wn:=r.lI
 have wo:=r.h0
 have wp:=r.hc
 have wq:=r.tp
 have wr:=r.ro
 have ws:=r.one
 have D:=r.sharp
 have wt:=r.sharper
 have tr:=r.tr
 have red:=r.red
 have wu:=r.yr
 have hh:=r.hh
 have la:=r.large
 obtain⟨r43,r44,r45,r46,r47,dy⟩:=r.ze rfl
 obtain⟨J,W,je,we,op⟩:=ahE r.raw rfl
 simp only[Tag.FL,VG.DJ] at op
 obtain⟨previous,Ext,old₁,old₂⟩:=pr.2 rfl
 obtain⟨pa,pc⟩:=old₁ true
 obtain⟨pb,pd⟩:=old₁ false
 simp only[Tag.FL,score,ufZ,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 have N:=old₂ (by simp[Tag.FL])
 simp only[Tag.FL,uey] at N
 obtain⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have S:=spec.new
 simp only[Tag.extra] at S
 have na:=S
 subst zd
 clear*-r eu ex ey ez je op pa pb pc pd N previous O u x c A n p B C j D r43 r44 r45 r47 U M q V F tv we
 suffices t:0<=7*k-l-7*s+2*a+3*d-o-(a%2)+23*i-8*b+R+H by simp only[grade];clear*-t;omega
 refine jdh (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (hyo r) (pc0 r) (pc1 r) (pc2 r) (pc3 r) (pc4 r) (pc5 r) (pc6 r) (pc7 r) (pc8 r) (pc9 r) (fks r) (fkt r) (fku r) (fkv r) (fkw r) (fkx r) ?_ (fky r) (cqJ r) (cqJ r) (fzJ r) ?_ ?_ ?_ (fkz r) (hyh r) (hyi r) ?_ ?_ (hyk r) (fkA r) (hZW r) (fkB r) (fkC r) ?_ (hZX r) (k2w r) ?_ ?_ ?_ (fzK r) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (nip r) ?_ ?_ ?_ ?_ ?_ ?_ (hyl r) ?_ (fkD r) (fzL r) (nie r) (nif r) ?_ (hym r) ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear*-c r44 M q;omega
 ·clear*-r45;omega
 ·clear*-r47;omega
 ·clear*-O u x c r44 U M q;omega
 ·clear*-c n r44 q;omega
 ·clear*-c n r44 M q F;omega
 ·clear*-O c B C r43 r44 q;omega
 ·clear*-c p r43;omega
 ·clear*-c p r43;omega
 ·clear*-c A D r43 V;omega
 ·clear*-ex;omega
 ·clear*-ex;omega
 ·clear*-ey;omega
 ·clear*-ey;omega
 ·clear*-eu;omega
 ·clear*-ez;omega
 ·clear*-tv;omega
 ·clear*-previous;omega
 ·clear*-pa;omega
 ·clear*-pd;omega
 ·clear*-pb;omega
 ·clear*-pc;omega
 ·clear*-N;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je op j we;omega
 ·clear*-ex ey je op j we;omega
 ·clear*-ex ey je op j we;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je op we;omega
end
section
lemma dNU(r:Cell .qb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)(O:aaj .qb k l s a d o i b yy P R H T v):
 0<=grade .qb k l s a d o (a%2) i b yy P R H T v w:=by
 have q:=r.data.site
 have r3:=r.bs
 have M:=r.data.leading
 have D:=r.data.middle
 have p:=r.data.factor
 have r8:=r.data.wronskian
 have r9:=r.data.plane
 have S:=r.data.plane_upper
 have U:=r.data.determinant
 have V:=r.data.OU
 have j:=r.data.source
 have n:=r.data.second_source
 have F:=r.data.denominator
 have c:=r.data.second_factor
 have t:=r.data.second_wronskian
 have wa:=r.data.polar
 have wb:=r.data.polar_lower
 have wc:=r.data.leading_odd
 have u:=r.data.quartic
 have wd:=r.data.GW
 have x:=r.data.second_companion
 have wf:=r.data.parity37
 have A:=r.g0
 have wg:=r.g1
 have B:=r.node
 have wh:=r.par
 have wi:=r.s0
 have wj:=r.ke
 have wk:=r.lI
 have wl:=r.h0
 have wm:=r.hc
 have wn:=r.tp
 have wo:=r.ro
 have wp:=r.one
 have wq:=r.sharp
 have C:=r.sharper
 have tr:=r.tr
 have red:=r.red
 have wr:=r.yr
 have hh:=r.hh
 have la:=r.large
 obtain⟨r43,r44,r45,r46,r47,dy⟩:=r.ze rfl
 obtain⟨J,W,je,we,op⟩:=ahE r.raw rfl
 simp only[Tag.FL,VG.DJ] at op
 obtain⟨previous,Ext,old₁,old₂⟩:=O.2 rfl
 obtain⟨pa,pc⟩:=old₁ true
 obtain⟨pb,pd⟩:=old₁ false
 simp only[Tag.FL,score,ufZ,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 obtain⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have N:=spec.new
 simp only[Tag.extra] at N
 obtain⟨na,nb,⟨nc,nd⟩⟩:=N
 subst zd
 clear*-r eu ex ey ez je nc nd op pa pb previous q j n c t u x A B C r43 r44 r45 M D p tu tw ty we
 refine jda (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rB:=((xr)%2)) (rC:=((yr)%2)) (pc48 r) (pc0 r) (pc1 r) (pc2 r) (pc3 r) (pc4 r) (pc6 r) (pc7 r) (pc8 r) (pc9 r) (fks r) (fkt r) (fku r) (fkv r) (fkw r) (fkx r) ?_ (fky r) (hyq r) (cqJ r) (cqJ r) (fzJ r) ?_ ?_ ?_ ?_ (fkz r) (hyi r) ?_ (fkA r) (fkB r) (fkC r) ?_ (k2v r) (hZX r) ?_ ?_ (fzK r) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (hZY r) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (hyl r) ?_ ?_ (k2y r) (fkD r) (fzL r) (fzM r) ?_ ?_ ?_ (nik r) (nih r) ?_ ?_ ?_ ?_ ?_ ?_
 ·clear*-c r44 D p;omega
 ·clear*-r45;omega
 ·clear*-q j n c r44 M D p;omega
 ·clear*-q j n c r44 M D p;omega
 ·clear*-q j n c r44 M D p;omega
 ·clear*-c u r44 p;omega
 ·clear*-q c A B r43 r44 p;omega
 ·clear*-c x r43;omega
 ·clear*-c t C r43;omega
 ·clear*-ex;omega
 ·clear*-ex;omega
 ·clear*-ey;omega
 ·clear*-ey;omega
 ·clear*-eu;omega
 ·clear*-eu;omega
 ·clear*-ez;omega
 ·clear*-ez;omega
 ·clear*-ty;omega
 ·clear*-tu;omega
 ·clear*-tw;omega
 ·clear*-ex ey je op we;omega
 ·clear*-nc;omega
 ·clear*-nd;omega
 ·clear*-previous;omega
 ·clear*-pa;omega
 ·clear*-pb;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-nc;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-ex ey je op we;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-ex;omega
 ·clear*-ex;omega
 ·clear*-ex;omega
 ·clear*-ex;omega
 ·clear*-;omega
 ·clear*-ex;omega
end
end
end ProximityPrize.SubmissionBinaryLower.ubQ.KV
namespace ProximityPrize.SubmissionBinaryLower.ubQ.KV
set_option maxRecDepth 6400
set_option maxHeartbeats 1700000
open O5
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w:ℤ}
section
set_option maxHeartbeats 3900000 in
lemma jUi(r:Cell .lg o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w):
 0<=grade .lg k l s a d o (a%2) i b yy P R H T v w:=by
 simp only[grade]
 have N:=r.data.site
 have O:=r.bs
 have S:=r.data.leading
 have U:=r.data.middle
 have V:=r.data.factor
 have F:=r.data.wronskian
 have r9:=r.data.plane
 have c:=r.data.determinant
 have j:=r.data.OU
 have n:=r.data.denominator
 have p:=r.data.quartic
 have q:=r.data.second_companion
 have t:=r.g0
 have u:=r.node
 have x:=r.par
 have z:=r.ke
 have A:=r.h0
 have B:=r.tp
 have C:=r.ro
 obtain⟨r43,r44,r45,r46,r47,dy⟩:=r.ze rfl
 obtain⟨J,W,r48,r49,op⟩:=ahE r.raw rfl
 simp only[Tag.FL,VG.DJ] at op
 obtain⟨r50,r51,r52⟩:=op
 have D:=r.tr
 have M:=r.hh
 subst zd
 clear*-N c j n p q t u O x z A B C r44 r45 r48 r49 S r51 r52 D M U V F r9
 grind (liaSteps:=99880) (splits:=44) -ring
end
section
lemma jUj(r:Cell .np o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w):
 0<=grade .np k l s a d o (a%2) i b yy P R H T v w:=by
 simp only[grade]
 have D:=r.data.site
 have J:=r.data.middle
 have M:=r.data.factor
 have N:=r.data.wronskian
 have O:=r.data.plane
 have j:=r.data.plane_upper
 have n:=r.data.OU
 have p:=r.data.source
 have q:=r.data.second_source
 have t:=r.data.second_factor
 have u:=r.data.quartic
 have x:=r.data.GW
 have z:=r.tp
 have A:=r.ro
 obtain⟨r43,r44,r45,r46⟩:=r.nz rfl
 have B:=r.tr
 have C:=r.hh
 obtain⟨xr,yr,uu,zz,ex,ey,eu,ez,t1,t2,spec⟩:=r.raw.atPlace
 have c:=spec.prod rfl
 clear*-ex c D j n p q t u x z A r43 r44 r45 r46 B C J M N O
 grind -ring
end
section
lemma eOT(r:Cell .ns o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w):
 0<=grade .ns k l s a d o (a%2) i b yy P R H T v w:=by
 simp only[grade]
 have x:=r.bs
 have z:=r.data.leading
 have A:=r.data.middle
 have B:=r.data.wronskian
 have C:=r.data.plane
 have c:=r.data.plane_upper
 have j:=r.data.determinant
 have n:=r.data.OU
 have p:=r.data.second_factor
 have q:=r.data.polar
 have t:=r.par
 obtain⟨r43,r44,r45,r46⟩:=r.nz rfl
 obtain⟨xr,yr,uu,zz,ex,ey,eu,ez,t1,t2,spec⟩:=r.raw.atPlace
 have u:=spec.new
 simp only[Tag.extra] at u
 obtain⟨hg,hh,hx,hy,hu,hz⟩:=u
 clear*-ex hg hh hu hx hy hz c j n p q x t r44 r46 z A B C
 grind -ring
end
end ProximityPrize.SubmissionBinaryLower.ubQ.KV
namespace ProximityPrize.SubmissionBinaryLower.ubQ.KV
lemma charge{c:Tag}{o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w:ℤ}(r:Cell c o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)
 (p:aaj c k l s a d o i b yy P R H T v):0<=grade c k l s a d o (a%2) i b yy P R H T v w:=by
 cases c with
 | pa=>exact jUg r p
 | pb=>exact ch5 r p
 | qa=>exact jUh r p
 | qb=>exact dNU r p
 | lg=>exact jUi r
 | ea=>exact dNV r p
 | eb=>exact dNW r p
 | ag3=>exact eOR r p
 | ha=>exact eOS r p
 | hb=>exact dNX r p
 | four=>exact dNY r p
 | aaD=>exact bu0 r p
 | np=>exact jUj r
 | nq=>exact aXH r p
 | nr=>exact bCc r p
 | ns=>exact eOT r
end ProximityPrize.SubmissionBinaryLower.ubQ.KV
end UnitCpCharge60
section UnitCpTotal60
namespace ProximityPrize.SubmissionBinaryLower.ubQ.KV
section
open Polynomial ubl lY Fl Hv
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
open O5
set_option maxHeartbeats 1800000
set_option maxRecDepth 6400
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation "∂" => rationalDerivative
local notation "deg" => jO
attribute [local irreducible] jF
private lemma bWR(p:K[X])(a:p≠0):ji p≠0:=
 fun z=>a ((IsFractionRing.injective K[X] E) (by simpa [ji] using z))
variable {D:kA}{s:pX D}{p q:K[X]}{R T:E}{r:K[X]}
 {A:CQ s p q R T}{c:Tag}{v w:G}
lemma lXc(A:CQ s p q R T)(g:D.gj 1≠0):
 4*(height A+(A.lU.den.natDegree:ℤ))<=((D.gj 2).natDegree:ℤ)+(((D.gj 1).natDegree:ℤ)-2097152)-
  2*deg A.lU.next:=by
 have h:jF≠0:=by
  intro z
  have d:=UZ
  rw[z,natDegree_zero] at d
  omega
 have e:ji A.Y≠0:=
  bWR _ (uic (c:=C A.eta) A.lU.coprime).ne_zero
 have f:St D=A.lU.next^2*ji A.Y:=A.lU.factor
 have a:=congrArg jO f
 unfold St at a
 rw[ufz (bWR _ (mul_ne_zero D.GV g)) (bWR _ h),
   EU (pow_ne_zero 2 A.lU.next_ne) e,El A.lU.next_ne,
   spatialDegree_algebraMap,spatialDegree_algebraMap,spatialDegree_algebraMap,
   natDegree_mul D.GV g,UZ] at a
 have b:4*max A.lU.num.natDegree A.lU.den.natDegree<=A.Y.natDegree:=
  dsa (C A.eta) A.lU.num A.lU.den (natDegree_C _) A.lU.abU
 unfold height
 omega
private lemma eco(A:CQ s p q R T):524288<=A.nu.natDegree:=by
 let U:=((Polynomial.X:K[X])+(C A.eta)^2*Polynomial.X^2)
 have right:((C A.gamma)^4*U).natDegree<=2:=by
  have t:U.natDegree<=2:=by
   have a:=natDegree_add_le (Polynomial.X:K[X]) ((C A.eta)^2*Polynomial.X^2)
   have b:=natDegree_mul_le (p:=(C A.eta)^2) (q:=(Polynomial.X:K[X])^2)
   simp only[natDegree_pow,natDegree_C,natDegree_X,mul_zero,zero_add,mul_one] at a b
   exact a.trans (max_le (by decide) b)
  have d:=natDegree_mul_le (p:=(C A.gamma)^4) (q:=U)
  rw[natDegree_pow,natDegree_C,mul_zero,zero_add] at d
  exact d.trans t
 have c:jF=A.nu^4+(C A.gamma)^4*U:=A.loc
 have d:=natDegree_add_le (A.nu^4) ((C A.gamma)^4*U)
 rw[<-c,UZ,natDegree_pow] at d
 omega
lemma i8a(A:CQ s p q R T)(m:R≠0)(g:T≠0)
  (norm:(D.f1.map ji).eval (Ec s)/ji (D.gj 2)=
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  (k:CQ.aea D s-2097152<4*jO R)
  (r:jO T+524288<=jO R):
  deg R=deg T+524288:=by
 have f:=A.u2l g norm
 have c:A.nu.natDegree=524288:=by
  have u:=eco A
  let U:=((Polynomial.X:K[X])+(C A.eta)^2*Polynomial.X^2)
  have right:((C A.gamma)^4*U).natDegree<=2:=by
   have t:U.natDegree<=2:=by
    have a:=natDegree_add_le (Polynomial.X:K[X]) ((C A.eta)^2*Polynomial.X^2)
    have b:=natDegree_mul_le (p:=(C A.eta)^2) (q:=(Polynomial.X:K[X])^2)
    simp only[natDegree_pow,natDegree_C,natDegree_X,mul_zero,zero_add,mul_one] at a b
    exact a.trans (max_le (by decide) b)
   have d:=natDegree_mul_le (p:=(C A.gamma)^4) (q:=U)
   rw[natDegree_pow,natDegree_C,mul_zero,zero_add] at d
   exact d.trans t
  have e:jF=A.nu^4+(C A.gamma)^4*U:=A.loc
  have j:((C A.gamma)^4*U).natDegree<(A.nu^4).natDegree:=by rw[natDegree_pow];omega
  have d:=natDegree_add_eq_left_of_natDegree_lt j
  rw[<-e,UZ,natDegree_pow] at d
  omega
 have l:ji A.nu≠0:=by
  intro z
  have nu:A.nu=0:=(IsFractionRing.injective K[X] E) (by simpa [ji] using z)
  rw[nu,natDegree_zero] at c
  omega
 have n:jO R<=jO T+524288:=by
  by_contra! h
  have j:jO (ji A.nu*T)<jO R:=by
   rw[EU l g,spatialDegree_algebraMap,c]
   omega
  obtain⟨un,eq⟩:=usV (mul_ne_zero l g) m j
  rw[add_comm] at un eq
  have o:=f.2.resolve_left un
  omega
 exact le_antisymm n r
lemma hNO
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (b:A.P=0):height A=(max B.num.natDegree B.den.natDegree:ℤ)-A.lU.den.natDegree:=by
 obtain⟨u,un,hd,hn,_⟩:=A.u1t B b
 have a (p:K[X]):(C u*p).natDegree=p.natDegree:=by
  by_cases h:p=0
  ·rw[h,mul_zero]
  rw[natDegree_mul (C_ne_zero.mpr un) h,natDegree_C,zero_add]
 rw[hd,hn,a,a]
 rfl
lemma Pass.QZ(j:Pass A r c v w)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q):
 A.P=0->v≠0 /\
   jO v<=c.FL.cap ((CQ.aea D s-2097152)/2+2*jO T)
    ((max B.num.natDegree B.den.natDegree:ℤ)-A.lU.den.natDegree) (jO R) /\
   ∀ x:L,
    let o:=ord x (ext A.lU.next)
    let l:= -ord x (ext (Uy s q r))
    let a:=ord x (ext (ji (D.gj 2)))
    let g:=ord x (ext (ji A.G))
    let z:=ord x (ext (ji B.den))
    let H:=ord x (ext (PE p q r))
    ∃ J W:ℤ,2*J=o-l+2*z-2*a/\2*W=H-2*a /\
     c.FL.DJ (g-z) J W (ord x (ext R)) (ord x (ext T)) (ord x v):=by
 intro b
 refine⟨j.vn,by rw[<-hNO B b];exact j.vc,?_⟩
 intro x
 obtain⟨u,un,hd,_⟩:=A.u1t B b
 have d:ord x (ext (ji B.den))=ord x (ext (ji A.lU.den)):=by
  rw[hd,map_mul,map_mul,sC x ((_root_.map_ne_zero ext).mpr (bWR _ (C_ne_zero.mpr un)))
   ((_root_.map_ne_zero ext).mpr (bWR _ A.lU.abU)),uiZ,zero_add]
 dsimp only
 rw[d]
 exact ahE (j.Sp x) (j.abl.mpr b)
lemma lvU(A:CQ s p q R T)
  (p0:s.P0≠0)(d:q≠0)(r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (a:q^2=(D.gj 2*D.gj 1).derivative)(b:r^2=(D.gj 1*D.gj 0).derivative)
  (norm:(D.f1.map ji).eval (Ec s)/ji (D.gj 2)=
   (ji jF)^3*R^4+(ji jF)^4*T^4)(o:ℤ)
  (g:o=deg A.lU.next+2*(A.lU.den.natDegree:ℤ))
  (f:(q.natDegree:ℤ)=1048576+o):
  2*distance A=deg (ji q*Uy s q r)-2*o:=by
 have c:=A.bQE r p0 p2 a b norm
 have e:=ukT s p0 q r a b
 rw[EU (bWR _ d) e,spatialDegree_algebraMap,A.bsm r p2 a b norm,
   EU A.lU.next_ne (pow_ne_zero 2 c),El c]
 unfold distance
 omega
end
section
open Polynomial ubl lY Fl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open O5
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 4900
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
private lemma nz(p:K[X])(a:p≠0):ji p≠0:=
 fun z=>a ((IsFractionRing.injective K[X] E) (by simpa [ji] using z))
attribute [local irreducible] jF
private noncomputable def support (u:G):Finset L:=
 (ratModel u).num.roots.toFinset∪(ratModel u).denom.roots.toFinset
private lemma ujZ(u:E)(a:u≠0)(s:Finset L)(h:support (ext u)⊆s):
  (∑ x∈s,ord x (ext u))=jO u:=by
 rw[ujp _ _ (Finset.subset_union_left.trans h) (Finset.subset_union_right.trans h)]
 exact uec jK u a
lemma collect{D:kA}{s:pX D}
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
  0<=grade c k l f a d o z i b y (jO A.P) (jO R) D.n3 (jO T)
   (c.FL.cap ((CQ.aea D s-2097152)/2+2*jO T) (height A) (jO R))
   (slit72 c (c.limit (CQ.aea D s) (distance A) (height A))
    (a+2*jO R-(k+4*(D.n3:ℤ))/2) (height A+jO R-distance A)):=by
 let k:=PE p q r
 let u:=Uy s q r
 let a:=ji (D.gj 2)
 let Φ:=ext (A.ag5 B)
 let wf:=(ratModel Φ).denom.roots.toFinset
 let wa:=support (ext k)∪support (ext u)
 let wb:=support (ext B.next)∪(support (ext A.P)∪support (ext a))
 let V:=((D.gj 2).map jK).roots.toFinset
 let O:=(wf∪uil D)∪((ui8 D∪V)∪support (ext A.lU.next))
 let den:=ji A.lU.den
 let S:=support (ext den)∪(support v∪((support (ext R)∪support (ext T))∪support w))
 let set:=(wa∪wb)∪(O∪S)
 have ck:support (ext k)⊆set:=
  Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)
 have cu:support (ext u)⊆set:=
  Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left)
 have cf:support (ext B.next)⊆set:=
  Finset.subset_union_left.trans (Finset.subset_union_right.trans Finset.subset_union_left)
 have cp:support (ext A.P)⊆set:=Finset.subset_union_left.trans
  (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_left))
 have ca:support (ext a)⊆set:=Finset.subset_union_right.trans
  (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_left))
 have n:O⊆set:=Finset.subset_union_left.trans Finset.subset_union_right
 have t:S⊆set:=Finset.subset_union_right.trans Finset.subset_union_right
 have cd:support (ext den)⊆set:=Finset.subset_union_left.trans t
 have cv:support v⊆set:=Finset.subset_union_left.trans (Finset.subset_union_right.trans t)
 have wc:support (ext R)∪support (ext T)⊆set:=
  Finset.subset_union_left.trans (Finset.subset_union_right.trans (Finset.subset_union_right.trans t))
 have cw:support w⊆set:=
  Finset.subset_union_right.trans (Finset.subset_union_right.trans (Finset.subset_union_right.trans t))
 have cr:support (ext R)⊆set:=Finset.subset_union_left.trans wc
 have wh:=ujZ T Tn set (Finset.subset_union_right.trans wc)
 have rs:=ujZ R Rn set cr
 have ct:wf⊆set:=Finset.subset_union_left.trans (Finset.subset_union_left.trans n)
 have cc:uil D⊆set:=Finset.subset_union_right.trans (Finset.subset_union_left.trans n)
 have co:ui8 D∪V⊆set:=Finset.subset_union_left.trans (Finset.subset_union_right.trans n)
 have cl:support (ext A.lU.next)⊆set:=Finset.subset_union_right.trans (Finset.subset_union_right.trans n)
 have ks:=ujZ k (ukF s p q r p2 q2 r2) set ck
 have us:=ujZ u (ukT s p0 q r q2 r2) set cu
 have fs:=ujZ B.next B.next_ne set cf
 have ts:=uxK Φ set ct
 have J:=uo9 D cap set cc
 have F:=umP D set
 have H:=ujZ a (nz _ D.GV) set ca
 have W:(∑ x∈set,ord x (ext a))=((D.gj 2).natDegree:ℤ):=by
  dsimp only[a] at H
  rw[spatialDegree_algebraMap] at H
  exact H
 let z:ℤ:=(sY.denominator (D.gj 2)).natDegree
 let M (x:L):=ord x (ext a)%2
 have we:(∑ x∈set,M x)=z:=by
  have h:=unq jK (D.gj 2) D.GV set
   (Finset.subset_union_right.trans co)
  unfold z
  rw[h,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only[M,a]
  rw[LD];omega
 let b:=TN D
 have bs:(∑ x∈set,b x)=(D.n1:ℤ):=urE D set (Finset.subset_union_left.trans co)
 have ls:=ujZ A.lU.next A.lU.next_ne _ cl
 let f (x:L):=((-ord x Φ).toNat:ℤ)
 have zs:(∑ x∈set,f x)=((A.aUw B):ℤ):=by
  dsimp only[f]
  rw[<- Nat.cast_sum,ts]
  rfl
 have pn (x:L):f x=max 0 (-ord x Φ):=by dsimp only[f];omega
 let N (x:L):=ord x (ext k)-4*PA D x
 have vs:(∑ x∈set,N x)=jO k-4*(D.n3:ℤ):=by
  dsimp only[N]
  rw[Finset.sum_sub_distrib,<- Finset.mul_sum,ks,J]
 have ds:(∑ x∈set,ord x (ext den))=(A.lU.den.natDegree:ℤ):=by
  have h:=ujZ den (nz _ A.lU.abU) set cd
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
  exact ujZ A.P h set cp
 have wg (x:L)(_:x∈set):
   0<=grade c (N x) (-ord x (ext u)) (f x) (ord x (ext a)) (ord x (ext B.next))
    (ord x (ext A.lU.next)) (M x) (Fb D x) (b x) (ord x (ext den))
    (ord x (ext A.P)) (ord x (ext R)) (PA D x) (ord x (ext T)) (ord x v) (ord x w):=by
  obtain⟨e,m,π₀,rw₀⟩:=site A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap g x j
  rw[pn]
  exact charge rw₀ (al9 A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap g x j)
 have U:=Finset.sum_nonneg wg
 have wd:=lWv c set N (fun x=> -ord x (ext u)) f (fun x=>ord x (ext a))
    (fun x=>ord x (ext B.next)) (fun x=>ord x (ext A.lU.next)) M (Fb D) b
    (fun x=>ord x (ext den)) (fun x=>ord x (ext A.P)) (fun x=>ord x (ext R)) (PA D)
    (fun x=>ord x (ext T)) (fun x=>ord x v) (fun x=>ord x w)
 rw[wd,vs,Finset.sum_neg_distrib,us,zs,W,fs,ls,we,bs,ds,ps,rs,J,wh,dv,dw] at U
 exact lWu _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ U F j.vc (by simpa only[sub_add_cancel] using j.lc72)
