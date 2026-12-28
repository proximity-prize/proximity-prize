import ProximityPrize.SubmissionBinaryLower.CpTree60r
import ProximityPrize.SubmissionBinaryLower.CpPrior60
local macro "om955" xs:ident* : tactic => `(tactic| (clear * - $xs*; omega))
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
set_option maxRecDepth 9200
set_option maxHeartbeats 8190000
open ucs
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w:ℤ}
theorem row_r (r:Cell .nr o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .nr k l s a d o i b yy P R H T v):
 0≤grade .nr k l s a d o (a%2) i b yy P R H T v w:=by
 have r0:=r.data.site
 have r3:=r.bs
 have r5:=r.data.leading
 have r6:=r.data.middle
 have r7:=r.data.factor
 have r8:=r.data.wronskian
 have r9:=r.data.plane
 have r10:=r.data.plane_upper
 have r11:=r.data.determinant
 have r12:=r.data.companion
 have r13:=r.data.source
 have r15:=r.data.second_source
 have r17:=r.data.denominator
 have r18:=r.data.second_factor
 have r19:=r.data.second_wronskian
 have r20:=r.data.polar
 have r21:=r.data.polar_lower
 have r22:=r.data.leading_odd
 have r23:=r.data.quartic
 have r24:=r.data.fourth
 have r25:=r.data.second_companion
 have r26:=r.data.parity37
 have r27:=r.g0
 have r28:=r.g1
 have r29:=r.node
 have r30:=r.par
 have r31:=r.s0
 have r32:=r.ke
 have r33:=r.boost
 have r34:=r.h0
 have r35:=r.hc
 have r38:=r.tp
 have r39:=r.ro
 have r40:=r.one
 have r41:=r.sharp
 have r42:=r.sharper
 have tr:=r.tr
 have red:=r.red
 have yr0:=r.yr
 have hh:=r.hh
 have la:=r.large
 obtain ⟨r43,r44,r45,r46⟩:=r.nz rfl
 have nonzero:=pr.1 rfl
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have ext₀:=spec.quo rfl
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨na,nb,⟨nc,nd⟩⟩:=he
 clear * - eu ex ext₀ ey ez hh na nb nc nd nonzero r0 r10 r11 r12 r13 r15 r17 r18 r19 r20 r21 r23 r24 r25 r26 r27 r28 r29 r3 r30 r31 r32 r33 r34 r35 r38 r39 r40 r41 r42 r43 r44 r45 r46 r5 r6 r7 r8 r9 red tr tu tv tw tx ty tz yr0
 suffices hsol:0≤4*k-l-5*s+a+d+2*o-(a%2)+16*i-3*b+4*yy-R+2*v+P by simp only[grade];(om955 hsol)
 refine tree_r (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (y:=y) (g₁:=g₁) (zd:=zd) (P:=P) (rA:=((-yy+g)%2)) (rB:=((xr)%2)) (rC:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·(om955 r0)
 ·(om955 r3)
 ·(om955 r3)
 ·(om955 r0)
 ·(om955 r0)
 ·(om955 r34)
 ·(om955 r35)
 ·(om955 hh)
 ·(om955 r5)
 ·(om955 r5)
 ·(om955)
 ·(om955)
 ·(om955 r9)
 ·(om955 r10 r8)
 ·(om955 r11)
 ·(om955 r11 r9)
 ·(om955 r15 r18)
 ·(om955 r15 r18)
 ·(om955 r13)
 ·(om955 r13)
 ·(om955 r28)
 ·(om955 r6 r7)
 ·(om955 r27)
 ·(om955 r31)
 ·(om955 r17)
 ·(om955 yr0)
 ·(om955 red)
 ·(om955 r43)
 ·(om955 r44)
 ·(om955 r46 r7 r8)
 ·(om955 r38)
 ·(om955 r39)
 ·(om955 r24)
 ·(om955 r23 r7)
 ·(om955 r23 r6 r7 r9)
 ·(om955 r12 r8)
 ·(om955 r10 r12 r8 r9)
 ·(om955 r21 r8)
 ·(om955 r10 r21 r8 r9)
 ·(om955 r20 r8)
 ·(om955 r0 r18 r27 r29)
 ·(om955 r0 r18 r28 r29)
 ·(om955 r0 r3 r33 r5)
 ·(om955 r0 r3 r33)
 ·(om955 r0 r11 r3 r40 r9)
 ·(om955 r0 r26 r5)
 ·(om955 r18 r25)
 ·(om955 r18 r25)
 ·(om955 r18 r19 r41 r8)
 ·(om955 r18 r19 r42)
 ·(om955 r8 tr)
 ·(om955 ex)
 ·(om955 ex)
 ·(om955 ey)
 ·(om955 ey)
 ·(om955 eu)
 ·(om955 eu)
 ·(om955 ez)
 ·(om955 ez)
 ·(om955 tx)
 ·(om955 ty)
 ·(om955 tz)
 ·(om955 tu)
 ·(om955 tv)
 ·(om955 tw)
 ·(om955 ext₀)
 ·(om955 nc)
 ·(om955 nd)
 ·(om955 nonzero)
 ·(om955)
 ·(om955)
 ·(om955 ext₀)
 ·(om955)
 ·(om955)
 ·(om955 nc)
 ·(om955)
 ·(om955)
 ·(om955 nd)
 ·(om955)
 ·(om955 eu ex na nb)
 ·(om955 ex)
 ·(om955)
 ·(om955 na)
 ·(om955 nb)
 ·(om955)
 ·(om955)
 ·(om955 nb)
 ·(om955 eu ex nb)
 ·(om955)
 ·(om955)
 ·(om955)
 ·(om955)
 ·(om955)
 ·(om955)
 ·(om955)
 ·(om955 ex)
 ·(om955)
 ·(om955)
 ·(om955)
 ·(om955)
 ·(om955)
 ·(om955)
 ·(om955)
 ·(om955 r18 r30 r32)
 ·(om955 eu ex na nb)
 ·(om955 na)
 ·(om955 r45)
 ·(om955 nb)
 ·(om955)
 ·(om955 eu ex nb r18 r30)
 ·(om955 eu ex nb r18 r30)
 ·(om955)
 ·(om955 eu ex na nb)
 ·(om955 na r32)
 ·(om955 r32)
 ·(om955 eu ex na nb)
 ·(om955 r32)
 ·(om955 eu ex nb r18 r30 r32)
 ·(om955 r32)
 ·(om955)
 ·(om955)
 ·(om955 ex)
 ·(om955)
 ·(om955)
 ·(om955)
 ·(om955 ex)
 ·(om955 na)
 ·(om955 nb r32)
 ·(om955 nb)
 ·(om955)
 ·(om955)
 ·(om955 r45)
 ·(om955 r45)
 ·(om955 na nb r45)
 ·(om955 r45)
 ·(om955 na)
 ·(om955 r45)
 ·(om955 na)
 ·(om955 r45)
 ·(om955 eu ex nb)
 ·(om955)
 ·(om955 eu ex na nb)
 ·(om955 na r18 r30)
 ·(om955 r32)
 ·(om955)
 ·(om955 ex)
 ·(om955 na)
 ·(om955 r32)
 ·(om955)
 ·(om955 r32)
 ·(om955 r32)
 ·(om955)
 ·(om955)
 ·(om955 eu ex nb)
 ·(om955 ex nb)
 ·(om955 r18 r30 r32)
 ·(om955 ex nb)
 ·(om955)
 ·(om955 ex)
 ·(om955 nb)
 ·(om955 r45)
 ·(om955 eu ex nb r18 r30)
 ·(om955 nb r45)
 ·(om955)
 ·(om955 ex r18 r30)
 ·(om955 na nb)
 ·(om955 nb)
 ·(om955)
 ·(om955 ex nb)
 ·(om955 ex)
 ·(om955 eu ex na nb)
 ·(om955)
 ·(om955)
 ·(om955)
 ·(om955 na r45)
 ·(om955 nb)
 ·(om955)
 ·(om955)
 ·(om955)
 ·(om955)
 ·(om955 eu ex na nb)
 ·(om955)
 ·(om955 eu ex na nb)
 ·(om955 nb r32)
 ·(om955 eu ex na nb)
 ·(om955 nb r32)
 ·(om955 eu ex nb)
 ·(om955)
 ·(om955 eu ex nb)
 ·(om955 ex)
 ·(om955)
 ·(om955 r32)
 ·(om955)
 ·(om955 r32)
 ·(om955 r32)
