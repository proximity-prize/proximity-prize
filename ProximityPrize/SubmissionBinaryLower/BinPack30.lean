import ProximityPrize.SubmissionBinaryLower.CrossArithmeticNq67
import ProximityPrize.SubmissionBinaryLower.CpBoost62
import ProximityPrize.SubmissionBinaryLower.BinPack00
import ProximityPrize.SubmissionBinaryLower.Arrays85
import ProximityPrize.SubmissionBinaryLower.IntSum67
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 12000
section
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem uBCl (r:Cell .nq o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .nq k l s a d o i b yy P R H T v)
 (exc:ℤ) (exc0:0≤exc) (exc1:e=1→i=0→H=0→0<a→1≤exc)
 (common67:d+2*min g g₁≤P)
 (pole66:e=1→i=0→a=1→h=0→m≤1):
 0≤5*k-3*l-6*s+4*a+3*o-4*(a%2)+20*i-1*b+6*P-4*R+2*H+4*w:=by
 have old62:=row_q r pr
 simp only[grade] at old62
 have score62:=row62q r pr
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
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨na,nb,⟨nc,nd,ne,nf,ng⟩⟩:=he
 refine uDkh (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (y:=y) (g₁:=g₁) (zd:=zd) (P:=P) (rA:=((xr+uu)%2)) (rB:=((xr)%2)) (rC:=((-yy+g)%2)) (rD:=((yr)%2)) (rE:=((-yy+g+xr+yr)%2)) (exc:=exc) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r3;omega
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r35;omega
 ·clear * - hh;omega
 ·clear * - r5;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r15 r18;omega
 ·clear * - r13;omega
 ·clear * - r28;omega
 ·clear * - r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r31;omega
 ·clear * - r17;omega
 ·clear * - yr0;omega
 ·clear * - r43;omega
 ·clear * - r44;omega
 ·clear * - r38;omega
 ·clear * - r39;omega
 ·clear * - r24;omega
 ·clear * - r23 r6 r7 r9;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r18 r25;omega
 ·clear * - r18 r19 r41 r8;omega
 ·clear * - r18 r19 r42;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - tx;omega
 ·clear * - tw;omega
 ·clear * - nb;omega
 ·clear * - nonzero;omega
 ·clear * - ;omega
 ·clear * - nb;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - nd;omega
 ·clear * - r18 r30;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - eu ex na;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ex r45;omega
 ·clear * - r45;omega
 ·clear * - r32;omega
 ·clear * - ex;omega
 ·clear * - old62;omega
 ·clear * - score62;omega
 ·clear * - r26 r32 r0 r11;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r29 r18 r0;omega
 ·clear * - r29 r18 r0;omega
 ·clear * - r32 r30 r18 r45 na nb nc nd ne nf ng;omega
 ·clear * - r0 r7 r6 r5 r13;omega
 ·clear * - r33 r0 r3 r5 r11;omega
 ·clear * - common67;omega
 ·clear * - pole66 r0 r7;omega
 ·clear * - r20 r8;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end
section
open ProximityPrize.SubmissionBinaryLower.Ar85
open ProximityPrize.SubmissionBinaryLower.IntSum67.Hdr74
open ProximityPrize.SubmissionBinaryLower.IntSum67.ubO
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option maxRecDepth 19000
private def bKA:=tree85 jP (fun _=>(wRl 0)) (fun i=>[(wRl),(wUU),(wHz),((fun t=>jD (t%268435456) (t >>> 28))),(wPE),(wDX),(wU),(wAZ),(wHs),(wS),(wFE),(wI5),(wAJ),(wAU),(wMN),(wLV),(wEC),(wIa),(wBe),(wI8),(wFj),(wD2),(wD9),(wKl),(wHy),(wJY),(wGT),(wKp),(wQn),(wLY),(wB4),(wB5),(wN9),(wB7),(wAs),(wBE),(wZ1)].getD i (wRl)) (wRl) 6 1 6
set_option maxHeartbeats 140000000 in
private theorem uDrP {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rC rD rE rG:ℤ}
 (a4:0≤ i)
 (a2:0≤ -i+e)
 (t:0≤ H)
 (S:0≤ a)
 (E:0≤ a-z)
 (f2:0≤ z)
 (c2:0≤ 1-z)
 (h0:0≤ m)
 (g7:0≤ 2*o+4*g-m)
 (W:0≤ k+2*i-m)
 (c3:0≤ 1+2*d-o)
 (q:0≤ -a-2*d+3*o+i)
 (f1:0≤ g)
 (d1:0≤ s)
 (I:0≤ yy)
 (J:0≤ -g∨0≤ -yy)
 (c1:0≤ -l+2*s-o)
 (n:0≤ k+3*i+T)
 (V:0≤ 1+4*T+π₀)
 (g8:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (f5:0≤ -2*l+4*i+3*m)
 (g0:0≤ 2*a+2*i+4*R+m)
 (C:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (b9:0≤ -b∨0≤ -a∨0≤ -2+a∨0≤ 1+k∨0≤ R)
 (P:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g)
 (r:0≤ -k+2*a+4*R-4*H+2*xr)
 (f9:0≤ k-2*a-4*R+4*H-2*xr)
 (y:0≤ l+2*a-o+4*R-2*g+2*yr)
 (A:0≤ -xr∨0≤ -yr)
 (j:0≤ 1-R-T+v)
 (g9:0≤ 9*k-4*s+3*a+d-z+30*i-2*b+4*v)
 (a8:0≤ 6*k+2*a-z+20*i-b+3*H+4*v)
 (g3:0≤ 1-rA)
 (e1:0≤ -R-T+v+rA)
 (f7:0≤ rC)
 (d4:0≤ -1-o∨0≤ o)
 (G:0≤ -i∨0≤ -1+i)
 (a1:0≤ -H∨0≤ -1+H)
 (m6:0≤ -k-2*z+2*rC∨0≤ -4+k+2*z-2*rC)
 (e2:0≤ -o∨0≤ -1+o)
 (d7:0≤ -z∨0≤ -1+z)
 (k8:0≤ -4-k-2*z+2*rC∨0≤ k+2*z-2*rC)
 (k7:0≤ -k+xr-rC∨0≤ -2+k-xr+rC)
 (l1:0≤ -4-R-T+rA∨0≤ 2+R+T-rA)
 (k3:0≤ -2-k-R-T-rA∨0≤ k+R+T+rA)
 (ub3:0≤ 1-i)
 (ubn:0≤ 1-b)
 (ubd:0≤ -b∨0≤ i-1)
 (ub0:0≤ (2)-(g-yy-rG)∨0≤ (g-yy-rG)-(4))
 (ubp:0≤ (0)-(g-yy-rG)∨0≤ (g-yy-rG)-(2))
 (plusflat:0≤ -rG)
 (plusflatx:0≤ -rC)
 (plusrG:0≤ rG∧0≤ 1-rG):
 0≤11*k+3*s+6*a+1*o+46*i-13*b+20*H+10*v:=by
 by_contra! bad62
 exact IntSum67.sumFalse
  (ebd k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rC rD rE rG)
   jFF6
  (jP 47 (bKA 0x711a41aa413f0d14867e0a3a00024160499d2fb1a95c026617e05c9f9959012eae26027ca20001f85829e6d4e87c9cd2a04dc0394e34300fa6a98840a035538502474e040d28817c2fce77e82cc8c6e35702d4b9e9d427822df25e131f87b836c61c031383b8eec36e0faf807013da743f03e35e00b785b8031ea1df40e4c5043911301ff9138c14c00f847c686f800a273bc98b34c22c748b8064c07f8728f13c475020d0209260e7fe728e36c46c01cef00a158e0ac3f4274f045be4bc263f0f706d8c3806270771dd86dc1f5f00e027b4e87e07c6bc016f0b70063d43be81c98a087ea041a04124c1d5f8e36c46c01cef00a158c0903e52c44e18146003e087c341be000a2743ecc9822c3922d0064de1997cf62b1056047a73e49cd04a991810ab96b253ce775659af14fbd9581ce1a1fe7181808f90737e541128ef851348015ee74398e74e3256015ec07386a7fc0214047af27282a739c21a9d483e747d0ce2fbb501ce159dc846e09ca85c1cf021381c02041679d1f9b03312722316b3d30dbc3537d02112a603fd1728618616408a44620e046064786342161c038e7faa6375a22e39579501c6a980ff138cf6251089bf0904b8620007821f0d080189cef930af4204340b4019378685f15244c07fd9ceb1361ac6c029f2725841a538de8e9744cb96b58d3e448b1073c04758c06744c07f13cae844a980ff9c0438e4121c7202644c4581370c8e439642df40b1cff54c70d221c676997058d5301fe2813e842922e2860c3059011444610701180c87861a105870071d1fdd6445c394bca4070d53788c3fb128a584825c310003c10f868400c4e87d7a1021a05a00c9bc2e23aa96ce1d609b0358360053c9384b020d0a706f4753ee58b5834f84482c4073d0b1b113788e3f214a700870e4090e1c804c44c22c04dc190e438b20b7d0163a3fc3444386734cb4161aa6f1246e8d2bc1cc0bc129e1d45002d81d44b00b0014e06858fe14ee743ed1c7988b9235d1b26228bd05f9c468f4848189d2fd28e0f00811fc2007980af227e6a933f1515c2b940048af8933a5d8c05f9bc2e073864278d2155c08fc7c71f8c467c0d020a74be8d513c1460ff0040d634300fccac80975713013e510000fc2c14f36a743e4e695026e01ca71a1807c694836113c78399c76088021c870708cce87cce3b110919f0310ba0bf388d1e9090313a5fa51c1e01023f8400f155303f0ce3fc38824f013c8604b60829d2fa3569333dc0b80e39) (bKA 0x29565cb972e6118acd03ecd381cf166e82740040227e2e5ce97faf339e3a4bb5504063c051d23c3f0fb3005fa84813e22f0fb5333a5fad2557c08f80501c68561f71b397c409e997041800c5e20a31d2fdae39e0b840f01ed70c24e6319d79009f358210022e414f9d2fdac64f0b11f2e020ab1a1887e33362798b08000ac2ac93ce97ee8d3cccdc03056302a0f918cd6ae02798584005570a79d2fda8c9c25713db8070ac68601faa5bc0be09e46082280142d006b53a5fbe477c16e8bfb7012758d0d43ee132c5931999ed489e2a53148548804090d40409f091d1f75824d9544a404fc368f8e14da33c20c23927c56580b8159120484a24d94fc383abe47426cdcafd2e009f8831732692c03295856f0561a618461a18414c342c208209f070843abeb78956216b35942013f1221ee02bd44de6d44800ce2d2424549444623600747a5409717d61a0013e1c41e63332da790051c54a4280a91008023020a69cc9d2fb38279b44009f86cffa0867a290bf85c20d24b821d03033b13ade5cac8a79a039e172bd62c999dab44e28a4502864080820b3ce97df52a0aee94a94013f0c5ef319daba138a29140a190202082a79d2f8b52b057ba51528027e19bbe3012f78e617894f3aa805b0ea96058029c34b1fce974eef315c0338d7ad1d6c027c4373cc999d9b44e70e9ce84000ca8a0f73a5ef6324981cf0a5bf42710d69484f980950f8cbae4eb7e2d4102b280e784cd72d779983e5409f1d6fc4b0c12501cf0799eb132c6633dc86c44f3c3612c22013c1c30747c9a761404ac66a672c013f0d98f3b19b6e28899c68929f843a3f24d09b06e0285a972804fc2d5fc3405b5629d9311b333320e0c90493cce0cc757d3b1d406ac11dace567c99809f882b759333b6689ce19038e84001fb9d2fb6a6419d935a24027e16abe66772d139c32071d08003f73a5fcd5284bb26b44804fc2d578d2906c2278f07338ec110047839d2f8cc760a01258cca67b06217117181033b7fa90394e33))
  ⟨⟨⟨⟨⟨a4,⟨a2,t⟩⟩,⟨S,⟨E,f2⟩⟩⟩,⟨⟨c2,⟨h0,g7⟩⟩,⟨⟨W,c3⟩,⟨q,f1⟩⟩⟩⟩,⟨⟨⟨d1,⟨I,J⟩⟩,⟨⟨c1,n⟩,⟨V,g8⟩⟩⟩,⟨⟨f5,⟨g0,C⟩⟩,⟨⟨b9,P⟩,⟨r,f9⟩⟩⟩⟩⟩,⟨⟨⟨⟨y,⟨A,j⟩⟩,⟨g9,⟨a8,g3⟩⟩⟩,⟨⟨e1,⟨f7,d4⟩⟩,⟨⟨G,a1⟩,⟨m6,e2⟩⟩⟩⟩,⟨⟨⟨d7,⟨k8,k7⟩⟩,⟨⟨l1,k3⟩,⟨ub3,ubn⟩⟩⟩,⟨⟨ubd,⟨ub0,ubp⟩⟩,⟨⟨plusflat,plusflatx⟩,⟨plusrG,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem uDBi (r:Cell .pa o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .pa k l s a d o i b yy P R H T v)
 (det0:umA .pa false (k+4*H) o l a g yy R T v fee):
 0≤11*k+3*s+6*a+1*o+46*i-13*b+20*H+10*v:=by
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
 obtain ⟨r43,r44,r45,r46,r47,dy⟩:=r.ze rfl
 obtain ⟨J,W,je,we,op⟩:=loc_old r.raw rfl
 simp only[Tag.route,Route.point] at op
 obtain ⟨previous,Ext,old₁,old₂⟩:=pr.2 rfl
 obtain ⟨pb,pc⟩:=old₁ true
 obtain ⟨pa,pd⟩:=old₁ false
 simp only[Tag.route,score,ufZ,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 have pe:=old₂ (by simp[Tag.route])
 simp only[Tag.route,uey] at pe
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨na,nb,nc⟩:=he
 subst zd
 obtain ⟨x₀,y₀,u₀,z₀,hx,hy,hu,hz,det⟩:=det0
 rw[show x₀=xr by omega,show y₀=yr by omega,show u₀=uu by omega,show z₀=zz by omega] at det
 simp only[ujk,Bool.false_eq_true,ite_false,ite_true] at det
 have flat69:=det
 refine uDrP (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R+T)%2)) (rB:=((uu)%2)) (rC:=((xr)%2)) (rD:=((zz)%2)) (rE:=((yr)%2)) (rG:=((g-yy)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r5;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r31;omega
 ·clear * - r17;omega
 ·clear * - red;omega
 ·clear * - r45;omega
 ·clear * - r38;omega
 ·clear * - r24;omega
 ·clear * - r18 r23 r44 r6 r7 r9;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r0 r3 r33;omega
 ·clear * - r0 r11 r3 r40 r9;omega
 ·clear * - r8 tr;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - tz;omega
 ·clear * - ex ey je op we;omega
 ·clear * - pd;omega
 ·clear * - pe;omega
 ·clear * - ;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ex;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ex;omega
 ·clear * - r32;omega
 ·clear * - ;omega
 ·clear * - r32;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r32 r30 r18 na nb nc;omega
 ·clear * - r32 r30 r18 na nb nc;omega
 ·clear * - flat69;omega
 ·clear * - flat69;omega
 ·clear * - ;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end
