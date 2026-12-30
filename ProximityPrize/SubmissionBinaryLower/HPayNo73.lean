import ProximityPrize.SubmissionBinaryLower.IntSum73
import ProximityPrize.SubmissionBinaryLower.F3Parity73
import ProximityPrize.SubmissionBinaryLower.F3Contact73
import ProximityPrize.SubmissionBinaryLower.TMiddle69
local notation "OB" a:arg => (by clear * - a;omega)
local notation "OE" a:arg b:arg c:arg d:arg => (by clear * - a b c d;omega)
local notation "OC" a:arg b:arg => (by clear * - a b;omega)
local notation "OD" a:arg b:arg c:arg => (by clear * - a b c;omega)
local notation "OF" a:arg b:arg c:arg d:arg e:arg => (by clear * - a b c d e;omega)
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
private theorem K8 {i b v k r e w g a z u n D m t Yb yn AX7 AJP:ℤ}
 (q0:0<=i)
 (q2:0<=b)
 (q4:0<=1-i-v)
 (q6:0<=1-e)
 (q7:0<=r)
 (q8:0<=k+i)
 (q9:0<=2*k-w-4*v+3*i-b)
 (q10:0<=a)
 (q19:u<=z+k-r+w/\z+k-r+w<=u)
 (q20:0<=D+AJP)
 (q22:0<=1-AJP)
 (q23:0<=k-a-2*g+2*w\/0<=2*k-r+2*w)
 (q25:g<=0/\0<=g)
 (q26:0<=r+i-w)
 (q28:0<= -v\/0<=r-2)
 (q30:0<= -v\/0<=w\/0<=k+w-1)
 (q31:0<=D+k-r+w\/0<=D-k+r-w)
 (q32:0<=D+u-z-a-2*g+w+r+e+1)
 (q33:0<= -1-(800*i-1452*v+400*k+800*r-400*e-775*g+400*D))
 (FGg:0<=(-2)-(r-e)\/0<=(r-e)-(0)):False:=by
 exact ugQ.Ac5
  (jYH i b v k r e w g a z u n D m t Yb yn AX7 AJP)
  jNU
  (pC 20821 5 0x6f000420864a624ec28c8e4965f204fd264a624ec33ca3238001082119949615e929892384f084001992841cec28d6280fe38978840006532d903b0b313909615073b000194cb240b31390961563b084000cd2cc70138e9616070a321049e166)
  ⟨⟨⟨⟨q0,q2⟩,⟨q4,⟨q6,q7⟩⟩⟩,⟨⟨q8,q9⟩,⟨q10,⟨q19,q20⟩⟩⟩⟩,⟨⟨⟨q22,q23⟩,⟨q25,⟨q26,q28⟩⟩⟩,⟨⟨q30,q31⟩,⟨q32,⟨q33,FGg⟩⟩⟩⟩⟩
  (by decide+kernel)
set_option maxHeartbeats 125000000 in
private theorem K9 {i b v k r e w g a z u n D m t Yb yn AX7 AJP:ℤ}
 (q0:0<=i)
 (q2:0<=b)
 (q4:0<=1-i-v)
 (q6:0<=1-e)
 (q9:0<=2*k-w-4*v+3*i-b)
 (q10:0<=a)
 (q19:u<=z+k-r+w/\z+k-r+w<=u)
 (q20:0<=D+AJP)
 (q22:0<=1-AJP)
 (q25:0<=g-16)
 (q28:0<=r-g)
 (q34:0<=D+u-z-a-2*g+w+r+e+1)
 (q35:0<= -1-(800*i-1452*v+400*k+800*r-400*e-775*g+400*D)):False:=by
 exact ugQ.Ac5
  (jYH i b v k r e w g a z u n D m t Yb yn AX7 AJP)
  jNV
  (pC 20801 1 0x9431cf24a0008822344b214a6b1407f789)
  ⟨⟨⟨q0,⟨q2,q4⟩⟩,⟨q6,⟨q9,q10⟩⟩⟩,⟨⟨q19,⟨q20,q22⟩⟩,⟨⟨q25,q28⟩,⟨q34,q35⟩⟩⟩⟩
  (by decide+kernel)
set_option maxHeartbeats 125000000 in
private theorem Kj {i b v k r e w g a z u n D m t Yb yn AX7 AJP:ℤ}
 (q0:0<=i)
 (q1:0<=i-b)
 (q2:0<=b)
 (q3:0<=v)
 (q4:0<=1-i-v)
 (q6:0<=1-e)
 (q7:0<=r)
 (q9:0<=2*k-w-4*v+3*i-b)
 (q10:0<=a)
 (q11:0<=z)
 (q12:0<=m+i)
 (q13:0<=t+i)
 (q14:0<=Yb)
 (q15:0<=yn)
 (q16:0<=1-yn)
 (q17:r<=t+2*Yb/\t+2*Yb<=r)
 (q18:a+m<=2*t+yn/\2*t+yn<=a+m)
 (q19:u<=z+k-r+w/\z+k-r+w<=u)
 (q25:0<=g-16)
 (q28:k<=r-w/\r-w<=k)
 (q32:u<=0/\0<=u)
 (q33:0<= -v\/0<=r-2)
 (q34:0<=D+u-z-a-2*g+w+r+e+1)
 (q35:0<= -1-(800*i-1452*v+400*k+800*r-400*e-775*g+400*D))
 (EXc:0<=(0)-(r-e)\/0<=(r-e)-(2))
 (FGh:0<=(-2)-(m-w)\/0<=(m-w)-(0))
 (DaN:0<=(0)-(Yb)\/0<=(Yb)-(1))
 (CxQ:0<=(-2)-(r-e)\/0<=(r-e)-(0))
 (B44:0<=(-4)-(m-w)\/0<=(m-w)-(-2))
 (B45:0<=(0)-(m)\/0<=(m)-(1))
 (Bx2:0<=(0)-(t)\/0<=(t)-(1))
 (CWh:0<=(0)-(m-w)\/0<=(m-w)-(2))
 (CWi:0<=(-1)-(k)\/0<=(k)-(0))
 (Bre:0<=(0)-(i)\/0<=(i)-(1))
 (Brf:0<=(0)-(w)\/0<=(w)-(1))
 (BmR:0<=(0)-(2*k-w)\/0<=(2*k-w)-(1))
 (Bx3:0<=(-1)-(k-w)\/0<=(k-w)-(0))
 (Bx4:0<=(0)-(v)\/0<=(v)-(1))
 (B46:0<=(2)-(r-e)\/0<=(r-e)-(4)):False:=by
 exact ugQ.A0y
  (jYH i b v k r e w g a z u n D m t Yb yn AX7 AJP)
  jNW 0x104c084a0c48101f0c400c23000e143018380c0e102614363c18102a343a082a381f3420401a20211844183e8001401c20100008100c80048003000080020c263c340806004208081c24383c8000140a302c0404 0x908d0089c25000000001414a4130000000012168c230000000010089c25000000000a059031
  (pC 18022 8 0xd47301c11cabf9015c7c4919680007b3824157f202b8f89d0a9195458400281d87d068aa61c473fc310bb0f12619778261c18f204f4fc994ba04d3de1047d1433c7eabf9085f93641a9c101c43f3c849f1e55f131a1049a9894148542367316bb0e2a6a400e307c2c2314912c5354068a9166c5384aec3aa883a8d1955a3fbf719509cc62ec38ea3432a112400e4148f89abb0f08d50b2aad3f8000503b0f01f04c8c4a5a0a64187920c463f0a128052150893d629c2cbe1554905ba1147ba8813434e44caddc842f918b27846f0ad9f34786292258a5a1accf46fd8a7072f85544f08de15b3a0991894148548b605bb16bb0f001d2ba29a80387c2b81d940002827bcf7dcbcc5c65472272ec393c237856cd1930)
  ⟨⟨⟨⟨⟨q0,q1⟩,⟨q2,q3⟩⟩,⟨⟨q4,q6⟩,⟨q7,⟨q9,q10⟩⟩⟩⟩,⟨⟨⟨q11,q12⟩,⟨q13,⟨q14,q15⟩⟩⟩,⟨⟨q16,q17⟩,⟨q18,⟨q19,q25⟩⟩⟩⟩⟩,⟨⟨⟨⟨q28,q32⟩,⟨q33,⟨q34,q35⟩⟩⟩,⟨⟨EXc,FGh⟩,⟨DaN,⟨CxQ,B44⟩⟩⟩⟩,⟨⟨⟨B45,Bx2⟩,⟨CWh,⟨CWi,Bre⟩⟩⟩,⟨⟨Brf,BmR⟩,⟨Bx3,⟨Bx4,B46⟩⟩⟩⟩⟩⟩
  (by decide+kernel)
set_option maxHeartbeats 125000000 in
private theorem L5 {i b v k r e w g a z u n D m t Yb yn AX7 AJP:ℤ}
 (q0:0<=i)
 (q2:0<=b)
 (q3:0<=v)
 (q4:0<=1-i-v)
 (q6:0<=1-e)
 (q9:0<=2*k-w-4*v+3*i-b)
 (q10:0<=a)
 (q20:0<=D+AJP)
 (q22:0<=1-AJP)
 (q25:0<=g-16)
 (q28:w<=2*g+a-r/\2*g+a-r<=w)
 (q29:0<=2*r+i-4*v-w)
 (q30:0<=4*g+4*r-2*e+5*i+2-5*w)
 (q31:0<= -v\/0<=a-1)
 (q34:0<= -1-(800*i-1452*v+400*k+800*r-400*e-775*g+400*D))
 (EXc:0<=(1)-(r-k)\/0<=(r-k)-(2))
 (DaN:0<=(0)-(e)\/0<=(e)-(1))
 (CxQ:0<=(-1)-(2*k-w)\/0<=(2*k-w)-(0))
 (B44:0<=(0)-(i)\/0<=(i)-(1))
 (B45:0<=(8)-(r-e)\/0<=(r-e)-(10))
 (Bx2:0<=(16)-(g)\/0<=(g)-(32))
 (CWh:0<=(0)-(r-k)\/0<=(r-k)-(1))
 (CWi:0<=(0)-(2*k-w)\/0<=(2*k-w)-(1))
 (Bre:0<=(-1)-(r-k)\/0<=(r-k)-(0)):False:=by
 exact ugQ.A0y
  (jYH i b v k r e w g a z u n D m t Yb yn AX7 AJP)
  jNX 0x6102a201a0c2e0c2a182c1815080600160000081a08161c280c1e00180c22002414201c12101508040c0a1c15102604021408200c8000 0x2408b00f
  (pC 13893 9 0x4e316b23dd40224e67b4b1662d61294a804444857b573d791d2f3c582950080a6057495ce58fd2c5b44b22402403a0282b6db1e580444108ca8142521730e2804d63808414fc2479b8b9ce257231f70bd0306b08044a1fd5cadb6c79e0f5103a33a01437b0b458d0052220571a014b5cc3cd509d68b75009c41ee8ce62c1ea2396113bb0b40052220579a114b5cc3cd871ac458b244014a907183589398781e)
  ⟨⟨⟨⟨q0,⟨q2,q3⟩⟩,⟨q4,⟨q6,q9⟩⟩⟩,⟨⟨q10,⟨q20,q22⟩⟩,⟨q25,⟨q28,q29⟩⟩⟩⟩,⟨⟨⟨q30,⟨q31,q34⟩⟩,⟨EXc,⟨DaN,CxQ⟩⟩⟩,⟨⟨B44,⟨B45,Bx2⟩⟩,⟨CWh,⟨CWi,Bre⟩⟩⟩⟩⟩
  (by decide+kernel)
theorem Rgq {j:ℕ} {i b v k r e w g a z u n D m t Yb yn:ℤ}
 (ft:Frame j 0 i b v k r e w g a z u n D)
 (hj:4<=j) (mid:AZh i v k r e w g a)
 (ml: -i<=m) (tl: -i<=t) (rt:t+2*Yb=r) (xx:0<=Yb)
 (BMO:0<=yn) (Aw2:yn<=1) (factor:a+m=2*t+yn)
 (A3R:0<g ->e=0 ->a=0 ->r<2*g ->k<r ->(r-k)%2=1 ->2<=m)
 (par:(m-w)%2=0) (KX:z+a+2*g-w-r-e-1<=D+u):
 0<=800*i-1452*v+400*k+800*r-400*e-775*g+400*D:=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have gd:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have zd:8∣z:=dvd_trans (show (2:ℤ)^3∣2^j from pow_dvd_pow _ (by omega)) zd
 obtain ⟨ms,mt,mz,ma⟩:=mid
 norm_num at ord cs
 by_contra! bd73
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,X4|Wu|high⟩
 .refine K8 (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (Yb:=Yb) (yn:=yn) (AX7:=(g%16)) (AJP:=(u%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  .exact OB ii
  .exact OB bn
  .exact OB iv
  .exact OB eu
  .exact OB rn
  .exact OB ki
  .exact OB so
  .exact OB an
  .exact OB ord
  .exact OB lo
  .clear * - ; omega
  .exact OB ms
  .exact OB g0
  .exact OB wi
  .exact OE z3 vn iv ii
  .exact OE z3 vn iv ii
  .exact OB zl
  .exact OB KX
  .exact OB bd73
  .exact OE er gd zd par
 .refine K9 (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (Yb:=Yb) (yn:=yn) (AX7:=(g%16)) (AJP:=(u%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  .exact OB ii
  .exact OB bn
  .exact OB iv
  .exact OB eu
  .exact OB so
  .exact OB an
  .exact OB ord
  .exact OB lo
  .clear * - ; omega
  .exact OC ge gd
  .exact OB X4
  .exact OB KX
  .exact OB bd73
 .refine Kj (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (Yb:=Yb) (yn:=yn) (AX7:=(g%16)) (AJP:=(u%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  .exact OB ii
  .exact OB bi
  .exact OB bn
  .exact OB vn
  .exact OB iv
  .exact OB eu
  .exact OB rn
  .exact OB so
  .exact OB an
  .exact OB zn
  .exact OB ml
  .exact OB tl
  .exact OB xx
  .exact OB BMO
  .exact OB Aw2
  .exact OB rt
  .exact OB factor
  .exact OB ord
  .exact OC ge gd
  .exact OB Wu
  .exact OB Wu
  .exact OD Wu iv ii
  .exact OB KX
  .exact OB bd73
  .exact OE er gd zd par
  .exact OE er gd zd par
  .exact OE er gd zd par
  .exact OE er gd zd par
  .exact OE er gd zd par
  .exact OE er gd zd par
  .exact OE er gd zd par
  .exact OE er gd zd par
  .exact OE er gd zd par
  .exact OE er gd zd par
  .exact OE er gd zd par
  .exact OE er gd zd par
  .exact OE er gd zd par
  .exact OE er gd zd par
  .exact OE er gd zd par
 .refine L5 (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (Yb:=Yb) (yn:=yn) (AX7:=(g%16)) (AJP:=(u%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  .exact OB ii
  .exact OB bn
  .exact OB vn
  .exact OB iv
  .exact OB eu
  .exact OB so
  .exact OB an
  .exact OB lo
  .clear * - ; omega
  .exact OC ge gd
  .exact OB high
  .exact OB high
  .exact OB high
  .exact OD high iv ii
  .exact OB bd73
  .exact OE er gd zd par
  .exact OE er gd zd par
  .exact OE er gd zd par
  .exact OE er gd zd par
  .exact OE er gd zd par
  .exact OE er gd zd par
  .exact OE er gd zd par
  .exact OE er gd zd par
  .exact OE er gd zd par
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsHPayNo73
section ProofsZ5PayYes73
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 1500000 in
theorem Opm {i b v k r e w g a z u n D m t Yb yn H ALk:ℤ}
 (ft:Frame 5 0 i b v k r e w g a z u n D)
 (mid:AZh i v k r e w g a)
 (ml: -i<=m) (tl: -i<=t) (rt:t+2*Yb=r) (xx:0<=Yb)
 (BMO:0<=yn) (Aw2:yn<=1) (factor:a+m=2*t+yn)
 (A3R:0<g ->e=0 ->a=0 ->r<2*g ->k<r ->(r-k)%2=1 ->2<=m)
 (par:(m-w)%2=0)
 (KX:u55 i r e w g a z u D H Yb yn)
 (tw:(e+u)%4<=1) (yl:(if 8<=(e+u)%16 then (-8:ℤ) else if 4<=(e+u)%16 then -4 else 0)<=ALk)
 (odd:u=0 ->n%2=1 ->D=n-1) (Gzq:u=0 ->n-n%2<=D)
 (ny:u=0 ->0<n ->0<g ->(D+2*e)%16=0/\ max (n+e-(n+e)%16) (n+e+2-(n+e+2)%16-4)<=ALk)
 (C7W:-4<=ALk):
 0<=28*i-54*v+14*k+32*r-16*e-28*g+14*D-m+14*ALk:=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ms,_,mz,_⟩:=mid
 norm_num at gd zd ord cs
 unfold u55 at KX
 obtain ⟨_,_,_,_,_,qlo,Bis,AqC⟩:=KX
 dsimp only at AqC
 have K2:-1<=D:=OB lo
 have mhi:m<=2*r+1:=OF an rt factor xx Aw2
 have K3:a+4*Yb-yn=2*r-m:=OC rt factor
 have K4:
    (D+u=z+2*g+r-w-e-m/\ D+u<=H+g) \/
    (H+g=D+u/\ D+u<=z+2*g+r-w-e-m) \/
    (H+g=z+2*g+r-w-e-m/\ z+2*g+r-w-e-m<=D+u):=by
  rwa[show z+a+2*g-w-r+4*Yb-e-yn=z+2*g+r-w-e-m by linarith only[K3]] at AqC
 have Cld:(e+u)%16<4 ->0<=ALk:=by
  intro h
  have L7:¬8<=(e+u)%16:=OB h
  simpa only[ite_eq_right L7,ite_eq_right (not_le_of_gt h)] using yl
 by_contra! KG
 rcases cs with ⟨g0,wi,_,z3,_⟩|⟨ge,zz,ve,X4|Wu|high⟩
 .have pos:0<=k+w:=by clear * - ms g0 so iv rn vn bn an;omega
  let B:=e+k-r+w
  have CUM:B%4<=1:=by
   clear * - tw zd ord B
   unfold B at*
   omega
  have AD0:B%16<4->0<=ALk:=by
   intro h
   apply Cld
   clear * - h zd ord B
   unfold B at*
   omega
  have EzN:-((B-e)%2)<=D:=by
   clear * - lo zd ord B
   unfold B at*
   omega
  by_cases hv:v=0
  .have r2:r<=2:=by clear * - hv g0 ii ki en eu K2 mhi C7W KG;omega
   have k5:k<=5:=by clear * - hv g0 ii rn en eu er K2 mhi C7W KG;omega
   have AoU:-2<=B/\ B<=7:=by
    clear * - hv iv en eu wi pos r2 k5 B
    unfold B
    omega
   have alt:B=0\/B=1\/B=4\/B=5:=OC CUM AoU
   have rf:r=0\/r=1\/r=2:=OC rn r2
   have L8:r≠1\/w≠1:=by
    by_cases hr:r=1
    .exact Or.inr (mz g0 hr)
    .exact Or.inl hr
   have CfB:B<=1->0<=ALk:=by
    intro h
    exact AD0 (OD h AoU CUM)
   clear * - B g0 hv ii iv er en eu ki wi par mhi KG EzN K2 C7W CfB L8 rf alt
   have ed:e=r%2:=OD er en eu
   rcases rf with rr|rr|rr<;>rcases alt with bb|bb|bb|bb<;>
     rw[rr] at ed<;>norm_num at ed<;>
     rw[bb,ed] at EzN<;>norm_num at EzN
   all_goals
    try have f0:=CfB (OB bb)
    omega
  have h1:v=1:=OE hv vn ii iv
  obtain ⟨rv,wv,_⟩:=z3 h1
  have i0:i=0:=OD ii iv h1
  have k2:2<=k:=OF h1 i0 pos so bn
  have rb:r<=3:=by clear * - g0 h1 i0 rv k2 eu K2 mhi C7W KG;omega
  have kb:k<=4:=by clear * - g0 h1 i0 rv rb er en eu K2 mhi C7W KG;omega
  have AoU:-2<=B/\ B<=2:=by
   clear * - rv rb er en eu pos wv kb B
   unfold B
   omega
  have f0:=AD0 (OC AoU CUM)
  clear * - g0 h1 i0 rv rb k2 en eu K2 mhi KG f0
  omega
 .obtain ⟨rg,wb,_,_,_⟩:=X4
  have Qm:32<=g:=OC gd ge
  rcases wb with gw|gr
  .clear * - ii bn vn iv eu so K2 mhi C7W KG rg gw Qm
   omega
  .clear * - ii vn iv eu ki K2 mhi C7W KG gr Qm
   omega
 .obtain ⟨kr,lg,vr,uz,np,opts⟩:=Wu
  have g32:32<=g:=OC ge gd
  obtain ⟨nc,nf⟩:=ny uz np (OB ge)
  have fl:=le_trans (le_max_left _ _) nf
  have fr:=le_trans (le_max_right _ _) nf
  have K6:n+e-13<=ALk:=OC fl fr
  have dn:n<=D+1:=by have h:=Gzq uz;clear * - h;omega
  have ks:3*k>=r+4*v-3*i+b:=OC kr so
  have me:m<=2*r+1-a:=OD K3 xx Aw2
  have bc:28*i-54*v+14*k+30*r-16*e-28*g+14*D+14*ALk+a-1<0:=by
   exact OC me KG
  have rg:r<=11/\ 2*g-r-i<=2*n:=by
   rcases opts with na|na
   .have L6:a+2*g+k-2*r<=n:=OC na kr
    exfalso
    by_cases hr:r<=g
    .linarith only[ii,iv,vn,eu,en,an,bn,g32,bc,ks,K6,dn,L6,hr]
    .linarith only[ii,iv,vn,eu,en,an,bn,g32,bc,ks,K6,dn,np,hr]
   refine ⟨?_,OB na⟩
   by_contra! hr
   linarith only[ii,iv,vn,eu,en,an,bn,bc,ks,K6,dn,na,
     show 12<=r by omega]
  have gg:g<=D+2*e:=by clear * - gd nc dn rg ii iv vn en;omega
  have gf:g-16<=ALk:=by clear * - gd fl rg ii iv vn en;omega
  have f0:g<=n+e→g<=ALk:=by
   intro h
   clear * - h gd fl
   omega
  have f4:g-2<=n+e→g-4<=ALk:=by
   intro h
   clear * - h gd fr
   omega
  have ev:v<=e:=by
   by_cases hv:v=1
   .have he:=ve hv
    exact OC hv he
   clear * - hv ii iv vn en
   omega
  by_cases first:r<=1
  .have fp:=f0 (by clear * - first rg ii iv vn er en eu rn;omega)
   have vv:v=0:=by
    by_contra! hv
    have h1:v=1:=OE hv ii iv vn
    have hv':=vr h1
    clear * - hv' first
    omega
   by_cases hh:D>=g
   .clear * - first fp hh ks kr ii bn vv iv rn en eu er mhi par KG
    omega
   have de:D=g-2*e:=by clear * - hh gg nc gd en eu;omega
   have dev:r=0\/r=1:=OC first rn
   rcases dev with dev|dev
   .clear * - dev de hh en eu er
    omega
   have K5:D+u<z+2*g+r-w-e-m:=by clear * - dev de g32 zz uz kr ks ii iv vn en eu bn mhi;omega
   have step:1<=Yb:=by
    clear * - K4 K5 qlo gg de uz dev er eu en
    omega
   have AD1:m<= -1:=OF step dev K3 an Aw2
   clear * - dev AD1 de fp ks ii bn vn iv vr rn en eu ev er KG
   omega
  by_cases low:r<=5
  .have fp:=f4 (by clear * - low rg ii iv vn er en eu;omega)
   by_cases hot:r=3/\ v=1
   .have fl':=f0 (by clear * - hot rg ii iv vn ev eu;omega)
    clear * - hot fl' gg ks ii bn vn iv ev en eu an bc
    omega
   clear * - low first hot fp gg ks ii bn iv vn ev en eu er an bc
   omega
  by_cases six:r=6
  .have e0:e=0:=OE six er en eu
   have ne:g-2<=n:=by
    by_contra! h
    have nn:n=g-3:=by clear * - h six rg ii iv vn;omega
    have dv:=odd uz (OC nn gd)
    clear * - dv nn gg e0
    omega
   have f6:=f4 (OC ne e0)
   clear * - six e0 f6 gg ks ii bn vn ev an bc
   omega
  by_cases Bhp:r=7
  .by_cases i0:i=0
   .have f7:=f4 (by clear * - i0 Bhp rg er en eu;omega)
    clear * - Bhp i0 f7 gg ks ii bn vn iv ev en eu an bc
    omega
   have unit:i=1 /\ v=0 /\ e=1:=by clear * - i0 Bhp ii iv vn er en eu;omega
   by_cases de:D=g-2
   .have K5:D+u<z+2*g+r-w-e-m:=by clear * - Bhp de unit g32 zz uz kr ks bn mhi;omega
    have qx:1<=Yb:=OF K4 K5 qlo de uz
    have AD1:m<=11:=OF qx Bhp K3 an Aw2
    clear * - Bhp de AD1 unit gf ks bn KG
    omega
   have K7:g+14<=D:=OF de gg nc gd unit
   clear * - Bhp gf K7 unit ks bn an bc
   omega
  clear * - Bhp six low gf gg ks ii bn vn iv ev en eu er an bc
  omega
 .obtain ⟨wm,wv,wp,va⟩:=high
  have Qm:32<=g:=OC ge gd
  by_cases many:64<=g
  .by_cases ZU:96<=g
   .clear * - ZU wm wv wp so an bn ii vn iv eu K2 mhi C7W KG
    omega
   have g64:g=64:=OD many ZU gd
   have rlo:43<=r:=by clear * - g64 wm wv an ii iv vn;omega
   by_cases Sl:r=43
   .have v0:v=0:=by clear * - Sl g64 wm wv an ii iv vn;omega
    clear * - Sl g64 wm wv so an bn ii iv v0 eu K2 mhi C7W KG
    omega
   have PZ:44<=r:=OC rlo Sl
   linarith only[g64,wm,wv,so,an,bn,ii,vn,iv,eu,K2,mhi,C7W,KG,PZ]
  have g32:g=32:=OD Qm many gd
  have rb:r<=24:=by clear * - g32 wm wv so an bn ii vn iv eu K2 mhi C7W KG;omega
  have rl:21<=r:=by clear * - wm wv g32 an ii iv vn;omega
  have u35:35<=u:=by
   clear * - g32 wm ord zz rb so bn ii vn iv an
   omega
  have small:D+u<=z+2*g+r-w-e-m->8<=Yb:=by
   intro h
   have de:D+u<=4*Yb-yn-e:=OE h wm K3 zz
   clear * - de u35 K2 BMO en
   omega
  have xc:8<=Yb:=by
   rcases K4 with ⟨heq,_⟩|⟨_,hb⟩|⟨heq,_⟩
   .exact small heq.le
   .exact small hb
   have hh:H=4*Yb-yn-e-32:=OF heq g32 wm K3 zz
   have x7:7<=Yb:=OE hh qlo BMO en
   by_contra! h
   have value:Yb=7:=OC x7 h
   have q:=Bis (by rw[value];decide) (by rw[value,g32];decide) (by rw[value];decide)
   clear * - q hh x7 h Aw2 eu
   omega
  have mm:m<=2*r-31:=OE K3 xc an Aw2
  by_cases b21:r=21
  .have z1:i=1 /\ v=0 /\ e=1 /\ a=0 /\ w=43:=by clear * - b21 g32 wm wv ii iv vn en eu er an;omega
   have kl:21<=k:=by clear * - z1 g32 zz b21 ord so bn tw;omega
   clear * - b21 g32 z1 kl mm K2 C7W KG
   omega
  by_cases b22:r=22
  .clear * - b22 g32 wm wv ii iv vn en eu er ve an so bn mm K2 C7W KG
   omega
  clear * - b21 b22 rl rb g32 wm wv ii iv vn en eu er an so bn mm K2 C7W KG
  omega
set_option maxRecDepth 6600 in
set_option maxHeartbeats 4000000 in
theorem Okn {i b v k r e w g a z u n D m t Yb yn H ALk:ℤ}
 (ft:Frame 5 0 i b v k r e w g a z u n D)
 (mid:AZh i v k r e w g a)
 (ml: -i<=m) (tl: -i<=t) (rt:t+2*Yb=r) (xx:0<=Yb)
 (BMO:0<=yn) (Aw2:yn<=1) (factor:a+m=2*t+yn)
 (A3R:0<g ->e=0 ->a=0 ->r<2*g ->k<r ->(r-k)%2=1 ->2<=m)
 (par:(m-w)%2=0)
 (KX:u55 i r e w g a z u D H Yb yn)
 (tw:(e+u)%4<=1) (yl:(if 8<=(e+u)%16 then (-8:ℤ) else if 4<=(e+u)%16 then -4 else 0)<=ALk)
 (odd:u=0 ->n%2=1 ->D=n-1) (Gzq:u=0 ->n-n%2<=D)
 (ny:u=0 ->0<n ->0<g ->(D+2*e)%16=0/\ max (n+e-(n+e)%16) (n+e+2-(n+e+2)%16-4)<=ALk) (Dn5:(e+u)%8<=1):
 0<=14*i-33*v+7*k+24*r-11*e-4*w-13*g+7*D-3*m+6*ALk:=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ms,mt,mz,ma⟩:=mid
 norm_num at gd zd ord cs
 unfold u55 at KX
 obtain ⟨_,_,_,_,qh,qlo,Bis,AqC⟩:=KX
 dsimp only at AqC
 have fy:-8<=ALk:=by clear * - yl;split_ifs at yl<;>omega
 have hn:-1<=D:=OB lo
 have me:m<=2*r+1-a:=OE factor rt Aw2 xx
 have Kw:g=0\/32<=g:=by clear * - gd cs;rcases cs with h|h <;> omega
 by_contra! bd73
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,X4|Wu|high⟩
 .have mx:=mz g0
  have ZI:(e+k-r+w<= -7 \/8<=e+k-r+w) \/(0<=e+k-r+w/\ e+k-r+w<=1/\ 0<=ALk):=by
   clear * - Dn5 yl zd ord
   split_ifs at yl<;>omega
  have pos:0<=k+w:=by clear * - ms g0 so iv rn vn bn an;omega
  have one:v=0 \/(v=1/\ 2<=r/\ w<=0):=by
   clear * - ii iv vn z3
   by_cases h:v=1
   .exact .inr ⟨h,(z3 h).1,(z3 h).2.1⟩
   left;omega
  have d0:k+w=0 ->r=0 ->0<=D:=OD lo ord zd
  clear * - d0 ii vn iv en eu er rn so bn an par g0 wi one mx me hn fy ZI pos bd73
  have ep:e<=r/\ (2<=r ->e<=r-2):=by omega
  have wm:w<=i ->11*w+3*m<=6*r+14*i:=by
   intro he
   by_cases h:w=0
   .have ht:m<=2*r:=by omega
    omega
   omega
  rcases ZI with (neg|Qm)|⟨d00,d1,yp⟩
  .omega
  .by_cases hr:r=0
   .have h:=wm (by omega)
    omega
   by_cases ho:r=1
   .by_cases hi:w<=i
    .omega
    have we:w=2:=by have h:w≠1:=mx ho;omega
    have L9:m<=2:=by omega
    omega
   rcases one with v0|vv<;>omega
  .rcases one with v0|vv
   .by_cases hr:2<=r
    .omega
    by_cases hr1:r=1
    .have h:w≠1:=mx hr1
     have he:=wm (by omega)
     omega
    have hr0:r=0:=by omega
    have he:=wm (by omega)
    have dx:k+w=0 ->0<=D:=fun q=>d0 q hr0
    by_cases h0:k+w=0
    .have:=dx h0;omega
    omega
   .omega
 .obtain ⟨gr,_,_,_,wr⟩:=X4
  clear * - ge Kw gr wr ii bn iv so eu an me hn fy bd73
  omega
 .obtain ⟨kw,gd0,vr,uu,np,alt⟩:=Wu
  obtain ⟨dy,hfy⟩:=ny uu np (OB ge)
  have dn:=Gzq uu
  have fl:=le_trans (le_max_left _ _) hfy
  have fr:=le_trans (le_max_right _ _) hfy
  have ag:32<=g:=OC Kw ge
  have cp:n+e-13<=ALk:=OC fl fr
  have sn:n<=D+1:=OB dn
  have bw:3*w<=2*r+3*i-4*v:=OD kw so bn
  have sh:14*i-33*v+25*r-11*w-11*e-13*g+7*D-3+6*ALk<0:=OE kw an me bd73
  have rg:r<=11/\ 2*g-r-i<=2*n:=by
   clear * - ii iv vn eu en rn ag cp sn bw sh alt an np
   rcases alt with ha|hb<;>omega
  have gg:g<=D+2*e:=by clear * - gd dy sn rg ii iv vn en;omega
  have gf:g-16<=ALk:=by clear * - gd fl rg ii iv vn en;omega
  have gm:r=7 -> v=1 -> g-4<=ALk:=by clear * - gd fr rg ii iv vn en er;omega
  have fs:2<=r -> r<=5 -> g-4<=ALk:=by clear * - gd fr rg ii iv vn en er;omega
  have ft:r<=1 \/ r=3 /\ v=1 -> g<=ALk:=by clear * - gd fl rg ii iv vn en er;omega
  have ev:v=0 \/(2<=r/\ e=1):=by
   clear * - vr ve ii iv vn
   by_cases h:v=1
   .exact .inr ⟨vr h,ve h⟩
   left;omega
  clear * - ii vn iv en eu rn er par an kw me bw sh gg gf gm fs ft ev bd73
  by_cases hr:r<=1
  .have wm:11*w+3*m<=6*r+14*i:=by
    have wi:w<=i:=by omega
    by_cases h:w=0
    .have ht:m<=2*r:=by omega
     omega
    omega
   have he:=ft (.inl hr)
   omega
  by_cases h5:r<=5
  .have he:=fs (by omega) h5
   by_cases h3:r=3/\ v=1
   .have he':=ft (.inr h3)
    omega
   omega
  by_cases h7:r=7/\ v=1
  .have he:=gm h7.1 h7.2
   omega
  omega
 .obtain ⟨hw,wr,w5,av⟩:=high
  have g32:32<=g:=OC Kw ge
  have cr:2*g+a-i+4*v<=3*r:=OC wr hw
  have cw:6*g+5*a+2*e-5*i-2<=9*r:=OC w5 hw
  have cu:6*g+3*a-5*r+4*v-3*i<=2*u:=OF hw so bn ord zz
  have lh:14*i-33*v+7*(D+u)+36*r-11*e-35*g-8*a+12*Yb-3*yn-48<0:=by
   clear * - bd73 ord zz hw rt factor fy
   omega
  have qt:4*Yb-e-yn<D+u:=by
   linarith only [ii,iv,vn,eu,en,an,g32,cr,cu,lh,hn,BMO,Aw2]
  have q:H+g=4*Yb-e-yn:=OE AqC hw zz qt
  have ye:yn=e:=by clear * - q qh gd BMO Aw2 eu en;omega
  have xl:g+2*e-1<=5*Yb:=OD qlo q ye
  have x8:g=32 ->8<=Yb:=by
   clear * - q Bis xl ye eu en
   intro h
   by_contra! KG
   have he:=Bis (by omega) (by omega) (by omega)
   omega
  have ls:7*i-38*v+37*r-28*g+5*a+24*Yb-28*e-110<0:=OE cu lh hn ye
  have la: -16*i+34*v-10*g+52*a+72*Yb-84*e-330<0:=OC cr ls
  have Kw:g=32\/g=64:=by
   clear * - ii vn iv an en eu gd g32 la xl
   by_cases h:g<=96
   .by_cases he:e=1<;>omega
   omega
  have vl:v<=e:=by
   clear * - ii iv vn en ve
   by_cases hv:v=1
   .have:=ve hv;omega
   omega
  rw[ye] at lh
  clear * - ii vn iv en eu er an cr cw cu lh hn xl x8 ls Kw vl Dn5
  rcases Kw with gg|gg
  .have lw:e+u<=41 \/48<=e+u:=OB Dn5
   have xg:=x8 gg
   have rr:r=21\/r=22\/r=23\/r=24:=by clear * - gg ii vn iv an cr ls xg eu;omega
   clear * - gg rr ii iv vn en eu er an cr cw cu lh hn xg vl lw
   rcases rr with rr|rr|rr|rr<;>omega
  .have lw:e+u<=81 \/88<=e+u:=OB Dn5
   have xg:13<=Yb:=OD gg en xl
   have rr:r=43\/r=44:=by clear * - gg ii vn iv an cr ls xg eu;omega
   clear * - gg rr ii iv vn en eu er an cr cw cu lh hn xg vl lw
   rcases rr with rr|rr<;>omega
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsZ5PayYes73
