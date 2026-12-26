import ProximityPrize.SubmissionBinaryLower.CapsBilling65
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
inductive Bill (x:ℕ→ℚ) (z:ℚ):Prop where
 | sm (row:0≤21*(x 10/2)+39*uDegree x-15*yDegree x-40*(qDegree x-x 14)+20*((x 18-x 19)/2+yDegree x/4)+100*(x 4+x 5)-11*x 5-42*x 6+8*(x 8-z)):Bill x z
 | sp (row:0≤43*(x 10/2)+42*uDegree x-18*yDegree x-56*(qDegree x-x 14)+27*((x 18-x 19)/2+yDegree x/4)+100*(x 4+x 5)-86*x 6+8*(x 8-z)):Bill x z
 | f2wide70 (ht:4*((x 18-x 19)/2)+8≤yDegree x) (e0:101500≤yDegree x) (row:0≤58*(x 10/2)+14*uDegree x-6*yDegree x-34*(qDegree x-x 14)-8*qDegree x+116*(x 4+x 5)-24*x 5-88*x 6+7*(x 8-z)+8*(((x 18-x 19)/2)+yDegree x/4)):Bill x z
 | f2short70 (ht:4*((x 18-x 19)/2)+8≤yDegree x) (e0:yDegree x≤101500) (e1:yDegree x-4*((x 18-x 19)/2)≤37000) (row:0≤8*(x 10/2)+2*uDegree x-4*(qDegree x-x 14)-2*qDegree x+16*(x 4+x 5)-4*x 5-16*x 6+1*(x 8-z)+1*(((x 18-x 19)/2)+yDegree x/4)):Bill x z
 | f2guard70 (ht:4*((x 18-x 19)/2)+8≤yDegree x) (e0:59*yDegree x≤4194400+84*((x 18-x 19)/2)) (row:0≤42*(x 10/2)+13*uDegree x+3*yDegree x-18*(qDegree x-x 14)-16*qDegree x+84*(x 4+x 5)-24*x 5-86*x 6+5*(x 8-z)+5*(((x 18-x 19)/2)+yDegree x/4)+2*((2097152+24*((x 18-x 19)/2)+17*yDegree x)/48)):Bill x z
 | f2final70 (ht:4*((x 18-x 19)/2)+8≤yDegree x) (e0:yDegree x≤101500) (row:0≤4*(x 10/2)+5*uDegree x-3*yDegree x-4*(qDegree x-x 14)-2*qDegree x+10*(x 4+x 5)+1*x 5-11*x 6+1*(x 8-z)+2*(((x 18-x 19)/2)+yDegree x/4)+6*((4194304+291*yDegree x+20*((x 18-x 19)/2))/512)):Bill x z
 | f3 (row:0≤3*(x 10/2)+7*uDegree x-3*yDegree x-3*(qDegree x-x 14)-3*qDegree x+13*(x 4+x 5)-12*x 6+1*((x 18-x 19)/2+yDegree x/4)):Bill x z
 | zhnilnew66 (row:0≤1*(x 10/2)+4*uDegree x-2*yDegree x-1*(qDegree x-x 14)-2*qDegree x+6*(x 4+x 5)-6*x 6):Bill x z
 | zhfirstnew66 (row:0≤194*(x 10/2)+241*uDegree x-95*yDegree x-114*(qDegree x-x 14)-146*qDegree x+1115*(x 4+x 5)-627*x 5-666*x 6+12*((x 18-x 19)/2+yDegree x/4)):Bill x z
 | zhlastnew66 (row:0≤8*(x 10/2)+7*uDegree x-3*yDegree x-2*(qDegree x-x 14)-7*qDegree x+32*(x 4+x 5)-13*x 5-18*x 6):Bill x z
 | zh4new66 (row:0≤4*(x 10/2)+6*uDegree x-3*yDegree x-3*(qDegree x-x 14)-3*qDegree x+15*(x 4+x 5)-3*x 5-12*x 6+1*(x 8-z)+1*((x 18-x 19)/2+yDegree x/4)):Bill x z
 | zh5plain67 (row:0≤34*(x 10/2)+58*uDegree x-24*yDegree x-21*(qDegree x-x 14)-34*qDegree x+117*(x 4+x 5)+1*x 5-112*x 6+1*((x 18-x 19)/2+yDegree x/4)):Bill x z
 | zh5log67 (row:0≤5*(x 10/2)+10*uDegree x-5*yDegree x-9*qDegree x+38*(x 4+x 5)-19*x 5-20*x 6):Bill x z
 | zh6new66 (row:0≤15*(x 10/2)+20*uDegree x-8*yDegree x-9*(qDegree x-x 14)-12*qDegree x+90*(x 4+x 5)-45*x 5-42*x 6+1*((x 18-x 19)/2+yDegree x/4)):Bill x z
 | uhstd63 (row:0≤48*(x 10/2)+32*uDegree x-15*yDegree x-4*(qDegree x-x 14)-44*qDegree x+205*(x 4+x 5)-103*x 5-94*x 6):Bill x z
 | z3low67 (row:0≤6*(x 10/2)+2*uDegree x-2*yDegree x-2*(qDegree x-x 14)-3*qDegree x+15*(x 4+x 5)-5*x 5-9*x 6+2*((x 18-x 19)/2+yDegree x/4)+3*((2097152+35*yDegree x)/96)):Bill x z
 | z3high67 (high:2097152≤34*yDegree x+4*((x 18-x 19)/2)) (row:0≤28*(x 10/2)+8*uDegree x-25*yDegree x-13*(qDegree x-x 14)-6*qDegree x+72*(x 4+x 5)-31*x 5-41*x 6+4*((x 18-x 19)/2+yDegree x/4)+7*x 20):Bill x z
 | u3lo63 (low:yDegree x≤59920) (row:0≤13*(x 10/2)+11*uDegree x-10*yDegree x-7*(qDegree x-x 14)-8*qDegree x+51*(x 4+x 5)-21*x 5-29*x 6+15*((2097152+35*yDegree x)/96)+3*((x 18-x 19)/2+yDegree x/4)+8*((x 18-x 19+yDegree x/4)/8)):Bill x z
 | u3hi63 (high:59920≤yDegree x) (row:0≤12*(x 10/2)+8*uDegree x-12*yDegree x-4*(qDegree x-x 14)-7*qDegree x+33*(x 4+x 5)-8*x 5-24*x 6+8*((x 18-x 19+yDegree x/4)/8)):Bill x z
 | llone65 (row:0≤5*(x 10/2)+5*uDegree x-3*yDegree x-1*(qDegree x-x 14)-5*qDegree x+13*(x 4+x 5)-12*x 6):Bill x z
 | e8lo63 (row0:0≤384*(x 10/2)+198*uDegree x-51*yDegree x-252*(qDegree x-x 14)-92*qDegree x+737*(x 4+x 5)+9*x 5-694*x 6+52*(x 8-z)+60*((x 18-x 19)/2+yDegree x/4)+1*x 20) (row1:0≤30*(x 10/2)+13*uDegree x-4*yDegree x-24*(qDegree x-x 14)-2*qDegree x+65*(x 4+x 5)-11*x 5-46*x 6+4*(x 8-z)+8*((x 18-x 19)/2+yDegree x/4)+19*x 20) (row2:0≤7*(x 10/2)+3*uDegree x-1*yDegree x-5*(qDegree x-x 14)-1*qDegree x+12*(x 4+x 5)+1*x 5-9*x 6+2*(x 8-z)+2*((x 18-x 19)/2+yDegree x/4)+3*x 20) (row3:0≤66*(x 10/2)+31*uDegree x-8*yDegree x-48*(qDegree x-x 14)-10*qDegree x+127*(x 4+x 5)-3*x 5-122*x 6+4*(x 8-z)+14*((x 18-x 19)/2+yDegree x/4)+21*x 20):Bill x z
 | d8 (row:0≤3*(x 10/2)+10*uDegree x-5*yDegree x-8*(qDegree x-x 14)+4*((x 18-x 19)/2+yDegree x/4)+13*(x 4+x 5)+3*x 5-15*x 6+1*(x 8-z)):Bill x z
structure Account (x:ℕ→ℚ) (z:ℚ) (i b v k r e w g a z0 c:ℤ):Prop where
 ii:(i:ℚ)≤x 4+x 5
 ib:(b:ℚ)=x 5
 iv:(v:ℚ)=x 6
 ik:2*(k:ℚ)=x 10
 ir:2*(r:ℚ)+e=uDegree x
 ie:(e:ℚ)=yDegree x
 iw:(w:ℚ)=x 14
 ig:(g:ℚ)=qDegree x
 ia:(a:ℚ)=x 8
 iz:(z0:ℚ)=z
 ic:4*(c:ℚ)≤2*(x 18-x 19)+yDegree x
variable {x:ℕ→ℚ} {z:ℚ} {i b v k r e w g a z0 c d y:ℤ}
theorem Account.sm (ac:Account x z i b v k r e w g a z0 c)
  (pay:0≤21*k+39*(2*r+e)-15*e-40*(g-w)+20*c+100*i-11*b-42*v+8*(a-z0)):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.sm
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h]
theorem Account.sp (ac:Account x z i b v k r e w g a z0 c)
  (pay:0≤43*k+42*(2*r+e)-18*e-56*(g-w)+27*c+100*i-86*v+8*(a-z0)):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.sp
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h]
theorem Account.f2wide70 (ac:Account x z i b v k r e w g a z0 c) (dn:d≤0) (ht:4*((x 18-x 19)/2)+8≤yDegree x) (e0:101500≤yDegree x)
  (pay:0≤58*k+14*(2*r+e)-6*e-34*(g-w)-8*g+116*i-24*b-88*v+8*d+7*(a-z0)+8*c):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.f2wide70 ht e0
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn]

theorem Account.f2short70 (ac:Account x z i b v k r e w g a z0 c) (dn:d≤0) (ht:4*((x 18-x 19)/2)+8≤yDegree x) (e0:yDegree x≤101500) (e1:yDegree x-4*((x 18-x 19)/2)≤37000)
  (pay:0≤8*k+2*(2*r+e)-4*(g-w)-2*g+16*i-4*b-16*v+2*d+1*(a-z0)+1*c):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.f2short70 ht e0 e1
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn]

theorem Account.f2guard70 (ac:Account x z i b v k r e w g a z0 c) (dn:d≤0) (ht:4*((x 18-x 19)/2)+8≤yDegree x) (e0:59*yDegree x≤4194400+84*((x 18-x 19)/2)) {j8:ℤ} (jj:48*(j8:ℚ)≤(2097152+24*((x 18-x 19)/2)+17*yDegree x))
  (pay:0≤42*k+13*(2*r+e)+3*e-18*(g-w)-16*g+84*i-24*b-86*v+16*d+5*(a-z0)+5*c+2*j8):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.f2guard70 ht e0
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn,jj]

theorem Account.f2final70 (ac:Account x z i b v k r e w g a z0 c) (dn:d≤0) (ht:4*((x 18-x 19)/2)+8≤yDegree x) (e0:yDegree x≤101500) {j8:ℤ} (jj:512*(j8:ℚ)≤(4194304+291*yDegree x+20*((x 18-x 19)/2)))
  (pay:0≤4*k+5*(2*r+e)-3*e-4*(g-w)-2*g+10*i+1*b-11*v+2*d+1*(a-z0)+2*c+6*j8):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.f2final70 ht e0
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn,jj]

theorem Account.f3 (ac:Account x z i b v k r e w g a z0 c) (dn:d≤0)
  (pay:0≤3*k+7*(2*r+e)-3*e-3*(g-w)-3*g+13*i-12*v+3*d+1*c):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.f3
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn]
theorem Account.zhnilnew66 (ac:Account x z i b v k r e w g a z0 c) (dn:d≤0)
  (pay:0≤1*k+4*(2*r+e)-2*e-1*(g-w)-2*g+6*i-6*v+2*d):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.zhnilnew66
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn]
theorem Account.zhfirstnew66 (ac:Account x z i b v k r e w g a z0 c) (dn:d≤0) (yn:y≤0)
  (pay:0≤194*k+241*(2*r+e)-95*e-114*(g-w)-146*g+1115*i-627*b-666*v+146*d+12*c+48*y):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.zhfirstnew66
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 have yn:=Int.cast_le (R:=ℚ).mpr yn
 push_cast at yn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn,yn]
theorem Account.zhlastnew66 (ac:Account x z i b v k r e w g a z0 c) (dn:d≤0) (yn:y≤0)
  (pay:0≤8*k+7*(2*r+e)-3*e-2*(g-w)-7*g+32*i-13*b-18*v+4*d+4*y):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.zhlastnew66
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 have yn:=Int.cast_le (R:=ℚ).mpr yn
 push_cast at yn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn,yn]
theorem Account.zh4new66 (ac:Account x z i b v k r e w g a z0 c) (dn:d≤0)
  (pay:0≤4*k+6*(2*r+e)-3*e-3*(g-w)-3*g+15*i-3*b-12*v+3*d+1*(a-z0)+1*c):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.zh4new66
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn]
theorem Account.zh5plain67 (ac:Account x z i b v k r e w g a z0 c) (dn:d≤0)
  (pay:0≤34*k+58*(2*r+e)-24*e-21*(g-w)-34*g+117*i+1*b-112*v+34*d+1*c):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.zh5plain67
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn]
theorem Account.zh5log67 (ac:Account x z i b v k r e w g a z0 c) (dn:d≤0) (yn:y≤0)
  (pay:0≤5*k+10*(2*r+e)-5*e-9*g+38*i-19*b-20*v+5*d+4*y):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.zh5log67
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 have yn:=Int.cast_le (R:=ℚ).mpr yn
 push_cast at yn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn,yn]
theorem Account.zh6new66 (ac:Account x z i b v k r e w g a z0 c) (dn:d≤0) (yn:y≤0)
  (pay:0≤15*k+20*(2*r+e)-8*e-9*(g-w)-12*g+90*i-45*b-42*v+12*d+1*c+3*y):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.zh6new66
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 have yn:=Int.cast_le (R:=ℚ).mpr yn
 push_cast at yn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn,yn]
theorem Account.uhstd63 (ac:Account x z i b v k r e w g a z0 c) (dn:d≤0) (yn:y≤0)
  (pay:0≤48*k+32*(2*r+e)-15*e-4*(g-w)-44*g+205*i-103*b-94*v+17*d+30*y):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.uhstd63
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 have yn:=Int.cast_le (R:=ℚ).mpr yn
 push_cast at yn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn,yn]
theorem Account.z3low67 {j8:ℤ} (ac:Account x z i b v k r e w g a z0 c) (dn:d≤0) (fee:(96:ℚ)*j8≤2097152+35*yDegree x)
  (pay:0≤6*k+2*(2*r+e)-2*e-2*(g-w)-3*g+15*i-5*b-9*v+2*d+2*c+3*j8):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.z3low67
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn,fee]

theorem Account.z3high67 {j8:ℤ} (ac:Account x z i b v k r e w g a z0 c) (dn:d≤0) (high:2097152≤34*yDegree x+4*((x 18-x 19)/2)) (fee:(j8:ℚ)≤x 20)
  (pay:0≤28*k+8*(2*r+e)-25*e-13*(g-w)-6*g+72*i-31*b-41*v+4*d+4*c+7*j8):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.z3high67 high
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn,fee]
theorem Account.u3lo63 {j8:ℤ} (ac:Account x z i b v k r e w g a z0 c) (dn:d≤0) (yn:(32:ℚ)*y≤4*(x 18-x 19)+yDegree x) (fee:(96:ℚ)*j8≤2097152+35*yDegree x)
  (low:yDegree x≤59920)
  (pay:0≤13*k+11*(2*r+e)-10*e-7*(g-w)-8*g+51*i-21*b-29*v+5*d+15*j8+3*c+8*y):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.u3lo63 low
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn,yn,fee]
theorem Account.u3hi63 (ac:Account x z i b v k r e w g a z0 c) (dn:d≤0) (yn:(32:ℚ)*y≤4*(x 18-x 19)+yDegree x) (high:59920≤yDegree x)
  (pay:0≤12*k+8*(2*r+e)-12*e-4*(g-w)-7*g+33*i-8*b-24*v+4*d+8*y):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.u3hi63 high
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn,yn]
theorem Account.llone65 (ac:Account x z i b v k r e w g a z0 c) (dn:d≤0)
  (pay:0≤5*k+5*(2*r+e)-3*e-1*(g-w)-5*g+13*i-12*v+5*d):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.llone65
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn]
theorem Account.e8lo63 {j8:ℤ} (ac:Account x z i b v k r e w g a z0 c) (dn:d≤0) (fee:(j8:ℚ)≤x 20)
  (pay0:0≤384*k+198*(2*r+e)-51*e-252*(g-w)-92*g+737*i+9*b-694*v+92*d+52*(a-z0)+60*c+1*j8)
  (pay1:0≤30*k+13*(2*r+e)-4*e-24*(g-w)-2*g+65*i-11*b-46*v+2*d+4*(a-z0)+8*c+19*j8)
  (pay2:0≤7*k+3*(2*r+e)-1*e-5*(g-w)-1*g+12*i+1*b-9*v+1*d+2*(a-z0)+2*c+3*j8)
  (pay3:0≤66*k+31*(2*r+e)-8*e-48*(g-w)-10*g+127*i-3*b-122*v+10*d+4*(a-z0)+14*c+21*j8)
:Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.e8lo63
 ·have h:=Int.cast_le (R:=ℚ).mpr pay0
  push_cast at h
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at dn
  linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn,fee]
 ·have h:=Int.cast_le (R:=ℚ).mpr pay1
  push_cast at h
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at dn
  linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn,fee]
 ·have h:=Int.cast_le (R:=ℚ).mpr pay2
  push_cast at h
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at dn
  linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn,fee]
 ·have h:=Int.cast_le (R:=ℚ).mpr pay3
  push_cast at h
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at dn
  linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn,fee]
theorem Account.d8 (ac:Account x z i b v k r e w g a z0 c)
  (pay:0≤3*k+10*(2*r+e)-5*e-8*(g-w)+4*c+13*i+3*b-15*v+1*(a-z0)):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.d8
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h]
end ProximityPrize.SubmissionBinaryLower.T60
