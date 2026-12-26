import ProximityPrize.SubmissionBinaryLower.CapsBilling65
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
inductive Bill (x:ℕ→ℚ) (z:ℚ):Prop where
 | sm (row:0≤21*(x 10/2)+39*uDegree x-15*yDegree x-40*(qDegree x-x 14)+20*((x 18-x 19)/2+yDegree x/4)+100*(x 4+x 5)-11*x 5-42*x 6+8*(x 8-z)):Bill x z
 | sp (row:0≤43*(x 10/2)+42*uDegree x-18*yDegree x-56*(qDegree x-x 14)+27*((x 18-x 19)/2+yDegree x/4)+100*(x 4+x 5)-86*x 6+8*(x 8-z)):Bill x z
 | f2lower69 (e0:(yDegree x-4*((x 18-x 19)/2))≤64000) (row:0≤8*(x 10/2)+2*uDegree x-4*(qDegree x-x 14)-2*qDegree x+16*(x 4+x 5)-4*x 5-13*x 6+1*(x 8-z)+1*((x 18-x 19)/2+yDegree x/4)):Bill x z
 | f2upper69 (e0:94000≤(yDegree x-4*((x 18-x 19)/2))) (row:0≤116*(x 10/2)+27*uDegree x-9*yDegree x-66*(qDegree x-x 14)-18*qDegree x+232*(x 4+x 5)-50*x 5-177*x 6+15*(x 8-z)+16*((x 18-x 19)/2+yDegree x/4)):Bill x z
 | f2width69 (e0:100000≤yDegree x) (row:0≤22*(x 10/2)+5*uDegree x-1*yDegree x-12*(qDegree x-x 14)-4*qDegree x+44*(x 4+x 5)-10*x 5-44*x 6+3*(x 8-z)+3*((x 18-x 19)/2+yDegree x/4)):Bill x z
 | f2lowrow69 (e0:64000≤(yDegree x-4*((x 18-x 19)/2))) (e1:(yDegree x-4*((x 18-x 19)/2))≤70300) (row:0≤716*(x 10/2)+181*uDegree x-11*yDegree x-369*(qDegree x-x 14)-170*qDegree x+1432*(x 4+x 5)-302*x 5-1113*x 6+96*(x 8-z)+96*((x 18-x 19)/2+yDegree x/4)+15*((2097152+24*((x 18-x 19)/2)+17*yDegree x)/48)):Bill x z
 | f2tight69 (e0:70300≤(yDegree x-4*((x 18-x 19)/2))) (e1:(yDegree x-4*((x 18-x 19)/2))≤94000) (e2:16*(2*(yDegree x-4*((x 18-x 19)/2))-131072)≤20*((x 18-x 19)/2)+yDegree x) (row:0≤38*(x 10/2)+9*uDegree x-1*yDegree x-20*(qDegree x-x 14)-8*qDegree x+76*(x 4+x 5)-17*x 5-59*x 6+5*(x 8-z)+5*((x 18-x 19)/2+yDegree x/4)):Bill x z
 | f2highrow69 (e0:70300≤(yDegree x-4*((x 18-x 19)/2))) (e1:(yDegree x-4*((x 18-x 19)/2))≤94000) (row:0≤42*(x 10/2)+13*uDegree x-5*yDegree x-25*(qDegree x-x 14)-8*qDegree x+84*(x 4+x 5)-15*x 5-69*x 6+6*(x 8-z)+7*((x 18-x 19)/2+yDegree x/4)+5*((2097152+24*((x 18-x 19)/2)+49*yDegree x)/96)):Bill x z
 | f3 (row:0≤3*(x 10/2)+7*uDegree x-3*yDegree x-3*(qDegree x-x 14)-3*qDegree x+13*(x 4+x 5)-12*x 6+1*((x 18-x 19)/2+yDegree x/4)):Bill x z
 | zhnilnew66 (row:0≤1*(x 10/2)+4*uDegree x-2*yDegree x-1*(qDegree x-x 14)-2*qDegree x+6*(x 4+x 5)-6*x 6):Bill x z
 | zhfirstnew66 (row:0≤107*(x 10/2)+131*uDegree x-52*yDegree x-63*(qDegree x-x 14)-79*qDegree x+280*(x 4+x 5)+25*x 5-288*x 6+9*((x 18-x 19)/2+yDegree x/4)):Bill x z
 | zhlastnew66 (row:0≤63*(x 10/2)+56*uDegree x-25*yDegree x-12*(qDegree x-x 14)-59*qDegree x+113*(x 4+x 5)+39*x 5-169*x 6):Bill x z
 | zh4new66 (row:0≤4*(x 10/2)+6*uDegree x-3*yDegree x-3*(qDegree x-x 14)-3*qDegree x+15*(x 4+x 5)-3*x 5-12*x 6+1*(x 8-z)+1*((x 18-x 19)/2+yDegree x/4)):Bill x z
 | zh5plain67 (row:0≤34*(x 10/2)+58*uDegree x-24*yDegree x-21*(qDegree x-x 14)-34*qDegree x+117*(x 4+x 5)+1*x 5-112*x 6+1*((x 18-x 19)/2+yDegree x/4)):Bill x z
 | zh5log67 (row:0≤22*(x 10/2)+40*uDegree x-18*yDegree x-8*(qDegree x-x 14)-29*qDegree x+78*(x 4+x 5)-75*x 6):Bill x z
 | zh6new66 (row:0≤44*(x 10/2)+75*uDegree x-31*yDegree x-27*(qDegree x-x 14)-44*qDegree x+157*(x 4+x 5)-5*x 5-144*x 6+1*((x 18-x 19)/2+yDegree x/4)):Bill x z
 | uhstd63 (row:0≤36*(x 10/2)+26*uDegree x-12*yDegree x-4*(qDegree x-x 14)-33*qDegree x+64*(x 4+x 5)+15*x 5-75*x 6):Bill x z
 | z3low67 (row:0≤6*(x 10/2)+2*uDegree x-2*yDegree x-2*(qDegree x-x 14)-3*qDegree x+15*(x 4+x 5)-5*x 5-9*x 6+2*((x 18-x 19)/2+yDegree x/4)+3*((2097152+35*yDegree x)/96)):Bill x z
 | z3high67 (high:59920≤yDegree x) (row:0≤97*(x 10/2)+28*uDegree x-87*yDegree x-45*(qDegree x-x 14)-21*qDegree x+250*(x 4+x 5)-90*x 5-142*x 6+12*((x 18-x 19)/2+yDegree x/4)+24*x 20):Bill x z
 | u3lo63 (row:0≤212*(x 10/2)+137*uDegree x-116*yDegree x-134*(qDegree x-x 14)-82*qDegree x+630*(x 4+x 5)-186*x 5-414*x 6+48*((x 18-x 19)/2+yDegree x/4)+88*((x 18-x 19+yDegree x/4)/8)+181*((2097152+35*yDegree x)/96)):Bill x z
 | u3hi63 (high:59920≤yDegree x) (row:0≤102*(x 10/2)+102*uDegree x-126*yDegree x-60*(qDegree x-x 14)-52*qDegree x+328*(x 4+x 5)-69*x 5-242*x 6+5*((x 18-x 19)/2+yDegree x/4)+80*((x 18-x 19+yDegree x/4)/8)):Bill x z
 | llone65 (row:0≤5*(x 10/2)+5*uDegree x-3*yDegree x-1*(qDegree x-x 14)-5*qDegree x+13*(x 4+x 5)-12*x 6):Bill x z
 | llshort69 (row:0≤31*(x 10/2)+31*uDegree x-14*yDegree x-6*(qDegree x-x 14)-31*qDegree x+63*(x 4+x 5)+16*x 5-75*x 6-124):Bill x z
 | llarc69 (hy0:256≤yDegree x) (hy1:yDegree x≤3840) (row:0≤57*(x 10/2)+57*uDegree x-114*yDegree x-11*(qDegree x-x 14)-57*qDegree x+129*(x 4+x 5)+17*x 5-138*x 6-912+99*((yDegree x+44)/2)):Bill x z
 | lllow69 (hy0:512≤yDegree x) (hy1:yDegree x≤3584) (row:0≤57*(x 10/2)+57*uDegree x-114*yDegree x-11*(qDegree x-x 14)-57*qDegree x+68*(x 4+x 5)+71*x 5-138*x 6-1824+160*(yDegree x/3)):Bill x z
 | lldeep69 (hy0:2048≤yDegree x) (hy1:yDegree x≤3072) (row:0≤53*(x 10/2)+53*uDegree x-106*yDegree x-10*(qDegree x-x 14)-53*qDegree x+120*(x 4+x 5)+16*x 5-129*x 6-3392+85*(yDegree x/4)):Bill x z
 | llwide69 (hy0:2048≤yDegree x) (row:0≤16*(x 10/2)+16*uDegree x-32*yDegree x-3*(qDegree x-x 14)-16*qDegree x+19*(x 4+x 5)+22*x 5-64*x 6-2048+15*1):Bill x z
 | llbroad69 (hy0:4096≤yDegree x) (row:0≤11*(x 10/2)+11*uDegree x-22*yDegree x-2*(qDegree x-x 14)-11*qDegree x+23*(x 4+x 5)+5*x 5-28*x 6-176):Bill x z
 | e8lo63 (row0:0≤384*(x 10/2)+198*uDegree x-51*yDegree x-252*(qDegree x-x 14)-92*qDegree x+737*(x 4+x 5)+9*x 5-694*x 6+52*(x 8-z)+60*((x 18-x 19)/2+yDegree x/4)+1*x 20) (row1:0≤131*(x 10/2)+51*uDegree x-14*yDegree x-97*(qDegree x-x 14)-13*qDegree x+272*(x 4+x 5)-47*x 5-155*x 6+16*(x 8-z)+32*((x 18-x 19)/2+yDegree x/4)+76*x 20) (row2:0≤7*(x 10/2)+3*uDegree x-1*yDegree x-5*(qDegree x-x 14)-1*qDegree x+12*(x 4+x 5)+1*x 5-9*x 6+2*(x 8-z)+2*((x 18-x 19)/2+yDegree x/4)+3*x 20) (row3:0≤340*(x 10/2)+156*uDegree x-37*yDegree x-236*(qDegree x-x 14)-60*qDegree x+625*(x 4+x 5)+10*x 5-614*x 6+18*(x 8-z)+66*((x 18-x 19)/2+yDegree x/4)+85*x 20):Bill x z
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
theorem Account.f2lower69 (ac:Account x z i b v k r e w g a z0 c) (dn:d≤0) (e0:(yDegree x-4*((x 18-x 19)/2))≤64000)
  (pay:0≤8*k+2*(2*r+e)-4*(g-w)-2*g+16*i-4*b-13*v+2*d+1*(a-z0)+1*c):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.f2lower69 e0
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn]

theorem Account.f2upper69 (ac:Account x z i b v k r e w g a z0 c) (dn:d≤0) (e0:94000≤(yDegree x-4*((x 18-x 19)/2)))
  (pay:0≤116*k+27*(2*r+e)-9*e-66*(g-w)-18*g+232*i-50*b-177*v+18*d+15*(a-z0)+16*c):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.f2upper69 e0
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn]

theorem Account.f2width69 (ac:Account x z i b v k r e w g a z0 c) (dn:d≤0) (e0:100000≤yDegree x)
  (pay:0≤22*k+5*(2*r+e)-1*e-12*(g-w)-4*g+44*i-10*b-44*v+4*d+3*(a-z0)+3*c):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.f2width69 e0
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn]

theorem Account.f2lowrow69 (ac:Account x z i b v k r e w g a z0 c) (dn:d≤0) (e0:64000≤(yDegree x-4*((x 18-x 19)/2))) (e1:(yDegree x-4*((x 18-x 19)/2))≤70300) {j8:ℤ} (jj:48*(j8:ℚ)≤(2097152+24*((x 18-x 19)/2)+17*yDegree x))
  (pay:0≤716*k+181*(2*r+e)-11*e-369*(g-w)-170*g+1432*i-302*b-1113*v+170*d+96*(a-z0)+96*c+15*j8):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.f2lowrow69 e0 e1
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn,jj]

theorem Account.f2tight69 (ac:Account x z i b v k r e w g a z0 c) (dn:d≤0) (e0:70300≤(yDegree x-4*((x 18-x 19)/2))) (e1:(yDegree x-4*((x 18-x 19)/2))≤94000) (e2:16*(2*(yDegree x-4*((x 18-x 19)/2))-131072)≤20*((x 18-x 19)/2)+yDegree x)
  (pay:0≤38*k+9*(2*r+e)-1*e-20*(g-w)-8*g+76*i-17*b-59*v+8*d+5*(a-z0)+5*c):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.f2tight69 e0 e1 e2
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn]

theorem Account.f2highrow69 (ac:Account x z i b v k r e w g a z0 c) (dn:d≤0) (e0:70300≤(yDegree x-4*((x 18-x 19)/2))) (e1:(yDegree x-4*((x 18-x 19)/2))≤94000) {j8:ℤ} (jj:96*(j8:ℚ)≤(2097152+24*((x 18-x 19)/2)+49*yDegree x))
  (pay:0≤42*k+13*(2*r+e)-5*e-25*(g-w)-8*g+84*i-15*b-69*v+8*d+6*(a-z0)+7*c+5*j8):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.f2highrow69 e0 e1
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
  (pay:0≤107*k+131*(2*r+e)-52*e-63*(g-w)-79*g+280*i+25*b-288*v+79*d+9*c+28*y):Bill x z:=by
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
  (pay:0≤63*k+56*(2*r+e)-25*e-12*(g-w)-59*g+113*i+39*b-169*v+31*d+32*y):Bill x z:=by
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
  (pay:0≤22*k+40*(2*r+e)-18*e-8*(g-w)-29*g+78*i-75*v+22*d+7*y):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.zh5log67
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 have yn:=Int.cast_le (R:=ℚ).mpr yn
 push_cast at yn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn,yn]
theorem Account.zh6new66 (ac:Account x z i b v k r e w g a z0 c) (dn:d≤0)
  (pay:0≤44*k+75*(2*r+e)-31*e-27*(g-w)-44*g+157*i-5*b-144*v+44*d+1*c):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.zh6new66
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn]
theorem Account.uhstd63 (ac:Account x z i b v k r e w g a z0 c) (dn:d≤0) (yn:y≤0)
  (pay:0≤36*k+26*(2*r+e)-12*e-4*(g-w)-33*g+64*i+15*b-75*v+14*d+22*y):Bill x z:=by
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

theorem Account.z3high67 {j8:ℤ} (ac:Account x z i b v k r e w g a z0 c) (dn:d≤0) (high:59920≤yDegree x) (fee:(j8:ℚ)≤x 20)
  (pay:0≤97*k+28*(2*r+e)-87*e-45*(g-w)-21*g+250*i-90*b-142*v+14*d+12*c+24*j8):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.z3high67 high
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn,fee]
theorem Account.u3lo63 {j8:ℤ} (ac:Account x z i b v k r e w g a z0 c) (dn:d≤0) (yn:(32:ℚ)*y≤4*(x 18-x 19)+yDegree x) (fee:(96:ℚ)*j8≤2097152+35*yDegree x)
  (pay:0≤212*k+137*(2*r+e)-116*e-134*(g-w)-82*g+630*i-186*b-414*v+49*d+48*c+88*y+181*j8):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.u3lo63
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn,yn,fee]
theorem Account.u3hi63 (ac:Account x z i b v k r e w g a z0 c) (dn:d≤0) (yn:(32:ℚ)*y≤4*(x 18-x 19)+yDegree x) (high:59920≤yDegree x)
  (pay:0≤102*k+102*(2*r+e)-126*e-60*(g-w)-52*g+328*i-69*b-242*v+22*d+5*c+80*y):Bill x z:=by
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
theorem Account.llshort69 (ac:Account x z i b v k r e w g a z0 c) (dn:d≤ -4)
  (pay:0≤31*k+31*(2*r+e)-14*e-6*(g-w)-31*g+63*i+16*b-75*v+31*d):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.llshort69
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn]
theorem Account.llarc69 {jm:ℤ} (ac:Account x z i b v k r e w g a z0 c) (dn:d≤ -16) (hy0:256≤yDegree x) (hy1:yDegree x≤3840) (fee:2*(jm:ℚ)≤yDegree x+44)
  (pay:0≤57*k+57*(2*r+e)-114*e-11*(g-w)-57*g+129*i+17*b-138*v+57*d+99*jm):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.llarc69 hy0 hy1
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn,fee]
theorem Account.lllow69 {jm:ℤ} (ac:Account x z i b v k r e w g a z0 c) (dn:d≤ -32) (hy0:512≤yDegree x) (hy1:yDegree x≤3584) (fee:3*(jm:ℚ)≤yDegree x)
  (pay:0≤57*k+57*(2*r+e)-114*e-11*(g-w)-57*g+68*i+71*b-138*v+57*d+160*jm):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.lllow69 hy0 hy1
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn,fee]
theorem Account.lldeep69 {jm:ℤ} (ac:Account x z i b v k r e w g a z0 c) (dn:d≤ -64) (hy0:2048≤yDegree x) (hy1:yDegree x≤3072) (fee:4*(jm:ℚ)≤yDegree x)
  (pay:0≤53*k+53*(2*r+e)-106*e-10*(g-w)-53*g+120*i+16*b-129*v+53*d+85*jm):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.lldeep69 hy0 hy1
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn,fee]
theorem Account.llwide69 {jm:ℤ} (ac:Account x z i b v k r e w g a z0 c) (dn:d≤ -128) (hy0:2048≤yDegree x) (fee:(jm:ℚ)≤1)
  (pay:0≤16*k+16*(2*r+e)-32*e-3*(g-w)-16*g+19*i+22*b-64*v+16*d+15*jm):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.llwide69 hy0
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn,fee]
theorem Account.llbroad69 (ac:Account x z i b v k r e w g a z0 c) (dn:d≤ -16) (hy0:4096≤yDegree x)
  (pay:0≤11*k+11*(2*r+e)-22*e-2*(g-w)-11*g+23*i+5*b-28*v+11*d):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.llbroad69 hy0
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn]
theorem Account.e8lo63 {j8:ℤ} (ac:Account x z i b v k r e w g a z0 c) (dn:d≤0) (fee:(j8:ℚ)≤x 20)
  (pay0:0≤384*k+198*(2*r+e)-51*e-252*(g-w)-92*g+737*i+9*b-694*v+92*d+52*(a-z0)+60*c+1*j8)
  (pay1:0≤131*k+51*(2*r+e)-14*e-97*(g-w)-13*g+272*i-47*b-155*v+13*d+16*(a-z0)+32*c+76*j8)
  (pay2:0≤7*k+3*(2*r+e)-1*e-5*(g-w)-1*g+12*i+1*b-9*v+1*d+2*(a-z0)+2*c+3*j8)
  (pay3:0≤340*k+156*(2*r+e)-37*e-236*(g-w)-60*g+625*i+10*b-614*v+60*d+18*(a-z0)+66*c+85*j8)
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
