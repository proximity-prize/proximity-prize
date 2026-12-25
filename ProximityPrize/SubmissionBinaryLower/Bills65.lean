import ProximityPrize.SubmissionBinaryLower.Fits60
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open BetaKernel.Table B6430Wall1R
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000
def wall1RowII48 (x:ℕ → ℚ):Prop :=
 1872*524288+268*(qDegree x-524288)≤208*x 10+2744*uDegree x-1373*yDegree x+2920*(x 4+x 5)-3816*x 6 ∨
 (yDegree x≤3072 ∧ 48*524288+4*(qDegree x-524288)≤8*x 10+64*uDegree x+41*yDegree x+16*(x 4+x 5)-96*x 6) ∨
 (11008≤yDegree x ∧ 384*524288+48*(qDegree x-524288)≤44*x 10+568*uDegree x-516*yDegree x+88*(x 4+x 5)-792*x 6) ∨
 (3072≤yDegree x ∧ yDegree x≤11008 ∧ 48*524288+4*(qDegree x-524288)≤8*x 10+64*uDegree x-71*yDegree x+16*(x 4+x 5)-96*x 6+112*((11*yDegree x)/20))
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
inductive Bill (x:ℕ→ℚ) (z:ℚ):Prop where
 | sm (row:0≤21*(x 10/2)+39*uDegree x-15*yDegree x-40*(qDegree x-x 14)+20*((x 18-x 19)/2+yDegree x/4)+100*(x 4+x 5)-11*x 5-42*x 6+8*(x 8-z)):Bill x z
 | sp (row:0≤43*(x 10/2)+42*uDegree x-18*yDegree x-56*(qDegree x-x 14)+27*((x 18-x 19)/2+yDegree x/4)+100*(x 4+x 5)-86*x 6+8*(x 8-z)):Bill x z
 | f2 (row:0≤25*(x 10/2)+7*uDegree x-1*yDegree x-13*(qDegree x-x 14)-6*qDegree x+50*(x 4+x 5)-9*x 5-39*x 6+3*(x 8-z)+3*((x 18-x 19)/2+yDegree x/4)):Bill x z
 | f3 (row:0≤3*(x 10/2)+7*uDegree x-3*yDegree x-3*(qDegree x-x 14)-3*qDegree x+13*(x 4+x 5)-12*x 6+1*((x 18-x 19)/2+yDegree x/4)):Bill x z
 | zh (row:0≤30*(x 10/2)+51*uDegree x-21*yDegree x-18*(qDegree x-x 14)-30*qDegree x+100*(x 4+x 5)-100*x 6):Bill x z
 | uhstd63 (row:0≤16*(x 10/2)+16*uDegree x-7*yDegree x-4*(qDegree x-x 14)-15*qDegree x+37*(x 4+x 5)-38*x 6):Bill x z
 | z3 (row:0≤146*(x 10/2)+52*uDegree x-18*yDegree x-50*(qDegree x-x 14)-72*qDegree x+396*(x 4+x 5)-124*x 5-196*x 6+4*(x 8-z)+36*((x 18-x 19)/2+yDegree x/4)):Bill x z
 | u3lo63 (row:0≤50*(x 10/2)+34*uDegree x-14*yDegree x-20*(qDegree x-x 14)-30*qDegree x+140*(x 4+x 5)-42*x 5-98*x 6+5*((x 18-x 19)/2+yDegree x/4)+32*((x 18-x 19+yDegree x/4)/8)):Bill x z
 | ll (row:0≤16*(x 10/2)+16*uDegree x-8*yDegree x-3*(qDegree x-x 14)-16*qDegree x+40*(x 4+x 5)-38*x 6):Bill x z
 | e8lo63 (nc:ℚ) (hp:nc≤x 7) (cap:1000000*x 1+2362333*x 4+1181086*x 5-1103926*x 6-82689*z+25066*x 7+75000*nc<285182000000) (row:0≤64*(x 10/2)+32*uDegree x-8*yDegree x-44*(qDegree x-x 14)-13*qDegree x+108*(x 4+x 5)+15*x 5-116*x 6+9*(x 8-z)+12*((x 18-x 19)/2+yDegree x/4)+6*nc+2*x 7):Bill x z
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
theorem Account.f2 (ac:Account x z i b v k r e w g a z0 c) (dn:d≤0)
  (pay:0≤25*k+7*(2*r+e)-1*e-13*(g-w)-6*g+50*i-9*b-39*v+6*d+3*(a-z0)+3*c):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.f2
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn]
theorem Account.f3 (ac:Account x z i b v k r e w g a z0 c) (dn:d≤0)
  (pay:0≤3*k+7*(2*r+e)-3*e-3*(g-w)-3*g+13*i-12*v+3*d+1*c):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.f3
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn]
theorem Account.zh (ac:Account x z i b v k r e w g a z0 c) (dn:d≤0)
  (pay:0≤30*k+51*(2*r+e)-21*e-18*(g-w)-30*g+30*d+100*i-100*v):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.zh
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn]
theorem Account.uhstd63 (ac:Account x z i b v k r e w g a z0 c) (dn:d≤0) (yn:y≤0)
  (pay:0≤16*k+16*(2*r+e)-7*e-4*(g-w)-15*g+37*i-38*v+9*d+6*y):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.uhstd63
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 have yn:=Int.cast_le (R:=ℚ).mpr yn
 push_cast at yn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn,yn]
theorem Account.z3 (ac:Account x z i b v k r e w g a z0 c) (dn:d≤0)
  (pay:0≤146*k+52*(2*r+e)-18*e-50*(g-w)-72*g+48*d+396*i-124*b-196*v+4*(a-z0)+36*c):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.z3
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn]
theorem Account.u3lo63 (ac:Account x z i b v k r e w g a z0 c) (dn:d≤0) (yn:(32:ℚ)*y≤4*(x 18-x 19)+yDegree x)
  (pay:0≤50*k+34*(2*r+e)-14*e-20*(g-w)-30*g+140*i-42*b-98*v+18*d+5*c+32*y):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.u3lo63
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn,yn]
theorem Account.ll (ac:Account x z i b v k r e w g a z0 c) (dn:d≤0)
  (pay:0≤16*k+16*(2*r+e)-8*e-3*(g-w)-16*g+40*i-38*v+16*d):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.ll
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn]
theorem Account.e8lo63 {j8:ℤ} (ac:Account x z i b v k r e w g a z0 c) (dn:d≤0) (fee:(j8:ℚ)≤x 7)
  (nc:ℚ) (hp:nc≤x 7) (cap:1000000*x 1+2362333*x 4+1181086*x 5-1103926*x 6-82689*z+25066*x 7+75000*nc<285182000000) (fee2:(y:ℚ)≤nc)
  (pay:0≤64*k+32*(2*r+e)-8*e-44*(g-w)-13*g+108*i+15*b-116*v+13*d+9*(a-z0)+12*c+6*y+2*j8):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.e8lo63 nc hp cap
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn,fee,fee2]
theorem Account.d8 (ac:Account x z i b v k r e w g a z0 c)
  (pay:0≤3*k+10*(2*r+e)-5*e-8*(g-w)+4*c+13*i+3*b-15*v+1*(a-z0)):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.d8
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h]
end ProximityPrize.SubmissionBinaryLower.T60
section
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open BetaKernel.Table B6430Wall1R
set_option maxHeartbeats 3600000
set_option maxRecDepth 8000
open T60
def eighthGuard64 (x:ℕ→ℚ) (z:ℚ):Prop:=
 1000000*x 1+2362333*x 4+1181086*x 5-1103926*x 6-82689*z+25066*x 7<285182000000
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end
