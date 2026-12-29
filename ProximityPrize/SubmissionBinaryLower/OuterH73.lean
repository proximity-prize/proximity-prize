import ProximityPrize.SubmissionBinaryLower.F3Parity73
import ProximityPrize.SubmissionBinaryLower.ContactLog72
import ProximityPrize.SubmissionBinaryLower.IntSum73
import ProximityPrize.SubmissionBinaryLower.F3Contact73
import ProximityPrize.SubmissionBinaryLower.TMiddle69
set_option Elab.async false
set_option linter.all false
section ProofsOuterH73
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
section
open ube ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 2300000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
theorem uAV2 (data:A.TerminalData B r) (input:NativeInputs A r) (x:L)
 {kind:TerminalSiteKind} {m:ℤ} (atx:TerminalSiteAt D x kind)
 (pr:TerminalPointRows kind (data.pointNumbers x m)) :
 let n:=data.pointNumbers x m
 0<n.secondNumerator -> n.finalSource=0 -> n.leading=0 ->
  2*n.terminalDenominator+n.finalSource<2*n.secondNumerator ->
  n.determinantRoot<2*n.terminalDenominator+n.finalSource ->
  (2*n.terminalDenominator+n.finalSource-n.determinantRoot)%2=1 -> 2<=n.middle:=by
 intro n hg he ha hi hk hj
 have out:kind.isNode=0:=by
  by_contra h
  have h1:kind.isNode=1:=by cases kind <;> first | rfl | exact False.elim (h rfl)
  have no:n.finalSource=if 0<n.secondNumerator then 1 else 0:=pr.originY1 h1
  rw[if_pos hg] at no
  omega
 have t:n.firstCoefficient=2*n.secondCoefficient+n.finalSource:=pr.second_factor
 have d:n.terminalDenominator=n.secondCoefficient+n.crossPolynomial:=pr.D_eq
 have non: -kind.lowAllowance<=n.firstCoefficient:=pr.uiX
 have cl:min (n.firstNumerator+n.secondDenominator) (n.secondNumerator+n.firstDenominator)<=n.crossPolynomial:=pr.cross_low
 have cu:min n.crossPolynomial (n.secondNumerator+n.firstDenominator)<=n.firstNumerator+n.secondDenominator:=pr.cross_upper_first
 have fd:0<=n.firstDenominator:=pr.first_denominator_nonneg
 have cc:n.secondNumerator=0\/n.secondDenominator=0:=pr.coprime_second
 have wr:n.wronskianOrder=n.firstCoefficient+2*n.firstNumerator:=pr.wronskian
 have il:kind.lowAllowance=0:=by clear * - out;cases kind <;> simp_all [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode]
 have dq:n.wronskianOrder=2*n.terminalDenominator+n.finalSource:=by omega
 have om:=atx.site_values.1.trans out
 have mm:=uBAY data input x om ha
 rw[<-dq] at hk hj
 change ord x (ext A.terminalK)<ord x (ext (planeMap q)) at hk
 specialize mm hk hj
 change 2<=ord x (ext (planeMap (D.gj 1)))-ord x (ext (planeMap Ndom))
 omega
end
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsOuterH73
section ProofsZhPaySb73
set_option maxHeartbeats 18500000
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
open ProximityPrize.SubmissionBinaryLower.ugQ
set_option maxRecDepth 22000
set_option maxHeartbeats 125000000 in
private theorem uDyW {i b v k r e w g a z u n D remU remA remT height c:ℤ}
 (q0:0 <= i)
 (q1:0 <= i-b)
 (q2:0 <= b)
 (q4:0 <= 1-i-v)
 (q5:0 <= e)
 (q6:0 <= 1-e)
 (q7:0 <= r)
 (q8:0 <= k+i)
 (q9:0 <= 2*k-w-4*v+3*i-b)
 (q10:0 <= a)
 (q12:u <= z+k-r+w/\z+k-r+w <= u)
 (q13:0 <= D+remU)
 (q15:0 <= 1-remU)
 (q16:0 <= k-a-2*g+2*w\/0 <= 2*k-r+2*w)
 (q20:0 <= 1-remA)
 (q21:0 <= remT)
 (q22:0 <= 1-remT)
 (q23:g <= 0/\0 <= g)
 (q24:0 <= r+i-w)
 (q26:0 <= -v\/0 <= r-2)
 (q29:0 <= D+k-r+w\/0 <= D-k+r-w)
 (q37:0 <= c)
 (q40:0 <= -1-(18302038941*i-9437893904*b-15299719616*v+4718946952*k+8136035797*r-3417088845*e-3172846107*w-4718946952*g+241933251*a-241933251*(remA)+4718946952*D+569129893*c))
 (extra41:0 <= (0)-(e+u-z-remT)\/0 <= (e+u-z-remT)-(4))
 (extra42:0 <= (-2)-(r-e)\/0 <= (r-e)-(0))
 (extra43:0 <= (-2)-(a-remA)\/0 <= (a-remA)-(0)):False:=by
 exact ugQ.peelFalse
  (jYI i b v k r e w g a z u n D remU remA remT height c)
  jNk
  (pC 22101 7 0x235739ac62d093c49308801348a510c686ad858d5ef739ac62ca54dd093c486088013486a14deb61666b18b24c0010c211a235739093c4a5615c1ec535cffa626352180019ccd651193c4b814c21586d857390913385ca35425d93c40019ccd250b814c21586d857390913385c9a98a52184c61707c0498000860843412a96e8d4e71942123c4d2d9d2701fd7e1e462e35464f121800348b81d0530854b615ce4244ce17298a52184c6170a2e)
  ⟨⟨⟨⟨q0,⟨q1,q2⟩⟩,⟨q4,⟨q5,q6⟩⟩⟩,⟨⟨q7,⟨q8,q9⟩⟩,⟨⟨q10,q12⟩,⟨q13,q15⟩⟩⟩⟩,⟨⟨⟨q16,⟨q20,q21⟩⟩,⟨q22,⟨q23,q24⟩⟩⟩,⟨⟨q26,⟨q29,q37⟩⟩,⟨⟨q40,extra41⟩,⟨extra42,extra43⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 125000000 in
private theorem uDyX {i b v k r e w g a z u n D remU remA remT height c:ℤ}
 (q0:0 <= i)
 (q1:0 <= i-b)
 (q4:0 <= 1-i-v)
 (q6:0 <= 1-e)
 (q9:0 <= 2*k-w-4*v+3*i-b)
 (q10:0 <= a)
 (q13:0 <= D+remU)
 (q15:0 <= 1-remU)
 (q20:0 <= 1-remA)
 (q23:0 <= g-16)
 (q26:0 <= r-g)
 (q31:0 <= 2*r+i-w)
 (q37:0 <= c)
 (q40:0 <= -1-(18302038941*i-9437893904*b-15299719616*v+4718946952*k+8136035797*r-3417088845*e-3172846107*w-4718946952*g+241933251*a-241933251*(remA)+4718946952*D+569129893*c)):False:=by
 exact ugQ.peelFalse
  (jYI i b v k r e w g a z u n D remU remA remT height c)
  jNl
  (pC 20801 1 0x8e3a1aec6429e494003594c44111a35b85)
  ⟨⟨⟨q0,⟨q1,q4⟩⟩,⟨⟨q6,q9⟩,⟨q10,q13⟩⟩⟩,⟨⟨q15,⟨q20,q23⟩⟩,⟨⟨q26,q31⟩,⟨q37,q40⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 125000000 in
private theorem uDyY {i b v k r e w g a z u n D remU remA remT height c:ℤ}
 (q0:0 <= i)
 (q1:0 <= i-b)
 (q2:0 <= b)
 (q3:0 <= v)
 (q4:0 <= 1-i-v)
 (q5:0 <= e)
 (q6:0 <= 1-e)
 (q7:0 <= r)
 (q9:0 <= 2*k-w-4*v+3*i-b)
 (q10:0 <= a)
 (q11:0 <= z)
 (q12:u <= z+k-r+w/\z+k-r+w <= u)
 (q20:0 <= 1-remA)
 (q21:0 <= remT)
 (q22:0 <= 1-remT)
 (q24:z <= 0/\0 <= z)
 (q25:0 <= -v\/0 <= e-1)
 (q26:k <= r-w/\r-w <= k)
 (q27:0 <= r+i+D-g)
 (q30:u <= 0/\0 <= u)
 (q31:0 <= -v\/0 <= r-2)
 (q37:0 <= c)
 (q40:0 <= -1-(18302038941*i-9437893904*b-15299719616*v+4718946952*k+8136035797*r-3417088845*e-3172846107*w-4718946952*g+241933251*a-241933251*(remA)+4718946952*D+569129893*c))
 (extra41:0 <= (0)-(e+u-z-remT)\/0 <= (e+u-z-remT)-(4))
 (extra42:0 <= (-2)-(r-e)\/0 <= (r-e)-(0))
 (extra43:0 <= (-1)-(D+u-g)\/0 <= (D+u-g)-(0))
 (extra44:0 <= (0)-(r-e)\/0 <= (r-e)-(2))
 (extra45:0 <= (0)-(e)\/0 <= (e)-(1))
 (extra46:0 <= (-1)-(k)\/0 <= (k)-(0))
 (extra47:0 <= (-1)-(k-w)\/0 <= (k-w)-(0))
 (extra48:0 <= (0)-(i)\/0 <= (i)-(1))
 (extra49:0 <= (-2)-(a-remA)\/0 <= (a-remA)-(0)):False:=by
 exact ugQ.peelBPEFalse
  (jYI i b v k r e w g a z u n D remU remA remT height c)
  jNm 0x38182414143628172012140a242e0c1008208000101710341c3200241823100e140c0c3a003c08080008442a103008060410142e0c3804023c1c80011c24 0x110adc0ca013000000001c0ca013
  (pC 18005 10 0xf6fe109c790bc29141a22700bd87440496cf07b14d73fd7c5a53aeb89a2ac1e1a1001c0547320367709e81b5ff1e2f9e13185c28910550dd711c015632d661c5e7500801e312b30fc115a111600e627f09ee097be986cc5f9d6953e124b0190530eca3fd45983d8a6b9ff1f24542fe17ee068cd0c3a2020b307b14d73fe3e490d7491f2d508246414cbab6fdfadf61b3cb9105550c010cbfb196b30f239a9fcbdca4c60ea010cb7635661f822b4222c01cc4fe13dc12f7d30d98bf3a91c9a9886a004b4a42416c66acc388960ea01002c4acc3f1b69913cb872138f94be1f082e)
  ⟨⟨⟨⟨⟨q0,q1⟩,⟨q2,q3⟩⟩,⟨⟨q4,q5⟩,⟨q6,q7⟩⟩⟩,⟨⟨⟨q9,q10⟩,⟨q11,q12⟩⟩,⟨⟨q20,q21⟩,⟨q22,q24⟩⟩⟩⟩,⟨⟨⟨⟨q25,q26⟩,⟨q27,q30⟩⟩,⟨⟨q31,q37⟩,⟨q40,extra41⟩⟩⟩,⟨⟨⟨extra42,extra43⟩,⟨extra44,extra45⟩⟩,⟨⟨extra46,extra47⟩,⟨extra48,extra49⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 125000000 in
private theorem uDyZ {i b v k r e w g a z u n D remU remA remT height c:ℤ}
 (q0:0 <= i)
 (q1:0 <= i-b)
 (q2:0 <= b)
 (q3:0 <= v)
 (q4:0 <= 1-i-v)
 (q5:0 <= e)
 (q6:0 <= 1-e)
 (q9:0 <= 2*k-w-4*v+3*i-b)
 (q10:0 <= a)
 (q11:0 <= z)
 (q12:u <= z+k-r+w/\z+k-r+w <= u)
 (q13:0 <= D+remU)
 (q14:0 <= remU)
 (q15:0 <= 1-remU)
 (q19:0 <= remA)
 (q20:0 <= 1-remA)
 (q21:0 <= remT)
 (q22:0 <= 1-remT)
 (q23:0 <= g-16)
 (q24:z <= 0/\0 <= z)
 (q25:0 <= -v\/0 <= e-1)
 (q26:w <= 2*g+a-r/\2*g+a-r <= w)
 (q27:0 <= 2*r+i-4*v-w)
 (q28:0 <= 4*g+4*r-2*e+5*i+2-5*w)
 (q29:0 <= -v\/0 <= a-1)
 (q30:0 <= -v\/0 <= 1-a)
 (q31:0 <= height-16)
 (q33:0 <= height-g\/0 <= g-2*height)
 (q35:0 <= height-g\/0 <= g-3*height\/0 <= c-g)
 (q36:0 <= c)
 (q37:0 <= c-g+height)
 (q38:height <= 16/\16 <= height)
 (q39:0 <= -1-(18302038941*i-9437893904*b-15299719616*v+4718946952*k+8136035797*r-3417088845*e-3172846107*w-4718946952*g+241933251*a-241933251*(remA)+4718946952*D+569129893*c))
 (extra40:0 <= (0)-(3*(r-e)-2*g)\/0 <= (3*(r-e)-2*g)-(2))
 (extra41:0 <= (-8)-(3*(e+u-remT)-4*g)\/0 <= (3*(e+u-remT)-4*g)-(-4))
 (extra42:0 <= (-1)-(2*k-w)\/0 <= (2*k-w)-(0))
 (extra43:0 <= (0)-(b)\/0 <= (b)-(1))
 (extra44:0 <= (0)-(remT)\/0 <= (remT)-(1))
 (extra45:0 <= (-2)-(3*(r-e)-2*g)\/0 <= (3*(r-e)-2*g)-(0))
 (extra46:0 <= (-1)-(D)\/0 <= (D)-(0))
 (extra47:0 <= (0)-(i)\/0 <= (i)-(1))
 (extra48:0 <= (-12)-(3*(e+u-remT)-4*g)\/0 <= (3*(e+u-remT)-4*g)-(-8))
 (extra49:0 <= (0)-(e)\/0 <= (e)-(1))
 (extra50:0 <= (0)-(a-remA)\/0 <= (a-remA)-(2))
 (uiW:0 <= (0)-(a)\/0 <= (a)-(1))
 (ukR:0 <= (-4)-(3*(e+u-remT)-4*g)\/0 <= (3*(e+u-remT)-4*g)-(0))
 (uey:0 <= (-6)-(3*u-3*remU-4*g)\/0 <= (3*u-3*remU-4*g)-(-4))
 (extra54:0 <= (-2)-(a-remA)\/0 <= (a-remA)-(0))
 (extra55:0 <= (-4)-(3*(r-e)-2*g)\/0 <= (3*(r-e)-2*g)-(-2))
 (extra56:0 <= (0)-(remU)\/0 <= (remU)-(1))
 (extra57:0 <= (-8)-(3*u-3*remU-4*g)\/0 <= (3*u-3*remU-4*g)-(-6))
 (extra58:0 <= (0)-(3*r-2*g)\/0 <= (3*r-2*g)-(1))
 (extra59:0 <= (-4)-(3*u-3*remU-4*g)\/0 <= (3*u-3*remU-4*g)-(-2))
 (uig:0 <= (-1)-(3*w-4*g)\/0 <= (3*w-4*g)-(0))
 (extra61:0 <= (0)-(3*(e+u-remT)-4*g)\/0 <= (3*(e+u-remT)-4*g)-(4))
 (extra62:0 <= (0)-(r-k)\/0 <= (r-k)-(1))
 (extra63:0 <= (0)-(3*u-3*remU-4*g)\/0 <= (3*u-3*remU-4*g)-(2))
 (extra64:0 <= (-2)-(3*u-3*remU-4*g)\/0 <= (3*u-3*remU-4*g)-(0))
 (extra65:0 <= (8)-(r-e)\/0 <= (r-e)-(10))
 (extra66:0 <= (-1)-(k-2*height)\/0 <= (k-2*height)-(0))
 (extra67:0 <= (0)-(g-3*height)\/0 <= (g-3*height)-(16))
 (extra68:0 <= (10)-(k-2*height)\/0 <= (k-2*height)-(11))
 (extra69:0 <= (16)-(g-3*height)\/0 <= (g-3*height)-(32))
 (uj4:0 <= (4)-(3*(e+u-remT)-4*g)\/0 <= (3*(e+u-remT)-4*g)-(8))
 (uju:0 <= (-1)-(r-k)\/0 <= (r-k)-(0))
 (extra72:0 <= (4)-(3*u-3*remU-4*g)\/0 <= (3*u-3*remU-4*g)-(6))
 (extra73:0 <= (-2)-(r-k)\/0 <= (r-k)-(-1))
 (extra74:0 <= (8)-(3*(e+u-remT)-4*g)\/0 <= (3*(e+u-remT)-4*g)-(12))
 (extra75:0 <= (0)-(2*k-w)\/0 <= (2*k-w)-(1))
 (extra76:0 <= (20)-(e+u-z-remT)\/0 <= (e+u-z-remT)-(24))
 (extra77:0 <= (2)-(3*u-3*remU-4*g)\/0 <= (3*u-3*remU-4*g)-(4))
 (extra78:0 <= (0)-(3*k-2*g)\/0 <= (3*k-2*g)-(1))
 (extra79:0 <= (2)-(a-remA)\/0 <= (a-remA)-(4))
 (extra80:0 <= (0)-(remA)\/0 <= (remA)-(1))
 (extra81:0 <= (0)-(v)\/0 <= (v)-(1))
 (extra82:0 <= (2)-(3*(r-e)-2*g)\/0 <= (3*(r-e)-2*g)-(4))
 (extra83:0 <= (1)-(D+u-g)\/0 <= (D+u-g)-(2))
 (extra84:0 <= (16)-(e+u-z-remT)\/0 <= (e+u-z-remT)-(20))
 (extra85:0 <= (-1)-(3*k-2*g)\/0 <= (3*k-2*g)-(0))
 (extra86:0 <= (0)-(3*w-4*g)\/0 <= (3*w-4*g)-(1))
 (extra87:0 <= (-3)-(k-g)\/0 <= (k-g)-(-2)):False:=by
 exact ugQ.peelBPEFalse
  (jYI i b v k r e w g a z u n D remU remA remT height c)
  jNn 0x102c802a8021385e14448071802c80708020806f80048032806e806d304e806c806b806a8069806880678066806580648063806280618060805f1815800e805e805d182c1074805c1c60805b805a80590c1580588057805680550c9c08940000248a805418468053182e80528051800580501c721c2b804f804e002c804d804c8010804b804a80498048801e8047148a083028704034443828723c2034188046106e1c4c8045102a80441c5c8025285a80438042080e804108320008144c286c8040082c1c68803f803e803d8007205e803c1066803b1096803a8039803880378036044880358034285c803380132844801520908031381c8030080808060002802f802e802d800a802b1c38443c104c80291428802820562030802780028026341a8024802380220828801f8009801d801c24270c80801b80111460801a8019801880170c8e10422815146c8016145a403e1c36346280141442140a1c24800b0c463016182b80030c888012202a800f00500c6e182a28140c0e102b8001800d80082058381e800c04021c3c8006201024120c1424263c22140c3c4a80001454 0x4062503484b982c000000001c0fa0570000022540008403000000001e10b81f000000000a14904d000000000a06904306836c05ce1ea8730281a410cc160c160887ae07da0db017000000000028982f00000a1cd213a057000000000637981500000d06d209a059000000000a05904d0000000bc4048403000003204c0a9c2b00000a1a5213a057000004184c158c1500000a1b5a34b017000000001a0ca427000000001a38b017000000001c0fb04f00000d06d2142011000000001c0f9c3d000000001e11b463000000000623a816000005034821982c000000004c17a02b00000000064e988900000000041484030000000bc201880f0807f10f5c0fb017000000000837a81607896e07d213a05700000000201f9c37000000001434a427000000000a2a9c6d00000201c004902d000000001e25b46300000d06d80ba057000000000a059097000000000644a815000000000224800300000f085213a059000005034830982c0000100fce12c43d00000f08d2142011000000000202800300000e075209a057000000001214205707896d06ce34940d00000000140a940d00000000080b1c2c000000144404840300000201c202805100000410cc158c1500000201c224800f07842e07d213a0570000110ee01fbc21000000000e38940d0000031bcc0a9c2b00000201c0018c0f00000201c004982d000000001018940d00000a1c5213a057000000001c0ea05700000000180b9c3d0000000012142059000005154821982c000000000000982f00000000102b9c3d000000000a069061000000001213a05900000425cc160c160000020c40008403000000001827b41700000d06d80b9c3d00000201c004840f0000060ac623a815000005034826982c0000000004038405000000001209a057000000000a1490430000000000178403000000000a2a90430000110ee01fb81d000000001e10b41b0000110ee01fbc4b000000001209a0110000020a40008403000000000a0590430000031bcc0b1c2c00000410cc160c16000000024607a816000000001e25b41b00000e07d80b9c3d000000001a0da41300000000121420110000110ee01fbc23000000000c0b1c2c0703ed06d80b9c3d000000000a2a904d000000001e10a427000000000607a816000000000c158c1500000000201fc43d000000001c0fb01700000000040384490000000004038009000000000000840300000e07da0db017000000001213a057000000001a0db01700000000221dc03f
  (pS 33 (pS 34 (pC 5990 8 0x110355d6640c4c390809843f90eee4e5818726ee2d481a70b613bf5928903130f513bb1928903130f313baae4a240d2c3d2240d57251286261e510c0d02643be3ed98a707b14d77bbd818b3d2ac41f0b42446) (pS 38 (pS 45 (pC 18278 6 0x47c8c669b0fb5b739ca7c9e41bab0f99cb61ec3ba57bbafe0d3b7bf8788f4f8daf58c6cf0b605fa2da8c36d798b36176a2c18556ccb16d4619662a66176a2c185bda93bb12afc481b587a002cc4c30a436596712a1edce72fd9ad7772b2c0c3e086053195e1ea66b0df2e01adc2896f9730d16172096a98068b0b51f354cc34585c50b0f8d4b3286ee135aeee5658187d404bf0b7a55c) (pS 52 (pC 5990 10 0x489d661b6c29c615b8527cd8c944a1d987942e50262476e33cc730d516e07963f5b23075d8b9071856e14983058d761655efcd8fd6a250dcc3dc9db1831ae246b70b6244eb00d6e16a209561abd9b6b9996e168489d661b6c29c615b8523f6cad244cc3cad9b9555018c9b76d997616360ca62346c18bdd69ad7f5a8903730f7155fb5afeb51287461f160) (pS 48 (pC 22647 14 0x8a5505d505ad805c276515030e83018e1736edb29fe1644f07986878512cf079867f8523f6384f85c4950d874a868482c0e039536edb29c615ab84803fee2b68d1a8953f7bee55a540e1ec3ba57b9b62e1200ffb8ae071f951a8953f7bee55a540c39c74840d624e223bac46185364ed142655b4ae9cc7ec3ba4008a5b35416b64a13495030e90fcd5acb4665c37f9c803bcc958b2a0c2c88f623fc28963d88db0af9c2038ad9b8931fb0e94fc77df94cb86ff390077992b1454185b4cef9d6b1bd76d29cb0ef882779ff314c6f78898db0af5699de3ad6376eda53961de1c907a7f314c6ef8898db0aec71d21035893888eeb118614da08a6bac5328af0ee8c9aa8f6336c2b1447ca65c3705ad9284d2540c3c477588c30a6d13ae65a2c37035d66ac9426b2a061dd121c08a80c64dbb6cc5b854ed95a4660c3b7118b81d6d2460e299c57874a6c) (pC 18295 11 0x277f42bb16676615c0c388a42b06465d98a830b9b623a32ec3a82b4efe85762ccecc2b81871148560c8dbb1db20a830bcb11d19761d40452d9ee8323c939506156158c01bb190c65d8722c6b8919b6174ab8b9980a739862557e59653892ecd77d44f95c5f872d87b0ee95eeebcf626ee588e8cbb0ea0c1e6712336c2ac2b5ecce6cae1663386998b911ec47f8512c7b11b615f38cc033fc2a52abf72b85ca713927bbea27cae2fc396c3d8774af775e7b13f184038430298caf0ea84211d0c81ef2e727df09ad7772c2c0c3e065a9039b6b994e70ba62f146b014e730c4a264b64b05b666cc3b7442b2772b85b491330f010c0a632bc3aa3603763218cbb0e458d712336c2c7635c48cb70a4f9b1928943b30e94229cac1918e82639a0a830a90c5ee8d602198792b0d883018c888173316e15515af7e594c472d33164180b37bad39197672a0c2ac10d960c6dc9838ce264a5da8b030f69b2806e5a662d51b1b904cedbf0cab0ae3a7297c2da72b85988e5a662e03032ac357b36d7331a616c382c469857ce3330cb70ac447ed95a4899874a860d47485d87546e6c5072)))) (pS 35 (pS 45 (pC 14182 7 0x2108d4b32867d8777282c0c3c778b51862c293e6ab9289436b0f2983c5a8c31616c4778b51862c2c2809943f90ec93396061e53078b51862c2d891585a62ff61ba1d4c96e525830a8993d92d257332d61f7115244c357b110787a5161634f64b495ccad187dc481f59289436b0f2b4b1d04c730d34fdf19ca16aa4e03fafa2fa38aed4ce951cc1dd79e2e7c6a5e862a3a098e61aa2c185b023130e9a18a8e8263986a8b0616f483d2ac41f0b43454) (pS 43 (pC 18295 13 0x8bd0ed4616d85114eb6598aa16c2ed0541854606f1bb4b88a6c3951e16c3771d2466d857cde372cd0b216e158a308c5f1f87697114ce57874ae1666a33244cc1d876af8b21285b96d1988c9e6a2dc0f2c7eb6460ebb17d3b5f12784d465cb3cd25818738e9081ac49c2eccacb8646cc39b5ea2b67c2ccd4664af70d2b5878a6ee1d8cf394d9bdd60e6809a87b0ee94839df20682b3c87b9a90e0cc7a55881f0aa0d9a55c51ae48998d307c4c69ec97c8acae5876e114e57a1d28e9e639a0a830a9045e2d4615b85913ac032dc2aa34107a55fdd6d878694bb495061588f4ab103e1541c983d0ed4615b8558) (pC 18551 10 0xa0cfe57d54e4ed6fb98d22b4185e4cf51b74fca11bef4522baa674a8e60e77d9566d2dc3c3e34c85fa15e1cb96d95a815a0c2837eb218c5d875406c24f6b47300eea5dfca11bed74011ce25c5c96ef6bad0c1c1cebcf48281717dbc9ec609d83502b418516b068cdaaa75325ced42b4185100f26333592e76715a0c2b7275eccbacd7c1b698e5879ddee6433dce6330ad030e2e92fbd9f7b9dc98a818764fa4f5067c98aba88a0db0b25211ce482d27a82b8ef8c4940b10fd57a1856c745ec543d8774a7fdddc4c4b862e5fd1501717db8d8e730d38ad06145ac1a336aa1d4c973b50ad0616f664f64b02e663861db93af665d66be0db4c72c3ceef73219ee7319856818717497decfbdcee4c540c3b27d27a833c0aba88a0db0b25211ce40dfac8631761d5104cedb9ea0ae3a60a1fa5f12a0504340207ae79ce8f0b972d8261ac15a0c2837eb218c5d875440467db487649fb5cb9ca4b61ec3ba57b9d7addebdbe83a9e9161c16234c29c612dc2b4097198065b85548508d57f45b3eda43bb9495030e953aa58b67dee77262a061d7023553ec6334cde3947b895a02a1ee5ea20cfb060e6361ec3ba53fcebd362726c70))) (pS 42 (pC 14199 9 0x1ab5968cc61ea05c2760d516061fa7961f19cb36af5601709d9858187d4045f855e5551ec81c441d0f39a616361eb2ada572c3c046c3d6b3207461da15607d6b3207961d89c8e3a4206b127111800ba0ffbe564cc67b25659841d78813c1de5f126c804f70450ecc58d878a) (pC 22647 14 0x11a0cf115e1677f42bc1ab11b74d02b40c3c88f623fc2837c18ccd6415e1c4b1ec46d854246ca9a43661db0891b2a690fd874a6e7e7032e8dc68b44ef328af0e2290af14bd998a830b2845e66858cdb0bd1b8d1689de6515e1c402d9bb3712b89f6692a061e5201c35819eaf623a272bce6985e8dc68b44ef328af0e4365831bd1e11519ecd254185946e6c8da0cf3b78e6c56d5b4665a16b876a73b683b47140e1ec3ba53fcdb1f22759866d8538c25b85b0d5300cb70ab4f9c1622ec2a546f46e26aeada62e61d73a76bcdc1abaf5695a0a81878e6c38e9081ac49c2eb271a6545eb2634c29b20d3de6a287662a361e2955dd1b89ad6660b461d89a15a77f42bc1ab1bb74d02b40c3c88f623fc2837c18ccd6415e1c4b1ec46d854246ca9a43661db0891b2a690fd874a6e7e70114e578a5c931506179c18c9a23905787d2d965342f24b77d44f95c5da396c3d8774af73af3db883010287bbc34b9282a0c2ac341145abd9b6743cc458521010286ee119c4c97254540c3b71206ab2d6d2856b0e94b5a62f1702aed982d30a31e9669b56d1996859f5fcac808c7e23a4e03faf91f68d4681d4ce951ca1e6d9318f582581cfca0a7b94e0703e2f13cc5cd67883abe2831a71d2103589385de6c13de8acf0d2a0b130a6c834f7c450ecc546c3c53430781576c81458558885630))))) (pS 34 (pC 22647 10 0x56d062010e673757ab4ad4540c382bb346334d1edfb49cb8965deff64595fd83fe5b2a07bbd4c0ee70982cce69e639b54c546c2498b9818d1328b42dbe31cd4f8cc5d7238f9c1ec535c83b21a079e8d2c8722d096b6f814c3c9560f629ae7fbea07963182b8f31e851e30d1e33175c8e3f11f1aeb72750f64340f22e27d0a45c57d3202a2aa67314a70b311042ea50e4f8829868c1ec535cff52fa818b528599a50e4f8829868c1ec535cff7d40f2d2846261d2845724350541855e30004530a42ea3c6fbe2624a8883de450ff7d40f2ca1102319a7edb56d198a2a20cfb060f2dfa92abf9c1d538a070f61dd29fe6d934408c669fb7038fb59ea20cfb060f2dfa92abf9c1d538a063ce3a4206b1270bae592cde422c29b20099af045d53151b0f3442ea3cd6771c1cb4ad383d8a6b9fefa81e59080804377356e50540c39375e6d48153855840280ea5fda81d5b94e5c4b2ef7fcc6540c5a9447ca4314910e043b72d2b515030eba4e2d65533a4988b0a6c940b02798e0d592267092650ec5cc27108080437735493415030e4dd79b52054e156084040a52f03aa499ca8187528501008703aa499ca81874a48469654) (pS 20 (pS 43 (pC 18551 12 0x83014940f149b7d395061445215bcd2be98a830b1de66c2321c28805b373ccae264afa92a061e01c216cb4940f5cf3971a8cb673515061529b08301d6da49b7d315061445395bc74afa62a0c2e965a69fae34d7d3d2701fd7d1772e2bb533a5473073af3e14075b6126df4c5418523b8d3ab8262c46568c5a5274b08a45bc5a1a57d395061644eb00cb70aa8d0d822916f75e695f4e54185587222de455db2056e1620571d1e6a32d9cce541851148b78af1d2be9ca830a8f961d5c1296232ae62e584522deebcd2be9ca830ab09de1bc62a5a01a57e508eaee72b8a87b0ee94ff3bf6486441c8bb9be1d26bd8a913f0a87719565b94b5876e2d00d2b5d79efcbadd0911d68e729ad8d87b0ee94ff3afb243220e45f4f9e8ec6b4d19161634b64be45653461db88ea6d057acb7296b0e94d12dca6d2563210e15622168403435196ce662a0c2aea096af6220745f6b257d51687b0ee95ee7712a9cddee8aa74db0ac6721c2f874da4ac644bc29357ba2a9d36b1a6a08b0a4753682bd65b94b5874a965a888d832ca69afa6bbea27cae2eb9cb61ec3ba57b9d79edcb88349cd682ba6948b0a45bc8ad262252dc2c76f22b4988948b0a4d776d3dd63928a4a02b5874a5a20c052443534fee24ac72c1359506167854a13d24cc78715a0e45c4fa160e5f122a3c67a4998f0e2b41c8b89f42c1cbe245a568d1e4569311d69ce49361506174b3ac26bb94d34731d4ad3abf3d1f5ff39e361ec3ba53fcebcfe52655b077004992d875068965460de6d46145855848469c) (pC 18551 10 0x277b42536b40bbb27c5a06a6599140ece9b47d7b9662e77f42b4928cd595ae9a45681879ded094dad02eec982d3f7532cc8a07674da3ebdcb3170aa5a4a078ae3b1b27348ad0614982ee3a490ff0a940d848ea977f1cb66a64e6aa008e712e2f2dcb77b5d6860e0e75e7a83f4b274e8674304d060ad9babbb256cea0782bebb41fe5d8b102f6d0a672d96d6a056830aba82b342edf2bd731a3bbd9a1720edb8da0c4aef3609ec335926ce5898536522b86336c2c5444848bb8e019b61551c215546128f53ad02fcc496cb2da0f674da3e90792440bdaf1a672d8cd6a056830add0b449c6f44a34ce5bad0d50ad0615288301a69d84a34ce5b25ad0d5150615a085d478eb533f17ad183d8a6b9feb5f50316b40d84a6ba7ee2eb43505b0f61dd2bdcebc5373ad0f793d183058cd30a7184b70ad08c154c042dc2ad13060b1976152b05519ea6b2fc868385b652f89102f6bcec63209d902b41856e404783a319b49466a3a929761d404b8cc032dc2a12301466b2513856b0eb4448c0519ac944e16cc3a54eef7dd835493315030e90e4a89d2c41a962df76c2e2eb89d6a66a2a061e454a9ba81601b07ec2e3e39d164687b0ee94ff3bf09567c161e2b1b1d3b1bda13f5807e283961560f629aef75cc56818b5a5c6c)) (pC 22647 12 0x23419e22bc288a59b554d46c46ec915a0c28461998251b74c37c0a9ddbcac97a2f1ddd7771fe0ec30f3af3c403535196a3763950615750566a5dbdac966345fca9f7ea1edb8da0c4aef36e0cd65c326ef5058995ce24d948ae18cdb0b151120e4205eda9f2cb51bb2056830a4365ece36e351a3760d4950614e3096e15a2154bd940fbb75344720af46fab515030e9510d882ea0580660fea447cf5a65872295e0eb78d0f61dd29fe771b1c644291d0240beafc5841522b40e45c4fa160e518b5abd566a2848e8388c4eb99664ccf364f1c6b06fb46540c5aef8745a67fd9cafe53986d358b2c87b0ee95ee6fc95df0d6563a2d13411d0e229aa36c5b126d40229caea697b331506165216e3a6ca878a4dd0679d9454185460ec9db721a615388c5ec9db721a61529b08b1ad8464385118f6ec9462a3341827651506174ab8b99ec94bb21c4c6fa72ada43461e0237d3196d21730eb8aaef4c65b4a68c3b14b373408c7b764a315a0c13b06a8a830a877a7458413a8982b5878501d910f149becce541859423bd3756d296b0e959aea688e6092a5b0f1d2cb445d48abb640a2c2c42b2b673add4f96c6eec815a0c2846199825bb74c37c0a9ddbcac97a2f1dbad03dc7f83b0c3c931eadbd753e596b77638ad0615750566a5dbe57ae634777b342e41db71b41895de6dc19acb864ddea0b132b9c49b2915c319b6162a2241c95b7aea7cb2d6eec715a0c2ab68d9c6f45c7cb6eec1aa15a0c29c612dc2b42b6405d940fbb75344720afc9515030e9510d882ea0580660fea447cf5a65872295e0eb78a0e1ec3ba53fc963639091a284817d5f8b0f81542b40e45c4fa160e518b5a20c076443c526f24e541855630))))
  ⟨⟨⟨⟨⟨⟨q0,q1⟩,⟨q2,⟨q3,q4⟩⟩⟩,⟨⟨q5,q6⟩,⟨q9,⟨q10,q11⟩⟩⟩⟩,⟨⟨⟨q12,q13⟩,⟨q14,⟨q15,q19⟩⟩⟩,⟨⟨q20,q21⟩,⟨q22,⟨q23,q24⟩⟩⟩⟩⟩,⟨⟨⟨⟨q25,q26⟩,⟨q27,⟨q28,q29⟩⟩⟩,⟨⟨q30,q31⟩,⟨q33,⟨q35,q36⟩⟩⟩⟩,⟨⟨⟨q37,q38⟩,⟨q39,⟨extra40,extra41⟩⟩⟩,⟨⟨extra42,extra43⟩,⟨extra44,⟨extra45,extra46⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨extra47,extra48⟩,⟨extra49,⟨extra50,uiW⟩⟩⟩,⟨⟨ukR,uey⟩,⟨extra54,⟨extra55,extra56⟩⟩⟩⟩,⟨⟨⟨extra57,extra58⟩,⟨extra59,⟨uig,extra61⟩⟩⟩,⟨⟨extra62,extra63⟩,⟨extra64,⟨extra65,extra66⟩⟩⟩⟩⟩,⟨⟨⟨⟨extra67,extra68⟩,⟨extra69,⟨uj4,uju⟩⟩⟩,⟨⟨extra72,extra73⟩,⟨extra74,⟨extra75,extra76⟩⟩⟩⟩,⟨⟨⟨extra77,extra78⟩,⟨extra79,⟨extra80,extra81⟩⟩⟩,⟨⟨extra82,⟨extra83,extra84⟩⟩,⟨extra85,⟨extra86,extra87⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
theorem uBSt {j:ℕ} {i b v k r e w g a z u n D:ℤ} {height c:ℤ}
 (ft:Frame j 0 i b v k r e w g a z u n D)
 (hj:4<=j) (mid:Middle69 i v k r e w g a)
 (tw:(e+u)%4<=1)
 (hb:16<=height) (hd:16∣height) (lower:g<=0\/height<=g) (upper:g<=height\/2*height<=g)
 (gt3:g<=2*height \/ 3*height<=g) (cd:g<=height \/ 3*height<=g \/ g<=c) (cn:0<=c) (cg:g-height<=c)
 (cap:height=16) :
 0<=18302038941*i-9437893904*b-15299719616*v+4718946952*k+8136035797*r-3417088845*e-3172846107*w-4718946952*g+241933251*a-241933251*(a%2)+4718946952*D+569129893*c:=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have gd:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have zd:16∣z:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ (by omega)) zd
 obtain ⟨ms,mt,mz,ma⟩:=mid
 norm_num at ord cs
 by_contra! bd73
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 .refine uDyW (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (remU:=(u%2)) (remA:=(a%2)) (remT:=((e+u)%4)) (height:=height) (c:=c) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  .clear * - ii; omega
  .clear * - bi; omega
  .clear * - bn; omega
  .clear * - iv; omega
  .clear * - en; omega
  .clear * - eu; omega
  .clear * - rn; omega
  .clear * - ki; omega
  .clear * - so; omega
  .clear * - an; omega
  .clear * - ord; omega
  .clear * - lo; omega
  .clear * - ; omega
  .clear * - ms; omega
  .clear * - ; omega
  .clear * - tw; omega
  .clear * - tw; omega
  .clear * - g0; omega
  .clear * - wi; omega
  .clear * - z3 vn iv ii; omega
  .clear * - zl; omega
  .clear * - cn; omega
  .clear * - bd73; omega
  .clear * - er gd zd hd; omega
  .clear * - er gd zd hd; omega
  .clear * - er gd zd hd; omega
 .refine uDyX (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (remU:=(u%2)) (remA:=(a%2)) (remT:=((e+u)%4)) (height:=height) (c:=c) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  .clear * - ii; omega
  .clear * - bi; omega
  .clear * - iv; omega
  .clear * - eu; omega
  .clear * - so; omega
  .clear * - an; omega
  .clear * - lo; omega
  .clear * - ; omega
  .clear * - ; omega
  .clear * - ge gd; omega
  .clear * - far; omega
  .clear * - far; omega
  .clear * - cn; omega
  .clear * - bd73; omega
 .refine uDyY (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (remU:=(u%2)) (remA:=(a%2)) (remT:=((e+u)%4)) (height:=height) (c:=c) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  .clear * - ii; omega
  .clear * - bi; omega
  .clear * - bn; omega
  .clear * - vn; omega
  .clear * - iv; omega
  .clear * - en; omega
  .clear * - eu; omega
  .clear * - rn; omega
  .clear * - so; omega
  .clear * - an; omega
  .clear * - zn; omega
  .clear * - ord; omega
  .clear * - ; omega
  .clear * - tw; omega
  .clear * - tw; omega
  .clear * - zz; omega
  .clear * - ve iv ii; omega
  .clear * - near; omega
  .clear * - near; omega
  .clear * - near; omega
  .clear * - near iv ii; omega
  .clear * - cn; omega
  .clear * - bd73; omega
  .clear * - er gd zd hd; omega
  .clear * - er gd zd hd; omega
  .clear * - er gd zd hd; omega
  .clear * - er gd zd hd; omega
  .clear * - er gd zd hd; omega
  .clear * - er gd zd hd; omega
  .clear * - er gd zd hd; omega
  .clear * - er gd zd hd; omega
  .clear * - er gd zd hd; omega
 .refine uDyZ (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (remU:=(u%2)) (remA:=(a%2)) (remT:=((e+u)%4)) (height:=height) (c:=c) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  .clear * - ii; omega
  .clear * - bi; omega
  .clear * - bn; omega
  .clear * - vn; omega
  .clear * - iv; omega
  .clear * - en; omega
  .clear * - eu; omega
  .clear * - so; omega
  .clear * - an; omega
  .clear * - zn; omega
  .clear * - ord; omega
  .clear * - lo; omega
  .clear * - ; omega
  .clear * - ; omega
  .clear * - ; omega
  .clear * - ; omega
  .clear * - tw; omega
  .clear * - tw; omega
  .clear * - ge gd; omega
  .clear * - zz; omega
  .clear * - ve iv ii; omega
  .clear * - high; omega
  .clear * - high; omega
  .clear * - high; omega
  .clear * - high iv ii; omega
  .clear * - high iv ii; omega
  .clear * - hb; omega
  .clear * - upper; omega
  .clear * - cd; omega
  .clear * - cn; omega
  .clear * - cg; omega
  .clear * - cap; omega
  .clear * - bd73; omega
  .clear * - er gd zd hd; omega
  .clear * - er gd zd hd; omega
  .clear * - er gd zd hd; omega
  .clear * - er gd zd hd; omega
  .clear * - er gd zd hd; omega
  .clear * - er gd zd hd; omega
  .clear * - er gd zd hd; omega
  .clear * - er gd zd hd; omega
  .clear * - er gd zd hd; omega
  .clear * - er gd zd hd; omega
  .clear * - er gd zd hd; omega
  .clear * - er gd zd hd; omega
  .clear * - er gd zd hd; omega
  .clear * - er gd zd hd; omega
  .clear * - er gd zd hd; omega
  .clear * - er gd zd hd; omega
  .clear * - er gd zd hd; omega
  .clear * - er gd zd hd; omega
  .clear * - er gd zd hd; omega
  .clear * - er gd zd hd; omega
  .clear * - er gd zd hd; omega
  .clear * - er gd zd hd; omega
  .clear * - er gd zd hd; omega
  .clear * - er gd zd hd; omega
  .clear * - er gd zd hd; omega
  .clear * - er gd zd hd; omega
  .clear * - er gd zd hd; omega
  .clear * - er gd zd hd; omega
  .clear * - er gd zd hd; omega
  .clear * - er gd zd hd; omega
  .clear * - er gd zd hd; omega
  .clear * - er gd zd hd; omega
  .clear * - er gd zd hd; omega
  .clear * - er gd zd hd; omega
  .clear * - er gd zd hd; omega
  .clear * - er gd zd hd; omega
  .clear * - er gd zd hd; omega
  .clear * - er gd zd hd; omega
  .clear * - er gd zd hd; omega
  .clear * - er gd zd hd; omega
  .clear * - er gd zd hd; omega
  .clear * - er gd zd hd; omega
  .clear * - er gd zd hd; omega
  .clear * - er gd zd hd; omega
  .clear * - er gd zd hd; omega
  .clear * - er gd zd hd; omega
  .clear * - er gd zd hd; omega
  .clear * - er gd zd hd; omega
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsZhPaySb73
