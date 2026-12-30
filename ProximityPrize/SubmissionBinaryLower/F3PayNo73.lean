import ProximityPrize.SubmissionBinaryLower.TerminalCompanion6407
import ProximityPrize.SubmissionBinaryLower.TMiddle69
import ProximityPrize.SubmissionBinaryLower.IntSum73
import ProximityPrize.SubmissionBinaryLower.F3Parity73
import ProximityPrize.SubmissionBinaryLower.F3Contact73
import ProximityPrize.SubmissionBinaryLower.Mid72
set_option Elab.async false
set_option linter.all false
section ProofsF3PayNo73
set_option maxHeartbeats 18500000
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
open ProximityPrize.SubmissionBinaryLower.ugQ
set_option maxRecDepth 22000
set_option maxHeartbeats 125000000 in
private theorem uDxr {i b v k r e w g a z u n D m t xx0 yn remG remU:ℤ}
 (q0:0<=i)
 (q2:0<=b)
 (q4:0<=1-i-v)
 (q6:0<=1-e)
 (q7:0<=r)
 (q8:0<=k+i)
 (q9:0<=2*k-w-4*v+3*i-b)
 (q10:0<=a)
 (q19:u<=z+k-r+w/\z+k-r+w<=u)
 (q20:0<=D+remU)
 (q22:0<=1-remU)
 (q24:0<=8-remG)
 (q26:g<=0/\0<=g)
 (q27:0<=r+i-w)
 (q28:0<=w\/0<=k+w)
 (q29:0 <=-v\/0<=r-2)
 (q31:0 <=-v\/0<=w\/0<=k+w-1)
 (q32:0<=D+k-r+w\/0<=D-k+r-w)
 (q33:0<=D+u-z-a-2*g+w+r+e+1)
 (q34:0 <=-1-(92000*i-108053*v+30000*k+59300*r-29300*e-3400*w-55225*g+30000*D+2000*(g-remG)))
 (extra35:0<=(-2)-(r-e)\/0<=(r-e)-(0))
 (extra36:0<=(0)-(remG)\/0<=(remG)-(8))
 (extra37:0<=(-16)-(g-remG)\/0<=(g-remG)-(0))
 (extra38:0<=(0)-(r-e)\/0<=(r-e)-(2)):False:=by
 exact ugQ.peelFalse
  (jYH i b v k r e w g a z u n D m t xx0 yn remG remU)
  jNI
  (pC 22101 7 0x210423349515b127611e5ba8b5aa03fc3124796e238b749515b12761a05191e388420008cb4cf0b2531247800210423345676146a2b6a80ff1c4c50494c491e28042000cc9420e7614715b04880df2c4c07646c2570b158ec89661ec8d4ec00065338912d04f42785a8ec8d84ae162b1d912cc3d91a9d867000329225a09e84f0b5387646c2570b158ec89661ec8d4ec21000334b41c44f42785aa278a32104a6168)
  ⟨⟨⟨⟨q0,⟨q2,q4⟩⟩,⟨q6,⟨q7,q8⟩⟩⟩,⟨⟨q9,⟨q10,q19⟩⟩,⟨q20,⟨q22,q24⟩⟩⟩⟩,⟨⟨⟨q26,⟨q27,q28⟩⟩,⟨q29,⟨q31,q32⟩⟩⟩,⟨⟨q33,⟨q34,extra35⟩⟩,⟨extra36,⟨extra37,extra38⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 125000000 in
private theorem uDxs {i b v k r e w g a z u n D m t xx0 yn remG remU:ℤ}
 (q0:0<=i)
 (q2:0<=b)
 (q4:0<=1-i-v)
 (q6:0<=1-e)
 (q9:0<=2*k-w-4*v+3*i-b)
 (q10:0<=a)
 (q19:u<=z+k-r+w/\z+k-r+w<=u)
 (q20:0<=D+remU)
 (q22:0<=1-remU)
 (q24:0<=8-remG)
 (q26:0<=g-8)
 (q29:0<=r-g)
 (q30:0<=w+r-2*g\/0<=r+i-2*g)
 (q35:0<=D+u-z-a-2*g+w+r+e+1)
 (q36:0 <=-1-(92000*i-108053*v+30000*k+59300*r-29300*e-3400*w-55225*g+30000*D+2000*(g-remG))):False:=by
 exact ugQ.peelFalse
  (jYH i b v k r e w g a z u n D m t xx0 yn remG remU)
  jNJ
  (pC 20804 2 0x250c73d0009822088d12c8529c65824406fdc4ca232c73d12cd8530008822345bb0b8)
  ⟨⟨⟨q0,⟨q2,q4⟩⟩,⟨⟨q6,q9⟩,⟨q10,q19⟩⟩⟩,⟨⟨⟨q20,q22⟩,⟨q24,q26⟩⟩,⟨⟨q29,q30⟩,⟨q35,q36⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 125000000 in
private theorem uDxt {i b v k r e w g a z u n D m t xx0 yn remG remU:ℤ}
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
 (q14:0<=xx0)
 (q15:0<=yn)
 (q16:0<=1-yn)
 (q17:r<=t+2*xx0/\t+2*xx0<=r)
 (q18:a+m<=2*t+yn/\2*t+yn<=a+m)
 (q19:u<=z+k-r+w/\z+k-r+w<=u)
 (q24:0<=8-remG)
 (q26:0<=g-8)
 (q27:z<=0/\0<=z)
 (q29:k<=r-w/\r-w<=k)
 (q33:u<=0/\0<=u)
 (q34:0 <=-v\/0<=r-2)
 (q35:0<=D+u-z-a-2*g+w+r+e+1)
 (q36:0 <=-1-(92000*i-108053*v+30000*k+59300*r-29300*e-3400*w-55225*g+30000*D+2000*(g-remG)))
 (extra38:0<=(0)-(r-e)\/0<=(r-e)-(2))
 (extra39:0<=(-2)-(m-w)\/0<=(m-w)-(0))
 (extra40:0<=(0)-(xx0)\/0<=(xx0)-(1))
 (extra41:0<=(-4)-(m-w)\/0<=(m-w)-(-2))
 (extra42:0<=(0)-(m)\/0<=(m)-(1))
 (extra43:0<=(-2)-(r-e)\/0<=(r-e)-(0))
 (extra44:0<=(0)-(t)\/0<=(t)-(1))
 (extra45:0<=(0)-(m-w)\/0<=(m-w)-(2))
 (extra46:0<=(0)-(w)\/0<=(w)-(1))
 (extra47:0<=(0)-(i)\/0<=(i)-(1))
 (extra48:0<=(0)-(2*k-w)\/0<=(2*k-w)-(1))
 (extra49:0<=(-1)-(k-w)\/0<=(k-w)-(0))
 (extra50:0<=(0)-(v)\/0<=(v)-(1))
 (uiW:0<=(2)-(r-e)\/0<=(r-e)-(4)):False:=by
 exact ugQ.peelBPEFalse
  (jYH i b v k r e w g a z u n D m t xx0 yn remG remU)
  jNK 0x84c0c4a080e00463c181434000224300c220016183a0c0e0c2a401a20211842102e343c082e3420000e184424290c2b24120c23102a381f100c080600003840401c0808201080013c3824221c26282c80000404140a30304424 0xa0590350000000010089c27
  (pC 18278 8 0x10cb36450903902563ce21e7cace254223a449dc35c4c023a43b0e0508a0751a710af2ca32c3c49c46d090390271e275e81fc338998da00972082371a55b86b47c9a59c4ca92081c811b8d2989cfa3e4c26ce264030c3205a12a86586a21565b3ccb0ea191d906f8cca80ec3c6315d12c5030e943281d221fe21529e34cb0eba2284641be31080f75b0b9cb04e2b2e0d06f118b85884814b68620c3c346231f85063542550cb0d4802215294d79961d7021a2d508a0d50f757dc41be310bcacb0e40111fc2be84e2018ae896280b50cdf47faaa89499654670ab880223f857cf0188481684ac4955514db34cb0f8824814f63228482d00e6104feb2e045d0e8316e80507c62101ec38f7d6ddc72c209e565c1a0de2316e1b34)
  ⟨⟨⟨⟨⟨q0,q1⟩,⟨q2,⟨q3,q4⟩⟩⟩,⟨⟨q6,q7⟩,⟨q9,⟨q10,q11⟩⟩⟩⟩,⟨⟨⟨q12,q13⟩,⟨q14,⟨q15,q16⟩⟩⟩,⟨⟨q17,q18⟩,⟨q19,⟨q24,q26⟩⟩⟩⟩⟩,⟨⟨⟨⟨q27,q29⟩,⟨q33,⟨q34,q35⟩⟩⟩,⟨⟨q36,extra38⟩,⟨extra39,⟨extra40,extra41⟩⟩⟩⟩,⟨⟨⟨extra42,extra43⟩,⟨extra44,⟨extra45,extra46⟩⟩⟩,⟨⟨extra47,extra48⟩,⟨extra49,⟨extra50,uiW⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 125000000 in
private theorem uDxu {i b v k r e w g a z u n D m t xx0 yn remG remU:ℤ}
 (q0:0<=i)
 (q1:0<=i-b)
 (q2:0<=b)
 (q3:0<=v)
 (q4:0<=1-i-v)
 (q5:0<=e)
 (q6:0<=1-e)
 (q9:0<=2*k-w-4*v+3*i-b)
 (q10:0<=a)
 (q11:0<=z)
 (q14:0<=xx0)
 (q15:0<=yn)
 (q16:0<=1-yn)
 (q17:r<=t+2*xx0/\t+2*xx0<=r)
 (q18:a+m<=2*t+yn/\2*t+yn<=a+m)
 (q19:u<=z+k-r+w/\z+k-r+w<=u)
 (q20:0<=D+remU)
 (q22:0<=1-remU)
 (q23:0<=remG)
 (q24:0<=8-remG)
 (q25:0<=7-g\/0<=g-9\/0<=5-r\/0<=r-7\/0<=9-w\/0<=w-11\/0<=4-k\/0<=k-6\/0<=i-1\/0 <=-i-1\/0<=a-1\/0 <=-a-1\/0<=e-1\/0 <=-e-1\/0<=m-3)
 (q26:0<=g-8)
 (q27:z<=0/\0<=z)
 (q28:0 <=-v\/0<=e-1)
 (q29:w<=2*g+a-r/\2*g+a-r<=w)
 (q30:0<=2*r+i-4*v-w)
 (q31:0<=4*g+4*r-2*e+5*i+2-5*w)
 (q32:0 <=-v\/0<=a-1)
 (q35:0 <=-1-(92000*i-108053*v+30000*k+59300*r-29300*e-3400*w-55225*g+30000*D+2000*(g-remG)))
 (extra36:0<=(0)-(g-remG)\/0<=(g-remG)-(16))
 (extra37:0<=(0)-(r-k)\/0<=(r-k)-(1))
 (extra39:0<=(-1)-(D)\/0<=(D)-(0))
 (extra40:0<=(0)-(v)\/0<=(v)-(1))
 (extra44:0<=(1)-(t)\/0<=(t)-(2))
 (extra45:0<=(8)-(u-remU)\/0<=(u-remU)-(10))
 (extra49:0<=(-6)-(m-w)\/0<=(m-w)-(-4))
 (extra50:0<=(1)-(xx0)\/0<=(xx0)-(2))
 (uiW:0<=(-2)-(m-w)\/0<=(m-w)-(0))
 (ukR:0<=(0)-(xx0)\/0<=(xx0)-(1))
 (extra54:0<=(0)-(a)\/0<=(a)-(1))
 (extra55:0<=(4)-(r-e)\/0<=(r-e)-(6))
 (extra56:0<=(0)-(2*k-w)\/0<=(2*k-w)-(1))
 (extra57:0<=(0)-(i)\/0<=(i)-(1))
 (extra59:0<=(0)-(e)\/0<=(e)-(1))
 (uig:0<=(-1)-(r-k)\/0<=(r-k)-(0))
 (extra63:0<=(-1)-(2*k-w)\/0<=(2*k-w)-(0))
 (extra65:0<=(-2)-(D+u-g)\/0<=(D+u-g)-(-1))
 (extra66:0<=(-1)-(D+u-g)\/0<=(D+u-g)-(0))
 (extra67:0<=(0)-(D+u-g)\/0<=(D+u-g)-(1))
 (extra68:0<=(1)-(r-k)\/0<=(r-k)-(2))
 (uj4:0<=(1)-(D+u-g)\/0<=(D+u-g)-(2))
 (extra72:0<=(-2)-(r-g)\/0<=(r-g)-(-1))
 (extra73:0<=(10)-(r-e)\/0<=(r-e)-(12))
 (extra74:0<=(0)-(remG)\/0<=(remG)-(8))
 (extra75:0<=(30)-(u-remU)\/0<=(u-remU)-(32))
 (extra76:0<=(16)-(g-remG)\/0<=(g-remG)-(32))
 (extra77:0<=(8)-(r-e)\/0<=(r-e)-(10))
 (extra78:0<=(14)-(r-e)\/0<=(r-e)-(16))
 (extra79:0<=(9)-(D+u-g)\/0<=(D+u-g)-(10))
 (extra80:0<=(32)-(g-remG)\/0<=(g-remG)-(48))
 (extra81:0<=(24)-(r-e)\/0<=(r-e)-(26))
 (extra82:0<=(5)-(D+u-g)\/0<=(D+u-g)-(6)):False:=by
 exact ugQ.peelBPEFalse
  (jYH i b v k r e w g a z u n D m t xx0 yn remG remU)
  jNL 0x80191058000e1078204e8011106800342844344a34463842183408321c6420281c60800a00281c5c80010002142e18521070800b286c4424101b3c4c201d3c48000840182030286080101c5e080e800580070c1f1032140a082e0c5a0c58183214344016101a2864800218281028084080248023802280210c288020801f801e0032801d801c446e801b0c52801a106680188017303e801680158014302080132412181f08088012107248220c0e800f800e443a800d800c0c1e103c242c0c628009103120368008105008061456000080060404083620101c2a1c311c3a0054800044268004183180030c3c140c 0x10088c5300000000060790630503e70ed82f940d00000101402a880f00000000142ea42d00000904d0089c2b0000000022139c3b00001208d810940d0000000008199c32000000000e3794570904711ad810a01100000000140f9c3b00000201c202800f0000000010089c2b000000002213a42d00000c0fe410c42709046c085209a011000000002411a8450000000000009835000000001810a01100000000182f940d00000000061e981f00000201c20280090000000008190c20000001014000880f000000002411c46b00000000181fc821000000001422a42d000000000e1d940d0000000002028001000000002213940d000000001209a01100000000001a883300001208e213b0210000000004038405000000002213b021000000002411b021
  (pS 29 (pS 30 (pC 13926 7 0x9dbdd117e368ec2325293a915dac4aeac88d04aa4983445a8adab9a88fc7cb8848106129a2bd39cc2c024083094d160e730ad890ed094d1749ce615711d40126e50599438c3d0b7292c8800599438f7797eac5da) (pS 31 (pS 46 (pC 5653 2 0x3164449b312de1dc7fc737d5cd4a77231eca4d9896f0a66a53bedff1cdf563f6) (pS 20 (pC 4433 1 0x140a985) (pS 20 (pC 12625 1 0x7a73512785) (pS 20 (pC 5206 2 0x1a4661827a041ca7cc2aed0e09bd4e4cec3c4) (pS 20 (pC 5717 2 0x10461826008b509e30e4852e0e3e504082f3b5407f7e276) (pS 20 (pC 5653 2 0x154a511c500a94f9454e30eaa52db1402a538f29c61f6) (pS 20 (pC 5206 3 0x27714244f2c31fa0afac4b48c86849ea0c53e615756714013ea727761e250) (pS 20 (pC 18262 5 0x6d39b5b1257e4779cc4b48cc2a4959fc08414f9855da1a94c5cc51fc3c4c4ca55effa63cad3e5c7827287518bbcdaeb5392e61dc568f7cb9c0a38c3d4) (pC 18278 19 0xda736b624afc8ef1cc4a2a83b36d84345371a63aa2b38c3b4856258c8a67a71c023068fb00da5371c0b5d29ce62d15c4f3a118616234857e538c8a67a75c023068fb00da5371c0b5d29ce62d15c4f3a11861622b544bd1050cf74eb10e59a43b252e8084ee9c62d17544b6110da57d1966acfa9cab65c71f3c5a1d578b82478ec7e4953194b31d55e3944ed5cd447eff467f55e7e056a877a20a19ee9c621cb348764a5d0109dd38c5a2ea876c2b2d1be88ed1fe61c31e0a19b4cb2ac2771f92348c4da736b624afc8ef1cc4b48566dea9c6607a11810a29b9d19ee4f9d895da11d555026e5143573511ec7cb898a132816635bc29c7fc737aae6a53b88c7de208d1f4c0116a12e30eca52bee3e507882b9daa03f9f896d3a02fa351857500499c534c3d0cd51d454440179357857b595c62e741b21ed0971a65265a4a6e6155406c86c0212629428a6e30f419406ff4c54035a89a94ef6b4b8c5e0e5c970c3e16a5aadda1298550da736b624afc8ef1cc4956327ba995069c66c4e4c976ba33dd2e3e3576847555409b9450d5cd447b1f2e2626502cc6b78538ff8e6f55cd4a77118fbc411a3e98022d425c61d94a57dc7ca0f10573b5407f3f12da7554efa351857500499c534c3d0cd514582530aa14e30cd213d038cb4e589c9a3dac4b164bb30cc6b78738ff8e6f55cd4a77118fc8db92e41254cf30e0457e4778e626a3164bb2cc545c2d425c761dcfeabb631439fc7e051e094c2a86d39b5b1257e4778e624ab193dd4ca834e33627264bb5d19ee971f1abb423aaaa04ca35143573511ec7cb8989940b31d14601f0e71ff1cdeab9a94ee231f79410461524a6016a12e30e40da9254dc18e615b28))))))))) (pC 5649 1 0x1d4544f2a7101d6bc4fcbcb))) (pC 22374 14 0x2ac1a2a3af2c39d791da7964b012415dbb21d485c61e043524c3a8314dc61f932d92e412592bd721e28e3a669bcf62ea329fd71511a80b4fc9b9df56971db18a1cfe3fd6213cda46b2a6e123eaeb5e27b2f3f508defa44d657482838f848e9b1622015f1ab216f5074b437b4fc2474de7c011852591acaa0e5371c650de9b174ae52b946cae3c738f848e9b16489494d160c730bba043524d0a8314dc61f95ca5723595c78fc247d59c62f55857db31ace1c20e3e123a6e1fc3b8cc79225253787063985810d49370a0c537187e435b0c48e69bc3839cc2eadd62e49651ae2041ca6e38ca1bd362d1385d2472208d62226e9c214bb4f3561dd379f605748c6ca88e71f091d362ee7491c8823dbb0f1374e10a5da79ab0ee9bcf21fbe028d887b41ca6e61604fbb811b3090729b8c3f87144c15de2763abae42531d7a83de5a713abb549cca7e9c4aa2d95bb52c2c71fd1f12252443da0c53730b021a926120c537187e435b0c48e621ed0729b985d5ba9364516d0b0d1ccc2420a6e30fc2c0be91357101d20a4e3e123a6c58084be15146321e9f78c29276900af2e3a668ee7b1772f3231ac01315c75195d362da46321898521fc16651d68bf48f6b13ba90d631fec04aac203d3e53573511ec7cbd902028182fb765a41485c61f52e4516d0b800a0661212537187d0fab3c))
  ⟨⟨⟨⟨⟨q0,⟨q1,q2⟩⟩,⟨⟨q3,q4⟩,⟨q5,q6⟩⟩⟩,⟨⟨⟨q9,q10⟩,⟨q11,q14⟩⟩,⟨⟨q15,q16⟩,⟨q17,q18⟩⟩⟩⟩,⟨⟨⟨⟨q19,q20⟩,⟨q22,q23⟩⟩,⟨⟨q24,q25⟩,⟨q26,q27⟩⟩⟩,⟨⟨⟨q28,q29⟩,⟨q30,q31⟩⟩,⟨⟨q32,q35⟩,⟨extra36,extra37⟩⟩⟩⟩⟩,⟨⟨⟨⟨extra39,⟨extra40,extra44⟩⟩,⟨⟨extra45,extra49⟩,⟨extra50,uiW⟩⟩⟩,⟨⟨⟨ukR,extra54⟩,⟨extra55,extra56⟩⟩,⟨⟨extra57,extra59⟩,⟨uig,extra63⟩⟩⟩⟩,⟨⟨⟨⟨extra65,extra66⟩,⟨extra67,extra68⟩⟩,⟨⟨uj4,extra72⟩,⟨extra73,extra74⟩⟩⟩,⟨⟨⟨extra75,extra76⟩,⟨extra77,extra78⟩⟩,⟨⟨extra79,extra80⟩,⟨extra81,extra82⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
theorem uBRd {i b v k r e w g a z u n D m t xx0 yn:ℤ}
 (ft:Frame 3 0 i b v k r e w g a z u n D)
 (ml: -i<=m) (tl: -i<=t) (rt:t+2*xx0=r) (xx:0<=xx0)
 (yn₀:0<=yn) (yn₁:yn<=1) (factor:a+m=2*t+yn)
 (special:g=8->r=6->w=10->k=5->i=0->a=0->e=0->3<=m)
 (par:(m-w)%2=0) (pay:z+a+2*g-w-r-e-1<=D+u) :
 0<=92000*i-108053*v+30000*k+59300*r-29300*e-3400*w-55225*g+30000*D+2000*(g-g%16):=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 norm_num at gd zd ord cs
 by_contra! bd73
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 .refine uDxr (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  .clear * - ii;omega
  .clear * - bn;omega
  .clear * - iv;omega
  .clear * - eu;omega
  .clear * - rn;omega
  .clear * - ki;omega
  .clear * - so;omega
  .clear * - an;omega
  .clear * - ord;omega
  .clear * - lo;omega
  .clear * - ;omega
  .clear * - gd;omega
  .clear * - g0;omega
  .clear * - wi;omega
  .clear * - zero;omega
  .clear * - z3 vn iv ii;omega
  .clear * - z3 vn iv ii;omega
  .clear * - zl;omega
  .clear * - pay;omega
  .clear * - bd73;omega
  .clear * - er gd zd par;omega
  .clear * - er gd zd par;omega
  .clear * - er gd zd par;omega
  .clear * - er gd zd par;omega
 .refine uDxs (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  .clear * - ii;omega
  .clear * - bn;omega
  .clear * - iv;omega
  .clear * - eu;omega
  .clear * - so;omega
  .clear * - an;omega
  .clear * - ord;omega
  .clear * - lo;omega
  .clear * - ;omega
  .clear * - gd;omega
  .clear * - ge gd;omega
  .clear * - far;omega
  .clear * - far;omega
  .clear * - pay;omega
  .clear * - bd73;omega
 .refine uDxt (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  .clear * - ii;omega
  .clear * - bi;omega
  .clear * - bn;omega
  .clear * - vn;omega
  .clear * - iv;omega
  .clear * - eu;omega
  .clear * - rn;omega
  .clear * - so;omega
  .clear * - an;omega
  .clear * - zn;omega
  .clear * - ml;omega
  .clear * - tl;omega
  .clear * - xx;omega
  .clear * - yn₀;omega
  .clear * - yn₁;omega
  .clear * - rt;omega
  .clear * - factor;omega
  .clear * - ord;omega
  .clear * - gd;omega
  .clear * - ge gd;omega
  .clear * - zz;omega
  .clear * - near;omega
  .clear * - near;omega
  .clear * - near iv ii;omega
  .clear * - pay;omega
  .clear * - bd73;omega
  .clear * - er gd zd par;omega
  .clear * - er gd zd par;omega
  .clear * - er gd zd par;omega
  .clear * - er gd zd par;omega
  .clear * - er gd zd par;omega
  .clear * - er gd zd par;omega
  .clear * - er gd zd par;omega
  .clear * - er gd zd par;omega
  .clear * - er gd zd par;omega
  .clear * - er gd zd par;omega
  .clear * - er gd zd par;omega
  .clear * - er gd zd par;omega
  .clear * - er gd zd par;omega
  .clear * - er gd zd par;omega
 .refine uDxu (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  .clear * - ii;omega
  .clear * - bi;omega
  .clear * - bn;omega
  .clear * - vn;omega
  .clear * - iv;omega
  .clear * - en;omega
  .clear * - eu;omega
  .clear * - so;omega
  .clear * - an;omega
  .clear * - zn;omega
  .clear * - xx;omega
  .clear * - yn₀;omega
  .clear * - yn₁;omega
  .clear * - rt;omega
  .clear * - factor;omega
  .clear * - ord;omega
  .clear * - lo;omega
  .clear * - ;omega
  .clear * - gd;omega
  .clear * - gd;omega
  .clear * - special;by_contra! nope;have lim:=special (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega);omega
  .clear * - ge gd;omega
  .clear * - zz;omega
  .clear * - ve iv ii;omega
  .clear * - high;omega
  .clear * - high;omega
  .clear * - high;omega
  .clear * - high iv ii;omega
  .clear * - bd73;omega
  .clear * - er gd zd par;omega
  .clear * - er gd zd par;omega
  .clear * - er gd zd par;omega
  .clear * - er gd zd par;omega
  .clear * - er gd zd par;omega
  .clear * - er gd zd par;omega
  .clear * - er gd zd par;omega
  .clear * - er gd zd par;omega
  .clear * - er gd zd par;omega
  .clear * - er gd zd par;omega
  .clear * - er gd zd par;omega
  .clear * - er gd zd par;omega
  .clear * - er gd zd par;omega
  .clear * - er gd zd par;omega
  .clear * - er gd zd par;omega
  .clear * - er gd zd par;omega
  .clear * - er gd zd par;omega
  .clear * - er gd zd par;omega
  .clear * - er gd zd par;omega
  .clear * - er gd zd par;omega
  .clear * - er gd zd par;omega
  .clear * - er gd zd par;omega
  .clear * - er gd zd par;omega
  .clear * - er gd zd par;omega
  .clear * - er gd zd par;omega
  .clear * - er gd zd par;omega
  .clear * - er gd zd par;omega
  .clear * - er gd zd par;omega
  .clear * - er gd zd par;omega
  .clear * - er gd zd par;omega
  .clear * - er gd zd par;omega
  .clear * - er gd zd par;omega
  .clear * - er gd zd par;omega
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsF3PayNo73
section ProofsF3PayNon73
set_option maxHeartbeats 18500000
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
open ProximityPrize.SubmissionBinaryLower.ugQ
open ProximityPrize.SubmissionBinaryLower.CutSumF Int.Internal.Linear
set_option maxRecDepth 6000
set_option maxHeartbeats 16000000
private def cutF3x78x0F:List CutSumF.Formula:=[(_p _v14),(_p (_a (_m (-1) _v11) _v14)),(_p _v11),(_p _v21),(_p (_a (_a (_m (-1) _v14) (_m (-1) _v21)) (_n 1))),(_p _v12),(_p (_a (_m (-1) _v12) (_n 1))),(_p (_a (_a _v18 (_m (-1) _v12)) (_m (-2) _v2))),(_p (_a (_a (_m (-1) _v18) _v12) (_m 2 _v2))),(_p _v18),(_p (_a _v15 _v14)),(_p (_a (_a (_a (_a (_m (-4) _v21) (_m 3 _v14)) (_m (-1) _v11)) (_m 2 _v15)) (_m (-1) _v22))),(_p _v10),(_p _v25),(_p (_a _v13 (_m (-8) _v4))),(_p (_a (_m (-1) _v13) (_m 8 _v4))),(_p (_a _v25 (_m (-8) _v7))),(_p (_a (_m (-1) _v25) (_m 8 _v7))),(_p (_a (_a (_a (_a _v20 (_m (-1) _v25)) (_m (-1) _v15)) _v18) (_m (-1) _v22))),(_p (_a (_a (_a (_a (_m (-1) _v20) _v25) _v15) (_m (-1) _v18)) _v22)),(_p (_a (_a _v8 _v20) (_m (-2) _v6))),(_p _v13),(_p (_m (-1) _v13)),(_p (_a (_a (_m (-1) _v22) _v18) _v14)),(_al (_p _v22) (_p (_a _v22 _v15))),(_al (_al (_p (_a (_n (-2)) _v21)) (_p (_m (-1) _v21))) (_bo (_p (_a _v18 (_n (-2)))) (_bo (_p (_m (-1) _v22)) (_al (_p _v22) (_p (_a (_a (_n (-1)) _v22) _v15)))))),(_al (_p (_a (_a (_a _v15 (_m (-1) _v18)) _v22) _v8)) (_p (_a (_a (_a (_m (-1) _v15) _v18) (_m (-1) _v22)) _v8))),(_al (_p (_a (_a (_a (_m (-1) _v10) (_m (-2) _v13)) (_m 2 _v22)) _v15)) (_p (_a (_a (_m (-1) _v18) (_m 2 _v22)) (_m 2 _v15)))),(_p (_a _v14 _v16)),(_p (_a _v14 _v19)),(_p (_a (_a _v19 (_m 2 _v23)) (_m (-1) _v18))),(_p (_a (_a (_m (-1) _v19) (_m (-2) _v23)) _v18)),(_p _v23),(_p _v24),(_p (_a (_m (-1) _v24) (_n 1))),(_p (_a (_a (_a _v10 _v16) (_m (-2) _v19)) (_m (-1) _v24))),(_p (_a (_a (_a (_m (-1) _v10) (_m (-1) _v16)) (_m 2 _v19)) _v24)),(_al (_al (_al (_p (_a (_n (-9)) _v13)) (_p (_a (_n 7) (_m (-1) _v13)))) (_al (_al (_p (_a (_n (-7)) _v18)) (_p (_a (_n 5) (_m (-1) _v18)))) (_al (_al (_p (_a (_n (-11)) _v22)) (_p (_a (_n 9) (_m (-1) _v22)))) (_al (_al (_p (_a (_n (-6)) _v15)) (_p (_a (_n 4) (_m (-1) _v15)))) (_al (_al (_p (_a (_n (-1)) _v14)) (_p (_a (_n (-1)) (_m (-1) _v14)))) (_al (_al (_p (_a (_n (-1)) _v10)) (_p (_a (_n (-1)) (_m (-1) _v10)))) (_al (_p (_a (_n (-1)) _v12)) (_p (_a (_n (-1)) (_m (-1) _v12)))))))))) (_p (_a _v16 (_n (-3))))),(_p (_a (_a (_m (-1) _v22) (_m (-2) _v0)) _v9)),(_al (_al (_p (_m (-1) _v20)) (_p (_a (_a _v18 _v14) (_m (-2) _v13)))) (_al (_p (_a (_a (_a (_m (-1) _v16) (_m (-1) _v20)) (_n 1)) _v9)) (_al (_p (_a (_a (_a (_a (_m (-1) _v16) (_m (-1) _v13)) _v1) (_n 1)) _v9)) (_p (_a (_a (_a (_m (-2) _v18) _v12) _v10) _v9))))),(_p (_a _v13 (_m (-16) _v3))),(_p (_a (_a (_m (-1) _v13) (_m 16 _v3)) (_n 8))),(_p (_a _v20 (_m (-2) _v6))),(_p (_a (_a (_m (-1) _v20) (_m 2 _v6)) (_n 1))),(_p (_a (_a _v16 (_m (-1) _v22)) (_m (-2) _v0))),(_p (_a (_a (_a (_m (-1) _v16) _v22) (_m 2 _v0)) (_n 1))),(_p (_a (_a _v18 _v14) (_m (-2) _v1))),(_p (_a (_a (_a (_m (-1) _v18) (_m (-1) _v14)) (_m 2 _v1)) (_n 1))),(_p (_a _v17 (_m (-2) _v5))),(_p (_a (_a (_m (-1) _v17) (_m 2 _v5)) (_n 1))),(_p (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n (-1)) (_m (-52) _v14)) (_m 17 _v11)) (_m 34 _v21)) (_m (-11) _v15)) (_m (-16) _v18)) (_m 7 _v12)) (_m 6 _v22)) (_m 11 _v13)) (_m (-16) _v3)) (_m (-11) _v8)) (_m (-1) _v9)))]
private def cutF3x78x0U:UProof:=(_J 25 (_J 25 (_W 4365408) (_C 3 (-1) (_W 4846049161391) (_C 2 (-1) (_W 1118535718) (_C 0 (-1) (_J 26 (_W 0x18812034089c09e920c188950061deb478030) (_W 0xc38e388278e1b3f8e6344ffe32ced8e447a66bc02988b11)) (_J 26 (_W 0x840901a00be0be0c1888d00619d26b478130) (_J 27 (_E (_s _v6 _v7) (-1) (_C 12 0 (_W 0x5283d0c9da09c55122bbb08a8c48a8b50b0760c4011d887b0) (_C 23 0 (_C 1 0 (_C 0 0 (_W 0x1871c88f960287b8e53c71b4133e8bd8f12be8fd28f1d7d08a8c63a7b1cab25c1cf504a7a70e3b) (_W 0x102b4413c70d17da2bb10b6044c3847620e4cf8014960c438)) (_W 0x15a09834063403d820882801004ba7a23c656030a8)) (_W 0x19f1d0114f1c375b46e4f1ca78e43a4ab8db07e0468cd3083f0))) (_E (_s _v20 (_m 2 _v7)) 0 (_W 0x1020540087904f1c345f68ae9423821300107e941a9b359e0cc38) (_C 12 0 (_W 0x16640453c70d17da2bb10b6044c3847620e44f83f960c438) (_C 23 0 (_C 1 0 (_C 0 0 (_W 0x1b230e38b279a386f1c56316aa622c4ba93104c1df457ca6cc3b09c60f838) (_W 0x102d4413c70d17da2bb10b6044c3847620e4cf8014960c438)) (_W 0x15a09a34063403d820882801004ba7a23c656030a8)) (_W 0x19f1d8114f1c375b46e4f1ca78e43a4ab8db07e0468cd3083f0))))) (_W 0x622084d028be515c782f0724bc2b8d10625d5987f0))))))) (_J 26 (_W 0x11e0418813c20c119010ff52c4878750) (_E (_s _v6 _v7) (-1) (_C 3 (-1) (_W 4846451814575) (_W 0xcd32c295a8513ca412c978ad08e3d0b8b12620ca38)) (_C 3 (-1) (_W 4846451814575) (_W 0xcd32c295a8513ca412c978ad08e3d0b8b12620ca38)))))
private theorem cutF3x78x0 (ctx:List ℤ) (h:allSeen (ctxOf 0 ctx) cutF3x78x0F):False:=
 _goL 32 7 ctx cutF3x78x0F cutF3x78x0U 51 h (by decide +kernel)
private def cutF3x78x1F:List CutSumF.Formula:=[(_p _v14),(_p (_a (_m (-1) _v11) _v14)),(_p _v11),(_p _v21),(_p (_a (_a (_m (-1) _v14) (_m (-1) _v21)) (_n 1))),(_p _v12),(_p (_a (_m (-1) _v12) (_n 1))),(_p (_a (_a _v18 (_m (-1) _v12)) (_m (-2) _v2))),(_p (_a (_a (_m (-1) _v18) _v12) (_m 2 _v2))),(_p _v18),(_p (_a _v15 _v14)),(_p (_a (_a (_a (_a (_m (-4) _v21) (_m 3 _v14)) (_m (-1) _v11)) (_m 2 _v15)) (_m (-1) _v22))),(_p _v10),(_p _v25),(_p (_a _v13 (_m (-8) _v4))),(_p (_a (_m (-1) _v13) (_m 8 _v4))),(_p (_a _v25 (_m (-8) _v7))),(_p (_a (_m (-1) _v25) (_m 8 _v7))),(_p (_a (_a (_a (_a _v20 (_m (-1) _v25)) (_m (-1) _v15)) _v18) (_m (-1) _v22))),(_p (_a (_a (_a (_a (_m (-1) _v20) _v25) _v15) (_m (-1) _v18)) _v22)),(_p (_a (_a _v8 _v20) (_m (-2) _v6))),(_p (_a _v13 (_n (-4)))),(_p _v25),(_p (_m (-1) _v25)),(_al (_al (_p (_a (_n (-2)) _v21)) (_p (_m (-1) _v21))) (_bo (_p (_a _v12 (_n (-1)))) (_p (_a (_m (-1) _v12) (_n 1))))),(_p (_a (_m (-1) _v13) _v18)),(_al (_p (_a (_a (_m (-2) _v13) _v22) _v18)) (_p (_a (_a (_m (-2) _v13) _v14) _v18))),(_al (_p (_a (_m (-5) _v13) (_m 4 _v18))) (_p (_a (_a (_m (-2) _v13) _v22) _v18))),(_al (_p (_a (_a (_m (-1) _v22) _v18) _v14)) (_bo (_p (_a (_a (_a _v22 (_m (-2) _v13)) (_m (-1) _v10)) _v18)) (_p (_a (_a (_a (_m (-1) _v22) (_m 2 _v13)) _v10) (_m (-1) _v18))))),(_p (_a (_a (_m (-1) _v22) (_m 2 _v18)) _v14)),(_al (_al (_p (_a (_n (-2)) _v21)) (_p (_m (-1) _v21))) (_bo (_p (_a _v10 (_n (-1)))) (_p (_a (_m (-1) _v10) (_n 1))))),(_p (_a _v14 _v16)),(_p (_a _v14 _v19)),(_p (_a (_a _v19 (_m 2 _v23)) (_m (-1) _v18))),(_p (_a (_a (_m (-1) _v19) (_m (-2) _v23)) _v18)),(_p _v23),(_p _v24),(_p (_a (_m (-1) _v24) (_n 1))),(_p (_a (_a (_a _v10 _v16) (_m (-2) _v19)) (_m (-1) _v24))),(_p (_a (_a (_a (_m (-1) _v10) (_m (-1) _v16)) (_m 2 _v19)) _v24)),(_al (_al (_al (_p (_a (_n (-9)) _v13)) (_p (_a (_n 7) (_m (-1) _v13)))) (_al (_al (_p (_a (_n (-7)) _v18)) (_p (_a (_n 5) (_m (-1) _v18)))) (_al (_al (_p (_a (_n (-11)) _v22)) (_p (_a (_n 9) (_m (-1) _v22)))) (_al (_al (_p (_a (_n (-6)) _v15)) (_p (_a (_n 4) (_m (-1) _v15)))) (_al (_al (_p (_a (_n (-1)) _v14)) (_p (_a (_n (-1)) (_m (-1) _v14)))) (_al (_al (_p (_a (_n (-1)) _v10)) (_p (_a (_n (-1)) (_m (-1) _v10)))) (_al (_p (_a (_n (-1)) _v12)) (_p (_a (_n (-1)) (_m (-1) _v12)))))))))) (_p (_a _v16 (_n (-3))))),(_p (_a (_a (_m (-1) _v22) (_m (-2) _v0)) _v9)),(_al (_al (_p (_m (-1) _v20)) (_p (_a (_a _v18 _v14) (_m (-2) _v13)))) (_al (_p (_a (_a (_a (_m (-1) _v16) (_m (-1) _v20)) (_n 1)) _v9)) (_al (_p (_a (_a (_a (_a (_m (-1) _v16) (_m (-1) _v13)) _v1) (_n 1)) _v9)) (_p (_a (_a (_a (_m (-2) _v18) _v12) _v10) _v9))))),(_p (_a _v13 (_m (-16) _v3))),(_p (_a (_a (_m (-1) _v13) (_m 16 _v3)) (_n 8))),(_p (_a _v20 (_m (-2) _v6))),(_p (_a (_a (_m (-1) _v20) (_m 2 _v6)) (_n 1))),(_p (_a (_a _v16 (_m (-1) _v22)) (_m (-2) _v0))),(_p (_a (_a (_a (_m (-1) _v16) _v22) (_m 2 _v0)) (_n 1))),(_p (_a (_a _v18 _v14) (_m (-2) _v1))),(_p (_a (_a (_a (_m (-1) _v18) (_m (-1) _v14)) (_m 2 _v1)) (_n 1))),(_p (_a _v17 (_m (-2) _v5))),(_p (_a (_a (_m (-1) _v17) (_m 2 _v5)) (_n 1))),(_p (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n (-1)) (_m (-52) _v14)) (_m 17 _v11)) (_m 34 _v21)) (_m (-11) _v15)) (_m (-16) _v18)) (_m 7 _v12)) (_m 6 _v22)) (_m 11 _v13)) (_m (-16) _v3)) (_m (-11) _v8)) (_m (-1) _v9)))]
private def cutF3x78x1U:UProof:=(_J 28 (_J 27 (_J 30 (_J 30 (_W 4406368) (_W 0x39992ae39cac89f90be394856a9438571c478a97516c716638)) (_J 42 (_J 42 (_W 0x8540a306390a290142785396ae438831ca624f54531cc38ea1c7032e58) (_W 0x43024c884ab0089e1468206423834122748d8390)) (_J 42 (_W 0x2153260c721452322785396ae438831ca624f54531cc38ea1c7032e58) (_J 42 (_W 0xa5854514948ae94102d5d84508e65128cd29210e38) (_W 0x3919cae39c9c8de90cd57870ae388f15368af8e96c7023658))))) (_J 30 (_J 30 (_W 4406368) (_C 3 (-1) (_W 4846049259695) (_C 6 0 (_W 0x3c413c70d8d2ae3c689ed72d5d85b15e8bc62a332897e0a238) (_W 0xb505a0181298113c2328bb0066448c81107e18251681f0)))) (_J 42 (_J 42 (_W 0x5b1a6d8b4af0689ed72d6285b15e8bc62a332897e0a238) (_W 0x43024c884ab0089e1468206423834122748d8390)) (_J 42 (_C 3 (-1) (_W 4846183477423) (_C 21 0 (_W 0x4080d1303305715466b403120632b0180b0) (_C 19 0 (_C 4 0 (_W 7689097343) (_W 0xcd43031082b8aa338188e2031952048181f0)) (_C 4 0 (_W 7689097343) (_W 0x3340280606211840fea338188e203195204818210))))) (_J 42 (_C 3 (-1) (_W 4846183477423) (_C 21 0 (_W 0x13a0b442c464c22b850d016a040c847068250d8270) (_C 19 0 (_C 4 0 (_W 7689097343) (_W 0xaf8f02c46442422b850d016c65429034122748d8570)) (_C 4 0 (_W 7689097343) (_W 0xaf8e128202c4644242c2421f8d016c65429034122748d85b0))))) (_C 21 0 (_W 0x19a0909d14525237b7066aa422847328b5248630) (_C 3 (-1) (_W 4846317695151) (_C 19 0 (_C 4 0 (_W 7689097343) (_W 0x1ef1da4274514948dedc19b45552465168cd2920d438)) (_C 4 0 (_W 7689097343) (_W 0x1ef1da4274514948dedc19b45552465168cd2920d438)))))))))) (_J 42 (_J 42 (_W 0x2d8d36c5a578344f6a96d142d8af45e12c22a332897e0a238) (_W 0x218126442548044f0903f7a06423834122748d83b0)) (_J 42 (_C 3 (-1) (_W 4846183477423) (_J 30 (_J 30 (_W 4406368) (_W 0x8d130330570011109368062400232b018190)) (_C 21 0 (_W 0x8111a260660ae008849b403120632b018190) (_C 19 0 (_C 4 0 (_W 7690145919) (_W 0x19aa606210570044250188e2031952048182d0)) (_C 4 0 (_W 7690145919) (_W 0x19a018606211840fc4250188e2031952048182f0)))))) (_J 42 (_C 3 (-1) (_W 4846183477423) (_J 30 (_J 30 (_W 4406368) (_C 4 0 (_W 7687000191) (_W 0x2ae3a0b11910908ae1074069d0ca832068250d8450))) (_C 21 0 (_W 0x9d002d000588c984570d5a6040c847068250d8470) (_C 19 0 (_C 4 0 (_W 7690145919) (_W 0x57c74100588c88484570d5a865429034122748d8770)) (_C 4 0 (_W 7690145919) (_W 0x2be38492900588c884858484575a865429034122748d87b0)))))) (_J 30 (_J 30 (_W 4406368) (_C 3 (-1) (_W 4846183477423) (_W 0x15a21c64c22f9d0280a4a6040c847068350d8470))) (_C 3 (-1) (_W 4846317695151) (_C 21 0 (_W 0x274168140038c984876e61c0c847068350d84d0) (_C 19 0 (_C 4 0 (_W 7690145919) (_W 0x1771d940038c88484876e8654590341a2748d87d0)) (_C 4 0 (_W 7690145919) (_W 0x1771d940038c88484876e8654590341a2748d87d0))))))))))
private theorem cutF3x78x1 (ctx:List ℤ) (h:allSeen (ctxOf 0 ctx) cutF3x78x1F):False:=
 _goL 32 7 ctx cutF3x78x1F cutF3x78x1U 54 h (by decide +kernel)
private def cutF3x78x2F:List CutSumF.Formula:=[(_p _v14),(_p (_a (_m (-1) _v11) _v14)),(_p _v11),(_p _v21),(_p (_a (_a (_m (-1) _v14) (_m (-1) _v21)) (_n 1))),(_p _v12),(_p (_a (_m (-1) _v12) (_n 1))),(_p (_a (_a _v18 (_m (-1) _v12)) (_m (-2) _v2))),(_p (_a (_a (_m (-1) _v18) _v12) (_m 2 _v2))),(_p _v18),(_p (_a _v15 _v14)),(_p (_a (_a (_a (_a (_m (-4) _v21) (_m 3 _v14)) (_m (-1) _v11)) (_m 2 _v15)) (_m (-1) _v22))),(_p _v10),(_p _v25),(_p (_a _v13 (_m (-8) _v4))),(_p (_a (_m (-1) _v13) (_m 8 _v4))),(_p (_a _v25 (_m (-8) _v7))),(_p (_a (_m (-1) _v25) (_m 8 _v7))),(_p (_a (_a (_a (_a _v20 (_m (-1) _v25)) (_m (-1) _v15)) _v18) (_m (-1) _v22))),(_p (_a (_a (_a (_a (_m (-1) _v20) _v25) _v15) (_m (-1) _v18)) _v22)),(_p (_a (_a _v8 _v20) (_m (-2) _v6))),(_p (_a _v13 (_n (-4)))),(_p _v25),(_p (_m (-1) _v25)),(_al (_al (_p (_a (_n (-2)) _v21)) (_p (_m (-1) _v21))) (_bo (_p (_a _v12 (_n (-1)))) (_p (_a (_m (-1) _v12) (_n 1))))),(_p (_a (_a _v15 (_m (-1) _v18)) _v22)),(_p (_a (_a (_m (-1) _v15) _v18) (_m (-1) _v22))),(_p (_a (_a (_a (_m (-1) _v13) _v8) _v18) _v14)),(_al (_al (_p (_a (_n (-2)) _v21)) (_p (_m (-1) _v21))) (_p (_a _v18 (_n (-2))))),(_p _v20),(_p (_m (-1) _v20)),(_p (_a (_n (-1)) _v17)),(_al (_p (_a (_a (_a (_a (_m (-1) _v10) (_m (-2) _v13)) _v22) _v18) _v17)) (_p (_a (_a (_a (_m (-2) _v13) _v18) _v14) (_m 2 _v17)))),(_p (_a _v14 _v16)),(_p (_a _v14 _v19)),(_p (_a (_a _v19 (_m 2 _v23)) (_m (-1) _v18))),(_p (_a (_a (_m (-1) _v19) (_m (-2) _v23)) _v18)),(_p _v23),(_p _v24),(_p (_a (_m (-1) _v24) (_n 1))),(_p (_a (_a (_a _v10 _v16) (_m (-2) _v19)) (_m (-1) _v24))),(_p (_a (_a (_a (_m (-1) _v10) (_m (-1) _v16)) (_m 2 _v19)) _v24)),(_al (_al (_al (_p (_a (_n (-9)) _v13)) (_p (_a (_n 7) (_m (-1) _v13)))) (_al (_al (_p (_a (_n (-7)) _v18)) (_p (_a (_n 5) (_m (-1) _v18)))) (_al (_al (_p (_a (_n (-11)) _v22)) (_p (_a (_n 9) (_m (-1) _v22)))) (_al (_al (_p (_a (_n (-6)) _v15)) (_p (_a (_n 4) (_m (-1) _v15)))) (_al (_al (_p (_a (_n (-1)) _v14)) (_p (_a (_n (-1)) (_m (-1) _v14)))) (_al (_al (_p (_a (_n (-1)) _v10)) (_p (_a (_n (-1)) (_m (-1) _v10)))) (_al (_p (_a (_n (-1)) _v12)) (_p (_a (_n (-1)) (_m (-1) _v12)))))))))) (_p (_a _v16 (_n (-3))))),(_p (_a (_a (_m (-1) _v22) (_m (-2) _v0)) _v9)),(_al (_al (_p (_m (-1) _v20)) (_p (_a (_a _v18 _v14) (_m (-2) _v13)))) (_al (_p (_a (_a (_a (_m (-1) _v16) (_m (-1) _v20)) (_n 1)) _v9)) (_al (_p (_a (_a (_a (_a (_m (-1) _v16) (_m (-1) _v13)) _v1) (_n 1)) _v9)) (_p (_a (_a (_a (_m (-2) _v18) _v12) _v10) _v9))))),(_p (_a _v13 (_m (-16) _v3))),(_p (_a (_a (_m (-1) _v13) (_m 16 _v3)) (_n 8))),(_p (_a _v20 (_m (-2) _v6))),(_p (_a (_a (_m (-1) _v20) (_m 2 _v6)) (_n 1))),(_p (_a (_a _v16 (_m (-1) _v22)) (_m (-2) _v0))),(_p (_a (_a (_a (_m (-1) _v16) _v22) (_m 2 _v0)) (_n 1))),(_p (_a (_a _v18 _v14) (_m (-2) _v1))),(_p (_a (_a (_a (_m (-1) _v18) (_m (-1) _v14)) (_m 2 _v1)) (_n 1))),(_p (_a _v17 (_m (-2) _v5))),(_p (_a (_a (_m (-1) _v17) (_m 2 _v5)) (_n 1))),(_p (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n (-1)) (_m (-52) _v14)) (_m 17 _v11)) (_m 34 _v21)) (_m (-11) _v15)) (_m (-16) _v18)) (_m 7 _v12)) (_m 6 _v22)) (_m 11 _v13)) (_m (-16) _v3)) (_m (-11) _v8)) (_m (-1) _v9)))]
private def cutF3x78x2U:UProof:=(_J 32 (_C 3 0 (_C 5 4 (_C 3 (-1) (_W 4846317760687) (_C 6 (-1) (_W 568395919599) (_C 4 0 (_W 7691194495) (_W 0x220e5a4a2d024dada9a27b4094b600c2faf1120bd198b92aa0ac38)))) (_C 3 (-1) (_W 4846317760687) (_C 5 8 (_C 6 (-1) (_W 568530137327) (_C 4 0 (_W 7692243071) (_C 2 (-1) (_W 1121157158) (_C 0 (-1) (_C 11 0 (_C 15 0 (_W 0x22c1a320486691ac409eda0c422b8829d5893) (_J 24 (_J 24 (_W 4357216) (_W 0x11279a418813ca0c1a5484f112b068170)) (_C 21 0 (_W 0x152224f348310279418345f112b068170) (_C 15 2 (_W 0x21196119c21c2bcc922) (_W 0x112d9a418813ca0c1a2f88952a4868530))))) (_W 0x3dc5281d52c2b2a289e5abc017ca879890a9624cc39)) (_J 28 (_J 28 (_W 4389984) (_C 12 0 (_W 0x25c224ea94472a28eee417882b950d11a0fd983d0) (_C 1 0 (_C 23 0 (_C 15 0 (_W 0x95268083a19a08e207f063515c414c2989169) (_W 0x8d309cd047103bb10060d17c0feb0781d0)) (_W 4644942185894167)) (_W 0x568c49d52b1a85451ddc82f10572a1a85d1981d0)))) (_C 21 0 (_W 0x5c8449d5288e5451dc682f10572a1a85d1983d0) (_J 24 (_J 24 (_W 4357216) (_W 18084039)) (_C 2 0 (_W 143004957734) (_C 1 1 (_C 19 0 (_C 23 1 (_W 0x108084f705708703f) (_W 4662542961873175)) (_C 22 0 (_W 0x23496904e6823881fc18830e89e61a4c4878610) (_W 0x1294a68be133c23b9822))) (_W 0x569c49d52b1a85451fd7882b950d42e2e4998690)))))))))) (_C 6 (-1) (_W 568530137327) (_C 2 (-1) (_W 1120895014) (_C 0 (-1) (_C 14 0 (_C 15 0 (_W 0x1084808be10e15e07e902) (_J 24 (_J 24 (_W 4357216) (_W 0x22546910c09e5060d2a43392b068170)) (_C 21 0 (_W 0x2a444a8d221813ca0c1a3b92b068170) (_C 5 9 (_C 4 0 (_W 7699583103) (_C 15 2 (_W 0x10a4a4808be10e15e08e2) (_W 0x890c8ce418813ca0c1a2f88952a4868530))) (_C 15 2 (_W 0x1094a4808be10e15e08e2) (_W 0x11213c6910c09e5060d1dc952a4868530)))))) (_W 0xf714a5348b0b8a2796af00771e6242a589311)) (_J 28 (_J 28 (_W 4389984) (_C 12 0 (_W 0x25c22e69145f28eee41788378d11a0fd983d0) (_C 1 0 (_C 15 0 (_W 0x12a2d0107486902f83f831a8de14c2989169) (_W 0x23482c6902f83bb10060d27eb0781d0)) (_W 0x2b462e69158d07e51ddc82f106f1a85d1981d0)))) (_C 21 0 (_W 0x5c845cd228be51dc682f106f1a85d1983d0) (_J 24 (_J 24 (_W 4357216) (_W 18051271)) (_C 5 9 (_C 4 0 (_W 7697485951) (_C 2 0 (_W 143038512166) (_C 1 1 (_C 19 0 (_C 23 1 (_W 0x108084ff05708703f) (_W 4662547256840471)) (_C 22 0 (_W 0x2349686587023881fc18830e89e61a4c4878610) (_W 0x1294c68ae133c23b9822))) (_W 0x5689d38e2b1a85451fd7882b950d42e2e4998690)))) (_C 2 0 (_W 143004957734) (_C 1 1 (_C 22 0 (_W 0x468ad30b1a40be0fe0c41874871a4c4878610) (_W 0x1284b68ae133c23b9822)) (_W 0x2b522e69158d07e51fd788378d42e2e4998690))))))))))))) (_J 28 (_J 28 (_W 4389984) (_W 0xcd02c2e289e58c417803b8f11245d188330)) (_W 0xcd02c2e289e582417803b8f42e2c4988770))) (_C 3 0 (_C 3 (-1) (_W 4846183542959) (_C 6 (-1) (_W 568261701871) (_C 2 (-1) (_W 1120370726) (_C 0 (-1) (_C 5 3 (_C 14 0 (_C 15 0 (_W 0x10849089e10e15e07e902) (_J 24 (_J 24 (_W 4357216) (_W 0x22546890c09e5060d2a43392b068170)) (_C 21 0 (_W 0x2a444a8d121813ca0c1a3b92b068170) (_C 4 0 (_W 7697485951) (_C 15 2 (_W 0x1094a49089e10e15e08e2) (_W 0x890c8ae418813ca0c1a2f88952a4868530)))))) (_W 0xf724a3344b0b8a2796af00771e6242a589311)) (_C 14 0 (_C 15 0 (_W 0x10849089e10e15e07e902) (_J 24 (_J 24 (_W 4357216) (_W 0x22546890c09e5060d2a43392b068170)) (_C 21 0 (_W 0x2a444a8d121813ca0c1a3b92b068170) (_C 15 2 (_W 0x1084a49089e10e15e08e2) (_W 0x11211c6890c09e5060d1dc952a4868530))))) (_W 0xf724a3344b0b8a2796af00771e6242a589311))) (_J 28 (_J 28 (_W 4389984) (_C 12 0 (_W 0x25c22a68945f28eee41788378d11a0fd983d0) (_C 5 3 (_C 14 0 (_C 4 0 (_W 7695388799) (_W 0x222e59da31850b41f9514571a6e417882bb321a85d1981d0)) (_W 0x5e9442d19a2517ca3bb905e20de34c6836331)) (_C 1 0 (_C 15 0 (_W 0x12a4d0107446882f83f831a8de14c2989169) (_W 0x234c286882f83bb10060d27eb0781d0)) (_W 0x2b4a2a68958d07e51ddc82f106f1a85d1981d0))))) (_C 5 3 (_C 21 0 (_W 0x5c8c54d128be51dc682f106f1a85d1983d0) (_J 24 (_J 24 (_W 4357216) (_W 18018503)) (_C 4 0 (_W 7695388799) (_C 2 0 (_W 142971403302) (_C 1 1 (_C 22 0 (_W 0x2345686586023881fc18830e89e61a4c4878610) (_W 0x1284b689e133c23b9822)) (_W 0x5689d38c2b1a85451fd7882b950d42e2e4998690)))))) (_C 21 0 (_W 0x5c8c54d128be51dc682f106f1a85d1983d0) (_J 24 (_J 24 (_W 4357216) (_W 18018503)) (_C 2 0 (_W 142937848870) (_C 1 1 (_C 22 0 (_W 0x468ad30a1a20be0fe0c41874871a4c4878610) (_W 0x1284a689e133c23b9822)) (_W 0x2b522a68958d07e51fd788378d42e2e4998690))))))))))) (_J 28 (_J 28 (_W 4389984) (_W 0xcd02c2e289e58c417803b8f11245d188330)) (_W 0xcd02c2e289e582417803b8f42e2c4988770))))
private theorem cutF3x78x2 (ctx:List ℤ) (h:allSeen (ctxOf 0 ctx) cutF3x78x2F):False:=
 _goL 32 7 ctx cutF3x78x2F cutF3x78x2U 56 h (by decide +kernel)
private def cutF3x78x3F:List CutSumF.Formula:=[(_p _v14),(_p (_a (_m (-1) _v11) _v14)),(_p _v11),(_p _v21),(_p (_a (_a (_m (-1) _v14) (_m (-1) _v21)) (_n 1))),(_p _v12),(_p (_a (_m (-1) _v12) (_n 1))),(_p (_a (_a _v18 (_m (-1) _v12)) (_m (-2) _v2))),(_p (_a (_a (_m (-1) _v18) _v12) (_m 2 _v2))),(_p _v18),(_p (_a _v15 _v14)),(_p (_a (_a (_a (_a (_m (-4) _v21) (_m 3 _v14)) (_m (-1) _v11)) (_m 2 _v15)) (_m (-1) _v22))),(_p _v10),(_p _v25),(_p (_a _v13 (_m (-8) _v4))),(_p (_a (_m (-1) _v13) (_m 8 _v4))),(_p (_a _v25 (_m (-8) _v7))),(_p (_a (_m (-1) _v25) (_m 8 _v7))),(_p (_a (_a (_a (_a _v20 (_m (-1) _v25)) (_m (-1) _v15)) _v18) (_m (-1) _v22))),(_p (_a (_a (_a (_a (_m (-1) _v20) _v25) _v15) (_m (-1) _v18)) _v22)),(_p (_a (_a _v8 _v20) (_m (-2) _v6))),(_p (_a _v13 (_n (-4)))),(_p _v25),(_p (_m (-1) _v25)),(_al (_al (_p (_a (_n (-2)) _v21)) (_p (_m (-1) _v21))) (_bo (_p (_a _v12 (_n (-1)))) (_p (_a (_m (-1) _v12) (_n 1))))),(_p (_a (_a (_a _v22 (_m (-2) _v13)) (_m (-1) _v10)) _v18)),(_p (_a (_a (_a (_m (-1) _v22) (_m 2 _v13)) _v10) (_m (-1) _v18))),(_p (_a (_a (_a (_m (-1) _v22) (_m 2 _v18)) _v14) (_m (-4) _v21))),(_p (_a (_a (_a (_a (_a (_m (-5) _v22) (_m 4 _v13)) (_m 4 _v18)) (_m (-2) _v12)) (_m 5 _v14)) (_n 2))),(_al (_al (_p (_a (_n (-2)) _v21)) (_p (_m (-1) _v21))) (_bo (_p (_a _v10 (_n (-1)))) (_p (_a (_m (-1) _v10) (_n 1))))),(_al (_p (_a (_a (_m (-2) _v22) _v18) (_m 2 _v14))) (_p (_a (_a (_a (_a (_m (-1) _v22) (_m (-1) _v12)) _v18) _v13) _v14))),(_p (_a _v14 _v16)),(_p (_a _v14 _v19)),(_p (_a (_a _v19 (_m 2 _v23)) (_m (-1) _v18))),(_p (_a (_a (_m (-1) _v19) (_m (-2) _v23)) _v18)),(_p _v23),(_p _v24),(_p (_a (_m (-1) _v24) (_n 1))),(_p (_a (_a (_a _v10 _v16) (_m (-2) _v19)) (_m (-1) _v24))),(_p (_a (_a (_a (_m (-1) _v10) (_m (-1) _v16)) (_m 2 _v19)) _v24)),(_al (_al (_al (_p (_a (_n (-9)) _v13)) (_p (_a (_n 7) (_m (-1) _v13)))) (_al (_al (_p (_a (_n (-7)) _v18)) (_p (_a (_n 5) (_m (-1) _v18)))) (_al (_al (_p (_a (_n (-11)) _v22)) (_p (_a (_n 9) (_m (-1) _v22)))) (_al (_al (_p (_a (_n (-6)) _v15)) (_p (_a (_n 4) (_m (-1) _v15)))) (_al (_al (_p (_a (_n (-1)) _v14)) (_p (_a (_n (-1)) (_m (-1) _v14)))) (_al (_al (_p (_a (_n (-1)) _v10)) (_p (_a (_n (-1)) (_m (-1) _v10)))) (_al (_p (_a (_n (-1)) _v12)) (_p (_a (_n (-1)) (_m (-1) _v12)))))))))) (_p (_a _v16 (_n (-3))))),(_p (_a (_a (_m (-1) _v22) (_m (-2) _v0)) _v9)),(_al (_al (_p (_m (-1) _v20)) (_p (_a (_a _v18 _v14) (_m (-2) _v13)))) (_al (_p (_a (_a (_a (_m (-1) _v16) (_m (-1) _v20)) (_n 1)) _v9)) (_al (_p (_a (_a (_a (_a (_m (-1) _v16) (_m (-1) _v13)) _v1) (_n 1)) _v9)) (_p (_a (_a (_a (_m (-2) _v18) _v12) _v10) _v9))))),(_p (_a _v13 (_m (-16) _v3))),(_p (_a (_a (_m (-1) _v13) (_m 16 _v3)) (_n 8))),(_p (_a _v20 (_m (-2) _v6))),(_p (_a (_a (_m (-1) _v20) (_m 2 _v6)) (_n 1))),(_p (_a (_a _v16 (_m (-1) _v22)) (_m (-2) _v0))),(_p (_a (_a (_a (_m (-1) _v16) _v22) (_m 2 _v0)) (_n 1))),(_p (_a (_a _v18 _v14) (_m (-2) _v1))),(_p (_a (_a (_a (_m (-1) _v18) (_m (-1) _v14)) (_m 2 _v1)) (_n 1))),(_p (_a _v17 (_m (-2) _v5))),(_p (_a (_a (_m (-1) _v17) (_m 2 _v5)) (_n 1))),(_p (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n (-1)) (_m (-52) _v14)) (_m 17 _v11)) (_m 34 _v21)) (_m (-11) _v15)) (_m (-16) _v18)) (_m 7 _v12)) (_m 6 _v22)) (_m 11 _v13)) (_m (-16) _v3)) (_m (-11) _v8)) (_m (-1) _v9)))]
private def cutF3x78x3U:UProof:=(_J 42 (_J 42 (_W 0x2d8d36c5a578344f6d967142d8af45e12c22a332897e0a238) (_W 0x43024c884a90089e1657a06423834122548d8330)) (_J 42 (_C 3 (-1) (_W 4846049259695) (_C 4 0 (_W 7685951615) (_J 40 (_J 40 (_J 40 (_C 3 0 (_W 37861863751) (_W 0x22fe5a22d8a3a882215c890708e2fe3cc51c914220fe386b1e318f3147023a58)) (_W 981249880183)) (_J 40 (_J 40 (_C 3 0 (_J 29 (_J 29 (_W 4398176) (_W 0x2fe3a3031e908908e10264062400232b018190)) (_C 21 0 (_W 0x2045fc746063d211211c23203120632b018190) (_C 19 0 (_C 23 3 (_W 141753737487) (_W 0xa537f1d1818f481f891120119018903195204818110)) (_C 1 3 (_C 6 4 (_W 0x1ba20422857cb2dca439696b696e8272d2d8af38a0bc62a3347e0ac38) (_W 0x18a09e3848631e053d5090b090ec97e2044a91902a0fc825178730)) (_W 0x14a014fe3a1892063d23082b9018903195204818130))))) (_W 0x22fe5a22d8a3a882215c890708e2fe3cc51c914220fe386b1e318f3147023a58)) (_W 0x88f964c0c421aa11c6644da0311b5001b08caa4d1c831)) (_J 40 (_J 40 (_C 14 0 (_C 3 0 (_C 10 0 (_W 0x4236802fa59467004b74b) (_C 19 0 (_C 15 5 (_W 0x10b28fe1ce07e902) (_J 24 (_J 24 (_W 4357216) (_C 12 0 (_W 0x12e0d45a04fcb65cbc4d894572b2a2d064d7896145fa60a238) (_C 2 2 (_W 0x214c25a3f945f10487894e) (_W 0x5e80700a00444fcb660625c44d2db18d2c4c1890a55478270)))) (_C 2 2 (_W 0x214c25a3f945f10487894e) (_W 0x10a095a00be1600948108703f)))) (_C 23 2 (_C 21 0 (_C 2 2 (_W 0x214c25a3f945f10487894e) (_W 0x15a004129fc766063d2308821f901890316347ac181b0)) (_W 0x44824a61818842121106c4b603120632b0180f0)) (_W 0xb50323fe3b0e32244425a424248b34861910c090a8250c83f0)))) (_W 0x22fe5b22d8a3a882215c890708e2fe3cc51c914220fe386b1e318f3147023a58)) (_W 0x23c8c0c4210471b4b6031201a232a808831)) (_J 29 (_J 29 (_W 4398176) (_W 0x33e393031084484708131680c4654002c232b018190)) (_W 0x33e393031084484708b31680c4654031952048182d0))) (_J 40 (_J 40 (_C 23 2 (_C 3 0 (_C 12 0 (_J 29 (_J 29 (_W 4398176) (_W 0x12e1fe380a45cbc49894b51292a8b122646b17896142457a60a438)) (_W 0xa50bf1c0d24e8a23452588a4a56581146225228a624d44fce0c438)) (_C 14 0 (_C 0 (-5) (_W 0x11032c3c8e2e890f961fc73190239e2313170e39871d087972780b1871e7118b1a112d427f11) (_C 19 1 (_W 0x1e968092213457f609a2bc4b467) (_C 23 1 (_C 1 2 (_W 0x122815353a5789a2bc4b45f48) (_J 29 (_J 29 (_W 4398176) (_W 0x2de382a87fe5b6bba56c7b8b4e51696a02752388a6cb62d8dc6d15070b038)) (_C 21 0 (_W 0x11312d3542ff2df7310e6f8f4b58e7a7a889dd0325bd18873d9dc4d260719838) (_W 0x162415b68972f1292b292a8b1a23449a2f12bc8292285d178570)))) (_J 29 (_J 29 (_W 4398176) (_W 0x1751c63002483e5b6d68b63ec5a72ae34a91c243fb62d8dc8d150713438)) (_C 21 0 (_W 0x11312d9122ff2df6f4310e6f8f4b58e2be302658d18873d9dc7d26071b638) (_W 0xb107e14368972f1292b292a8b1a23449a2f12bc8292285d178570)))))) (_W 0x1621cdf8e069274511a292c45252b35188948a29890042b12a671))) (_W 0x4bfcb1f488b628e948113222449aa0f08e3263cc51c91422102386b1e2d8f3147023658)) (_C 3 0 (_J 29 (_J 29 (_W 4398176) (_W 0x89f961e918189710850696a2a204225893683121ab078130)) (_J 24 (_J 24 (_W 4357216) (_W 0x16813f2c3d230312e210aa544a811a58983121ab078090)) (_C 21 0 (_W 0x1622d027e587a460625c42154a895023683121ab078090) (_C 23 3 (_C 1 3 (_C 6 4 (_W 0x76895012837e596e561cb4b5b4b50139a75d2d8b73ba0dc64a334760a438) (_W 0x6287d0c8631f05355090b090a4bc97e2044a91902a0fc8251786b0)) (_W 0x15a096fe3b18d2063d2308821f90189031952048180f0)) (_W 0xa537f1d9818f481f891120119018903195204818110))))) (_W 0x22fe5b22d8a3a882215c890708e2fe3cc51c914220fe386b1e318f3147023a58))) (_W 0x17f1c981884264238c21d0188c6800380f4a903b3)) (_J 40 (_J 40 (_W 0x15a25cbc4a4a6a8472b1223d17895a4140f02285c908af1) (_W 141280)) (_J 40 (_J 40 (_C 19 0 (_C 15 5 (_W 0x7fc72bbe590ed1c390e21c6a8711c3945550f238721ceec701c734789c3a17d2c8b1) (_J 24 (_J 24 (_W 4357216) (_C 12 0 (_C 3 0 (_W 0x113f2c1706a65cbc4d894b4472b2a2d064d7896145fa60a238) (_W 0x117f2c318f08b628ea2088bf8e239120e11c5fc798a39228445ac713f147023a58)) (_C 2 2 (_W 0x119b2ce5133f2cb75b16969901c476a6252038a91ddb16b671c36668e6b078a839) (_C 3 0 (_W 0x44fcb0f403805002460625c44d2db18d2c4c1890a55478270) (_W 0x1bf1f77310e8a3a538711fa849270e16476c439ece9b28cd18870fe38))))) (_C 14 0 (_C 2 2 (_W 0x1220d7343bb45f134578de9ae) (_C 3 0 (_C 21 0 (_W 0x58809f961e905002460625c44d2db18d21cc1890a55478270) (_C 23 3 (_W 0x10a0b0b704708703f) (_W 0xa517f1c3f3031e90944889029018903195204818110))) (_W 0x117f2c3f22d8a3a88222fe388e448384717f1e628e48a1116b1e318f3147023a58))) (_W 0x16a2961c644242428470a05485432218120502a1d1)))) (_C 23 2 (_C 14 0 (_C 19 1 (_W 0x1e868223343bb77609a2bc4470d) (_J 24 (_J 24 (_W 4357216) (_C 12 0 (_W 0x1631c353bf1c916c51c911222da39222441f8708e2fe3cc51c9133a0445ac713f147025e58) (_C 2 2 (_W 0x1224d5343bb45f134578de9ae) (_W 0x4e98532e5e25252544a4aa3128d82935e2585244c2811784f0)))) (_C 2 2 (_W 0x1224d5343bb45f134578de9ae) (_C 3 0 (_W 0x57c70c4f2c38c8e484b4848526b4d4159910c090a63d4c83f0) (_W 0x4bfcb9f4c8b628e948111811c911224d5078471931e628e48a1116b1e2d8f3147023658))))) (_W 0x225e596a17e3922d8a39222445b472444883f0e11c5fc798a3922674088b58f18c798a39)) (_C 3 0 (_C 1 3 (_C 6 4 (_W 0x12a51150de390e5a212122c42424a238f432214c480511e825078350) (_W 0x4a88ff963e84524e622d452d2525ab0b1498a8a110fc9a2549e0ac38)) (_W 0x14a0fe390a1892063d23082b9018903195204818130)) (_W 0x8bf965a9116c51d441116d1c911220fc384717f1e628e48a1116b1e318f3147025e58)))) (_W 17690727)) (_J 40 (_C 6 3 (_W 0x1ba02be596e521cb4b4576d9696c579c505e12c22a332897e0a238) (_C 14 0 (_C 2 2 (_W 0x2441a668d713457896be9ae) (_C 3 0 (_J 29 (_J 29 (_W 4398176) (_W 0x23be585d1ca5172b15e252842394b108ebc4811e72d588750)) (_C 21 0 (_W 0x1022fe384a86063d21a88e1190189031625418190) (_C 19 0 (_C 23 3 (_W 0x2103091e60cf03f) (_W 0xa537f1e9818f481f891120119018903195204818110)) (_C 1 3 (_C 6 4 (_W 0x1ba20423457cb2dca439696b696e8272d2d8af38a0bc62a3347e0ac38) (_W 0xc504f1c24318e1f853d5090b090ec97e2044a91902a0fc825178730)) (_W 0x14a014fe3d1892063d23082b9018903195204818130))))) (_W 0x22fe5d22d8a3a882215c890708e2fe3cc51c914220fe386b1e318f3147023a58))) (_W 0x1aa2b44b9789494572b1223d17895a4140f02285c908af1))) (_W 140005)))))))) (_C 19 1 (_C 23 2 (_W 0x16d1c5b012f2c98188426b6a6c4ea0311b9001d08caa511c831) (_C 3 0 (_W 0x5fc7094cc0c7a4391535424239018901911952048182f0) (_W 0x22fe5c22d8a3a88222442f8708e2fe3cc51c914220fe386b1e318f3147025e58))) (_C 6 4 (_C 12 0 (_W 0x5985d00202be596e521cb4b5b4b4579696c579c505e1042283f897e0ac38) (_C 2 2 (_W 0x7fc730e388859f2c97320e4a4aca4a2bb40f178fb3b31c7b0651c5527f1cca0e9a4702) (_W 0x3140034228b9f89495949457168bc41a0300a064cc90924e09438))) (_C 18 5 (_W 0x1781c450481af2c8447090b09088fd45b8952320552c8b302092cf1caf1) (_C 3 0 (_J 29 (_J 29 (_W 4398176) (_W 0xeff9621c71b63b0211fa472044085713f2c2b4631d368e18c70fdb33290717038)) (_C 21 0 (_W 0xed0560a3e58521c453088ea6390908deac8a91902a0fc825178750) (_W 0x14f1c93f967a9a70118a292919e59a928a0a41fd6254ce09c38))) (_W 0x8bf969a9116c51d44113222441f8708e2fe3cc51c914220da386b1e318f3147025e58)))))))) (_J 42 (_C 3 (-1) (_W 4846049259695) (_C 4 0 (_W 7685951615) (_J 40 (_J 40 (_J 40 (_C 3 0 (_W 37861863751) (_E (_s _v15 (_m 1 _v2)) 5 (_W 0x5685f8e82c46480804570d168641f8b046634425e8d4070) (_C 12 0 (_C 4 2 (_W 0x7681f0320b482c464c22b859118c32995160d125884f0) (_C 0 (-17) (_C 14 0 (_C 3 1 (_W 0x123f2ce114a896109c628bd148aebcd5b4508e641fa58e648290) (_W 0x1da70522cab8884c4578b5a29d3883f4e0bc1fdd1ee0cc38)) (_W 0xaf00912816009910908ae560c7b0c83fe8060fca89b1)) (_C 14 0 (_C 20 31 (_W 0xed22df2c794026d4da39022042b8155a1e368e769ad8e3682d0e15870ff2548714038) (_C 6 15 (_W 4429705591) (_C 3 1 (_W 0xa3f9620c74346ea65a4e41914f1ce4775e1df12571c7107e0c1fcb8e5f0713c38) (_W 0x6fc761458a4594c47128888de90445fa7107efc1784fee0cc38)))) (_W 0x2cc395a10522cab88c4c4578b5a29d38aa4a705e0fee8f71)))) (_C 23 5 (_C 19 0 (_W 0x328381312c9905ff2d0588c92e8e02c242a607bdc6fa1907f6cc189f2cf1cb11) (_C 16 5 (_C 1 5 (_C 19 2 (_C 23 4 (_W 0x9c89606d0b0051b47022be7a02cda3a10b2c013022048720b95c150722425c6d1c3f1172ddb12695239) (_C 6 10 (_J 29 (_J 29 (_W 4398176) (_W 0x4c81910872320348c64c610834626d80c41a0304b06245078330)) (_W 0x1631d451d112097e5a8e731d7908b898a0a78cf7a711a294469954cf4a60d638)) (_W 0x18a4a23ac8495a414f41f85848526740f14a2648c81964215d884d0))) (_W 0xa78e2218a2f8ea3b89c5bd17a0fda088bd4e211d7a2d4ee0c838)) (_J 29 (_J 29 (_W 4398176) (_C 2 5 (_W 0xdb0964920c0690ce903318441a0c5b0183f4b5e2f48088f1) (_W 0x1c91cc91cf1c280e57c751655c4e2ea8d52671dfd006555388475e6c83dee0aa38))) (_W 0x2448e92f8ea2c297138b898a0a6c41a088bd4e211d7a2d4ee0b038))) (_C 1 5 (_C 6 10 (_W 0x950484b7a1b493ac9a47746255228814020542a8a8cd4ce0c438) (_W 0xc50591c0524ad20a8a0fc237f40f14a2648c81964a15d88550)) (_J 29 (_J 29 (_W 4398176) (_C 23 4 (_C 2 5 (_W 0x788647d55a416dc8c985848526831028641fe40325e32c8a89b1) (_W 0x4881d65f1d45957138b898a0a8d0445ea7107ec4179f41b4ee0c238)) (_C 19 2 (_W 585034155978855) (_C 4 2 (_W 0x35e38521b44b1690588c985044b50e914ca193068250d84b0) (_W 0x15ab9a162322121612149811122d0caa4870068050d82b0))))) (_W 0xf4852bf1d0538a831d853292a8b4c1c0106a29e3c831c47e29b5224718638))))) (_C 2 5 (_W 0x5c470b239320b482c464c21fc718e0166440a1907e04fa8a88e8a8b11) (_C 23 6 (_C 1 6 (_J 29 (_J 29 (_W 4398176) (_C 4 2 (_W 0x267e5802226e59571ccf8e80b368ec0857022ee3803f6d1e338eed9cd8f5c871c038) (_W 0xcd022610ffa5789a2bc4b45f48))) (_C 21 0 (_W 0x3f4620e81d35f1d477138b898a0a724019554e211d79850ccee0b038) (_W 0x254423232d69071930b090a4bc9062050c84706690050d8370))) (_C 4 2 (_W 0x5fc71643316905a523261612149a521865069834122148d8270) (_C 2 7 (_W 0xe88e093cb390fc2c4644242c24293658c9432a92398a00c9a072ec3aa31c9b1) (_W 0xb523a0fe2cab88c4c5c4c505448222cd3883f4e0bcc880d4ee0cc38)))) (_C 4 2 (_W 0x35e38da8b482c464c28225a2a40b0a650c9834122748d8390) (_C 14 0 (_C 2 7 (_W 0x2441a2690f13457896be9ae) (_J 29 (_J 29 (_W 4398176) (_C 3 1 (_W 0x15df2c096975487804da9b472ce390215c08bb8e00fdb4711ed9cb0f5c871b638) (_W 0x37e38be44fab147312442b912121645c8798a387ee438621e308f3387023058))) (_C 21 0 (_C 3 1 (_W 0x113f2c1d006d522816232264422b8614c847066b54d8470) (_W 0x37e38d71c67227d58a39892215c88cb0e1694b0f314711d8879a533871e838)) (_W 0x374d68478b2ae2313115e2538ad14e9c55297a414ee0cc38)))) (_W 0x2cc385a11e2cab88c4c4578b5a29d38aa4a705e904ae8f71))))))))) (_W 981249880183)) (_J 40 (_J 40 (_C 3 0 (_J 29 (_J 29 (_W 4398176) (_W 0x2bbe5a026d4da39671c811961c47022ee3803f6d1c47b69d51c871b638)) (_C 21 0 (_W 0x2740027e5a0b119132212b4238614c847068250d8470) (_C 19 0 (_C 18 7 (_C 23 3 (_W 142290608399) (_W 0x84042fc21be4)) (_W 0x2b48027e5a0b1191322115c30a6423834122748d8770)) (_C 1 3 (_C 6 4 (_W 0x52008a54d46b090e565c17101208e108) (_W 0x18a0a63848671e053f5090b090ea9863d2648c8190ce25188750)) (_W 0x768249409f9682d791913221612113ca6423834122748d83b0))))) (_E (_s _v15 (_m 1 _v2)) 5 (_W 0x5685f8e82c46480804570d168641f8b046634425e8d4070) (_C 23 5 (_C 16 5 (_C 19 2 (_C 23 4 (_W 0x13892c0d8169b47021fe7a026d4da3a1052c013022048710b954150722385c6d1c3f1122ddb12e95239) (_C 19 0 (_W 0x3283b1312c1905ff2d0588c92e8e02c242a607bdc6fa1907f6cc189f2cf1cb11) (_C 1 5 (_J 29 (_J 29 (_W 4398176) (_C 22 21 (_W 0x264021b8713320b4838c9858484af4ea6050c83fcb0627d188790) (_C 6 10 (_W 0xa40406870c26f860604a0) (_W 0xc51511e64ad20a7a0fc2c242932a0d89d1324640cb1908e74588550)))) (_W 0xac8f32487cb41514cc92d00b090a4b7215112f50c8470613cd8530)) (_J 29 (_J 29 (_W 4398176) (_C 14 0 (_C 2 5 (_W 0x420011bc51c26) (_W 0x52a031522b482c464c2c24285a831028641fe4033126544d8350)) (_W 0xbb5c8885a41623261612149a2440a1907f9194523c8a8a11))) (_W 0x2450e8af8ea2c297138b898a0a6c41a088bd4e211d7a2d4ee0b038))))) (_W 0x14c1c310895f1d45957138b7a2f48b1a088bd4e211d7a2d4ee0c238)) (_C 1 5 (_C 6 10 (_W 0x95048497a1b493ac9a47746255228814020542a8a8cd4ce0c438) (_W 0x6282c8e02969054507e11bea0d89d1324640cb1d08e745885d0)) (_J 29 (_J 29 (_W 4398176) (_C 23 4 (_C 2 5 (_W 0x788647d35a416dc8c985848526831028641fe40325e32c8a89b1) (_W 0x4881d45f1d45957138b898a0a8d0445ea7107ec4179f41b4ee0c238)) (_C 19 2 (_W 585025566044263) (_C 4 2 (_W 0x35e38521b44a9690588c985044b50e914ca193068250d84b0) (_W 0x15a998162322121612149811122d0caa4870068050d82b0))))) (_W 0xf4051bf1d0538a831d853292a8b4c1c0106a29e3c831c47e29b5224718638)))) (_C 2 5 (_W 0x5c470b238320b482c464c21fc718e0166440a1907e04fa8a88e8a8b11) (_C 6 11 (_J 29 (_J 29 (_W 4398176) (_W 0x628288e97c751654ae3b88af1294d4a711328641484537e04c20e038)) (_W 0x2541a96d24b0ab26915d24a8d49548a205008a33220051f87f0)) (_C 12 0 (_C 4 2 (_W 0x54fcb1d1b638b253e3a026dc042b8121e0a83b6d1d368e1b4774e387e8d6a4714838) (_C 0 (-17) (_C 14 0 (_C 3 1 (_W 0x91f96708a507e96109c628bd148aebcd5b4508e641fa58e648290) (_W 0xed3820fe2cab8884c4578b5a29d3883f4e0bc1fdd1ee0cc38)) (_W 0x578048907e16009910908ae560c7b0c83fe8060fca89b1)) (_C 20 31 (_W 0x76896f963c83f026d4da39022042b8155a1e368e769ad8e3682d0e15870ff2548714038) (_C 6 15 (_W 4429771127) (_C 3 1 (_W 0x51fcb106391a3741fe5a4e41914f1ce4775e1df12571c7107e0c1fcb8e5f0713c38) (_W 0x37e3a0a2c41fc594c47128888de90445fa7107efc1784fee0cc38)))))) (_C 8 (-1) (_C 1 6 (_C 19 0 (_C 4 2 (_W 0xbbf96320490999619c75be3a1215c4924a6912360ec384a991d4c8e26477de387f557b471da38) (_W 0xcd1222115fa5789a2bc4b45f48)) (_C 10 0 (_C 4 2 (_W 0x235e5826084e282508a2b482cc161212658780f2324640c9d907e25588550) (_W 0xcd2222115fa5789a2bc4b45f48)) (_C 21 0 (_W 0x7e84900a11cbe3a8ee27171310fc19554e211d7a154ee0b038) (_W 0x6c824044723263484641f8c208e645a4190300619eb078330)))) (_C 4 2 (_W 0x113f2c258e8a9ed24b7a4c4d22ba58f302514009bd31e895298470) (_C 23 8 (_C 2 7 (_W 0x1cd1c917962b8588c88484570b8e3150caf918a00c99872e83a9b1c9b1) (_J 29 (_J 29 (_W 4398176) (_C 3 1 (_W 0x151f2c098961e9ac0e1f8136a6d1cad8e40981102454ddc7054051b4711ed9cc0f5c871b638) (_W 0x768e45f0b1192080b090a4c0889168641f870068050d82b0))) (_C 21 0 (_C 3 1 (_W 0x89f960e8147d0cb320fc2c4644c88584852714c847066d54d84b0) (_W 0x7681d2c8be16232410161214963c1289a1908e0d230d8230)) (_W 0x4e9642d0ae1623221216121497d21441a1954a068250d8330)))) (_C 3 1 (_W 0x223e58c217c2c4644a8843f4e29c02cc6423834122548d8330) (_W 0x37e38ce44fab147312442b912121645c8798a387ee438621e308f3387023058))))) (_W 0x38a3dbf1d113ec892215c89090b22e438cee438621e308f3387023058)))))))) (_C 12 0 (_W 0x22408bcb21623221212cc388e171c62a195f23140183f9b1c9b1) (_C 11 0 (_W 0x136273e590b11910909ab1c470bea3cd0cab98e798034125ee3b) (_C 23 2 (_C 15 4 (_W 0x1fa1901c467cb21623221216121490fd9a195aa2bc25a0917213a3b) (_W 0x264322698588c884848d1090a4d2e3d8641fd68921a2a239)) (_C 15 4 (_W 0x3b47a457cb216232212115c355a1958a2ac21a0914a1063b) (_W 0x132324c2c46442424a8470b2e3d8641ff68921a29e39)))))) (_J 40 (_J 40 (_C 14 0 (_C 3 0 (_C 10 0 (_W 0x4236802fa59467004b74b) (_C 19 0 (_C 15 5 (_W 0x10b28fe1ce07e902) (_C 6 5 (_J 24 (_J 24 (_W 4357216) (_C 12 0 (_W 0x4484508a3d81628a2121208e1bd1d4cc89943217d88730) (_C 2 2 (_W 0x215025a3f945f10487894e) (_W 0x1551c271320744a7cb61623231442828855128147a9990cf0d5885b0)))) (_C 2 2 (_W 0x215025a3f945f10487894e) (_W 0x10b095a00be1600948108703f))) (_W 0x18a45037e5b0b229108ae14903c4a4c91903219e3188290))) (_C 23 2 (_C 23 0 (_C 12 0 (_W 0x810ca0e4b442c4644242c24293022245a1954a0613cd82b0) (_C 2 2 (_W 0x215025a3f945f10487894e) (_W 0x2d412328a1fc761623220442c24293625b0c847066454d83f0))) (_C 19 3 (_C 23 1 (_W 0x4284584b47f2e8c1049f0d) (_C 19 1 (_W 0x62c2884b47f2e8c1049f0d) (_C 0 (-5) (_C 12 0 (_C 10 1 (_W 0x21210501ab4238c342103f0d7) (_J 29 (_J 29 (_W 0x212927cc16d216e4) (_W 0x8f08dcc5a21623221216121496741289a1954a0613cd8230)) (_W 131615))) (_W 0x8d04d1e518ed882d10b03b13221216fc5f9288f05844bf432a940c279b1)) (_C 15 5 (_W 0x844f28fe1ce07e902) (_J 24 (_J 24 (_W 0x212927cc1a2693e4) (_C 12 0 (_W 0x112064048210faa37e5b0b0d419152214d2d4d41fb4f533225d88770) (_C 2 2 (_W 0x10a13c25a3f945f10487894e) (_W 0x17d1c3318c4a21f2da584944517229611043f04d38a11cc9eb5920ba38)))) (_C 2 2 (_W 0x10a13c25a3f945f10487894e) (_J 29 (_J 29 (_W 0x212927cc16d216e4) (_W 0x2fa3a8c4a21f2da58494451722961105cd303338a11cc9eb5920ba38)) (_W 0x8022bad0ce160de108703f)))))))) (_C 12 0 (_W 0x4481104a450fe3b0b119102216121225a25b0c8470613cd83f0) (_C 2 2 (_W 0x215425a3f945f10487894e) (_W 0x16205099be3b0b11911a2125212111e2430c8470663d4d83f0))))) (_J 29 (_J 29 (_W 4398176) (_W 0x8969625872bbe5b026d4da39671c8107f2c3a022ee3803f6d1c47b69d51c871b638)) (_W 0x20080ad0ce16503f0d7))))) (_E (_s _v15 (_m 1 _v2)) 5 (_W 0x5685f8ec2c46480804570d168641f8b046634425e8d4070) (_C 23 5 (_C 16 5 (_C 19 2 (_C 23 4 (_W 0x46d4b1a43a8a10be582e4961514a0470969295b43c3e0c461879141fc10eccb751) (_C 19 0 (_W 0x95c4ad0067089e5a10670474b) (_C 1 5 (_J 29 (_J 29 (_W 4398176) (_C 10 0 (_C 22 21 (_W 0x264421b8713320b4c38c9858484af4ea6050c83fcb0627d188790) (_C 6 10 (_W 0x520243421f8c26f860604a0) (_W 0xc52511e64ad30a7a0fc2c242932a0d89d1324640cb1908e74588550))) (_W 0x3d426a1d0e20be3b8a2e7c4e2e262829e58e0c9248f3885f5e2ad19470f038))) (_W 0xac8f32487cb61514cc92d00b090a4b7215112f50c8470613cd8530)) (_C 10 0 (_J 29 (_J 29 (_W 4398176) (_C 2 5 (_W 0x42421f9851c26) (_W 0x52a031522b4c2c464c2c24285a831028641fe4033126544d8350))) (_W 17953007)) (_W 0x2c408a1d15f1dc5852e27171314151a088bd4e211d7a2d4ee0b038))))) (_W 0x14c1c310895f1dc5957138b7a2f48b1a088bd4e211d7a2d4ee0c238)) (_C 1 5 (_C 6 10 (_W 0x95048497a1b4d3ac9a47746255228814020542a8a8cd4ce0c438) (_W 0x6282c8e02969854507e11bea0d89d1324640cb1d08e745885d0)) (_C 23 4 (_C 2 5 (_W 9106966780966) (_W 0x4881d45f1dc5957138b898a0a8d0445ea7107ec4179f41b4ee0c238)) (_C 19 2 (_W 585029861011559) (_J 29 (_J 29 (_W 4398176) (_C 4 2 (_W 0x35e38521b44a9698588c985044b50e914ca193068250d84b0) (_W 0x15a99a162322121612149811122d0caa4870068050d82b0))) (_W 0xf4051bf1d8538a831d853292a8b4c1c0106a29e3c831c47e29b5224718638)))))) (_C 2 5 (_W 0x8405057842fc26) (_J 29 (_J 29 (_W 4398176) (_C 6 11 (_W 0x628288e97c771654ae3b88af1294d4a711328641484537e04c20e038) (_C 12 0 (_C 4 2 (_W 0x54fcb1d1b638b253e3b026dc042b8121e0a83b6d1d368e1b4774e387e8d6a4714838) (_C 0 (-17) (_C 3 1 (_W 0x91f96308a508e96109c628bd148aebcd5b4508e641fa58e648290) (_W 0xed28211e2cab8884c4578b5a29d3883f4e0bc1fdd1ee0cc38)) (_C 19 1 (_C 23 7 (_W 0x188291ac16e5a1057090474b) (_C 20 31 (_W 0x76996f963c847026d4da39022042b8155a1e368e769ad8e3682d0e15870ff2548714038) (_C 6 15 (_W 4429869431) (_C 3 1 (_W 0x51fcb1063b1a37423e5a4e41914f1ce4775e1df12571c7107e0c1fcb8e5f0713c38) (_W 0x95f96f286d11211c2c2b40c94100a522a41f9d3568641fe700613cd84b0))))) (_W 0x8515a10423c595711898b89888eb453a71549360bc1fdd1ee0d838)))) (_C 4 2 (_W 0xbaf961f871b6381012d4f8ec09b7010ae04454cb0c51b474da386d1df58e1fc00f6a4714838) (_C 2 7 (_W 0x24426b34df13457896be9ae) (_C 3 1 (_W 0xaef9604b4b2a4388e04da9b472ce390215c08bb8e00fdb4711ed9cb0f5c871b638) (_W 0x37e38be44fab147312442b912121645c8798a387ee438621e308f3387023058))))))) (_C 21 0 (_C 4 2 (_W 0x22be58ea014288610320b4c2c464c21fa714e018154ca4507e25588390) (_C 16 1 (_C 12 0 (_W 0xb08e57c713c89f5628e488910ae445c870242c8b90f3147a14988713f387023058) (_C 19 0 (_C 23 8 (_W 0x1221d013359a5bf5b409a2bc477) (_C 3 1 (_W 0x44fcb1b50e801f8588c8991087eb45680614c847068250d8070) (_W 0x37e3dd71c47227d58a39892215c88cb0e1694b0f314711d8879a533871e838))) (_C 6 15 (_W 0x17f1c1522df2c4f026d55a3902204c08816501dad0f1b473b4d6c71b455879e4b2548715438) (_C 3 1 (_W 0x54fcb106380a034b2c711e2cb1647317131cdc139431e25c43888f651c690) (_W 0x1bf1cb53d71c47227d58a39892264448b420e1694b0f314711d8879a53387020c58))))) (_W 0x1220be38d71c47227d58a392224433cb0e1694b0f3147a1498879a53387020c58))) (_W 0x375369c5957110988af129c568a74e211d7a414ee0cc38))))))) (_C 11 0 (_W 0x13617c82c4644242411c2c18f61907fd00d049153) (_C 23 2 (_C 15 4 (_W 9325018729556139) (_W 0x31192f482c4644242c24293438f61907f519824868a11)) (_C 12 0 (_W 0x892624162322121208e160c7b0c83fe8060fca89b1) (_C 15 4 (_W 9360203101644971) (_C 3 0 (_W 0x49fcb1c4ef4751655c4648c4578b86359c41fd6c115a4ca39) (_W 0x3b5198751655c442622bc5ad14e9c41fa705e904ae8f71))))))) (_J 29 (_J 29 (_W 4398176) (_W 0x457cb21623221212b423849d356865628ab0068250d8470)) (_W 0x457cb21623221212b42384ab356865629034122748d8770))) (_J 40 (_J 40 (_C 14 0 (_C 18 5 (_W 0x12800d1be1057090474b) (_C 3 0 (_J 29 (_J 29 (_W 4398176) (_C 2 2 (_W 1111890982) (_C 19 0 (_W 0x4e825029f2c2730b11918a21264028855123d482a990ce255885b0) (_C 16 0 (_W 0x32c1e4709e3877f2e093aa991cc28e448cc8e738e761db2c272ce93238cef57b4702a258) (_C 10 1 (_W 0x10a012940a7cb09cc2c46462884990afd482a990ce25588770) (_W 0x1ce02453c70efe5c127553239851c891991c571db2c272ce93238cef57b4702a258)))))) (_J 24 (_J 24 (_W 4357216) (_C 12 0 (_W 0x22402814f962198588c8c51093211c3028f533225d88730) (_C 19 0 (_C 2 2 (_W 1124473894) (_W 0x554729c02814f9702c464628849908e18147a9990cf0d588730)) (_C 23 2 (_C 23 1 (_W 0x72c4814f962598588c8c510932212149c147a9990de25188770) (_C 2 2 (_W 1132862502) (_W 0xae8e7257809029f2e0588c8c510932212149c147a9990cf2d588770))) (_W 0x2aa38962240a7cb816232314424c88484c307e147a9990de25188770))))) (_C 19 0 (_C 2 2 (_W 1124473894) (_C 21 0 (_W 0x7a82a8e82814f9702c464628849908e1814539990cf0d588730) (_C 18 7 (_C 23 3 (_W 0x10a080df04708703f) (_W 580575985275143)) (_W 0x2b50027e5c0b1191322115c30a6423834122748d8770)))) (_C 23 2 (_C 21 0 (_C 23 1 (_W 0x723a989029f2c4b30b11918a2126442429382a990de25188770) (_C 2 2 (_W 141998562342) (_W 0xae8e7a86509029f2e0588c8c510932212149c14579990cf2d588770))) (_C 1 3 (_C 0 (-3) (_C 6 4 (_W 0x46a4b1e638e813d2c10597a61cb3d8f2391372cf4f5c10e6087420a5bd27803c621cea0ec4c0b1a8399b1e6b32a) (_W 0xc514b1c338e322385375090b090a4ba9863d2648c8190ce251886d0)) (_C 19 3 (_C 6 4 (_W 0x74881068087e34e596d68551cb4b4679e73d2d8ab3ae0ac61a334820b038) (_W 0x2ae38491c288e122284f4d7e49294dc5b83fb631c488c528a11433a54ea0bc38)) (_W 0x29210541f8d10e3221216121d920c40a1950a068250d8370))) (_W 0xfd1ca2813f2e05b723226442c242938a6423834122748d8330))) (_C 21 0 (_W 0x3d4154712c44814f9702c464628849910909860fc2a990de25188770) (_C 1 3 (_C 6 4 (_W 0x29004121fcd46b090e565c17101208e108) (_W 0xc50531c338e521f853f5090b090ea9863d2648c8190ce25188750)) (_W 0x769249409f9702d791913221612113ca6423834122748d83b0))))))) (_E (_s _v15 (_m 1 _v2)) 5 (_W 0x5685f8f02c46480804570d168641f8b046634425e8d4070) (_C 23 5 (_C 16 5 (_C 19 2 (_C 23 4 (_W 0x46d4b1a43a8a10be592e4961514a0470969295b43c3e0c461879141fc10eccb751) (_C 19 0 (_W 0x95c4ad1067089e5a10670474b) (_C 1 5 (_J 29 (_J 29 (_W 4398176) (_C 22 21 (_W 0x264021b8713320b5038c9858484af4ea6050c83fcb0627d188790) (_C 6 10 (_W 0x52020342238c26f860604a0) (_W 0xc51511e64ad40a7a0fc2c242932a0d89d1324640cb1908e74588550)))) (_W 0xac8f32487cb81514cc92d00b090a4b7215112f50c8470613cd8530)) (_J 29 (_J 29 (_W 4398176) (_C 2 5 (_W 0x4202239851c26) (_W 0x529831522b502c464c2c24285a831028641fe4033126544d8350))) (_W 0x2450e8af8f22c297138b898a0a6c41a088bd4e211d7a2d4ee0b038))))) (_W 0x14c1c310895f1e45957138b7a2f48b1a088bd4e211d7a2d4ee0c238)) (_C 1 5 (_C 6 10 (_W 0x95048497a1b513ac9a47746255228814020542a8a8cd4ce0c438) (_W 0x6282c8e0296a054507e11bea0d89d1324640cb1d08e745885d0)) (_J 29 (_J 29 (_W 4398176) (_C 23 4 (_C 2 5 (_W 9107100998694) (_W 0x4881d45f1e45957138b898a0a8d0445ea7107ec4179f41b4ee0c238)) (_C 19 2 (_W 585034155978855) (_C 4 2 (_W 0x35e38521b44a96a0588c985044b50e914ca193068250d84b0) (_W 0x15a99c162322121612149811122d0caa4870068050d82b0))))) (_W 0xf4051bf1e0538a831d853292a8b4c1c0106a29e3c831c47e29b5224718638)))) (_J 29 (_J 29 (_W 4398176) (_C 2 5 (_W 0x8405857842fc26) (_C 6 11 (_W 0x628288e97c791654ae3b88af1294d4a711328641484537e04c20e038) (_C 12 0 (_C 4 2 (_W 0x54fcb1d1b638b253e3c026dc042b8121e0a83b6d1d368e1b4774e387e8d6a4714838) (_C 0 (-17) (_C 3 1 (_W 0x91f96308a509e96109c628bd148aebcd5b4508e641fa58e648290) (_W 0xed28213e2cab8884c4578b5a29d3883f4e0bc1fdd1ee0cc38)) (_C 20 31 (_W 0x76896f963c84f026d4da39022042b8155a1e368e769ad8e3682d0e15870ff2548714038) (_C 6 15 (_W 4429836663) (_C 3 1 (_W 0x51fcb106391a37427e5a4e41914f1ce4775e1df12571c7107e0c1fcb8e5f0713c38) (_W 0x37e3a0a2c427c594c47128888de90445fa7107efc1784fee0cc38)))))) (_C 4 2 (_W 0xbaf961f871b6381012d4f8f009b7010ae04454cb0c51b474da386d1df58e1fc00f6a4714838) (_C 2 7 (_W 0x1221341fb4df13457896be9ae) (_C 3 1 (_W 0xaef9604b4b2a4389e04da9b472ce390215c08bb8e00fdb4711ed9cb0f5c871b638) (_W 0x37e38ce44fab147312442b912121645c8798a387ee438621e308f3387023058)))))))) (_C 21 0 (_C 4 2 (_W 0x115f2c7500a0d638320b502c464c21fd91b2018154ca4560627d188070) (_C 23 8 (_C 16 1 (_C 6 15 (_W 0x63c72f40e7cb13c09b55a8e408813022048a9ae0ed9878da39fa6e638fa2b43cf2474538714438) (_C 12 0 (_W 0x3b4028670a714fa390a2142b851491c01076292398a831c443fd613e30717438) (_C 3 1 (_W 0xf1f962e80c5967e89319623913ecf51c913222449a9c10e168752839c51d628e314723c4c4b14a38) (_W 0x6fc7093d0d41f810ce153a7a889802808cf)))) (_W 0x1222be38d71c47227d58a392224433cb0e1694b0f3147a1498879a53387020c58)) (_C 3 1 (_W 0x44fcb1b44e801f8588c8991087eb45680614c847068250d8070) (_W 0x37e3ad71c47227d58a39892215c88cb0e1694b0f314711d8879a533871e838)))) (_W 0x374f6a45957110988af129c568a74e211d7a414ee0cc38))))))) (_C 3 0 (_W 0x49fcb17a3a8b2ae232462788478b86359c41fd6c115a4ca39) (_W 0x3b4198751655c442622bc5ad14e9c41fa705e904ae8f71))) (_W 0x7fc721623221213242385949f432ab44f831412290a63b)) (_J 40 (_J 40 (_C 11 0 (_W 0x7b82d18b2ae23131356388f16b453a715494e0bd2095d3) (_C 12 0 (_W 0x304568c5957118989661c478b5a29d38aa4a705e0fee8f71) (_C 23 2 (_C 15 4 (_W 0x1fa1921c067cb21623221216121490fd9a195aa2bc25a0917213a3b) (_W 0x311981623221212f4424293438f61907f519824868a11)) (_C 24 0 (_C 3 0 (_W 0x113f2c0d0da816232264426b80d45a4450a641f8b0068244e91b1) (_W 0x3b5a2cab8884c4b30e23c5ad14e9c41fa705e904ae8f71)) (_C 6 4 (_W 0x5fc785be59026d55a3902204680711c0aad0f1b473b4d6c71b416870ac3cf2592a439) (_C 3 0 (_W 0x4bfcb11472a05928884af01622c9490f32602c8c91903219c4964b11) (_W 0x1da0fe2cab8884c4b30e23c5ad14e9c41fa705e904ae8f71))))))) (_W 141280)) (_J 40 (_J 40 (_C 19 0 (_C 6 4 (_C 12 0 (_W 0x3e41fc725be59026d55a3902204568711c0aad0f1b473b4d6c71b455870ff2548714038) (_C 23 3 (_W 0x4504b36638a01c3979652c2a14729293083ea01ca6c20f228ac8ef9470b239e6894a0c721) (_W 0xad8e5e9c5952a8e626251ac919211a8d3889542a30d208ad2c60c838))) (_C 8 (-1) (_C 12 0 (_C 14 0 (_C 15 5 (_W 0x428091880a21c22f88262a2221f96848502a) (_J 24 (_J 24 (_W 4357216) (_C 20 11 (_W 0xc30561ca531a29615145252498474d2610e3b8a30cc22185fea10a38) (_C 6 5 (_W 4429705591) (_C 3 0 (_W 0x11bf2c4538d0b229109288e14903c4a4c91903223d88290) (_W 0x37e3c611e913eac51cc4911721c47224242c8b90f314711d88713f387023058))))) (_W 17920199))) (_W 0xf704a2969615045252488474b3624442a28043f2e0fde8cb1)) (_C 14 0 (_C 21 0 (_C 3 0 (_C 2 2 (_W 0x1224d9343bb45f134578de9ae) (_W 0xd68e157cb1d47f8c50ea4164571c8531162ad5189192320642fab0f5882f0)) (_C 4 2 (_W 0x334047cb1ae387e44fab147644658711c892d2961e628f22d8879a533871e838) (_C 23 8 (_W 0x1221349a02ba3fb77609a2bc477) (_C 3 1 (_W 0x113f2c6d23a0fc2c4644c885044b45481614c847068250d8090) (_W 0x37e3bd71c3f227d58a39892232c388e449694b0f314711d8879a533871e838))))) (_C 3 0 (_W 0x46fcb134e280120b22910a696dab4e0d4648c8190ce251882f0) (_W 0x1da1741fc59571109894e11e2d68a74e211d7a414ee0cc38))) (_W 0x22305c5f1c913eac51c911222e4388e44848591721e628f429310f184799c39))) (_C 2 2 (_W 0x12312c368e983cb204db008811db1c47024ec148ed8e2be08ead908c164440b8e439) (_J 24 (_J 24 (_W 4357216) (_C 3 0 (_W 0x2fe384a06502c804425a2385c4b46f066254d83b0) (_W 0x37e39c51e113ec892232c388e449694b0e35c719d8879a533871e838))) (_C 3 0 (_W 0x2fe394a06502c804425a2385c4b46f066254d83b0) (_W 0x37e3ac51e113ec89222e4388e44848591721c6f621e308f3387023058)))))) (_C 23 2 (_C 14 0 (_C 19 1 (_W 0x1e868223343bb77609a2bc4470d) (_C 0 (-5) (_C 10 1 (_C 3 0 (_W 0xdf8e038110220d13fac2af4f43f0a4a70d) (_W 0xed4cb0b119208090e212149811122d0c847068050d82b0)) (_J 29 (_J 29 (_W 4398176) (_W 0x4481128a2b442c1d2644242c18832326742a8fa1954a0613cd8050)) (_W 131567))) (_C 15 5 (_W 0x1fa4e432467cb21623221212bc4242921fb3432b54a5a092771c072) (_J 24 (_J 24 (_W 4357216) (_C 16 3 (_C 12 0 (_W 0x2241f8190551e0af9642c30c0c88484ab0eeac3a99958a19d88770) (_C 2 2 (_W 0x122ad5343bb45f134578de9ae) (_W 0xa78e108250321049a98584b8191090be9ea220ffa3a9990cef5588770))) (_C 0 (-4) (_C 19 2 (_C 6 5 (_C 12 0 (_W 0x22422884144507e1600c510909e8efd1d4cc89943217d88770) (_C 2 2 (_W 0x10a71056d13ca1f845f10487894e) (_W 0x2101304bf0cf03f))) (_W 0xc5072604b698585a82425081495ad4a81e26c4c91903223d880f0)) (_C 3 0 (_W 0x448fcf1ca38b11c88e961fa130e0b03911d2c89e96509b90e5c870ffe9390e0dccb623a58dee506e4b043058) (_W 0x6fc7815a2ca623894444d70be04ab87d3e211d7a194ee0b438))) (_C 12 0 (_C 23 1 (_C 3 0 (_W 0x8ff960e8412e20fe2cab88b918969898a0ab2c4180d3e225d94713e38) (_W 0x3b432008570b119208090e212149811122d0c8470613cd82b0)) (_W 0x18a024108c43f0b08703221212540188323211fa1a99908f913d08570)) (_C 2 2 (_W 0x122cd5343bb45f134578de9ae) (_C 3 0 (_W 0x223e58d203c12421f858420c8951091e94cc847026ad4e84f0) (_W 0x37e3a0a13e2ca623894444d70be04ab87d3e211d7a194ee0b438))))))) (_C 21 0 (_C 2 2 (_W 0x122ad5343bb45f134578de9ae) (_C 3 0 (_W 0x121f2c3e8e2694525a584944517229611043f03338a11cc9eb5920ba38) (_W 0x6fc73f482b4594c47128889ae17c09574e211d7a194ee0b438))) (_C 1 3 (_C 19 3 (_C 0 (-3) (_C 6 4 (_W 0x235258f31cf409e97482cb330e59ec791c89b967a7a748c10e6087420a587f803c621cea0ec4c0b1a8399b1e6b32a) (_W 0x628b7008671ea88ec2238484d484853f5863d2648c8190ce25188230)) (_C 6 4 (_W 0x74801168087e34e596d68551cb4b4cf0ef3d2d8ab3ae0ac61a334820b038) (_W 0x2ae38511c248e122284f4d7e492936c1b8b709f1c488c528a11433a54ea0bc38))) (_W 0x148082a0fc68871910909c909088e0c40a1950a068250d8370)) (_W 0x4280d5cb0baa32212135212149a047b0c847068250d82b0))))))) (_W 0x156192b442c464424243884852604448b432a940d00a1b1)) (_C 3 0 (_C 21 0 (_W 0xbb8e177cb025a58961d0136a6d1cb38e4083f961d01203f6d1c47b69d51c871b638) (_J 24 (_J 24 (_W 4357216) (_W 17920199)) (_C 1 3 (_C 6 4 (_W 0x52008a5cd46b0d28ee5c17101208e108) (_W 0xc50531cb38e92829fa8484d4848447863d2648c8190ce25188750)) (_W 0x70908f9702d491912a2115c2cc6423834122548d8330)))) (_C 21 0 (_C 9 14 (_W 0x844d0da21492caa29c4a3189887f54bd2284732825248610) (_C 23 7 (_W 0x2742223c717e3c0a655063b89661cc4c5054364d83c831c47e28e5224715238) (_C 3 1 (_W 0x547cb021259771d4c0e809b5368e56c7204c08811841e950146d1c47b69b51c871b638) (_W 0x1bf1d6b8e9a9113eac51cc4911841c911220fd694b0f314711d8879a53387020c58)))) (_W 0x1ba1b44294595711098936313111d68a74e211d7a414ee0d838))))) (_W 17690727)) (_J 40 (_C 20 7 (_W 0x1da05be59026d4da39022042b8155a1e368e769ad8e3682d0e15879e4b2548714038) (_C 6 3 (_W 4429508983) (_C 14 0 (_C 8 (-1) (_C 2 2 (_W 0x2445aa68d713457896be9ae) (_J 29 (_J 29 (_W 4398176) (_C 3 0 (_W 0x15df2c09697809b5368e59c7204548711c08bb8e00fdb4711ed9cb0f5c871b638) (_E (_s _v15 (_m 1 _v2)) 5 (_W 0x2b42fc70fc2c4648080484470d168641f8b046634de8d4070) (_C 23 5 (_C 16 1 (_W 0x7a1a8df8e808770a493d3d4450280867067) (_C 1 5 (_C 18 10 (_W 0x7b17c74d1de2822f89a33b467) (_C 19 3 (_C 0 (-9) (_C 22 21 (_W 0x1324bc02024c82d07e1c64c233f53028641f8130627d188790) (_C 6 10 (_W 0x5202c2822f8c26f860604a0) (_W 0xc54511ce4ad07e14f41f84a4848526740f14a2648c81964215d884d0))) (_C 6 10 (_W 0xbd04936015041683f0d08826119fa9814322550a80132e2cd188790) (_W 0xc18e0297a8ed7c70fe29dc751913917cf85314f1cf12e21c593c715d94713238))) (_W 0x428c5af8e1fc77138b89887ed0445ea7107ec417a2d4ee0c838))) (_C 2 5 (_W 0x4203811c51c26) (_C 4 2 (_W 0x4b7cb02625a7a33e387e04da9b476045607204409153771c150146d1e2d8eed9cc0f5c871b638) (_W 0xad3c89e162322121612149811122d0caa4870068050d82b0))))) (_C 2 5 (_W 0x840605f842fc26) (_C 23 6 (_C 1 6 (_C 4 2 (_W 0x133f2c0111372d4f8e1f8166d1d811571c47022ee3803f6d1e338eed9cd8f5c871c038) (_W 0x668110ffd13c22f89a2bc4b45f48)) (_C 4 2 (_W 0x267e5812d2e4f8e1f8139b1d368ec0857022ee3803f6d1e338eeda754721c770) (_C 2 7 (_W 0x12213423b4ef13457896be9ae) (_W 0xb523a17e2cab88c4c5c4c505448222cd3883f4e0bcc880d4ee0cc38)))) (_C 4 2 (_W 0x1af1c6d35a0fc2c464c28225a2a40a4e914ca193068250d8090) (_C 23 8 (_C 19 2 (_C 2 7 (_W 0x1225341fb4ef13457896be9ae) (_C 3 1 (_W 0x151f2c098965e86f026d4da395b1c811581c81102454ddc7054051b4711ed9cc0f5c871b638) (_W 0x2be39e82211da3bc5077609a33b467))) (_C 3 1 (_W 0x2a3e58981d084962f8136a6d1cad8e409811023083c771c150146d1c47b69b51c871b638) (_W 0x768e46f0b1192080b090a4c0889168641f870068050d82b0))) (_C 3 1 (_W 0x113f2c6d0de16232264428225a2a40a4e914c847068250d8090) (_W 0x37e38ee44fab147312442b912121645c8798a387ee438621e308f3387023058)))))))))) (_C 9 3 (_W 0x2ac381e5ac0c88af96471502ae38aeae3c1e40c8180348a0fea5890f1) (_C 21 0 (_C 3 0 (_W 0x8af960e804038b071913a64c3794c847066bd4d84d0) (_C 19 0 (_C 4 2 (_W 0x334447cb1ae389e44fab1476442b911961c2d2961e628f22d8879a533871e838) (_C 23 8 (_W 0x1221343b9a478775b409a2bc477) (_C 3 1 (_W 0x44fcb1b4ce881f8588c8991087eb45680614c847068250d8070) (_W 0x37e3cd71c4f227d58a39892215c88cb0e1694b0f314711d8879a533871e838)))) (_C 9 14 (_W 0x84050da13427a5954538b898e46154bd2284732825248610) (_C 23 7 (_W 0x13a1137e388f1c4f0a655063b8b898a0a6cc38364d83c831c47e28e5224715238) (_C 3 1 (_W 0x227e58da2d44e8943f0b1191322161212b41f94c847068250d84b0) (_W 0x1bf1d351d71c4f227d58a39892264448b420e1694b0f314711d8879a53387020c58)))))) (_C 19 0 (_C 23 3 (_W 0x2103093e60cf03f) (_C 3 0 (_W 0x22be58e241007e1c644e84f5e2bd4a6423834122748d83b0) (_W 0x1da57427c5957110988af129c568a74e211d7a414ee0cc38))) (_C 1 3 (_C 6 4 (_W 0x29004521fcd46b090e565c17101208e108) (_W 0xc50531c24338e27853f5090b090ea9863d2648c8190ce25188750)) (_C 3 0 (_W 0x227e58da09450fc2d791913221612113ca6423834122748d83b0) (_W 0x1da2142e84f8b2ae221317131c6c568a74e211d7a414ee0d838)))))))) (_C 23 2 (_C 16 3 (_C 0 (-5) (_W 0xa68e68c70641892d10b03b309091a2fc5f9288f05844bf0ae940c279b1) (_C 8 0 (_C 19 1 (_W 0x1eb222d5343b877609a2bc4b467) (_W 0xb914a0ac4c9cf8e42c2248242c989308f124c2b952068250d83f0)) (_W 0xf100acbe398b298a8988de90445f8570a2fc17a314ee0cc38))) (_C 8 0 (_C 2 2 (_W 0x2451aa68d713457896be9ae) (_J 29 (_J 29 (_W 4398176) (_C 3 0 (_W 0x15df2c09696408b68f409b6338e408a90e2bbb8e021ed9cb0f5c871ca38) (_W 0x1da7906542ca101612149811122c33870068050d82b0))) (_W 0x2d48e87158b2c898b898a0a69c12088b30debcc880d4ee0cc38))) (_W 0xe28e08aaf8e489f6111221bc48591721c570a2e438621e308f3387025458))) (_J 29 (_J 29 (_W 4398176) (_C 2 2 (_W 0x840485f842fc26) (_C 3 0 (_W 0x15df2c096965b47a04db19c7204548711c08bb8e021ed9cb0f5c871b638) (_W 0x37e3ac51e913ec892215c89090b22e438cee438621e308f3387023058)))) (_C 2 2 (_W 0x848485f842fc26) (_C 3 0 (_W 0x2fe384a46542c804422b84b4c4b46f066254d83b0) (_W 0x37e3bc51e913ec892215c88b90e048591721c6f621e308f3387023058)))))) (_C 23 2 (_C 11 0 (_W 0x9b0c8c24b442c4644242c2429342883432a93d00d0491d3) (_C 15 4 (_W 0x1fa01c32c67cb21623221216121490fd9a195aa2bc25a0917213a3b) (_W 0x31390f502c4644242c24293438f61907f519824868a11))) (_C 6 4 (_W 0x5fc73403a2df2c8136aad1c8110215c0aad0f1b473b4d6c71b416870ac3cf2592a439) (_C 3 0 (_W 0x4bfcb1143282f40b25110a1622c9490f32602c8c91903219c4964b11) (_W 0x3b4998791655c442622bc5ad14e9c41fa705e904ae8f71))))))) (_W 140005)))))))) (_C 19 1 (_C 23 2 (_W 0xec8e1b07049e590b119109090e6c1ecb192865524732401a092a31c9b1) (_C 3 0 (_J 29 (_J 29 (_W 4398176) (_W 0x113f2c6d30b119132212440688d25a8748a641f8b0068250d84b0)) (_W 582723999887599)) (_E (_s _v15 (_m 1 _v2)) 5 (_W 0x5685f8f02c464808048477168641f8b046634425e8d40b0) (_C 1 5 (_C 0 (-10) (_C 6 10 (_W 0x5212020223842434257860604a0) (_W 0x628ac8e56a054507e12117ea0d89d1324640cb1d08e745885d0)) (_J 29 (_J 29 (_W 4398176) (_W 0x2da380832087e59691d06db0325c402ab8d707fd4e1a1907ebe3b0627d188790)) (_W 582723999887599))) (_J 29 (_J 29 (_W 4398176) (_C 23 5 (_W 0xba8e1747064168e320b9a464c243b1a991028641f8130627c8a8b11) (_C 4 2 (_W 0x8af961ac726416a0588c984a704628caca7520aa652290b30627d188770) (_C 14 0 (_C 18 16 (_C 23 7 (_W 0x18900d5296e5a1057090474b) (_W 0x29012fc01104af067)) (_C 3 1 (_W 0x227e585a0fc282c4644c88494040fce914c847068250d84b0) (_W 0x37e38be44fab147312444885f121645c8798a387ee438621e308f3387025458))) (_W 0x2d8385a11e2cab88c4c4c4675a29d38aa4a705e904ae8f71))))) (_W 582723999887599)))))) (_C 0 (-4) (_C 14 0 (_C 10 0 (_C 3 0 (_W 0x76834022221f95a6949447004b74b) (_E (_s _v15 (_m 1 _v2)) 5 (_W 0x5685f8ed282c46480805848457168641f87046634425e8d40b0) (_C 23 4 (_C 0 (-9) (_W 0x84250013c13c220d0bf4b) (_C 16 5 (_W 0x4a1212768670b4c08821f8467067) (_C 24 0 (_C 1 5 (_C 6 10 (_W 0x950494a7a1b593ac9a47746255228814020542a8a8cd4ce0c438) (_W 0xc50511d252d60a7a41811bea0b89d1324640cb1d08e34588590)) (_C 2 5 (_W 0x21010fc11c51c26) (_W 0x18b4a5ac1610832611bc112150c83f0a00cca3b0d8350))) (_C 0 (-8) (_C 1 5 (_C 6 10 (_W 0x1c9c8014a42482ba4a43f204774c4c090e) (_W 0xc50511c8564ad60a7a0fc2c3132a0d89d1324640cb1908e74588550)) (_W 0x244628e8af8fa2c297138b8c0a8d0445ea7107ec417a2d4ee0b038)) (_W 0x14c885ac1610832611bc1d2150c83f0a194522d1083b0))))) (_J 29 (_J 29 (_W 4398176) (_C 2 5 (_W 0x420342bc33c26) (_C 12 0 (_W 0xc13da614a2cab8884c5c4c4475a29d3883f360bc1fdd1ee0d838) (_C 23 5 (_C 4 2 (_W 0x457cb190bc1cc72641680950b11930b090a4bea4154ca4507f2d588770) (_W 0xad0c8be162322121612149811122d0caa4870068050d82b0)) (_C 4 2 (_W 0xd78e36a2d02a6a4162326161212b50e914ca193068250d84b0) (_C 2 7 (_W 0x1221341fb4ef13457896be9ae) (_C 3 1 (_W 0x113f2c6d222854941623226442c2438e914c847066b54d84b0) (_W 0xdf8e2fb52227d58a3989226444883f121645c8798a387ec038621e308f3387025458)))))))) (_W 17756399))))) (_C 0 (-5) (_C 3 0 (_W 0x327e58e51f65a4390e55c733639c97a1c5f2607595c711e2a1145b1c770) (_C 21 0 (_W 0x75c717e39961e913eac51cc49112217d694b0f314711d8879a53387020c58) (_W 0x374368a758b2ae221313119d68a74e211d7a414ee0d838))) (_C 15 5 (_W 0x3b455821215f2c8588c88484847756865629434124ce38ea) (_C 20 11 (_J 24 (_J 24 (_W 4357216) (_C 12 0 (_W 0xa50860ac392663452c2a28a4a4a4772610e3b8a30cc22185fea11238) (_C 2 2 (_W 0x2451a1aa68d7134578de9ae) (_C 3 0 (_W 0x447cb1a40788427058420c8951091e94cc847026ad4e84f0) (_W 0x227e5a0a2904d42c2106488804872686442a0511e825078330))))) (_C 2 2 (_W 0x2451a1aa68d7134578de9ae) (_C 21 0 (_C 3 0 (_W 0x447cb0943490427058420c8951091e3ccc847026ad4e84f0) (_W 0x227e5b0a2904d42c2106488804872686442a0511e825078330)) (_C 23 2 (_W 0x3143283f222b442c1d2644242c1883232a5c41a1954a068250d8210) (_W 0x58c7634428232a25165311c462621fd108e8d3888d41a2fd208bd2ce14838))))) (_C 3 0 (_J 24 (_J 24 (_W 4357216) (_W 0x297e58e221415ac594c4711511cc46f2e064558398e389710e223d94709e38)) (_C 21 0 (_W 0x498cb3c7e58c51cb50881e913e92218a39f51c910dea83a881c450c51d628e314723c4c4b18638) (_W 0x1971ca3f963888d6cb49c8571ca78e723baf0ef892b8e3883f069751f0713c38))) (_W 0xdf8e8283f58b2988e251111bd2088bf4e211d7a314ee0cc38)))))) (_W 0x16a011141600991090b29288e0c7b0c83f88068248a89b1)) (_C 20 9 (_C 12 0 (_W 0x3e43689502df2c8136a6d1c81102604408575a1e368e769ad8e368280e15870ff2548715438) (_C 6 3 (_W 0x17f1d9502df2c8136aad1c81102604408575a1e368e769ad8e368280e15879e4b2548715438) (_C 2 2 (_W 0x240e5a8b1c051b9f2cc594c471189890fa83ce23163b1732c458e35070cc3a1032c89696b3c702) (_J 29 (_J 29 (_W 4398176) (_W 0x2c639c81a014e2ca62388c4c4677a68d3888d41a08c1f9d15ce0f838)) (_W 0x2141267c721610832212119c9993432214ca80511e825078330))))) (_C 14 0 (_C 23 1 (_C 2 2 (_W 0x2445ae68d713457896be9ae) (_J 29 (_J 29 (_W 4398176) (_C 3 0 (_W 0x2a3e581312c3d6026d4da395b1c813022048a9bb8e0a80a368e23db3981cac0edc871b638) (_W 0xed1ce0b1192080b090a4c0889168641f870068050d82b0))) (_J 24 (_J 24 (_W 4357216) (_C 3 0 (_W 0x113f2c147d0ce0b11913221612149c13a664238336a264cd84b0) (_W 0xed2ce0b1192080b090a4b1e0944c0e99908e0d230d8230))) (_C 21 0 (_C 3 0 (_W 0x113f2c1d128fa19c1623226442c242938264cc847066d54d84b0) (_W 0xed03a79c16232410161214963c1289a1908e0d230d8230)) (_W 0x11a4143382c4644242c24292ea408f61908e0ce2330d8370))))) (_J 29 (_J 29 (_W 4398176) (_C 3 0 (_C 12 0 (_W 0x2240c7cb11239320d41b9058488191aa21434469774ea4348c91903223d88770) (_C 2 2 (_W 0x4282c2bc33c26) (_W 0x1bd1c57035f2d040538b2988e23946233a58f42b88043f5a6bc3df211c38))) (_W 0x3b40690530b0c4192080a494ace89068641f8b0068250d83f0))) (_J 24 (_J 24 (_W 4357216) (_C 3 0 (_W 0x14bf2c8a9967885a8ee2ca56871c45447314a839541d548f124740c72c71c4b88710cf05194719c38) (_W 0x6fc7814e2ca62389444467ae004ab87d3e211d7a194ee0b438))) (_C 21 0 (_C 3 0 (_W 0x14bf2c658e854cb3c42d4771652b438e22a2398a541caa0eaa478923a065c4b88710cf05194719c38) (_W 0x6fc71f5429c594c47128888cf5c009574e211d7a194ee0b438)) (_C 19 2 (_C 23 2 (_W 0x188284b18d15e561082b8477) (_W 0x1631f446134b094e11452528f89f2a290cc88c5450887e4d128e529e13e38)) (_C 0 (-3) (_C 1 3 (_C 6 4 (_W 568127254903) (_W 0xc50531ca4338e27853f5090b090ea9863d2648c8190ce25188750)) (_W 0x852cd4b0ba90832212119fa727b0c847068250d82f0)) (_C 1 3 (_C 6 4 (_W 568127254903) (_W 0x628258e1257c713c29b905048467e97e3d2648c8190ce25188710)) (_W 0x42824e44f0ba90832212119fa727b0c847068250d82f0)))))))) (_W 0x2dc52568858420c88484770220d0caa4830068248689b1)))))))) (_C 3 (-1) (_W 4846049259695) (_C 4 0 (_W 7685951615) (_J 40 (_J 40 (_J 40 (_C 14 0 (_C 3 0 (_W 37862912327) (_W 0x8bf96c8b628ea20886f2616462c798a387ef238621e348f3387023458)) (_W 0x16a1d477118989c8cedc58a7107e9417a4d24b1cf71)) (_W 981249880183)) (_J 40 (_J 40 (_J 29 (_J 29 (_W 4398176) (_C 3 0 (_W 0xadf9680b368e5947204674715ddc7054051b4711eda248f1c871c038) (_W 0x8bf9688b628ea20886f2616462c798a387ef238621e348f3387023458))) (_C 21 0 (_C 3 0 (_W 0x8af960e815071913a212dc3794c847068350d84d0) (_W 0x8bf9635c7645b1475104433ce8e1b9578f314711d8879e533871ec38)) (_W 0x254c38c88484a457c9062050c847068350d8370))) (_W 0x92796438c88484b50e33cd196865524731c01a0d2a71c9b1)) (_J 40 (_J 40 (_C 14 0 (_C 3 0 (_C 24 0 (_C 10 0 (_W 0x4276802fa59467004b74b) (_C 19 0 (_W 0x4200108703f0ff) (_C 23 2 (_C 15 5 (_W 0x10d28fe1ce07e902) (_J 24 (_J 24 (_W 4357216) (_C 12 0 (_W 0x3900c82be3b3031a9077c9080b0625c78230) (_C 2 2 (_W 0x215029a3f945f10487894e) (_W 0x113b2c298f56fcb6059b472ca39021bca8083b8edb4711ed9ce8f5c871c038)))) (_C 2 2 (_W 0x215029a3f945f10487894e) (_W 0xc56ff1d8719122212519e24222cc847066654d8410)))) (_W 0x628192ff1d87191222125a65a2430c847068350d8410)))) (_C 16 0 (_C 15 5 (_W 0x10b28fe1ce07e902) (_J 24 (_J 24 (_W 4357216) (_C 12 0 (_W 0x1c8060002f8ecc0c6a4650cc9080b0625c781f0) (_C 2 2 (_W 0x4290404f47f290d4b10487894e) (_W 0x113b2c298ed6fcb6059b472ca39021bca8083b8edb4711ed9ce8f5c871c038)))) (_C 2 2 (_W 0x4290404f47f290d4b10487894e) (_W 0xc54ff1d8719122212519e24222cc847066654d8410)))) (_C 10 0 (_W 0x42b6802fa59467004b74b) (_C 19 0 (_W 4535506309423) (_C 23 2 (_C 0 (-1) (_C 0 (-5) (_W 0x1f31c8f396de472d838da318f239e231316f23cf31e4b0222fe3ce2b94bd649f71) (_C 19 1 (_W 0x8405833980112f) (_C 0 (-4) (_C 15 5 (_W 0x845728fe1ce07e902) (_J 29 (_J 29 (_W 4398176) (_C 12 0 (_W 0x3900d84be3b3031a906709c90c0625c78230) (_C 2 2 (_W 0x10a11c2da3f945f10487894e) (_W 0x89d9614c715d6fcb6059b472ca390219ddc7054051b4711ed9ce8f5c871c038)))) (_J 24 (_J 24 (_W 0x842d2c13c13c81a2693e4) (_C 12 0 (_W 0x1c90613d7c766063520ce1c9080b0625c78230) (_C 2 2 (_W 0x10a1bda3f94570810487894e) (_W 0x18828090b4b02d08e30d20704b943f)))) (_C 2 2 (_W 0x10a1bda3f94570810487894e) (_W 0x189090b4b02d08e30d20704a43943f))))) (_C 23 1 (_C 0 (-3) (_W 0xf98e079cb11de472d838da318f239e231316f23cf31e4b0222fe3ce2b94bd649f71) (_C 19 3 (_W 0x42021f833980112f) (_J 29 (_J 29 (_W 4398176) (_C 10 1 (_C 15 5 (_W 0x847728fe1ce07e902) (_C 12 0 (_W 0x1c80615c4be3b3031a906709c90c0625c78230) (_C 2 2 (_W 0x10a19c2da3f945f10487894e) (_W 0xa48e0b8946715f2d871913a2119ce914c847066dd4d84d0)))) (_W 0x33a38ef7e3922d8a392224433eb8e1b9578f3147a7498879e533871ec38))) (_C 15 5 (_W 0x847728fe1ce07e902) (_J 24 (_J 24 (_W 4357216) (_C 12 0 (_W 0x1c8061bd7c766063520ce1c9080b0625c78230) (_C 2 2 (_W 0x10a21da3f94570810487894e) (_W 0xa48e0b8946715f2d871913a211fc274cc847066dd4d84d0)))) (_C 2 2 (_W 0x10a21da3f94570810487894e) (_W 0x85033ad0ce160de108703f))))))) (_W 0x55c7114239df96c34c8191d22132c0c89928ad10554c847068350d8410))))) (_C 19 5 (_W 0x8405033980112f) (_J 29 (_J 29 (_W 4398176) (_C 12 0 (_W 0x4482b04a108f96c38c89520dd20ad0e990c8470613cd84d0) (_C 10 1 (_C 2 2 (_W 0x21582da3f945f10487894e) (_W 0xa48e0a0b83f15f2d871913a2119ce914c847066dd4d84d0)) (_W 0x1a31d3507f7e3922d8a39224442feb8e159518f3147a7498879b53387022858)))) (_J 24 (_J 24 (_W 4357216) (_C 12 0 (_W 0x448ab04d11f2d871912a41ba415a0c074cc8470613cd84d0) (_C 2 2 (_W 0x10a15da3f94570810487894e) (_W 0xa48e0b8143f15f2d871913a211fc274cc847066dd4d84d0)))) (_C 21 0 (_C 2 2 (_W 0x10a17da3f94570810487894e) (_W 0xa48e0e8943f15f2d871913a211fc25ccc847066dd4d84d0)) (_W 0x34e39d20fe2fcb61c646347212d438cf3432a9908e0d06a1b1)))))) (_W 0x628193ff1d87191222125a65a2430c847068350d8410)))))) (_W 0x8bf96c8b628ea20886f2616462c798a387ef238621e348f3387023458)) (_W 0x2cc838c8848484670e2050c83fc8068349289b1)) (_W 0x233e590e3221212dc3bb5432b545880341a2748d87d0)) (_J 40 (_J 40 (_C 23 2 (_C 0 (-5) (_J 29 (_J 29 (_W 4398176) (_C 3 0 (_W 0x15f1c1106a44e9063521063d3d444c4824348140625c78010) (_W 0x17f1c3a8e3ac75198c7890445e31c64ea3c3a07454479c41f8f05e0fce8f71))) (_C 3 0 (_W 0x1bf1c54510631d061f132224424c89f13e545320789543225d88070) (_W 0x8bf9748b628ea208867791c130b23163cc51c47621e348f3387023458))) (_C 19 1 (_W 0x1501cd08e05fcb2606210836501eb314e80d668a55ca691c8f1) (_J 29 (_J 29 (_W 4398176) (_C 23 1 (_C 2 2 (_W 0xd08f05fcb2606210830cecc53a0359a294d4072b03a691c8f1) (_C 3 0 (_W 0x287e58711f375b1fe2d36c2bd48e2a9b2d867be2acd50711638) (_W 0x45fcb0fc8b628ea20886f2616462c798a387ef238621e348f3387023458))) (_C 3 0 (_C 2 2 (_W 0x424202fc33c26) (_W 0x6a821f963482b46eb63fc5a6daab4a91c55365b0ce85550711638)) (_W 0x8bf9788b628ea20886f2616462c798a387ef238621e348f3387023458)))) (_J 24 (_J 24 (_W 4357216) (_C 12 0 (_C 3 0 (_W 0x2be38ce3031a90830ae1c9080b0625c78230) (_W 0x45fcb0d23e22d8a3a882219de4704c2c8c58f314711d88713f387023458)) (_C 14 0 (_C 2 2 (_W 0x2441b668cf68134578de9ae) (_C 3 0 (_W 0x115f2c248e4b816871913a211fc274cc847066dd4d84d0) (_W 0x45fcb13c8b628ea2088679d1c372af1c6b8ef14711d8879e533871ec38))) (_W 0xb50e1fc771189890a15d88341d17a9c423a347289439)))) (_C 14 0 (_C 21 0 (_C 2 2 (_W 0x2445b668cf68134578de9ae) (_C 3 0 (_W 0x115f2c248e0e916871913a211fc25ccc847066dd4d84d0) (_W 0x45fcb3ae388e45b1475104433ce8e1b9578f314711d8879e533871ec38))) (_W 0x14b1f6d18ee2313119d28b71629c57297a4d4ee0d438)) (_W 0xb50e1fc771189890a15d88341d17a9c423a347289439)))))) (_J 29 (_J 29 (_W 4398176) (_C 3 0 (_W 0x115f2c4d23031362106153547440854b128d061bf3078110) (_W 0x8bf96c8b628ea20886f2616462c798a387ef238621e348f3387023458))) (_C 21 0 (_C 3 0 (_W 0x115f2c310a89a460626c420d4e89d58d061bf3078030) (_W 0x8bf9635c7845b1475104433ce8e1b9578f314711d8879e533871ec38)) (_W 0x14b1d6d18ee2313119d28b71629c57297a4d4ee0d438)))) (_W 0x231e592e5e25253dc33d4bd45eb445b85343a2910a3b)) (_J 40 (_J 40 (_W 0x1da31dc462625a8719db8b14e2b929417a4d24b1cf71) (_W 141280)) (_J 40 (_J 40 (_C 14 0 (_C 19 0 (_C 15 5 (_W 0x5b8950cf1c98188423c3b91406a848ea65690aa) (_J 24 (_J 24 (_W 4357216) (_C 12 0 (_C 3 0 (_W 0x2be38c80686063521067c9080b0625c78230) (_W 0x45fcb0d23d22d8a3a88222f238be4c2c8c58f314711d88713f387023458)) (_C 2 2 (_W 0x1226d1343bb45f134578de9ae) (_C 3 0 (_W 0x22be58491c1718b0e32274428a4b4b0274cc847066dd4d8470) (_W 0x45fcb0fc8b628ea2088ce8e2fb72af1c6b8ef14711d8879e533871ec38))))) (_C 21 0 (_C 2 2 (_W 0x1228d1343bb45f134578de9ae) (_C 3 0 (_W 0x22be58491c1d28b0e32274428a4b4b025ccc847066dd4d8470) (_W 0x8bf9675c7c45b14751044674717db9578f314711d8879e533871ec38))) (_W 0x14b1e6d18ee2313129433b71629c57297a4d4ee0d438)))) (_C 23 2 (_C 19 1 (_W 0x1e8222d1343bb77609a2bc4470d) (_C 0 (-5) (_J 29 (_J 29 (_W 4398176) (_C 12 0 (_C 3 0 (_W 0x1aff2c71013b2c09d9750a4e8e4474b392394273a399d1f09b963d95b8f0474b11e38713c4a8b021858) (_W 0x22fe58691c3f22d8a3a88222f238be4c2c8c58f314711d88713f387023458)) (_W 0x2a23813b2c93b966d071b46327473c46262e74733a3a13b2dfd0de5463ce2b94bc27f71))) (_C 3 0 (_W 0xdf8e038110224d0ffac2af4f43f0a4a70d) (_W 0x45fcb11c8b628ea208867791c130b23163cc51c47621e348f3387023458))) (_C 16 3 (_C 12 0 (_W 0x8d0260e537c721a4c0c88484990cf12750caa520613cd8410) (_C 2 2 (_W 0x122cd1343bb45f134578de9ae) (_W 0x7280900e00456a06b4191090bc9ca1ab12050c847066a54d8410))) (_C 19 2 (_C 0 (-4) (_C 15 5 (_W 0x210124287e24e07e902) (_J 24 (_J 24 (_W 0x210102489e0ee1a2693e4) (_C 12 0 (_C 3 0 (_W 0x15f1c64030ae6063521067c9080b0625c78230) (_W 0x2b4ca42422b8c28202303f0cf)) (_C 2 2 (_W 0x10a51258d0fca1f845f10487894e) (_W 0x2102184c70cf03f)))) (_C 21 0 (_C 2 2 (_W 0x10a71258d0fca1f845f10487894e) (_W 0x10c184c704708703f)) (_W 0x294101024903f0770d0df)))) (_W 0x1082b0a1a0fcc101181f82b8477)) (_C 23 1 (_C 0 (-3) (_C 19 3 (_W 0x1e922cd1343bb77609a2bc4470d) (_J 29 (_J 29 (_W 4398176) (_C 3 0 (_W 0x115f2c3f0491c7109e98dc628a114b6e2dc979cd01a4fd228473213e480d0) (_W 0x45fcb19c8b628ea2088ce8e2beb8e1b9578f314711d8879e533871ec38))) (_C 3 0 (_W 0x6fc701c0881107ed0ffac2af4f43f0a4a70d) (_W 0x45fcb1bc8b628ea208867791c130b23163cc51c47621e348f3387023458)))) (_C 23 0 (_C 0 (-1) (_C 15 5 (_W 0x31010911fa16b01f8422087e115d28a1f8502a) (_J 29 (_J 29 (_W 4398176) (_C 3 0 (_W 0x2be3806190342f912418d485a5252b2d88250140625c780b0) (_W 0x45fcb1dc8b628ea2088ce8e2beb8e1b9578f314711d8879e533871ec38))) (_C 3 0 (_W 0xdf8e2a0c8510631c5f0c3e264448859f13e545320789543225d88070) (_W 0x45fcb1fc8b628ea208867791c130b23163cc51c47621e348f3387023458)))) (_C 12 0 (_C 24 0 (_W 0x10e1041c857da31a1c388c5444b00e75410b111629c5729784fee0fa38) (_C 19 5 (_W 0x9504044f1a0fcc101181f82b8477) (_J 29 (_J 29 (_W 4398176) (_C 3 0 (_W 0x223e58562241233871912a4104d20ad0e990c8470613cd84d0) (_W 0x117f2d318e1a86722d8a3a89220fe38be1c2c8bf8f314711d88713f387027058))) (_J 24 (_J 24 (_W 4357216) (_C 3 0 (_W 0x223e59562241233871912a41ba415a0c074cc8470613cd84d0) (_W 0x117f2db18e1a86722d8a3a892217dfc701c2c8bf8f314711d88713f387027058))) (_W 18182343))))) (_C 2 2 (_W 0x910bed1343bb45f134578de9ae) (_C 21 0 (_C 3 0 (_W 0x497cb13420470d42233a7451822028fe48a11cc9ef5920be38) (_W 0x22fe58d71d350ce45b1475124428c717d59518f314711d8879b53387022858)) (_W 0x12a191dc38c88484e467062050c84706690150d8370))))) (_C 12 0 (_C 24 0 (_W 0x4984d04b1c3908fb46349871189899604d1cb111629c5729784fee0fa38) (_C 19 3 (_W 0x9584043f1a0fcc101181f82b8477) (_J 24 (_J 24 (_W 4357216) (_C 3 0 (_W 0x92f96378ad08d1c44574d288a304528a4abd84704d38a11cc84f920be38) (_W 0x22fe5a691c6722d8a3a88222f238be4c2c8c58f314711d88713f387023458))) (_W 18149575)))) (_C 2 2 (_W 0x910aed1343bb45f134578de9ae) (_C 3 0 (_W 0x67c70e40a33871910a212519e25b0c8470664d4d8410) (_W 0x45fcb1dc8b628ea2088bc8e2f930b23163cc51c47621e348f3387023458)))))) (_C 21 0 (_C 3 0 (_W 0x15bf2c3b8e04ecb13a388e059b472ca39020fe747a54051b4711eda248f1c871c038) (_W 0x45fcb1ae38ae45b14751044674717db9578f314711d8879e533871ec38)) (_W 0x254321223871910909cd4e062050c847068350d8370))))))) (_C 3 0 (_W 0x67c70e4099871910a2125a4da25b0c847068350d8410) (_W 0x8bf9748b628ea2088bc8e2f930b23163cc51c47621e348f3387023458)))) (_W 0x4468b17e3922d8a39222445e4717c985918b1e628f4e9310f1a4799c39)) (_W 17690727)) (_J 40 (_C 14 0 (_C 2 2 (_W 0x2441a268d713457896be9ae) (_J 29 (_J 29 (_W 4398176) (_C 3 0 (_W 0x15bf2c09d96c0b368e594720454c715ddc7054051b4711ed9ce8f5c871c038) (_W 0x8bf9708b628ea20886f2616462c798a387ef238621e348f3387023458))) (_C 3 0 (_W 0xcf8e5c9871910a212515ca625b0c8470664d4d8410) (_W 0x8bf9748b628ea208867791c130b23163cc51c47621e348f3387023458)))) (_W 0x16a1c6d18ee231311ddb8b14e2b929417a4d24b1cf71)) (_W 140005)))))))) (_C 19 1 (_C 23 2 (_W 0x3aa386a1c12796438c88484476a1ecd196865524731c01a0d2a71c9b1) (_C 3 0 (_W 0x95f9624c769d14668a4b706e2dc92470fc36283f56065168cd29211e38) (_W 0x8bf9708b628ea20886f2616462c798a387ef238621e348f3387023458))) (_C 0 (-4) (_C 14 0 (_C 18 5 (_W 0xb40404040d604f08238482b8457cb) (_C 12 0 (_C 3 0 (_J 29 (_J 29 (_W 4398176) (_W 0x56fcb092389d1e8166d1cb28e40867771c150146d1c47b613dc871c038)) (_W 0x67c703409a871910a2119ca625b0c8470613cd8410)) (_W 0x17f1c4d68ee241111ddb8b14e20fd282f07e9639ee0d438)) (_C 10 0 (_C 3 0 (_W 0x2b402421010fc61a104f0d7) (_W 0x45fcb11c8b628ea20886f2616462c798a387ef238621e348f3387023458)) (_C 6 4 (_W 0x292389aa37e596e5b1cb4b487ae96c5b9dd06e3251e9091760a438) (_C 8 (-1) (_C 3 0 (_C 2 2 (_W 1128684582) (_W 0x1571c0ff964288564e722d4523b8b1498a8a110fc99c559e0ac38)) (_W 0x45fcb4f2387e45b1475104437930b23163cc51c47621e348f3387023458)) (_W 0x788b110ab111e26237b41117a1bd7a394ee0c838)))))) (_W 0x2cc121283024c884858484470e2050c83f88068349289b1)) (_C 24 0 (_C 6 4 (_C 12 0 (_W 0x17a0923b1bf2cb72d8e5a5a43d74b62dcee83709a1241f891760a438) (_C 2 2 (_W 0x7cc731a3b59f2c97338e4a4a43b40f178fb3b31c7b0651c552791cc88e9a4702) (_W 0x1ba090654ba28949487168bc41a0300a064d290924e09438))) (_C 14 0 (_C 8 (-1) (_C 3 0 (_C 10 0 (_C 23 1 (_C 2 2 (_W 0x2451b268d713457896be9ae) (_W 0xa88e4981af96a2a8447ba211dc780f2324640c85f7e27cd88570)) (_W 0x68c729fe5a831c3f0511dc6bf2551cc53f4511f530025c4b887163eb35194713c38)) (_C 23 1 (_C 19 3 (_W 0x1e8220d4d93457f609a2bc4470d) (_C 15 5 (_W 0x8520988120147b88262a2221f96848502a) (_J 24 (_J 24 (_W 4357216) (_C 2 2 (_W 0x244da9b268d7134578de9ae) (_W 0x1711c5b343f2c476eb63fc5a37d534548eed867be2acd50711638))) (_C 21 0 (_C 2 2 (_W 0x2455a9b268d7134578de9ae) (_W 0x89d961dc7ab7e588e059b472ca39021bca808298edb4711ed9ce8f5c871c038)) (_W 0x132afe3a12a649e90770a21aa06150fc333058130))))) (_W 0x346383e09fe5a831c3f0511dc6bf2551cc53f4511f530025c4b88710cf35194713c38))) (_W 0x45fcb11c8b628ea20886f2616462c798a387ef238621e348f3387023458)) (_C 16 4 (_W 0x126064dc8ef8e43499048477893a15d28990068350d8410) (_C 23 1 (_C 0 (-3) (_W 0xcb8e04bcb3c407a6d18c4b1dc4c5a58e52c752e3c3a0fc544715f29783f5b1cf71) (_C 19 3 (_W 0x94040608683f03f281f82b848467) (_C 18 5 (_W 0x12d20d1be1057090474b) (_J 29 (_J 29 (_W 4398176) (_C 3 0 (_W 0x15bf2c4e8f1b470fc0847651c810ceee382a021beda248f1c871c038) (_W 0x117f2ee28e1f9109f104437930b231638cef238621e348f3387023458))) (_W 0x2153883f888f13119d88341117a1bd7a394ee0c838))))) (_W 0x294020c9540130d6a090aac12d1204338b0068350d8410)))) (_W 0x9100d3011083bd4b488181921b32848851))) (_C 0 (-3) (_C 6 4 (_C 12 0 (_W 0x17a0923c1bf2cb72d8e5a5a43d74b62dcee83709a1241f891760a438) (_C 14 0 (_C 2 2 (_W 0x40814a64d08e129cb82e2020a04d2d4902) (_W 0xa523a0242a4490654b11090ba8ce050c88540a001e62403078350)) (_W 0x2a439491e0df965b96c72d2d21eba5b16e7741b84d0928f4848bb1))) (_C 14 0 (_C 18 5 (_W 0x12828d1be1057090474b) (_C 3 0 (_C 2 2 (_W 1111931942) (_W 0x7680ff960288564e722d4523b8b1498a8a110fc99ad59e0ac38)) (_W 0x45fcb13c8b628ea20886f2616462c798a387ef238621e348f3387023458))) (_W 0x9100e3011083bd4b488181921b32848851))) (_C 23 1 (_C 14 0 (_C 2 2 (_W 0x2441b668d713457896be9ae) (_J 29 (_J 29 (_W 4398176) (_C 3 0 (_W 0xadf9604ecb11c0b368e594720433bb8e0a80a368e23db39d1ca98edc871c038) (_W 0x45fcb13c8b628ea20886f2616462c798a387ef238621e348f3387023458))) (_J 24 (_J 24 (_W 4357216) (_C 3 0 (_W 0x8af960a124711c38c89d108fe13a664238336e25ccd84d0) (_W 0x45fcb15c8b628ea2088679d1c372af1c6b8ef14711d8879e533871ec38))) (_C 21 0 (_C 3 0 (_W 0x8af960e894248e23871913a211fc25ccc847066dd4d84d0) (_W 0x45fcb1ae38be45b1475104433ce8e1b9578f314711d8879e533871ec38)) (_W 0x12a5911c38c8848467c9062050c84706690150d8370))))) (_W 0x16a1eed18ee231311ddb8b14e2b929417a4d24b1cf71)) (_J 29 (_J 29 (_W 4398176) (_W 0x1931c248ef68c6b70e231314dc5b9248f3e9b14e2b93bc17a4d4ee11e38)) (_W 0x14b1c393da31a4c388c4c5131264e5258911629c57297a4d4ee0fa38)))))))))))))
private theorem cutF3x78x3 (ctx:List ℤ) (h:allSeen (ctxOf 0 ctx) cutF3x78x3F):False:=
 _goL 32 7 ctx cutF3x78x3F cutF3x78x3U 54 h (by decide +kernel)
theorem f3Rate78 {i b v k r e w g a z u n D m t xx0 yn H:ℤ}
 (ft:Frame 3 0 i b v k r e w g a z u n D)
 (ml: -i<=m) (tl: -i<=t) (rt:t+2*xx0=r) (xxH:0<=xx0)
 (yn₀:0<=yn) (yn₁:yn<=1) (factor:a+m=2*t+yn)
 (special:g=8->r=6->w=10->k=5->i=0->a=0->e=0->3<=m)
 (floor:m-(m-w)%2<=H)
 (fee:0<u->r+i<2*g->min (min (m+u-1) (m+g-(r+i)/2-1)) (2*r-e-a)<=H)
 (mid:Middle69 i v k r e w g a) (sp:2*w<=r+2*i\/w+e<=r+g+i) (va:v=1->a=1):
  0<=52*i-17*b-34*v+11*k+16*r-7*e-6*w-11*g+(g-g%16)+11*D+H:=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨sh,mth,msm,ma⟩:=mid
 norm_num at gd zd ord cs
 by_contra! bad
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·have c0:(0<=i):=by clear * - ii;omega
  have c1:(0<=(-1)*b+i):=by clear * - bi;omega
  have c2:(0<=b):=by clear * - bn;omega
  have c3:(0<=v):=by clear * - vn;omega
  have c4:(0<=(-1)*i+(-1)*v+1):=by clear * - iv;omega
  have c5:(0<=e):=by clear * - en;omega
  have c6:(0<=(-1)*e+1):=by clear * - eu;omega
  have c7:(0<=r+(-1)*e+(-2)*((r-e)/2)):=by clear * - er;omega
  have c8:(0<=(-1)*r+e+(2)*((r-e)/2)):=by clear * - er;omega
  have c9:(0<=r):=by clear * - rn;omega
  have c10:(0<=k+i):=by clear * - ki;omega
  have c11:(0<=(-4)*v+(3)*i+(-1)*b+(2)*k+(-1)*w):=by clear * - so;omega
  have c12:(0<=a):=by clear * - an;omega
  have c13:(0<=z):=by clear * - zn;omega
  have c14:(0<=g+(-8)*(g/8)):=by clear * - gd;omega
  have c15:(0<=(-1)*g+(8)*(g/8)):=by clear * - gd;omega
  have c16:(0<=z+(-8)*(z/8)):=by clear * - zd;omega
  have c17:(0<=(-1)*z+(8)*(z/8)):=by clear * - zd;omega
  have c18:(0<=u+(-1)*z+(-1)*k+r+(-1)*w):=by clear * - ord;omega
  have c19:(0<=(-1)*u+z+k+(-1)*r+w):=by clear * - ord;omega
  have c20:(0<=D+u+(-2)*(u/2)):=by clear * - lo;omega
  have c21:(0<=g):=by clear * - g0;omega
  have c22:(0<=(-1)*g):=by clear * - g0;omega
  have c23:(0<=(-1)*w+r+i):=by clear * - wi;omega
  have c24:((0<=w)\/(0<=w+k)):=by clear * - zero;omega
  have c25:(((0<=-2+v)\/(0<=(-1)*v))\/((0<=r+-2)/\((0<=(-1)*w)/\((0<=w)\/(0<=-1+w+k))))):=by clear * - z3;omega
  have c26:((0<=k+(-1)*r+w+D)\/(0<=(-1)*k+r+(-1)*w+D)):=by clear * - zl;omega
  have c27:((0<=(-1)*a+(-2)*g+(2)*w+k)\/(0<=(-1)*r+(2)*w+(2)*k)):=by clear * - sh;omega
  have c28:(0<=i+m):=by clear * - ml;omega
  have c29:(0<=i+t):=by clear * - tl;omega
  have c30:(0<=t+(2)*xx0+(-1)*r):=by clear * - rt;omega
  have c31:(0<=(-1)*t+(-2)*xx0+r):=by clear * - rt;omega
  have c32:(0<=xx0):=by clear * - xxH;omega
  have c33:(0<=yn):=by clear * - yn₀;omega
  have c34:(0<=(-1)*yn+1):=by clear * - yn₁;omega
  have c35:(0<=a+m+(-2)*t+(-1)*yn):=by clear * - factor;omega
  have c36:(0<=(-1)*a+(-1)*m+(2)*t+yn):=by clear * - factor;omega
  have c37:((((0<=-9+g)\/(0<=7+(-1)*g))\/(((0<=-7+r)\/(0<=5+(-1)*r))\/(((0<=-11+w)\/(0<=9+(-1)*w))\/(((0<=-6+k)\/(0<=4+(-1)*k))\/(((0<=-1+i)\/(0<=-1+(-1)*i))\/(((0<=-1+a)\/(0<=-1+(-1)*a))\/((0<=-1+e)\/(0<=-1+(-1)*e))))))))\/(0<=m+-3)):=by clear * - special;by_contra! hh;have h0:=special (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ;omega
  have c38:(0<=(-1)*w+(-2)*((m-w)/2)+H):=by clear * - floor;omega
  have c39:(((0<=(-1)*u)\/(0<=r+i+(-2)*g))\/((0<=(-1)*m+(-1)*u+1+H)\/((0<=(-1)*m+(-1)*g+((r+i)/2)+1+H)\/(0<=(-2)*r+e+a+H)))):=by clear * - fee;by_contra! hh;have h0:=fee (by omega) (by omega);omega
  have c40:(0<=g+(-16)*(g/16)):=by clear * - ;omega
  have c41:(0<=(-1)*g+(16)*(g/16)+8):=by clear * - gd;omega
  have c42:(0<=u+(-2)*(u/2)):=by clear * - ;omega
  have c43:(0<=(-1)*u+(2)*(u/2)+1):=by clear * - ;omega
  have c44:(0<=m+(-1)*w+(-2)*((m-w)/2)):=by clear * - ;omega
  have c45:(0<=(-1)*m+w+(2)*((m-w)/2)+1):=by clear * - ;omega
  have c46:(0<=r+i+(-2)*((r+i)/2)):=by clear * - ;omega
  have c47:(0<=(-1)*r+(-1)*i+(2)*((r+i)/2)+1):=by clear * - ;omega
  have c48:(0<=n+(-2)*(n/2)):=by clear * - ;omega
  have c49:(0<=(-1)*n+(2)*(n/2)+1):=by clear * - ;omega
  have c50:(0<=-1+(-52)*i+(17)*b+(34)*v+(-11)*k+(-16)*r+(7)*e+(6)*w+(11)*g+(-16)*(g/16)+(-11)*D+(-1)*H):=by clear * - bad;omega
  exact cutF3x78x0 [((m-w)/2),((r+i)/2),((r-e)/2),(g/16),(g/8),(n/2),(u/2),(z/8),D,H,a,b,e,g,i,k,m,n,r,t,u,v,w,xx0,yn,z] ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36,c37,c38,c39,c40,c41,c42,c43,c44,c45,c46,c47,c48,c49,c50⟩
 ·have c0:(0<=i):=by clear * - ii;omega
  have c1:(0<=(-1)*b+i):=by clear * - bi;omega
  have c2:(0<=b):=by clear * - bn;omega
  have c3:(0<=v):=by clear * - vn;omega
  have c4:(0<=(-1)*i+(-1)*v+1):=by clear * - iv;omega
  have c5:(0<=e):=by clear * - en;omega
  have c6:(0<=(-1)*e+1):=by clear * - eu;omega
  have c7:(0<=r+(-1)*e+(-2)*((r-e)/2)):=by clear * - er;omega
  have c8:(0<=(-1)*r+e+(2)*((r-e)/2)):=by clear * - er;omega
  have c9:(0<=r):=by clear * - rn;omega
  have c10:(0<=k+i):=by clear * - ki;omega
  have c11:(0<=(-4)*v+(3)*i+(-1)*b+(2)*k+(-1)*w):=by clear * - so;omega
  have c12:(0<=a):=by clear * - an;omega
  have c13:(0<=z):=by clear * - zn;omega
  have c14:(0<=g+(-8)*(g/8)):=by clear * - gd;omega
  have c15:(0<=(-1)*g+(8)*(g/8)):=by clear * - gd;omega
  have c16:(0<=z+(-8)*(z/8)):=by clear * - zd;omega
  have c17:(0<=(-1)*z+(8)*(z/8)):=by clear * - zd;omega
  have c18:(0<=u+(-1)*z+(-1)*k+r+(-1)*w):=by clear * - ord;omega
  have c19:(0<=(-1)*u+z+k+(-1)*r+w):=by clear * - ord;omega
  have c20:(0<=D+u+(-2)*(u/2)):=by clear * - lo;omega
  have c21:(0<=g+-4):=by clear * - ge;omega
  have c22:(0<=z):=by clear * - zz;omega
  have c23:(0<=(-1)*z):=by clear * - zz;omega
  have c24:(((0<=-2+v)\/(0<=(-1)*v))\/((0<=e+-1)/\(0<=(-1)*e+1))):=by clear * - ve;omega
  have c25:(0<=(-1)*g+r):=by clear * - far;omega
  have c26:((0<=(-2)*g+w+r)\/(0<=(-2)*g+i+r)):=by clear * - far;omega
  have c27:((0<=(-5)*g+(4)*r)\/(0<=(-2)*g+w+r)):=by clear * - far;omega
  have c28:((0<=(-1)*w+r+i)\/((0<=w+(-2)*g+(-1)*a+r)/\(0<=(-1)*w+(2)*g+a+(-1)*r))):=by clear * - far;omega
  have c29:(0<=(-1)*w+(2)*r+i):=by clear * - far;omega
  have c30:(((0<=-2+v)\/(0<=(-1)*v))\/((0<=a+-1)/\(0<=(-1)*a+1))):=by clear * - va;omega
  have c31:(0<=i+m):=by clear * - ml;omega
  have c32:(0<=i+t):=by clear * - tl;omega
  have c33:(0<=t+(2)*xx0+(-1)*r):=by clear * - rt;omega
  have c34:(0<=(-1)*t+(-2)*xx0+r):=by clear * - rt;omega
  have c35:(0<=xx0):=by clear * - xxH;omega
  have c36:(0<=yn):=by clear * - yn₀;omega
  have c37:(0<=(-1)*yn+1):=by clear * - yn₁;omega
  have c38:(0<=a+m+(-2)*t+(-1)*yn):=by clear * - factor;omega
  have c39:(0<=(-1)*a+(-1)*m+(2)*t+yn):=by clear * - factor;omega
  have c40:((((0<=-9+g)\/(0<=7+(-1)*g))\/(((0<=-7+r)\/(0<=5+(-1)*r))\/(((0<=-11+w)\/(0<=9+(-1)*w))\/(((0<=-6+k)\/(0<=4+(-1)*k))\/(((0<=-1+i)\/(0<=-1+(-1)*i))\/(((0<=-1+a)\/(0<=-1+(-1)*a))\/((0<=-1+e)\/(0<=-1+(-1)*e))))))))\/(0<=m+-3)):=by clear * - special;by_contra! hh;have h0:=special (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ;omega
  have c41:(0<=(-1)*w+(-2)*((m-w)/2)+H):=by clear * - floor;omega
  have c42:(((0<=(-1)*u)\/(0<=r+i+(-2)*g))\/((0<=(-1)*m+(-1)*u+1+H)\/((0<=(-1)*m+(-1)*g+((r+i)/2)+1+H)\/(0<=(-2)*r+e+a+H)))):=by clear * - fee;by_contra! hh;have h0:=fee (by omega) (by omega);omega
  have c43:(0<=g+(-16)*(g/16)):=by clear * - ;omega
  have c44:(0<=(-1)*g+(16)*(g/16)+8):=by clear * - gd;omega
  have c45:(0<=u+(-2)*(u/2)):=by clear * - ;omega
  have c46:(0<=(-1)*u+(2)*(u/2)+1):=by clear * - ;omega
  have c47:(0<=m+(-1)*w+(-2)*((m-w)/2)):=by clear * - ;omega
  have c48:(0<=(-1)*m+w+(2)*((m-w)/2)+1):=by clear * - ;omega
  have c49:(0<=r+i+(-2)*((r+i)/2)):=by clear * - ;omega
  have c50:(0<=(-1)*r+(-1)*i+(2)*((r+i)/2)+1):=by clear * - ;omega
  have c51:(0<=n+(-2)*(n/2)):=by clear * - ;omega
  have c52:(0<=(-1)*n+(2)*(n/2)+1):=by clear * - ;omega
  have c53:(0<=-1+(-52)*i+(17)*b+(34)*v+(-11)*k+(-16)*r+(7)*e+(6)*w+(11)*g+(-16)*(g/16)+(-11)*D+(-1)*H):=by clear * - bad;omega
  exact cutF3x78x1 [((m-w)/2),((r+i)/2),((r-e)/2),(g/16),(g/8),(n/2),(u/2),(z/8),D,H,a,b,e,g,i,k,m,n,r,t,u,v,w,xx0,yn,z] ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36,c37,c38,c39,c40,c41,c42,c43,c44,c45,c46,c47,c48,c49,c50,c51,c52,c53⟩
 ·have c0:(0<=i):=by clear * - ii;omega
  have c1:(0<=(-1)*b+i):=by clear * - bi;omega
  have c2:(0<=b):=by clear * - bn;omega
  have c3:(0<=v):=by clear * - vn;omega
  have c4:(0<=(-1)*i+(-1)*v+1):=by clear * - iv;omega
  have c5:(0<=e):=by clear * - en;omega
  have c6:(0<=(-1)*e+1):=by clear * - eu;omega
  have c7:(0<=r+(-1)*e+(-2)*((r-e)/2)):=by clear * - er;omega
  have c8:(0<=(-1)*r+e+(2)*((r-e)/2)):=by clear * - er;omega
  have c9:(0<=r):=by clear * - rn;omega
  have c10:(0<=k+i):=by clear * - ki;omega
  have c11:(0<=(-4)*v+(3)*i+(-1)*b+(2)*k+(-1)*w):=by clear * - so;omega
  have c12:(0<=a):=by clear * - an;omega
  have c13:(0<=z):=by clear * - zn;omega
  have c14:(0<=g+(-8)*(g/8)):=by clear * - gd;omega
  have c15:(0<=(-1)*g+(8)*(g/8)):=by clear * - gd;omega
  have c16:(0<=z+(-8)*(z/8)):=by clear * - zd;omega
  have c17:(0<=(-1)*z+(8)*(z/8)):=by clear * - zd;omega
  have c18:(0<=u+(-1)*z+(-1)*k+r+(-1)*w):=by clear * - ord;omega
  have c19:(0<=(-1)*u+z+k+(-1)*r+w):=by clear * - ord;omega
  have c20:(0<=D+u+(-2)*(u/2)):=by clear * - lo;omega
  have c21:(0<=g+-4):=by clear * - ge;omega
  have c22:(0<=z):=by clear * - zz;omega
  have c23:(0<=(-1)*z):=by clear * - zz;omega
  have c24:(((0<=-2+v)\/(0<=(-1)*v))\/((0<=e+-1)/\(0<=(-1)*e+1))):=by clear * - ve;omega
  have c25:(0<=k+(-1)*r+w):=by clear * - near;omega
  have c26:(0<=(-1)*k+r+(-1)*w):=by clear * - near;omega
  have c27:(0<=(-1)*g+D+r+i):=by clear * - near;omega
  have c28:(((0<=-2+v)\/(0<=(-1)*v))\/(0<=r+-2)):=by clear * - near;omega
  have c29:(0<=u):=by clear * - near;omega
  have c30:(0<=(-1)*u):=by clear * - near;omega
  have c31:(0<=-1+n):=by clear * - near;omega
  have c32:((0<=(-1)*a+(-2)*g+w+r+n)\/(0<=(-2)*g+r+i+(2)*n)):=by clear * - near;omega
  have c33:(0<=i+m):=by clear * - ml;omega
  have c34:(0<=i+t):=by clear * - tl;omega
  have c35:(0<=t+(2)*xx0+(-1)*r):=by clear * - rt;omega
  have c36:(0<=(-1)*t+(-2)*xx0+r):=by clear * - rt;omega
  have c37:(0<=xx0):=by clear * - xxH;omega
  have c38:(0<=yn):=by clear * - yn₀;omega
  have c39:(0<=(-1)*yn+1):=by clear * - yn₁;omega
  have c40:(0<=a+m+(-2)*t+(-1)*yn):=by clear * - factor;omega
  have c41:(0<=(-1)*a+(-1)*m+(2)*t+yn):=by clear * - factor;omega
  have c42:((((0<=-9+g)\/(0<=7+(-1)*g))\/(((0<=-7+r)\/(0<=5+(-1)*r))\/(((0<=-11+w)\/(0<=9+(-1)*w))\/(((0<=-6+k)\/(0<=4+(-1)*k))\/(((0<=-1+i)\/(0<=-1+(-1)*i))\/(((0<=-1+a)\/(0<=-1+(-1)*a))\/((0<=-1+e)\/(0<=-1+(-1)*e))))))))\/(0<=m+-3)):=by clear * - special;by_contra! hh;have h0:=special (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ;omega
  have c43:(0<=(-1)*w+(-2)*((m-w)/2)+H):=by clear * - floor;omega
  have c44:(((0<=(-1)*u)\/(0<=r+i+(-2)*g))\/((0<=(-1)*m+(-1)*u+1+H)\/((0<=(-1)*m+(-1)*g+((r+i)/2)+1+H)\/(0<=(-2)*r+e+a+H)))):=by clear * - fee;by_contra! hh;have h0:=fee (by omega) (by omega);omega
  have c45:(0<=g+(-16)*(g/16)):=by clear * - ;omega
  have c46:(0<=(-1)*g+(16)*(g/16)+8):=by clear * - gd;omega
  have c47:(0<=u+(-2)*(u/2)):=by clear * - ;omega
  have c48:(0<=(-1)*u+(2)*(u/2)+1):=by clear * - ;omega
  have c49:(0<=m+(-1)*w+(-2)*((m-w)/2)):=by clear * - ;omega
  have c50:(0<=(-1)*m+w+(2)*((m-w)/2)+1):=by clear * - ;omega
  have c51:(0<=r+i+(-2)*((r+i)/2)):=by clear * - ;omega
  have c52:(0<=(-1)*r+(-1)*i+(2)*((r+i)/2)+1):=by clear * - ;omega
  have c53:(0<=n+(-2)*(n/2)):=by clear * - ;omega
  have c54:(0<=(-1)*n+(2)*(n/2)+1):=by clear * - ;omega
  have c55:(0<=-1+(-52)*i+(17)*b+(34)*v+(-11)*k+(-16)*r+(7)*e+(6)*w+(11)*g+(-16)*(g/16)+(-11)*D+(-1)*H):=by clear * - bad;omega
  exact cutF3x78x2 [((m-w)/2),((r+i)/2),((r-e)/2),(g/16),(g/8),(n/2),(u/2),(z/8),D,H,a,b,e,g,i,k,m,n,r,t,u,v,w,xx0,yn,z] ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36,c37,c38,c39,c40,c41,c42,c43,c44,c45,c46,c47,c48,c49,c50,c51,c52,c53,c54,c55⟩
 ·have c0:(0<=i):=by clear * - ii;omega
  have c1:(0<=(-1)*b+i):=by clear * - bi;omega
  have c2:(0<=b):=by clear * - bn;omega
  have c3:(0<=v):=by clear * - vn;omega
  have c4:(0<=(-1)*i+(-1)*v+1):=by clear * - iv;omega
  have c5:(0<=e):=by clear * - en;omega
  have c6:(0<=(-1)*e+1):=by clear * - eu;omega
  have c7:(0<=r+(-1)*e+(-2)*((r-e)/2)):=by clear * - er;omega
  have c8:(0<=(-1)*r+e+(2)*((r-e)/2)):=by clear * - er;omega
  have c9:(0<=r):=by clear * - rn;omega
  have c10:(0<=k+i):=by clear * - ki;omega
  have c11:(0<=(-4)*v+(3)*i+(-1)*b+(2)*k+(-1)*w):=by clear * - so;omega
  have c12:(0<=a):=by clear * - an;omega
  have c13:(0<=z):=by clear * - zn;omega
  have c14:(0<=g+(-8)*(g/8)):=by clear * - gd;omega
  have c15:(0<=(-1)*g+(8)*(g/8)):=by clear * - gd;omega
  have c16:(0<=z+(-8)*(z/8)):=by clear * - zd;omega
  have c17:(0<=(-1)*z+(8)*(z/8)):=by clear * - zd;omega
  have c18:(0<=u+(-1)*z+(-1)*k+r+(-1)*w):=by clear * - ord;omega
  have c19:(0<=(-1)*u+z+k+(-1)*r+w):=by clear * - ord;omega
  have c20:(0<=D+u+(-2)*(u/2)):=by clear * - lo;omega
  have c21:(0<=g+-4):=by clear * - ge;omega
  have c22:(0<=z):=by clear * - zz;omega
  have c23:(0<=(-1)*z):=by clear * - zz;omega
  have c24:(((0<=-2+v)\/(0<=(-1)*v))\/((0<=e+-1)/\(0<=(-1)*e+1))):=by clear * - ve;omega
  have c25:(0<=w+(-2)*g+(-1)*a+r):=by clear * - high;omega
  have c26:(0<=(-1)*w+(2)*g+a+(-1)*r):=by clear * - high;omega
  have c27:(0<=(-1)*w+(2)*r+i+(-4)*v):=by clear * - high;omega
  have c28:(0<=(-5)*w+(4)*g+(4)*r+(-2)*e+(5)*i+2):=by clear * - high;omega
  have c29:(((0<=-2+v)\/(0<=(-1)*v))\/((0<=a+-1)/\(0<=(-1)*a+1))):=by clear * - high;omega
  have c30:((0<=(-2)*w+r+(2)*i)\/(0<=(-1)*w+(-1)*e+r+g+i)):=by clear * - sp;omega
  have c31:(0<=i+m):=by clear * - ml;omega
  have c32:(0<=i+t):=by clear * - tl;omega
  have c33:(0<=t+(2)*xx0+(-1)*r):=by clear * - rt;omega
  have c34:(0<=(-1)*t+(-2)*xx0+r):=by clear * - rt;omega
  have c35:(0<=xx0):=by clear * - xxH;omega
  have c36:(0<=yn):=by clear * - yn₀;omega
  have c37:(0<=(-1)*yn+1):=by clear * - yn₁;omega
  have c38:(0<=a+m+(-2)*t+(-1)*yn):=by clear * - factor;omega
  have c39:(0<=(-1)*a+(-1)*m+(2)*t+yn):=by clear * - factor;omega
  have c40:((((0<=-9+g)\/(0<=7+(-1)*g))\/(((0<=-7+r)\/(0<=5+(-1)*r))\/(((0<=-11+w)\/(0<=9+(-1)*w))\/(((0<=-6+k)\/(0<=4+(-1)*k))\/(((0<=-1+i)\/(0<=-1+(-1)*i))\/(((0<=-1+a)\/(0<=-1+(-1)*a))\/((0<=-1+e)\/(0<=-1+(-1)*e))))))))\/(0<=m+-3)):=by clear * - special;by_contra! hh;have h0:=special (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ;omega
  have c41:(0<=(-1)*w+(-2)*((m-w)/2)+H):=by clear * - floor;omega
  have c42:(((0<=(-1)*u)\/(0<=r+i+(-2)*g))\/((0<=(-1)*m+(-1)*u+1+H)\/((0<=(-1)*m+(-1)*g+((r+i)/2)+1+H)\/(0<=(-2)*r+e+a+H)))):=by clear * - fee;by_contra! hh;have h0:=fee (by omega) (by omega);omega
  have c43:(0<=g+(-16)*(g/16)):=by clear * - ;omega
  have c44:(0<=(-1)*g+(16)*(g/16)+8):=by clear * - gd;omega
  have c45:(0<=u+(-2)*(u/2)):=by clear * - ;omega
  have c46:(0<=(-1)*u+(2)*(u/2)+1):=by clear * - ;omega
  have c47:(0<=m+(-1)*w+(-2)*((m-w)/2)):=by clear * - ;omega
  have c48:(0<=(-1)*m+w+(2)*((m-w)/2)+1):=by clear * - ;omega
  have c49:(0<=r+i+(-2)*((r+i)/2)):=by clear * - ;omega
  have c50:(0<=(-1)*r+(-1)*i+(2)*((r+i)/2)+1):=by clear * - ;omega
  have c51:(0<=n+(-2)*(n/2)):=by clear * - ;omega
  have c52:(0<=(-1)*n+(2)*(n/2)+1):=by clear * - ;omega
  have c53:(0<=-1+(-52)*i+(17)*b+(34)*v+(-11)*k+(-16)*r+(7)*e+(6)*w+(11)*g+(-16)*(g/16)+(-11)*D+(-1)*H):=by clear * - bad;omega
  exact cutF3x78x3 [((m-w)/2),((r+i)/2),((r-e)/2),(g/16),(g/8),(n/2),(u/2),(z/8),D,H,a,b,e,g,i,k,m,n,r,t,u,v,w,xx0,yn,z] ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36,c37,c38,c39,c40,c41,c42,c43,c44,c45,c46,c47,c48,c49,c50,c51,c52,c53⟩
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsF3PayNon73
