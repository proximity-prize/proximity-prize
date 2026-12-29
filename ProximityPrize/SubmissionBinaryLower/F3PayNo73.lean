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
 (q0:0 <= i)
 (q2:0 <= b)
 (q4:0 <= 1-i-v)
 (q6:0 <= 1-e)
 (q7:0 <= r)
 (q8:0 <= k+i)
 (q9:0 <= 2*k-w-4*v+3*i-b)
 (q10:0 <= a)
 (q19:u <= z+k-r+w/\z+k-r+w <= u)
 (q20:0 <= D+remU)
 (q22:0 <= 1-remU)
 (q24:0 <= 8-remG)
 (q26:g <= 0/\0 <= g)
 (q27:0 <= r+i-w)
 (q28:0 <= w\/0 <= k+w)
 (q29:0 <= -v\/0 <= r-2)
 (q31:0 <= -v\/0 <= w\/0 <= k+w-1)
 (q32:0 <= D+k-r+w\/0 <= D-k+r-w)
 (q33:0 <= D+u-z-a-2*g+w+r+e+1)
 (q34:0 <= -1-(92000*i-108053*v+30000*k+59300*r-29300*e-3400*w-55225*g+30000*D+2000*(g-remG)))
 (extra35:0 <= (-2)-(r-e)\/0 <= (r-e)-(0))
 (extra36:0 <= (0)-(remG)\/0 <= (remG)-(8))
 (extra37:0 <= (-16)-(g-remG)\/0 <= (g-remG)-(0))
 (extra38:0 <= (0)-(r-e)\/0 <= (r-e)-(2)):False:=by
 exact ugQ.peelFalse
  (jYH i b v k r e w g a z u n D m t xx0 yn remG remU)
  jNI
  (pC 22101 7 0x210423349515b127611e5ba8b5aa03fc3124796e238b749515b12761a05191e388420008cb4cf0b2531247800210423345676146a2b6a80ff1c4c50494c491e28042000cc9420e7614715b04880df2c4c07646c2570b158ec89661ec8d4ec00065338912d04f42785a8ec8d84ae162b1d912cc3d91a9d867000329225a09e84f0b5387646c2570b158ec89661ec8d4ec21000334b41c44f42785aa278a32104a6168)
  ⟨⟨⟨⟨q0,⟨q2,q4⟩⟩,⟨q6,⟨q7,q8⟩⟩⟩,⟨⟨q9,⟨q10,q19⟩⟩,⟨q20,⟨q22,q24⟩⟩⟩⟩,⟨⟨⟨q26,⟨q27,q28⟩⟩,⟨q29,⟨q31,q32⟩⟩⟩,⟨⟨q33,⟨q34,extra35⟩⟩,⟨extra36,⟨extra37,extra38⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 125000000 in
private theorem uDxs {i b v k r e w g a z u n D m t xx0 yn remG remU:ℤ}
 (q0:0 <= i)
 (q2:0 <= b)
 (q4:0 <= 1-i-v)
 (q6:0 <= 1-e)
 (q9:0 <= 2*k-w-4*v+3*i-b)
 (q10:0 <= a)
 (q19:u <= z+k-r+w/\z+k-r+w <= u)
 (q20:0 <= D+remU)
 (q22:0 <= 1-remU)
 (q24:0 <= 8-remG)
 (q26:0 <= g-8)
 (q29:0 <= r-g)
 (q30:0 <= w+r-2*g\/0 <= r+i-2*g)
 (q35:0 <= D+u-z-a-2*g+w+r+e+1)
 (q36:0 <= -1-(92000*i-108053*v+30000*k+59300*r-29300*e-3400*w-55225*g+30000*D+2000*(g-remG))):False:=by
 exact ugQ.peelFalse
  (jYH i b v k r e w g a z u n D m t xx0 yn remG remU)
  jNJ
  (pC 20804 2 0x250c73d0009822088d12c8529c65824406fdc4ca232c73d12cd8530008822345bb0b8)
  ⟨⟨⟨q0,⟨q2,q4⟩⟩,⟨⟨q6,q9⟩,⟨q10,q19⟩⟩⟩,⟨⟨⟨q20,q22⟩,⟨q24,q26⟩⟩,⟨⟨q29,q30⟩,⟨q35,q36⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 125000000 in
private theorem uDxt {i b v k r e w g a z u n D m t xx0 yn remG remU:ℤ}
 (q0:0 <= i)
 (q1:0 <= i-b)
 (q2:0 <= b)
 (q3:0 <= v)
 (q4:0 <= 1-i-v)
 (q6:0 <= 1-e)
 (q7:0 <= r)
 (q9:0 <= 2*k-w-4*v+3*i-b)
 (q10:0 <= a)
 (q11:0 <= z)
 (q12:0 <= m+i)
 (q13:0 <= t+i)
 (q14:0 <= xx0)
 (q15:0 <= yn)
 (q16:0 <= 1-yn)
 (q17:r <= t+2*xx0/\t+2*xx0 <= r)
 (q18:a+m <= 2*t+yn/\2*t+yn <= a+m)
 (q19:u <= z+k-r+w/\z+k-r+w <= u)
 (q24:0 <= 8-remG)
 (q26:0 <= g-8)
 (q27:z <= 0/\0 <= z)
 (q29:k <= r-w/\r-w <= k)
 (q33:u <= 0/\0 <= u)
 (q34:0 <= -v\/0 <= r-2)
 (q35:0 <= D+u-z-a-2*g+w+r+e+1)
 (q36:0 <= -1-(92000*i-108053*v+30000*k+59300*r-29300*e-3400*w-55225*g+30000*D+2000*(g-remG)))
 (extra38:0 <= (0)-(r-e)\/0 <= (r-e)-(2))
 (extra39:0 <= (-2)-(m-w)\/0 <= (m-w)-(0))
 (extra40:0 <= (0)-(xx0)\/0 <= (xx0)-(1))
 (extra41:0 <= (-4)-(m-w)\/0 <= (m-w)-(-2))
 (extra42:0 <= (0)-(m)\/0 <= (m)-(1))
 (extra43:0 <= (-2)-(r-e)\/0 <= (r-e)-(0))
 (extra44:0 <= (0)-(t)\/0 <= (t)-(1))
 (extra45:0 <= (0)-(m-w)\/0 <= (m-w)-(2))
 (extra46:0 <= (0)-(w)\/0 <= (w)-(1))
 (extra47:0 <= (0)-(i)\/0 <= (i)-(1))
 (extra48:0 <= (0)-(2*k-w)\/0 <= (2*k-w)-(1))
 (extra49:0 <= (-1)-(k-w)\/0 <= (k-w)-(0))
 (extra50:0 <= (0)-(v)\/0 <= (v)-(1))
 (uiW:0 <= (2)-(r-e)\/0 <= (r-e)-(4)):False:=by
 exact ugQ.peelBPEFalse
  (jYH i b v k r e w g a z u n D m t xx0 yn remG remU)
  jNK 0x84c0c4a080e00463c181434000224300c220016183a0c0e0c2a401a20211842102e343c082e3420000e184424290c2b24120c23102a381f100c080600003840401c0808201080013c3824221c26282c80000404140a30304424 0xa0590350000000010089c27
  (pC 18278 8 0x10cb36450903902563ce21e7cace254223a449dc35c4c023a43b0e0508a0751a710af2ca32c3c49c46d090390271e275e81fc338998da00972082371a55b86b47c9a59c4ca92081c811b8d2989cfa3e4c26ce264030c3205a12a86586a21565b3ccb0ea191d906f8cca80ec3c6315d12c5030e943281d221fe21529e34cb0eba2284641be31080f75b0b9cb04e2b2e0d06f118b85884814b68620c3c346231f85063542550cb0d4802215294d79961d7021a2d508a0d50f757dc41be310bcacb0e40111fc2be84e2018ae896280b50cdf47faaa89499654670ab880223f857cf0188481684ac4955514db34cb0f8824814f63228482d00e6104feb2e045d0e8316e80507c62101ec38f7d6ddc72c209e565c1a0de2316e1b34)
  ⟨⟨⟨⟨⟨q0,q1⟩,⟨q2,⟨q3,q4⟩⟩⟩,⟨⟨q6,q7⟩,⟨q9,⟨q10,q11⟩⟩⟩⟩,⟨⟨⟨q12,q13⟩,⟨q14,⟨q15,q16⟩⟩⟩,⟨⟨q17,q18⟩,⟨q19,⟨q24,q26⟩⟩⟩⟩⟩,⟨⟨⟨⟨q27,q29⟩,⟨q33,⟨q34,q35⟩⟩⟩,⟨⟨q36,extra38⟩,⟨extra39,⟨extra40,extra41⟩⟩⟩⟩,⟨⟨⟨extra42,extra43⟩,⟨extra44,⟨extra45,extra46⟩⟩⟩,⟨⟨extra47,extra48⟩,⟨extra49,⟨extra50,uiW⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 125000000 in
private theorem uDxu {i b v k r e w g a z u n D m t xx0 yn remG remU:ℤ}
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
 (q14:0 <= xx0)
 (q15:0 <= yn)
 (q16:0 <= 1-yn)
 (q17:r <= t+2*xx0/\t+2*xx0 <= r)
 (q18:a+m <= 2*t+yn/\2*t+yn <= a+m)
 (q19:u <= z+k-r+w/\z+k-r+w <= u)
 (q20:0 <= D+remU)
 (q22:0 <= 1-remU)
 (q23:0 <= remG)
 (q24:0 <= 8-remG)
 (q25:0 <= 7-g\/0 <= g-9\/0 <= 5-r\/0 <= r-7\/0 <= 9-w\/0 <= w-11\/0 <= 4-k\/0 <= k-6\/0 <= i-1\/0 <= -i-1\/0 <= a-1\/0 <= -a-1\/0 <= e-1\/0 <= -e-1\/0 <= m-3)
 (q26:0 <= g-8)
 (q27:z <= 0/\0 <= z)
 (q28:0 <= -v\/0 <= e-1)
 (q29:w <= 2*g+a-r/\2*g+a-r <= w)
 (q30:0 <= 2*r+i-4*v-w)
 (q31:0 <= 4*g+4*r-2*e+5*i+2-5*w)
 (q32:0 <= -v\/0 <= a-1)
 (q35:0 <= -1-(92000*i-108053*v+30000*k+59300*r-29300*e-3400*w-55225*g+30000*D+2000*(g-remG)))
 (extra36:0 <= (0)-(g-remG)\/0 <= (g-remG)-(16))
 (extra37:0 <= (0)-(r-k)\/0 <= (r-k)-(1))
 (extra39:0 <= (-1)-(D)\/0 <= (D)-(0))
 (extra40:0 <= (0)-(v)\/0 <= (v)-(1))
 (extra44:0 <= (1)-(t)\/0 <= (t)-(2))
 (extra45:0 <= (8)-(u-remU)\/0 <= (u-remU)-(10))
 (extra49:0 <= (-6)-(m-w)\/0 <= (m-w)-(-4))
 (extra50:0 <= (1)-(xx0)\/0 <= (xx0)-(2))
 (uiW:0 <= (-2)-(m-w)\/0 <= (m-w)-(0))
 (ukR:0 <= (0)-(xx0)\/0 <= (xx0)-(1))
 (extra54:0 <= (0)-(a)\/0 <= (a)-(1))
 (extra55:0 <= (4)-(r-e)\/0 <= (r-e)-(6))
 (extra56:0 <= (0)-(2*k-w)\/0 <= (2*k-w)-(1))
 (extra57:0 <= (0)-(i)\/0 <= (i)-(1))
 (extra59:0 <= (0)-(e)\/0 <= (e)-(1))
 (uig:0 <= (-1)-(r-k)\/0 <= (r-k)-(0))
 (extra63:0 <= (-1)-(2*k-w)\/0 <= (2*k-w)-(0))
 (extra65:0 <= (-2)-(D+u-g)\/0 <= (D+u-g)-(-1))
 (extra66:0 <= (-1)-(D+u-g)\/0 <= (D+u-g)-(0))
 (extra67:0 <= (0)-(D+u-g)\/0 <= (D+u-g)-(1))
 (extra68:0 <= (1)-(r-k)\/0 <= (r-k)-(2))
 (uj4:0 <= (1)-(D+u-g)\/0 <= (D+u-g)-(2))
 (extra72:0 <= (-2)-(r-g)\/0 <= (r-g)-(-1))
 (extra73:0 <= (10)-(r-e)\/0 <= (r-e)-(12))
 (extra74:0 <= (0)-(remG)\/0 <= (remG)-(8))
 (extra75:0 <= (30)-(u-remU)\/0 <= (u-remU)-(32))
 (extra76:0 <= (16)-(g-remG)\/0 <= (g-remG)-(32))
 (extra77:0 <= (8)-(r-e)\/0 <= (r-e)-(10))
 (extra78:0 <= (14)-(r-e)\/0 <= (r-e)-(16))
 (extra79:0 <= (9)-(D+u-g)\/0 <= (D+u-g)-(10))
 (extra80:0 <= (32)-(g-remG)\/0 <= (g-remG)-(48))
 (extra81:0 <= (24)-(r-e)\/0 <= (r-e)-(26))
 (extra82:0 <= (5)-(D+u-g)\/0 <= (D+u-g)-(6)):False:=by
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
 (special:g=8 -> r=6 -> w=10 -> k=5 -> i=0 -> a=0 -> e=0 -> 3<=m)
 (par:(m-w)%2=0) (pay:z+a+2*g-w-r-e-1<=D+u) :
 0<=92000*i-108053*v+30000*k+59300*r-29300*e-3400*w-55225*g+30000*D+2000*(g-g%16):=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 norm_num at gd zd ord cs
 by_contra! bd73
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 .refine uDxr (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  .clear * - ii; omega
  .clear * - bn; omega
  .clear * - iv; omega
  .clear * - eu; omega
  .clear * - rn; omega
  .clear * - ki; omega
  .clear * - so; omega
  .clear * - an; omega
  .clear * - ord; omega
  .clear * - lo; omega
  .clear * - ; omega
  .clear * - gd; omega
  .clear * - g0; omega
  .clear * - wi; omega
  .clear * - zero; omega
  .clear * - z3 vn iv ii; omega
  .clear * - z3 vn iv ii; omega
  .clear * - zl; omega
  .clear * - pay; omega
  .clear * - bd73; omega
  .clear * - er gd zd par; omega
  .clear * - er gd zd par; omega
  .clear * - er gd zd par; omega
  .clear * - er gd zd par; omega
 .refine uDxs (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  .clear * - ii; omega
  .clear * - bn; omega
  .clear * - iv; omega
  .clear * - eu; omega
  .clear * - so; omega
  .clear * - an; omega
  .clear * - ord; omega
  .clear * - lo; omega
  .clear * - ; omega
  .clear * - gd; omega
  .clear * - ge gd; omega
  .clear * - far; omega
  .clear * - far; omega
  .clear * - pay; omega
  .clear * - bd73; omega
 .refine uDxt (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  .clear * - ii; omega
  .clear * - bi; omega
  .clear * - bn; omega
  .clear * - vn; omega
  .clear * - iv; omega
  .clear * - eu; omega
  .clear * - rn; omega
  .clear * - so; omega
  .clear * - an; omega
  .clear * - zn; omega
  .clear * - ml; omega
  .clear * - tl; omega
  .clear * - xx; omega
  .clear * - yn₀; omega
  .clear * - yn₁; omega
  .clear * - rt; omega
  .clear * - factor; omega
  .clear * - ord; omega
  .clear * - gd; omega
  .clear * - ge gd; omega
  .clear * - zz; omega
  .clear * - near; omega
  .clear * - near; omega
  .clear * - near iv ii; omega
  .clear * - pay; omega
  .clear * - bd73; omega
  .clear * - er gd zd par; omega
  .clear * - er gd zd par; omega
  .clear * - er gd zd par; omega
  .clear * - er gd zd par; omega
  .clear * - er gd zd par; omega
  .clear * - er gd zd par; omega
  .clear * - er gd zd par; omega
  .clear * - er gd zd par; omega
  .clear * - er gd zd par; omega
  .clear * - er gd zd par; omega
  .clear * - er gd zd par; omega
  .clear * - er gd zd par; omega
  .clear * - er gd zd par; omega
  .clear * - er gd zd par; omega
 .refine uDxu (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
  .clear * - xx; omega
  .clear * - yn₀; omega
  .clear * - yn₁; omega
  .clear * - rt; omega
  .clear * - factor; omega
  .clear * - ord; omega
  .clear * - lo; omega
  .clear * - ; omega
  .clear * - gd; omega
  .clear * - gd; omega
  .clear * - special; by_contra! nope; have lim:=special (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega); omega
  .clear * - ge gd; omega
  .clear * - zz; omega
  .clear * - ve iv ii; omega
  .clear * - high; omega
  .clear * - high; omega
  .clear * - high; omega
  .clear * - high iv ii; omega
  .clear * - bd73; omega
  .clear * - er gd zd par; omega
  .clear * - er gd zd par; omega
  .clear * - er gd zd par; omega
  .clear * - er gd zd par; omega
  .clear * - er gd zd par; omega
  .clear * - er gd zd par; omega
  .clear * - er gd zd par; omega
  .clear * - er gd zd par; omega
  .clear * - er gd zd par; omega
  .clear * - er gd zd par; omega
  .clear * - er gd zd par; omega
  .clear * - er gd zd par; omega
  .clear * - er gd zd par; omega
  .clear * - er gd zd par; omega
  .clear * - er gd zd par; omega
  .clear * - er gd zd par; omega
  .clear * - er gd zd par; omega
  .clear * - er gd zd par; omega
  .clear * - er gd zd par; omega
  .clear * - er gd zd par; omega
  .clear * - er gd zd par; omega
  .clear * - er gd zd par; omega
  .clear * - er gd zd par; omega
  .clear * - er gd zd par; omega
  .clear * - er gd zd par; omega
  .clear * - er gd zd par; omega
  .clear * - er gd zd par; omega
  .clear * - er gd zd par; omega
  .clear * - er gd zd par; omega
  .clear * - er gd zd par; omega
  .clear * - er gd zd par; omega
  .clear * - er gd zd par; omega
  .clear * - er gd zd par; omega
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsF3PayNo73
section ProofsF3PayNon73
set_option maxHeartbeats 18500000
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
open ProximityPrize.SubmissionBinaryLower.ugQ
set_option maxRecDepth 22000
set_option maxHeartbeats 125000000 in
private theorem uDxv {i b v k r e w g a z u n D m t xx0 yn remG remU H oddM:ℤ}
 (q0:0 <= i)
 (q2:0 <= b)
 (q4:0 <= 1-i-v)
 (q6:0 <= 1-e)
 (q7:0 <= r)
 (q8:0 <= k+i)
 (q9:0 <= 2*k-w-4*v+3*i-b)
 (q12:0 <= m+i)
 (q20:0 <= D+remU)
 (q22:0 <= 1-remU)
 (q24:0 <= 8-remG)
 (q26:g <= 0/\0 <= g)
 (q27:0 <= r+i-w)
 (q28:0 <= w\/0 <= k+w)
 (q29:0 <= -v\/0 <= r-2)
 (q30:0 <= -v\/0 <= -w)
 (q32:0 <= D+k-r+w\/0 <= D-k+r-w)
 (q34:0 <= 1-oddM)
 (q35:0 <= H-m+oddM)
 (q37:0 <= -1-(159500*i-154033*v+45750*k+77950*r-32200*e-31350*w-45750*g+45750*D+4250*(g-remG)+3600*H))
 (extra38:0 <= (-2)-(r-e)\/0 <= (r-e)-(0))
 (extra39:0 <= (0)-(remG)\/0 <= (remG)-(8))
 (extra40:0 <= (-2)-(m-w-oddM)\/0 <= (m-w-oddM)-(0))
 (extra41:0 <= (-16)-(g-remG)\/0 <= (g-remG)-(0))
 (extra42:0 <= (0)-(r-e)\/0 <= (r-e)-(2)):False:=by
 exact ugQ.peelFalse
  (jYG i b v k r e w g a z u n D m t xx0 yn remG remU H oddM)
  jNM
  (pC 22101 7 0x92588238001082119a9169e728a8eb2e1aac246f86248e2e0471703ae3712b858a875c4bb0f70003299adb4e51a9d64816827293c2d220034f3946a759ac329205a09cb4f0b619adb4e51a9d6000ca4816827293c2d220034f3946a759ac329205a09cb4f0b63553948800d3ce5151d667946470e0212d3c2d220034f39493153107591c661462784233393c2bc75c6e2570b150eb89761ee21000331b69ca353acb41c04e52785a440069e728d4eb3588c2d07013969e16ca9c80a32104a6168)
  ⟨⟨⟨⟨q0,⟨q2,q4⟩⟩,⟨q6,⟨q7,q8⟩⟩⟩,⟨⟨q9,⟨q12,q20⟩⟩,⟨q22,⟨q24,q26⟩⟩⟩⟩,⟨⟨⟨q27,⟨q28,q29⟩⟩,⟨q30,⟨q32,q34⟩⟩⟩,⟨⟨q35,⟨q37,extra38⟩⟩,⟨⟨extra39,extra40⟩,⟨extra41,extra42⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 125000000 in
private theorem uDxw {i b v k r e w g a z u n D m t xx0 yn remG remU H oddM:ℤ}
 (q0:0 <= i)
 (q2:0 <= b)
 (q4:0 <= 1-i-v)
 (q6:0 <= 1-e)
 (q9:0 <= 2*k-w-4*v+3*i-b)
 (q11:0 <= z)
 (q12:0 <= m+i)
 (q19:u <= z+k-r+w/\z+k-r+w <= u)
 (q20:0 <= D+remU)
 (q22:0 <= 1-remU)
 (q24:0 <= 8-remG)
 (q26:0 <= g-8)
 (q29:0 <= r-g)
 (q32:0 <= r+i-w\/0 <= w+r-2*g-a)
 (q34:0 <= 2*r+i-w)
 (q36:0 <= 1-oddM)
 (q37:0 <= H-m+oddM)
 (q38:0 <= -u\/0 <= r+i-2*g\/0 <= H-m-u+1\/0 <= 2*H-2*m-2*g+r+i+2\/0 <= H-2*r+e+a)
 (q39:0 <= -1-(159500*i-154033*v+45750*k+77950*r-32200*e-31350*w-45750*g+45750*D+4250*(g-remG)+3600*H))
 (extra40:0 <= (-2)-(r-k)\/0 <= (r-k)-(-1))
 (extra42:0 <= (6)-(r-e)\/0 <= (r-e)-(8)):False:=by
 exact ugQ.peelFalse
  (jYG i b v k r e w g a z u n D m t xx0 yn remG remU H oddM)
  jNN
  (pC 22101 7 0xeb230003390d28e719262a62042084646a585a3c0069a709262a620eb230cd28c4208464725856800698eb232719262a6207310821310a36a585001a628c943b2719262a620ce1cc42625853aca32306a61689a2000d31251d623067042042190a3e714928a8c40a33d261e2a3c0069a709262a620eb244ce28c420846472585895124a3ac460000840843228f34c9c124a2a31028cf49d848de7e2e2)
  ⟨⟨⟨⟨q0,q2⟩,⟨q4,⟨q6,q9⟩⟩⟩,⟨⟨q11,q12⟩,⟨q19,⟨q20,q22⟩⟩⟩⟩,⟨⟨⟨q24,q26⟩,⟨q29,⟨q32,q34⟩⟩⟩,⟨⟨q36,⟨q37,q38⟩⟩,⟨q39,⟨extra40,extra42⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 125000000 in
private theorem uDxx {i b v k r e w g a z u n D m t xx0 yn remG remU H oddM:ℤ}
 (q0:0 <= i)
 (q2:0 <= b)
 (q4:0 <= 1-i-v)
 (q6:0 <= 1-e)
 (q7:0 <= r)
 (q9:0 <= 2*k-w-4*v+3*i-b)
 (q11:0 <= z)
 (q12:0 <= m+i)
 (q19:u <= z+k-r+w/\z+k-r+w <= u)
 (q24:0 <= 8-remG)
 (q26:0 <= g-8)
 (q27:z <= 0/\0 <= z)
 (q28:0 <= -v\/0 <= e-1)
 (q29:k <= r-w/\r-w <= k)
 (q30:0 <= r+i+D-g)
 (q34:0 <= -v\/0 <= r-2)
 (q36:0 <= 1-oddM)
 (q37:0 <= H-m+oddM)
 (q39:0 <= -1-(159500*i-154033*v+45750*k+77950*r-32200*e-31350*w-45750*g+45750*D+4250*(g-remG)+3600*H))
 (extra40:0 <= (-2)-(r-e)\/0 <= (r-e)-(0))
 (extra41:0 <= (-2)-(m-w-oddM)\/0 <= (m-w-oddM)-(0))
 (extra42:0 <= (-1)-(2*k-w)\/0 <= (2*k-w)-(0))
 (extra43:0 <= (-1)-(D+u-g)\/0 <= (D+u-g)-(0))
 (extra45:0 <= (0)-(r-e)\/0 <= (r-e)-(2))
 (extra46:0 <= (-1)-(k-w)\/0 <= (k-w)-(0))
 (extra47:0 <= (0)-(H)\/0 <= (H)-(1))
 (uiW:0 <= (0)-(w)\/0 <= (w)-(1)):False:=by
 exact ugQ.peelFalse
  (jYG i b v k r e w g a z u n D m t xx0 yn remG remU H oddM)
  jNO
  (pC 22101 7 0x1b45192e3684202cf3149d4c72ab2f7766f84cf28a4750ac12e000c70da0db108a4987d2794526c4750ac12e000c70d40db108b4987c8a325c4c08400195b49c6293a98e5a65919dbe4b1481a85180e210423291b38c527531ccbd5323e00e5e4d04796e238b71d427842000ca46b1cab256da4e314966d4bcb233a3123c08d8003b8ab1263689c5148b309e5a4e1346fa3283ba38f28c931e021015b49c6293a98e508e453ae976fddd8eea6e165206a09e1080e32ce3149d446b1c51b2d8210f1658928c931d69013c21015a79c6293a98e61642363fb7c9aa828c841278599e)
  ⟨⟨⟨⟨q0,⟨q2,q4⟩⟩,⟨q6,⟨q7,q9⟩⟩⟩,⟨⟨q11,⟨q12,q19⟩⟩,⟨⟨q24,q26⟩,⟨q27,q28⟩⟩⟩⟩,⟨⟨⟨q29,⟨q30,q34⟩⟩,⟨⟨q36,q37⟩,⟨q39,extra40⟩⟩⟩,⟨⟨extra41,⟨extra42,extra43⟩⟩,⟨⟨extra45,extra46⟩,⟨extra47,uiW⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 125000000 in
private theorem uDxy {i b v k r e w g a z u n D m t xx0 yn remG remU H oddM:ℤ}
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
 (q12:0 <= m+i)
 (q13:0 <= t+i)
 (q15:0 <= yn)
 (q16:0 <= 1-yn)
 (q17:r <= t+2*xx0/\t+2*xx0 <= r)
 (q18:a+m <= 2*t+yn/\2*t+yn <= a+m)
 (q19:u <= z+k-r+w/\z+k-r+w <= u)
 (q20:0 <= D+remU)
 (q22:0 <= 1-remU)
 (q23:0 <= remG)
 (q24:0 <= 8-remG)
 (q25:0 <= 7-g\/0 <= g-9\/0 <= 5-r\/0 <= r-7\/0 <= 9-w\/0 <= w-11\/0 <= 4-k\/0 <= k-6\/0 <= i-1\/0 <= -i-1\/0 <= a-1\/0 <= -a-1\/0 <= e-1\/0 <= -e-1\/0 <= m-3)
 (q26:0 <= g-8)
 (q27:z <= 0/\0 <= z)
 (q28:0 <= -v\/0 <= e-1)
 (q29:w <= 2*g+a-r/\2*g+a-r <= w)
 (q30:0 <= 2*r+i-4*v-w)
 (q31:0 <= 4*g+4*r-2*e+5*i+2-5*w)
 (q32:0 <= -v\/0 <= a-1)
 (q33:0 <= -v\/0 <= 1-a)
 (q34:0 <= oddM)
 (q35:0 <= 1-oddM)
 (q36:0 <= H-m+oddM)
 (q37:0 <= -u\/0 <= r+i-2*g\/0 <= H-m-u+1\/0 <= 2*H-2*m-2*g+r+i+2\/0 <= H-2*r+e+a)
 (q38:0 <= -1-(159500*i-154033*v+45750*k+77950*r-32200*e-31350*w-45750*g+45750*D+4250*(g-remG)+3600*H))
 (extra39:0 <= (0)-(g-remG)\/0 <= (g-remG)-(16))
 (extra40:0 <= (-2)-(r-g)\/0 <= (r-g)-(-1))
 (extra41:0 <= (-1)-(D)\/0 <= (D)-(0))
 (extra42:0 <= (-1)-(D+u-g)\/0 <= (D+u-g)-(0))
 (extra43:0 <= (0)-(e)\/0 <= (e)-(1))
 (extra44:0 <= (2)-(xx0)\/0 <= (xx0)-(3))
 (extra45:0 <= (8)-(u-remU)\/0 <= (u-remU)-(10))
 (extra46:0 <= (0)-(i)\/0 <= (i)-(1))
 (extra47:0 <= (0)-(a)\/0 <= (a)-(1))
 (extra48:0 <= (0)-(t)\/0 <= (t)-(1))
 (extra49:0 <= (0)-(r-k)\/0 <= (r-k)-(1))
 (extra50:0 <= (0)-(2*k-w)\/0 <= (2*k-w)-(1))
 (uiW:0 <= (4)-(r-e)\/0 <= (r-e)-(6))
 (ukR:0 <= (-1)-(r-k)\/0 <= (r-k)-(0))
 (uey:0 <= (0)-(v)\/0 <= (v)-(1))
 (extra54:0 <= (0)-(yn)\/0 <= (yn)-(1))
 (extra55:0 <= (0)-(D+u-g)\/0 <= (D+u-g)-(1))
 (extra56:0 <= (-2)-(k-g)\/0 <= (k-g)-(-1))
 (extra57:0 <= (-2)-(r-k)\/0 <= (r-k)-(-1))
 (extra58:0 <= (-1)-(m)\/0 <= (m)-(0))
 (extra59:0 <= (1)-(D+u-g)\/0 <= (D+u-g)-(2))
 (uig:0 <= (1)-(t)\/0 <= (t)-(2))
 (extra61:0 <= (1)-(xx0)\/0 <= (xx0)-(2))
 (extra62:0 <= (-1)-(k-g)\/0 <= (k-g)-(0))
 (extra63:0 <= (3)-(xx0)\/0 <= (xx0)-(4))
 (extra65:0 <= (8)-(r-e)\/0 <= (r-e)-(10))
 (extra66:0 <= (16)-(g-remG)\/0 <= (g-remG)-(32))
 (extra67:0 <= (0)-(remG)\/0 <= (remG)-(8))
 (extra68:0 <= (14)-(r-e)\/0 <= (r-e)-(16))
 (extra69:0 <= (1)-(w-g)\/0 <= (w-g)-(2))
 (uj4:0 <= (1)-(r-k)\/0 <= (r-k)-(2))
 (uju:0 <= (-1)-(2*k-w)\/0 <= (2*k-w)-(0))
 (extra72:0 <= (3)-(H)\/0 <= (H)-(4))
 (extra73:0 <= (0)-(m)\/0 <= (m)-(1))
 (extra74:0 <= (1)-(2*k-w)\/0 <= (2*k-w)-(2))
 (extra75:0 <= (1)-(a)\/0 <= (a)-(2))
 (extra77:0 <= (-6)-(m-w-oddM)\/0 <= (m-w-oddM)-(-4))
 (extra78:0 <= (10)-(r-e)\/0 <= (r-e)-(12))
 (extra79:0 <= (30)-(u-remU)\/0 <= (u-remU)-(32))
 (extra80:0 <= (26)-(r-e)\/0 <= (r-e)-(28))
 (extra81:0 <= (32)-(g-remG)\/0 <= (g-remG)-(48))
 (extra82:0 <= (24)-(r-e)\/0 <= (r-e)-(26))
 (extra83:0 <= (9)-(D+u-g)\/0 <= (D+u-g)-(10))
 (extra84:0 <= (30)-(r-e)\/0 <= (r-e)-(32))
 (extra85:0 <= (48)-(g-remG)\/0 <= (g-remG)-(64))
 (extra86:0 <= (17)-(D+u-g)\/0 <= (D+u-g)-(18))
 (extra87:0 <= (46)-(r-e)\/0 <= (r-e)-(48))
 (extra88:0 <= (64)-(g-remG)\/0 <= (g-remG)-(80))
 (extra89:0 <= (2)-(2*k-w)\/0 <= (2*k-w)-(3))
 (extra90:0 <= (5)-(xx0)\/0 <= (xx0)-(6))
 (extra91:0 <= (13)-(xx0)\/0 <= (xx0)-(14))
 (extra92:0 <= (4)-(2*k-w)\/0 <= (2*k-w)-(5))
 (extra93:0 <= (-7)-(k-g)\/0 <= (k-g)-(-6))
 (extra94:0 <= (2)-(D+u-g)\/0 <= (D+u-g)-(3))
 (extra95:0 <= (5)-(D+u-g)\/0 <= (D+u-g)-(6))
 (extra96:0 <= (8)-(xx0)\/0 <= (xx0)-(9))
 (extra97:0 <= (-2)-(m-w-oddM)\/0 <= (m-w-oddM)-(0))
 (extra98:0 <= (0)-(xx0)\/0 <= (xx0)-(1)):False:=by
 exact ugQ.peelBPEFalse
  (jYG i b v k r e w g a z u n D m t xx0 yn remG remU H oddM)
  jNP 0x185c18211834286e381e143028661c6e806d083a80248028806c107e44261078806b806a8069806880678066341e8065800580648063381d284c4c868018806280618060805f805e805d805c3870002a0c68805b805a805980588057805680551032805480538052203a805180500c743c76804f804e804d804c804b804a242f80490016003480480c8480228047188080468045106a8044804380428014801b80418040803f80200c823c72803e1c662032803d803c801c803b803a8039803820338016800980370c0e80018036803580348033101d803280318030140a802f802e2820802d381c28520c21802c1c7a80111c33802b802a80291436800f1832105a34888027800b38581033103480128026104880250404080e401a8003802300140c5c8021801f0808801e182a0806801d800e0c2a48241836801a8019800d3c50102a4446201e800640182412302280178015304a8013083080100c600838342a00362056346c80040c20800c341f8008800018332038447c2821202a005434140c5a242e800a1c2c08624c428007144e08342010000080021c464428140c 0x62d88310000071eca27907f000000001a15a413000000001c38b42b030665034610883508852711ca18905f00000a19d2182011000000000a0688390000110a4e23940d000000000a278831000000000c1a0055000000000202800f000012095429a42f00000218c000903500000000062d9822000000000431800900000303c82d9c34000000000000883500000000063490610000060d0403803508852711ca27905f000000000e23901e00000000062e88630000040d00009437000000002214a05700000201c20280090000020d42028c0f000000000000880f0988720958119837000008044e23940d00000316cc2e80370281a417cc1a0037000000002214a03900000000081a0c5b0100e015481a9c3400000711c8249834000000000e23982b000012095429a413088520005a0a9c4700000000062da822000000000a15905f0000110a50089c47000010065e28b81d000000000202880f000000001209a0110682b310e214940d00000000062d8863000000000615906100001310e214b0230000031748309c34000012096214b02300000000062d98210000110a600db859000000000a27803700000503481a00010000040d06110405000000002214a011000000001433a42f0988710a5825940d00000000101c9c2d000000002621b04b00000711ca05905f0000000010159c2d00000317482d9c34000000002621b02300000000062d88350000110a600cb85900000201c20280550281a417cc1a00550000060cca068c21000000000c1a0037000000001825c82300000201c202800f000000001a0a9c470988720958118835000000001433a43004069310e412b023000000000a18905f000000001a0acc43000000005a0aa4130000120958119c2d000000000a27905f0000000004038055000000000000983705045310e214b04b00000000081a0c22098872095811940d00001310e214940d000010065c2cb420000000000a05905f0904ac12d4299c2d00000000062d985d000000000a06903400000000101a3420000000002214c01b00000000081a9c34000000001429a42f0000000002028003000000002412b0230000000010089c2d000000000a06905f0000000002028c0f0682b310e412b0230000000022149c470000000004038405000000001a0aa41300000000200cb859098872096214b023000000002621c42900001310e412b023
  (pS 33 (pC 22289 1 0x150bb2e0cb98e8fbfa703a3605227ce79bf4b) (pS 33 (pC 22289 1 0x51f747a703a378242e2a09ad498987) (pS 33 (pS 35 (pS 36 (pS 37 (pS 38 (pC 5905 1 0x2771b5ef645453d55cd058987) (pS 21 (pC 4433 1 0x160ab85) (pS 21 (pC 12625 1 0x7af7512985) (pS 21 (pC 5910 3 0xdd7d79c8df3f0b669e8808d29638a7130ef1e1e454539ccc1d87a5bad2faf231a8845b34f5615014d0bd7044c3bc78791514e7330761e950) (pS 21 (pC 4449 1 0xdaf224985) (pS 21 (pC 5649 1 0x314bb236787) (pS 21 (pC 22374 9 0xa8c2930bbb92fa75e4623a58b669e897b1a52c794e261ef5461498591864efa75e46a2116d33a50cee5f36393130f7b740b7d7cfd02e34d806532d4d9f721dee6898bb8e1442cf0b4a44542011fcc24f2e4cb4a01d221ee44c3e6143277d26ce474a9de96cb7b5a3a12baf44c3e4d0d83e5dd66d245b968a54589c29a3fb6c5c889a5f49b231d2a48b63582937adc8987354ae459b2116d330510a2c4ee7c3bacc5e235b1c6cd90c068a126629a713a87552edb1782837edd3d8094de16b6e8a048eb9220e02cda4c99362627aeaa13edb1772a48b4be8b6cb4b399b6443c63b249a6c99c0f44c3d2a0025b4b43ca3a12623948987a9a5cecdbfd0931a866e52261dc13185354aea424d9998b13b9f0eeb3166b6a2cb51424c9a8ec4f32c3b8ac5e060dac5f08090de14d6c91e56436c3deb96a837ee7b60c86b0b5aa4e) (pS 21 (pC 22374 6 0x1ba05beab4b81a6e54c83de827263706df27e7713898b510b3c2d2d4aeaf28e72a5d844cd9126406e55e3fd44f2d442cf0b4a8237a60f94747350ec5c9e741bc45899d3bad996039ab99913e73cdfa5e601f407895cecc3bf484980b44c3d4) (pS 21 (pC 14182 7 0x4025a2305ca84aeb1298987d8c2930a2275f91f2b21b61ef54100969ac172a12bac4a6261f630a4c29a9d7e47cac86d87bd505526a452c03095d414a261eb54d815db571a126414a261d41dd4bd5c24cc3b4e2718aaa5db716e825d663f5347598afa6725a1382829c4c3e8c0e04025a6b05ca84aeb1298987a8c2930a6a75f91f2b21b61ef5415491ca5c6848ca6a5130f385526a452c03095d4d4a261eb54d815db571a1264d4a261d41dd4bd5c24cc3b4e2718aaa5db716e825d663f534759d565a1232099d130fa3030) (pC 18278 15 0xd180051b7dd3d16e5a2962da7139a6549f678b510b3c2d29dd6ccb01cd3d3cce89f39e6fd2f354614985c036236c3dea8a84e44f587cb34dc3a92c4e06c3bacc5b6b82336ff4f7439cb33ea2eb608eedf92e098c2a92bdec24d99a0e589dcf877598b550a2677b45093392589dcf877598bc0c04d2a9d974df0a4b2848c91672c694e261c4d2a9b1631938525942464e58d29c4c3e12360feb219e1ef7202f7324f853b28fc2e123cac66d87bdc2e5aa93be5af665cc67a69b9089f39e6fd2f34e22c2570aab7407c2d9a792faaf6f54ded6ccc4c3a8859e169686c1f2eeb36922dcb452a2c4e14d1fdb62d442cf0b4a84eeb66580e6ae6644f9cf37e9799b5b3124c2e01b11b61ef5454a095c2aa102903b0131d4d639cb3775b4e273f0b53edb173bf1b282996039a6279a513e73cdfa5ee102c17c08ca1d87d8c2930a41836236c3dea8c2930a41836236c3de054acc59424d99a10589dcf877598b20e8b31654509326a3b13ccb0ee2b17827306d62f840486f0a0a3dadee0242b6d2b3177ae5aa82310520777ba9ac73966eeb69c4e7e16a7db62e44c586df1b2829977b9a79ad13e73cdfa5eed8a9012b8555bb61f85b34f25f55edea9bdad998987510b3c2d2d0e86c3e5dd66d245b968a56589c29a3fb6c5a8859e169509df2d7b32ec3cd5cce89f39e6fd2f32a)))))))))) (pC 14182 20 0x56768b6cb614072c4ee7c3bacc5888f7bdc282d3304e2773e087598b5257bdc2ea683162773e1dd662f145ef68b0a826ccb0ef3bec4c5e071bda47c30a43961ca7130fbde012f715e429cb12538987bd71542899dec7615c82c4ee7c3bacc5ce22c2570aaa2382e8f596b764d8108987110eea6e61686ec4e5ce28f6dc5ba21d663f1292ba985d4ca589dcf877598bc5165a8b0a826ec4f32c3baac5e070dad9c665a124db0e538987c4565bc85618a7130f7ae2a504ae15508160ba3d65add93604a261c143ba9b985a1bb139738a3db716e887598fc40a3dfa6725b0ac3e4e27d0d825d662ee107d29b53c8504ce589e658ded316c15202570aa941dd865bc8561da7138c5552edb8b7412eb31eaa2382e8f596b764d810898788c9d24a0996ca849374576274e60478cc5e2154900a5c68493682944c3a83ba94585619a7138c5552edb8b7412eb31f81c2ac4afe8a916725b0ac494e261d550705d1eb2d6ec9b021130e6b686c94b61413a2332c6fb996262f11a8f7e99c96c2b0f9389f436097598bb86b6e94da9e4282682c4f32c6f698b6141bf73dd0bd65add93604a261eb2ac52ec8ccf0ea9b5e44930aab0f35596f2140744c3aaeaf75114c2aab04ae1555a)) (pC 14182 8 0x314448596db22add981a331b13130f8a2242cb6d915e4282d35a6261efbbcca746c44c2402517dc9378f89510b3c2d2f16550eeb3ed64f3456a513ea9223dc7a96487598fcd8b606c92c6a4b2b766a2d130f8a55aa928f6455bb30193426261ca3456f296c86126024b1393447f678b02e3b2487fb9188e96ca0bd8d0919ad7a261e3bed28e1cf71fd6633c3f6e953606cc6b766a21130f8ad58a9b036635047424c944c3b8)) (pC 22294 8 0x2b3b45b6ea5a12ba82c4f522ba8c5888f6eb5212bac384e27a9067518b51c6ea5b721232828ec4e5ce28f6dcfb19d463dc287b8fae819684e09f271384d07f518b1737199684e098a7130e1b25f27ea5adde09ca7130ff834437707199684e0a0a7130ff3d71725f07ea5adde09ca7130fe2e2a85132ea5a3a1232e51627a915d462e75a)) (pS 33 (pS 35 (pS 51 (pC 14455 20 0x9a6cb238691a4a067cb6514d936a5130f3be5af608bdc54533a130ebd3bade16d36590a0d37326aa179be134a262d380b7d3d238655a7681974c029b26d4a275ea725c7b1722fb65b0db5b839c54534a130ea0e13bad996039a7a799c89e85e6fd2ddb08c40f85548422c22b852a46f5399b720f1cfa6f6204c0d87708b13e301a94356ff3015ceb5244fdc2c47ecdaa439679f053b8dc06a32c0735734113d0bcdfa5a6236474dc33ac53a6076292a261dcb6ce53a0e948b0ac5806c436c3af2a152822b852ac5b387b2924a674c029e6ad28987f180c1543d91514dd5084c518b489d74c170b59d53ccf2b388784ca898b849115c7e6123a6e18ec21f20308987ed7cfd6d934f271bd38f4746116158bc6030550f6454537542131462d22771b80c170b25cd5cd044f42f37e96993ae982e17aab99a1e310f0995131708b054808ae14a91bd4e66dc83c73e9bd88130361dc22c4f8c06a50d5bfcec35ceb5244fdc2c47ecdaa439679f053b8dc06a32ec3cd5cd044f42f37e9698552215b091d370e5610f494480c9b5289879142ee3f3091d37170e7b14f4580ec3c8891e6123a6e1cac21f2051a44c3b12c15237a9ccdb9078e7d37b102606c3b845899dd6e564171528870f053b8dc06ae995d55cd0544e91d08f21c5a615488a84047f3091d3a51d843e4069130e556a5120614a91b23a6e1bc8a74c0ec40a2a261dcb795d8da0e988b0ac4553badbc8a8a739981d872ae57ba88530a55608ae14a91e28dc3e9302b475244c3a3d870fa4da98ea089873880) (pS 21 (pC 4433 1 0x160ab85) (pS 21 (pC 12625 1 0x7af7512985) (pS 21 (pC 5990 4 0x1879aafc598e99130e27d79c8df3eae592c302e3b5b13130ea216785a4d2faf231a886d55a670202962261d442cf0b4a84a) (pS 21 (pC 14183 7 0x2b112123ca09b1504d6a4c4c38a5b2509795646b81014acb13fc587f658b510b3c2a90572d9091e49645df47452261d89cb795d8decc74c8b0a7495898171d92f847db217655ed6bcc4c3c77daf231d8576c4d0bb8fd62edc643fa34a2c2c321623a591e6f645df474522c2b12c396f2bb1a823a6458538) (pS 21 (pC 5905 1 0x11ec52f49a65d80a6b548987) (pS 21 (pC 18535 10 0x403d5d2d0f293601d4a2c2e29a90d2e76005edb2cd044c38897aba5a729360e251614d4e35990956933f513a548a3cdbdc50ee598f620ac93e1493926d8729a261f14d486d15c84aa25a4a689875e5c5a01f1ad2e776d96672261d0b01f38bf73dd0e6b0a6a71fa4255a4cfd44e95228f36f7143b9663d89b58be10121bc29a8f6abdc048536d2598b5e5c5a58a0dfb9ed8321ac2ab2a0be5fb76ff5032b7f64d298b0a296dfb58c8670a2f922c6894f9d9a11614e85f249a06517fb4d422c28be49344a68a9a745856017c927198ca699161570c16b17e65b187f0e159123894919ecc75044c39d62fcc0ffced16d99c82a2725c379662dc13185c5f981ff459bbb37513dc50ee59c13c3f8563cc1693a202b24f8d09d275464e544c385649f1a13a49ce09ca689875a8411892602334b359d316150b31717ee7be04670f8542cc5fb58d3b28fc288c49344a4727b585c403eed88b0a60b4a823124ef466966b3a62c2b62c09f4ebc8df3eae592c302e20194b1c944c3a8859e1549a5f4eb18d4436aad33812959130ea21678552505e4a) (pS 21 (pC 14182 3 0xc74caeaf8b3322748e8fed317bb032b10f4204fa273587c4a8859e1694a) (pS 21 (pC 18535 8 0x2342599592ccdb3951392e1bcb316296c979d8b0c080a5258bfc587f6713d9858e14e9442cf0aa494225eae57f576368845851138ae8c1c3359418144951392e1bcb3162345ac991686ea2782787f7b8a1dcb3cf600ac8b1f1a2ba49ce0a0a68987c51121b456612ce5344c3af452d31216e2495fd00f46f7365a1cf33e07262d76d6271302e3bed7cfab2edc4abdad4944c3c77da51a0e7b8feb30cf0eed89a1771fac5db8a43fa34a2c2c321623a59163bd1900d6b4a2c29894715984b294d130ebc62221ddef0cc384d13b83f439b7b8a0fe558f6c625a5872d6394e5504a8b0a052c4bf0abc4beb576d59811a8294585c7492826d3c2dc84d21a0aba89c90c11e198b68e436ac57d33983105344c3ba3534759d570014898768603872d2394e5534a8b0a052c4bf0abc2f92296819fef33422c28be492bfd9169b81a37c65418b0ab8e5cafe8cba3534e8b0b8bf303ffa6f41337768ea27b8a1dcb382787f0ac7ad44396a5ca4727b585c403ccd48b0ab09c4beb576d59811a9a94585c7492827e34869a8ea272430478662da390dab1540e0c394d130ee8d4d1d6755c0052261da309a8e5f19d5da0a89e9147733c5b4759d5707148987684e6030) (pS 21 (pC 5990 5 0x2a86c399f1663a72c4e4b86f598b46c85db1761cd7627cc5efd921d0c489f4ebc8df3eae592c302e20194b1c98987510b3c2d2697d3ac63510d0d87f586699c094b5130ea216785a542f4a) (pS 21 (pC 4433 1 0x80ab85) (pS 21 (pS 44 (pC 18295 11 0x8386f57c5994b139f63382c1684b33e2ccdb3962725c37acc5829c663212ad267ec4e95228f6dee2877598f6211892719936c314d1614c4838ae425512ce5389875e5c5a31050eef642559ad0d389c9aea976dee2821d663db3439ccdb483ec7439e33e82efc58ee6fc912a93e3d4b689a07635aa6a2e606e14e671285aa93e3d22681f93b9766b2a2e3f0ce3f1274e5a472c9edf8f4e20194b16945853120e2b33b6c314e261d7815dbfd0ccc6f4c0624271392e07f598b6c0576ff43340fc66232713b79823d662e116bc59417c356ff331013ceb5489fb8588fd9b548759e7e4f698aae94344d3b7508d4811fc1fcdc4c0b8ecc417db217655f4769af3130f89c88a3bed6120d0e71502d6f5b1130eed89a166362edc49510fdad29458586f16505f0eeb3141e744a27ee1623f66d521d679ec4b4a9e2ca0be1ab7f998de9e75aa44fdc2c47ecdaa43acf3db1ba0b27b4c5574a1a269dbaa50ba047f9ae08c61446249a252393dac2e201f76c22c2981890691fa984b314e261d796816133133874c589c970deb316ed846207c2aa421882d0decc99c3a82c4e4b86f598b6c4e4a) (pC 18551 8 0xb9da2db592ccc544e4b86f2cc5e87399b6905f15265a1cf19ba8a89d42e3f9b62c4aa4f8f489808278a932ad669463fa7644c5f8b2f86adfe67dac809e75aa2279b548779c388f2ac7b702c26b2670e98a89c970de598b4e82f9b6ca0d119c541c64d4944c38a233c16e0128db0e90aba88dd4344dd4233860a707f36311bd0466dfe8e6a1fcc9ca81b0ee116253be6db28948856c303fc541c64da944c3857f303fe0be04660761d222151281684b32b259f0e544e4b86f2cc58a5b2509796c58604052b2a2ff161fcce27b3098e14e94426785524a0538ae8c1c3359418144951392e1bcb3160bd24a09ac991688ea2782787f7b8a1dcb3cf600ac8b1f1a2ba49ce0a0a68987c50521b4566b9620a689875e8a620538ae8c1c335941809a92a2725c379662c17a4941359322a6a209e1fd3bea27b8a1dcb31ec0159123e34574939c1414d130f8a0a4368acd72c414d130ebd140a95aca0d9998a89c970de598b20fa494135935769a8921823d3bea262c2b052125662a459ce0a4a6898768604e300ac93e14939c1314d130f8a0a4368acc259ca689875e5c5a)) (pS 21 (pC 4433 1 0xa0ab85) (pS 21 (pC 14183 8 0x56224246cd04d8acd694c4c38572d9091b3251ae04032962d3130ea2167855272db394fb31d2a2c29d2562605c768f08fb642ecabdad7989878efb5b318ec2bb62685dc7eb176e321fd1a516161844bd5b672c9ed2edc40329a3116158961cb6ce53411d2a2c29c6012f715a17afc676d289875e5427e2cc74a589c970deb31605be80f95edd3635c0ed6acc4c3a8859e154b760513c0db41366d264919c4e3fe94bb4fe2c88f198fbed83e5e336a210cd33029139539bd062d69442cf0aa4a094ed84620f855484) (pC 18551 11 0x255d3b7fa39a867bab202f0a21fc2a2c4c46776ff4333d4180c9a42689c9703f9662d57511ba8689ba990b860a79b1894a08edb3d2cca544e4b86f2cc58953dce9b015d8dad1d49130fbb0289e06da09b4aa631a4c963344e3fe94b9a7f164478663d44267855272dd02f738122269da072628a68bf66f6538fc4a884cf0aa4e0a84cf4ce1d3151392e1bcb3169c94ed846207c2aa4208d09664f4b336ce544e4b86f2cc5816fa7a23edd3689177d1d6ac8987beef329d113364491ac0a2271879dc3b16a2133c2a9282508f48b1a2535ace45853d28e2b35cb0c5344c3af3108f48b1a253e20a08b0b83ad17fb20cf0ebc7b6aedab25302350524585c5167a690d04dd44e48608f0cc588f54490dab15f4ce70545344c3ba3508f544acc57d339c1494d130ed0c070a4acf5059a698a89c970de598b11e91232597c7a8d294d591617075a2ff6419e1d791bd5ca30e39f867a89666a81b0ee116253bc597c3bacfb69b2c85079a6ac89e6d521cb3e70e23c431edd93b9aaebc345621d3b754977408ff37c57bf0eeb3d41e69a8227ee1623f66d521cb3cf6e704a3db576d5a0c08d4d4916171d24a099e9a434d47513921823c331623d512436ac5503c1494d130ee8d423d512b31540f0505344c3b461351ca7a6757682a27a451dccf1623d512b3aac65c82261da13980c04a9ee74df09167382829a261d509b4aa63190981c4951395387f2cc589a55362c63270a49ce0a8a68987c03621b61d7951c80bdcc93e14eca1f853dc0117b8ad0bd66e2489875e705c5a22c22b852a))))))))))))))) (pS 45 (pS 39 (pC 18551 8 0x61d0a266c555c3a892e1bd2a262dc118c298695a2199964b86f4a898b30e8513307229e4b86f4a898b603030ee756660e36e287796fa898b13cbe45a4af19c18729a2c2cb06a843724a7f58096829a261e503554289983b8892e1bdeb2a262df3745527e84322ee508739658afa8bedabd1ee4c886d49765512eb3973099e2e48344322d2478ce0c394d1615f1eb8b511c921fd6025a0a68987905c4a) (pS 46 (pC 18551 13 0x30c7b40ec55586b79823e5bc9a262c4f2fb92678cec5558829a2c2cb06a843024c7f5b15512d25344c3cc283bb9d139cd0db1554e4fa0977ae108e89ca2af4f9a63df2831ed03830b6f3047bd79344c598709c01c2c970def5951316618f681c185b79823e93c9a262e837a5dc947f094670b481aa79ee04a2f95986d87a2507773a2739a1b0464fa0979ee108e89ca2af4f9a63df04aaf3fd50fa75ca10e026aa6a13389f15ede83dd61a54b65cc2678fa00d3579fdc93bf098670af93dc5a9e5b81273fac04b414d130f3941bcbee499f84a33850d50860498feb012d05344c3cc2a9ab07cae67d4dfa290d4865e55d897c965456f15ede6bdd7c594f5973099e3e69285cdc670614a68b0a1b25f27eb012cc5344c3bf06886ee0e33830e5345857c7ae2e4be0fd602598a6898778) (pC 22647 9 0x223456ccacae8eb39e4b86f4a898b0dc520ebb9ab3e8cc7ca92baa4a261e231d67a60732b2ba7dc50eef5f51317118863aeffb71fd6619e1deabab0344684b32b2ba6da24b86f4a898b7c1138c4b23238af43ee28777a89d2a451e6d8f110ec944b233499f7143bbd7d44e95228f36c78be79be1a2f3919a208b0af58bf281fe719a9336e28defd9513d6427f36c7c406e28890901c9fa8c896a29a261dfa2844e30d5919a4cdb8a1ddea274a91479b63df1885da22f9d6ccc003ace992e1bd2a262c3727b5c483afcd5bcf74bd5d59172bce479ac4c463acf4c0e66003ee28777afa898b88c431d77fdb8feb30cf0ef55d581a23444cc003a892e1bd2a262df044e3140715e86dc50eef513a548a3cdb1e22718a149977143bbd7d44e95228f36c7a17cdf0d17a77a5dee0a128b0af41a622240727ea3372c514d130efd15118f6637abac349703fa1344c5b6089c61b0a4cbb8a1ddea274a91479b63df18960c31c5723070cd10d4cf25c37a544c5b4beab92b85ba884ab45fec3336a6c2261d495c5ebb4beab8c64285d4156338def9951317541aa4ad10d4cd25c37bd6544c5be0b9be1a2f398209c8b0a1b25f27eb0b961ca689877e0d7d4710cabe1a2b81f3820a81689dcad11e6d8b7c7a5256ead2fa8e3190a175054544f19c6f26c5d4451863a6ed5866d2870b7215d4154970de951316aa2c4d2e16e423236ae82982787f4ef7143bbd44c7b51863a6e460e19a07061ede608f96f26898b11e5f7126745353e730624a68b0b2c1aa10c0498feb045624a68987980d50e9b918386681c188b79823debc9a262df05cda29a9f39830e5345850d92f93f5822b0e5344c3bf06886ee0d14d4f9cc18929a2c2be3d71725f07eb04561ca6898778a66038))) (pC 18551 12 0x1a386f56c554062a273ec6705b47d2adeac0062a273ec6705c463da20064cd25c0fe84d1316618f6886a6592e1bd2a262ce0c384e0056cb25c37bd6544c58807dcdca6add69c8b0af41b25f27eb056d8729a261dfbc746af65e1bd5593cd1f44754c89c970de418f30c4386d675574d16237ae6544c5aae8d5ecf44c4119cf7099c1f1af4ac618476db4f0b7215d3c970def595131605fda701e16fe10cab56ffb4ed41ec3bd06fdafdaaa4ab3f483ba2611a81f0b68b0a9e2bdbd9756ff30d3173236133c7d94886b092ac3e950dead8816544e7d8ce418b7cf15edec3ab7f9f1662e646c2678fb05c68e1bd5838a544e7d8ce0b4e824a))) (pS 35 (pS 42 (pS 45 (pS 21 (pC 4433 1 0x160ab85) (pS 21 (pC 12625 1 0x7af7512985) (pS 21 (pC 5649 1 0x30f2c1fd646787) (pS 21 (pC 5910 4 0x2fbbcca745b4fb00d6844e14d3b8ec5bc651e1604cf46633f8c5a1ed69898ba5a1bcc4daad6544c3e2d0de626d7882644c3b8) (pS 21 (pC 5905 1 0xc528766e22b4e8987) (pS 21 (pC 5974 6 0x36d2de67d806474e8987d8e26d56b22261cd4eb35856e4e58829c4c3dec46a3dfa602436c3dc6d62e26d7bb2a261cd6c0d8cdb0f798506fdcf6c191ac2d6) (pS 21 (pC 5649 1 0xc4afe8a9160266d87) (pS 21 (pC 14182 6 0x17da2e41e981b69f601ad289fada77698b78ca3c2c09992e69fc62d0f6b4c4c5d2a8e26d56b22261c0a5897e16f36b94b89b5a19130f3b1547136bc412a261c0a5897e16f36b94b89b54132261e7385316620aa2da674c4c3e01b11b61ef60) (pC 22647 16 0xfb658880ab31057969a928987a1e702d5311d2c868ee55806b8129b4da1344ed8208f32c5bc651c3604ced332513b68552e438b52beef329d16d3ec035a089c29a770ec5bc76bacfba1f766db1dce38c3f8b528e50a8e26d56b21130e5183621b61d784a9d9647157136ab5a489874e62a8e26d788252261cd6c0d8c6d875e12a76591c55c4daf105444c3a72a7659a80ab31003e20a1644c3ab1c50f3816fb8ee2435b72acabdc6b8129b4d9944e22bf4b9979d46870cc7bc651c3604ced332513b68552e438b52beef329d16dbf341c4c240288bb609bc3e25e328f0ba1f7697dc718c86681c4c20d198dde316875ad2898b52d8e25b6fcd07f15acc458562b8d8e26d788252261ce052d92f32afe35c094a08b99e87f3389a1f7916954d6318c5b65badb6dec7db03f875296d63312256b3116158b6389b5e76652261cead9b58b89b5eeca44c398601b10db0ebce593b9b8ac662007c456a88b0b93b9b8b1662007dda12458530c03621b61d79c08b08ae14aafbbcca745b4fb00d682270a69dc3b16f1947858133d198cfe316875ad2898b526d6ce26d56b29130ec4dad9c4daf104c44c39c601b10db0ebc54a08ae14aafb453107a606da7d806b4913f5b4ee698b78c83c2c09992e69fc62d0eb5a51316a5b1c4daad642261c8306c436c3af3102d113203229ca89dcf8772cc590745991685ea271f86730c5b13036b17136bdd94898720c1b10db0ebc6054808ae14a80422b852a))))))))) (pC 5910 4 0x11b2637a48d133ee5a331a93130f806c46d87bd886f55c62c07477a996262e74ee36bd9973180d33a27c13cefa5cc)) (pC 5990 4 0x2a130484aa3a72c4ee7c3bacc5e86c1f29f635c0949cb1385347f6d8b510b3c2d29df2d7b32c0734069a113e09e77d2f34a)) (pC 22358 10 0x1509ba806474c589ea457518b50476dba8064c589ea457518b1138dd4644b2b4e276d0aa5db73ec1dd463d471ba8cdca09bb13b6dca3db73ec67518f507773a2739b1f5c651084789c6a6f4fb4e48610ea31e2e6f86d4e58629c4c386c97c9e56436c3fe0d10ddc1f08099bc2fcf571c71725f079590db0fe15428997570c8ea0b13d48aea3173ad54))))))
  ⟨⟨⟨⟨⟨⟨q0,q1⟩,⟨q2,⟨q3,q4⟩⟩⟩,⟨⟨q5,⟨q6,q9⟩⟩,⟨q10,⟨q11,q12⟩⟩⟩⟩,⟨⟨⟨q13,⟨q15,q16⟩⟩,⟨q17,⟨q18,q19⟩⟩⟩,⟨⟨q20,⟨q22,q23⟩⟩,⟨q24,⟨q25,q26⟩⟩⟩⟩⟩,⟨⟨⟨⟨q27,q28⟩,⟨q29,⟨q30,q31⟩⟩⟩,⟨⟨q32,⟨q33,q34⟩⟩,⟨q35,⟨q36,q37⟩⟩⟩⟩,⟨⟨⟨q38,⟨extra39,extra40⟩⟩,⟨extra41,⟨extra42,extra43⟩⟩⟩,⟨⟨extra44,⟨extra45,extra46⟩⟩,⟨extra47,⟨extra48,extra49⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨extra50,uiW⟩,⟨ukR,⟨uey,extra54⟩⟩⟩,⟨⟨extra55,⟨extra56,extra57⟩⟩,⟨extra58,⟨extra59,uig⟩⟩⟩⟩,⟨⟨⟨extra61,⟨extra62,extra63⟩⟩,⟨extra65,⟨extra66,extra67⟩⟩⟩,⟨⟨extra68,⟨extra69,uj4⟩⟩,⟨uju,⟨extra72,extra73⟩⟩⟩⟩⟩,⟨⟨⟨⟨extra74,⟨extra75,extra77⟩⟩,⟨extra78,⟨extra79,extra80⟩⟩⟩,⟨⟨extra81,⟨extra82,extra83⟩⟩,⟨extra84,⟨extra85,extra86⟩⟩⟩⟩,⟨⟨⟨extra87,⟨extra88,extra89⟩⟩,⟨extra90,⟨extra91,extra92⟩⟩⟩,⟨⟨extra93,⟨extra94,extra95⟩⟩,⟨extra96,⟨extra97,extra98⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
theorem uBRe {i b v k r e w g a z u n D m t xx0 yn H:ℤ}
 (ft:Frame 3 0 i b v k r e w g a z u n D)
 (ml: -i<=m) (tl: -i<=t) (rt:t+2*xx0=r) (xx:0<=xx0)
 (yn₀:0<=yn) (yn₁:yn<=1) (factor:a+m=2*t+yn)
 (special:g=8 -> r=6 -> w=10 -> k=5 -> i=0 -> a=0 -> e=0 -> 3<=m)
 (floor:m-(m-w)%2<=H)
 (fee:0<u -> r+i<2*g -> min (min (m+u-1) (m+g-(r+i)/2-1)) (2*r-e-a)<=H) :
 0<=159500*i-154033*v+45750*k+77950*r-32200*e-31350*w-45750*g+45750*D+4250*(g-g%16)+3600*H:=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 norm_num at gd zd ord cs
 by_contra! bd73
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 .refine uDxv (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) (H:=H) (oddM:=((m-w)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  .clear * - ii; omega
  .clear * - bn; omega
  .clear * - iv; omega
  .clear * - eu; omega
  .clear * - rn; omega
  .clear * - ki; omega
  .clear * - so; omega
  .clear * - ml; omega
  .clear * - lo; omega
  .clear * - ; omega
  .clear * - gd; omega
  .clear * - g0; omega
  .clear * - wi; omega
  .clear * - zero; omega
  .clear * - z3 vn iv ii; omega
  .clear * - z3 vn iv ii; omega
  .clear * - zl; omega
  .clear * - ; omega
  .clear * - floor; omega
  .clear * - bd73; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
 .refine uDxw (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) (H:=H) (oddM:=((m-w)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  .clear * - ii; omega
  .clear * - bn; omega
  .clear * - iv; omega
  .clear * - eu; omega
  .clear * - so; omega
  .clear * - zn; omega
  .clear * - ml; omega
  .clear * - ord; omega
  .clear * - lo; omega
  .clear * - ; omega
  .clear * - gd; omega
  .clear * - ge gd; omega
  .clear * - far; omega
  .clear * - far; omega
  .clear * - far; omega
  .clear * - ; omega
  .clear * - floor; omega
  .clear * - fee; by_contra! nope; have lim:=fee (by omega) (by omega); omega
  .clear * - bd73; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
 .refine uDxx (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) (H:=H) (oddM:=((m-w)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  .clear * - ii; omega
  .clear * - bn; omega
  .clear * - iv; omega
  .clear * - eu; omega
  .clear * - rn; omega
  .clear * - so; omega
  .clear * - zn; omega
  .clear * - ml; omega
  .clear * - ord; omega
  .clear * - gd; omega
  .clear * - ge gd; omega
  .clear * - zz; omega
  .clear * - ve iv ii; omega
  .clear * - near; omega
  .clear * - near; omega
  .clear * - near iv ii; omega
  .clear * - ; omega
  .clear * - floor; omega
  .clear * - bd73; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
 .refine uDxy (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) (H:=H) (oddM:=((m-w)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
  .clear * - ml; omega
  .clear * - tl; omega
  .clear * - yn₀; omega
  .clear * - yn₁; omega
  .clear * - rt; omega
  .clear * - factor; omega
  .clear * - ord; omega
  .clear * - lo; omega
  .clear * - ; omega
  .clear * - gd; omega
  .clear * - gd; omega
  .clear * - special; by_contra! nope; have lim:=special (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega); omega
  .clear * - ge gd; omega
  .clear * - zz; omega
  .clear * - ve iv ii; omega
  .clear * - high; omega
  .clear * - high; omega
  .clear * - high; omega
  .clear * - high iv ii; omega
  .clear * - high iv ii; omega
  .clear * - ; omega
  .clear * - ; omega
  .clear * - floor; omega
  .clear * - fee; by_contra! nope; have lim:=fee (by omega) (by omega); omega
  .clear * - bd73; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
  .clear * - er gd zd; omega
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsF3PayNon73
