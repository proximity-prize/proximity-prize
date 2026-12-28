import ProximityPrize.SubmissionBinaryLower.IntSum73
import ProximityPrize.SubmissionBinaryLower.FlatPoint74
import ProximityPrize.SubmissionBinaryLower.F3Contact73
import ProximityPrize.SubmissionBinaryLower.ThinSite69
import ProximityPrize.SubmissionBinaryLower.GroupOfThirdGlobal6438
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionWitness6430
import ProximityPrize.SubmissionBinaryLower.TZH4New66
import ProximityPrize.SubmissionBinaryLower.TerminalCompanion6407
set_option Elab.async false
set_option linter.all false
noncomputable section
section
section ProofsF3PayNo73
set_option maxHeartbeats 18500000
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
open ProximityPrize.SubmissionBinaryLower.ugQ
private abbrev WD:=Proof.step
private abbrev WS:=Proof.sum
private abbrev JA:=(WD 22 (nI 0xc19c1682c) (nN 0x7d602b))
private abbrev JB:=(jI 2233741 0x2a848621b4b46a1219d5cd301c9ce151eec1b770815cd33a1fc462c2a121bc57e308bb1bd)
private abbrev JC:=(jI 2769550 0x7911392c205ae6843c8eb0c13e843c8c843c8c03e28cf682d8f3803c519ed3bfc21e4724d2463939fe566c9e077)
private abbrev JD:=(jI 2098191 0x1a746d87f18c1f3cefedc6fedc12a1f12a1c6746c57f6c5c9ccc9a90d7f6dd2fa543cb738054f)
private abbrev JE:=(jI 2233741 0x2a848621b4b46a1219d5cd301c9ce151eec1b770815cd33a1fc462c2a121bc57e308bb1bd)
private abbrev JF:=(nW 0x19e0fcd09f)
private abbrev JG:=(WD 23 (nI 0xc17c1482e) (nI 0xc1682a82e))
private abbrev JH:=(jI 2421644 0x7078464f52886ee3278acad7861a7cf4f707e042643ee399656b32cd84077)
private abbrev JI:=(nG 0x82ac2c)
private abbrev JJ:=(nI 0xc2884682a)
private abbrev JK:=(nH8 0x9ab923c4508543843b1f209fe02af)
private abbrev JL:=(nG 0x84e830)
private abbrev JM:=(nW 0x793f1c2023)
private abbrev JN:=(nW 0x19defc90e5)
private abbrev JO:=(jI 2958352 0x11b631540aa4e710437e26d16e78e55a71b2432f164865e0fd1fb1fa3f0bf47e1437e2666a6baef5858db95f6c6f5e09fdfa3f042f)
private abbrev JP:=(nW 0x19defc90e5)
private abbrev JQ:=(nG 0xc0082a)
private abbrev JR:=(nKq 0x120cafb3adfe094a52a)
private abbrev JS:=(nG 0x82ac10)
private abbrev JT:=(nG 0xc0a82a)
private abbrev JU:=(jI 2540815 0xf4c1f701f495a8ce71cdc1e670783c1e287dc7ba9ff2a3e9c6062de2cad619a6b3098c498f83c93e92b071f)
private abbrev JV:=(jI 2290320 0xaf9cfa620a5f8a87e2a39cf802e383d3b8567dc73c13473bd23b856703ce8ac0d7ce7d206b21c1c087)
private abbrev JW:=(nCQ 0x1e006fff17aa)
private abbrev JX:=(nW 0x19defc90e5)
private abbrev JY:=(nSJ 0x266ba32f03780e802d8a3399934fdc62980e1efb1b83bec6e108c9f8c2327e5c62e43badfcae76185bec6c32327f542327d758e1e7055f)
private abbrev JZ:=(nCA 0x2432ed06ceb7f0940a9f)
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
 exact ugQ.sumFalse
  (jYH i b v k r e w g a z u n D m t xx0 yn remG remU)
  jNI
  (WD 20 (nN 0x3dd029) (WD 15 (WD 17 (WD 21 (jI 2233737 0x2a09de067f44e67e78dc9cf3d5f03e7c0727388ea5f0e9852f) (WD 22 (nI 0xc19c1682c) (nN 0x7d602b))) (WD 14 (WD 21 (jI 2233481 0x333fa2cea5fa1f3fe7abc0f9f03939c8ea5f1d30a40cfcfe) JA) (WD 21 (jI 2233481 0x333fa2c8277a3939e7abc0f9f03939c8ea5f1d30a40cfcfe) JA))) (WD 16 (jI 2101902 0x121f805eaea203e7c630f8c61f0487e090fc3187d09274c61e6963cf7fbfe939e8e03f) (WD 16 (WD 17 (jI 2499212 0x801b4df7500bb7c209df08277e104ef8abadc5d0bd0413bcb2e2d3dd85a9fac462e03f) (jI 2368140 0x180379fd1c07cfe0baab05d55cd30a67273eb4c290ab409eed77699742f489c9603f)) (WD 23 (nI 0x82ec0681e) (jI 2560908 0x1326fba80bb7857e3c2bf1e4827735d0bd082770b2e2d3d1eaeb6c5a9f0afc7807f))))))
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
 exact ugQ.sumFalse
  (jYH i b v k r e w g a z u n D m t xx0 yn remG remU)
  jNJ
  (WD 12 (jI 2290316 0x974a7228500f9e3a978ea5e9d4b8e4e6177691d4b8b9a64f9eb53c033) (jI 2285966 0x121f002c8e7a1f3c3187c630f921f121f31871092737fd2c61c658c4f9dcf47019))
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
 exact ugQ.sumFalse
  (jYH i b v k r e w g a z u n D m t xx0 yn remG remU)
  jNK
  (WD 26 (WD 27 (WD 28 (jI 2560785 0x10d7e3d56cd7d93d9042ede35f8f0afc792bf1fbafc7805fb66b8a9c5b956dd721067168c40db35cf2fd7e3f9afc781b7) (WD 29 (jI 2687761 0x10283d5fae452b7dc5c28c9e283d5f3022c02045b5022c00fca003ed27f1a4e452ae0930e64640ce452af278ff7c49022dc1c7) (jI 2687759 0x2ea5e013c69d841f3c5d4bc7de9c13f312bde9d4c35d345b35f53f312469852f37fbd38cfcc4da0a9041a7))) (WD 30 (WD 31 (nN 0x3cb03f) (WD 23 (nQ9 0x3a97e069da00f9f0752f808e752fdb3afc59d7e787b9e8e1ef4f4f7a7bd30a40bf) (nI 0x83482ec0a))) (WD 32 (WD 28 (WD 33 (WD 31 (nN 0x3cb03f) (jI 2561041 0x106bf1e359d7f527b2042ede0b79791675fed675fc6bf1e1b3af9d56801b3af9e0fd3c9c2b3afe2adbae34f271d9d7f838f)) (WD 23 (jI 2425616 0x2ea5e6ea5e0ea5e2ea5e434ec20f9e7ef4e7ef4eab3afead9af7cf463cf4678ffde9c756af811ed30a4177) (nAg 0x81c210183c82e))) (nHt 0x48b1579be1e6834f)) (WD 33 (nF5 0x855f8f3b66bd44f64105dbc17a1f157e3d95f8f7b66bcd6cd73b66bc4106713462056cd7783eafc78d7e3f61161834f) (WD 34 (WD 23 (jI 2233359 0x2752f99d4be0752f89d4be41a76881f3e8e7a3b73d1ee752fab9e8f3675fbbbf7bd3cdcf47023fa61482ef) (nI 0x82e834c0a)) (WD 35 (jI 263690 0x2122aa01a1e08ef7f818f74) (jI 2421777 0x1ea5e3ea5e0ea5e1ea5e234ec10f9e33de9e0f7a7c8f7a79fbd3f75b35eaf7a7c5a614bc1fc35d267bd3f507ab834f))))))) (WD 36 (jI 2507405 0x58afc7fbde9fd27b2702edfcafc7f011d7e3f93c8fafbd3fd3c8faa01c29dbc89cf404ec79be06b) (WD 37 (jI 2368141 0x30ea5fee7a3e8d3b701f3f8ea5fc046ea5fc69852f3d1f9a614a55a04ed78f37c6e1aa093) (WD 38 (jI 2290828 0x3a978bde984d3b003e783a97a3a978bde992cebf3b3fa61487bd356bcf01af) (WD 39 (WD 34 (jI 2422028 0x3d4bc3ea5e0752f10d3b021f3d1ea5e0f52f1da6149f0d74bbbf9ef4f79cf47069f) (jI 398602 0x2450860e0a8c76bf83a75089f)) (jI 2368141 0x20afc7e7bd3e89ec90176f8afc7c046afc7c3de9ebde9f1139ebad37498b1a76731e6e09f))))))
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
 exact ugQ.sumFalse
  (jYH i b v k r e w g a z u n D m t xx0 yn remG remU)
  jNL
  (WD 29 (WD 30 (WD 45 (jI 2421516 0xab3afc6b6b60ddc61f3cfa978f52f00ffadacf939afeed5757ceeab81df2943c1e7) (WD 40 (jI 2364172 0x15675f8652bfa5976b01f3ec752f91d4be03fb295f7f71fefeed5757c3a97809fbde5c287) (WD 23 (jI 2233483 0x4054f6712c44ea5f03a97e9ca1f4ad0bcebfd48cf2752f836a22ba614817f) (WD 27 (nMw 0x202a799c4b109d4be03a97df5a179d7fd48ce93a97c0da88874c291b943f7) (WD 32 (nMw 0x202a799c4b109d4be03a97df5a179d7fd48ce7d30a42752f81b5112b943f7) (WD 34 (jI 2364431 0x65734ecf4df4c07cf9bbe9711d4be0b50df16a1ba8e4e7369852786ba470d74bbdf5a86eeefa5d55cd3836f) (jI 2101901 0x103518e3bb9d4bf72806752f8ea5f019f273ce4e79d8daf3e017752fa42c5b74c2077))))))) (WD 31 (WD 46 (WD 27 (jI 2098191 0xd3a36c3f8c60f9e77f6e37f6e0950f8950e33a362bfb62e4e6ebfb668f96e8fd2a1c12f9352036f) (jI 2097935 0x1a746f0fe3307cf77f6e6fedc254380ce950ed7f6cb939b26a46bfb6db9c1d1f4a8704be746c1b7)) (WD 20 (nG 0x828c2a) (WD 20 (nI 0xc2683a828) (WD 20 (WD 34 (nH8 0x9ab92384508543843bff206fe028f) (jI 2904717 0x990fddaa107cd19b09dfd05c0fe6c277e3613bf0118204733c7b613bf91e21f88f10fc806f7e0231467b6053)) (WD 20 (WD 27 (nRR 0x428b53f1459150a09df0209df00b53f3904ef02aeb71904ef0d5d6f3a3f16a7f08546a1ba17a6c462f4) (jI 2237453 0xcd70f4d1f3e67d4bf8f52fe047f4c291e4e7df4c29355a05e1fddda625db99dc3d3ab630828f)) (WD 20 (WD 27 (jI 2421772 0x32b9a74ea5e197bba61f3cfd4bdaae69cf939ad675fba3fea5e04bed30a75df4b828f) (jI 2422284 0x32b9a713a978197bba187cf0fd4bc8f27306d30a47c35d2e8ffea5e955cd39aefa5e8)) (WD 20 (WD 40 (WD 34 (jI 398347 0x11591831a8e88ecfeb80dfa828f) (jI 2904717 0x990fddaa107cd19b09dfd05c0fe6c277e3613bf0118c384f3bb8a33db00bb613bf91e21f88f10fc806f7e077)) (jI 2102412 0x207cf6e7588ba97c1d4bf0e28f31f0a838a3cecfb551e5b57e1bf1187787814f)) (WD 20 (WD 42 (jI 2552846 0xc5734e9d4bc297bba61f3cfd4bda5734e277d2e3c9ccb75c6a277d2ee9ffa979e1b41c15fbbe97828f) (WD 47 (jI 2503695 0x1cd43e12c5c89a60f9fe775c6a375c6a08b66b88b66a343e122d30a62e4e7eed30a6e97d16cd64ab40c15f8c138828f) (WD 49 (WD 34 (jI 132617 0x347043009d6ff74da8) (jI 2904717 0x990fddaa107cd19b09dfd05c0fe6c277e3613bf0118204733c7b613bf91e21f866418c806f7e0231467b6053)) JB))) (WD 20 (WD 27 (jI 2233227 0x80a9f9c4b12752f83a97c04f3691ed685e787b740e1b5113a614ea919c0a7) (jI 2368525 0xccb87a687cf99ba97f1752fe047da6148b939f769852655a05e1fc5b351176e66b87a74b630828f)) (WD 20 (WD 47 (jI 2097935 0x1a746f0fe3307cf77f6e6fedc254380ce950e6746cafed9727364d48d7f6dd2f4a8706bdb9c0147) (WD 49 (WD 34 (jI 2364686 0x195cd39a5eee8c07cf8ddf4b896a1bb16a1b855cd38c72738da614ba5fbbe9718ea5fcbbe97de1ae9051f) JC) JB)) (WD 20 (nG 0xc00828) (WD 20 (WD 48 (nRS 0x30d1392c6161da183e7f0e8af0834578402d8c2616c610da61482e4e7c76985219568173ff96c618cc138a71392e8) (WD 42 (jI 2233485 0x15424321b4b4d424375734c0e4e7289c9415cd33a3ea121aa8f7742bf186231602ec681df) (WD 50 (jI 2097935 0xd3a3787f1983e7bbfb737f6e12a1c0674a876bfb65c9cd935235fdb73fd2a1c07f6e70057e746c147) (jI 2634892 0x1c222725034c299421e448b212a708791816c799d3f843c8b9467b69269220934910289ca81df)))) (WD 20 (nG 0x828c10) (WD 20 (WD 42 (WD 51 (WD 40 (jI 525063 0x1265033d1b3b7e8e0287) (nDo 0x3bff52914)) (WD 27 (nRR 0x428b53f01f8e1082edf0a09df0209df00b53f3904ef02aeb71904ef0d5d6f399fc462e416a7f2ba17bb) (jI 2237965 0xc35c3d23161da187cfe1f52fe0f52fe8e98520f273e3e98521aad02e67f5b1869bbb4c5b87a76))) (WD 47 JD (WD 49 (WD 34 (jI 2364430 0x65734ed2f774c07cf9bbe9725a86f8b50dc55cd398e4e7369852e97ddf4b98ea5f9c35d203fddf4b844f) JC) JB))) (WD 20 (nG 0xc0a828) (WD 43 (WD 45 (WD 42 (nDP 0xf01d4e28157) (WD 48 (jI 2368527 0x669d1bec3f8dcc1f3f9dfdbf1bfb7e0950ff12a1f8ce8df1698532d30a5d1fa543f509a926e4e7c4ab40854f) (WD 40 (jI 2774028 0x2631fbb54507cd108f10fd124f7f16680fcc1387f7493dff63c43f75fe927bfcdff91eb6fc0d850f) (jI 2774155 0x9840c795041f344924f7f24a0efcd24f7f90858bcea7a49efeb1e21f8a4d24748a59f81df)))) (jI 2282765 0x21a8487353303bb7875f8f86bf1f7d090e1b3afceab4086cebf753f15d87575be6e94f079f)) (WD 42 (WD 51 (WD 40 (jI 525063 0x1265033d1b3b7e8e0287) (nDo 0x3bff3895d)) (WD 27 (nRR 0x428b53f01f8e1082edf0a09df0209df00b53f3904ef02aeb71904ef0d5d6f399fc462e416a7f2ba17bb) (jI 2237965 0xc35c3d23161da187cfe1f52fe0f52fe8e98520f273e3e98521aad02e67f5b1869bbb4c5b87a76))) (WD 47 JD (WD 33 (WD 49 (WD 34 (jI 2364430 0x65734ed2f774c07cf9bbe9725a86f8b50dc55cd398e4e7369852e97ddf4b98ea5f9c35d203fddf4b844f) (jI 2962065 0x265fbb5020f9a2519ed3011e6eabafef40479b2023cd9467b4d19ed005c811c8f1f011e6c28cf6eadf81b16fc0d9527ddc047467b4053)) JE) (WD 49 (WD 36 (WD 35 (WD 50 (jI 394256 0xb074281092664d4818e87d0a033fc4846f) (jI 2425872 0x339390c1ea823efc8ea5e527f03ba97823efc48fbfce3efda752e1a3da3a1f752f01bf8fbfe31f7eb202003af)) (WD 48 (jI 2364430 0xcae69d87fa2980f9f377d2e2efa5c16a1be2d43715734e63939cda614ba5f77d2e2b50def0d74854f) (WD 38 (WD 37 (WD 50 (jI 2695955 0x61c9c953e2ec73c5180f9e78b818e2e06150e98d3e2e4a7c5f74f8b9d43a66c5c0aa2ca3cc709d4b170273fea1d3017f4f8bf34f8b8257) (nCp 0x33939060f5408fbf11d4bc527f01dd4bc08fbf091f7f8e3efcd3a97068f68e87eea5ebc7dff0c7df9e4040075f)) (WD 34 JF (nR0 0x4d815680c816b96d5d40d8ed3aeb575025aba81240b5c840b5cd102d72e05ae7a41f3411e6a3403f20f9a1dcf205ae6b575035192c13107c998c62ac1d7))) (WD 34 JF (nDV 0x4cc0ab403205ae4daba8158ed3ad5aba8116aea044816b9040b5cc8816b9920f9a0479a8d720f9a1dbfc0b5cea40b5c8b57502a8c9608c41f26318c5583af))))) (jI 2421773 0x182a769c4b13ea5e1ea5e4548cfdb48c6d30a5d2ff52f6e0059ba919eaa919dcda8883af)) JE)))))))))))))))))))) (jI 2011916 0x14ae86b6beddc7f3c057eb6b9eeab3c9cf5e5d4f755bc5fd4be7cbdc1e7))) (WD 30 (WD 43 (WD 31 (WD 52 (jI 2905356 0x130c3f76a8483e6881b09dfb155b9f84927bf84927bfbdb09dfba7fc0479b8c24c0fc924f7f0abefbf075f) (WD 23 (WD 53 (jI 2102541 0x115d5220cfe8bba97e1ea5fbf3fa21752f9d76e61752f8fe79ae57e1f3f08a6663a0350adf) (WD 54 (jI 2233614 0xd5cd3bbbe9709d4be0b50dd96a1b86b9a77d9d7ee4ff6a1b87c3dd99c9cf9efa5c3e9beaf4c2905df) (WD 41 (WD 55 (jI 2638989 0x404517e60c88fb297c1f9656b44a5f07e12f83fba3b3a9cbfc671884be0fe85e87e255d6f955d6f81ff) (jI 2368781 0x214ba53814243a802a28d5f8f855f8fbd42438529439e9c20852943b95f82999baaeb718f2f70a5f)) (jI 2680334 0xe1484e2a019fd1c4a6642fcfe0cdff9609d4bfc1a664699fd1cf92774b93fe9992a7273f0c6ffcb1a713dee)))) (nG 0x82e856))) (jI 1971468 0xaf86e0d6d7500e0d75b5c2ea5e779750ba978fcbddd4ff939efd4be30ddd075f)) (WD 56 (nR6 0x260c3f76a8241f34406c277e62ab73f04927bf82493dfcf6c277e1c24c0f737fc0479bcc927bf82afbeffa) (WD 27 (WD 41 (WD 55 (WD 53 (jI 2905227 0x2610fddaa041f345c927bf8124f7f3aff87ce8c201bdf8c1703f9bfde5e2d84efebf3b7f81ef) (WD 57 (nR6 0x260c3f76a8241f34406c277e7124f7f04927bf9ed84efc384981ee67f808f363aab73fb4927bf82afbeffa) (jI 2905227 0x2610fddaa041f34560b81f8924f7f0249efe75bf0f9d18c037bfbbfde5e2d84efebf3b7f81ef))) (WD 31 (WD 58 (jI 394507 0xb00505013104b9bfa28d8ac079f) (WD 39 (WD 42 (WD 59 (WD 53 (jI 668812 0x8061a6ab9ce3f9052154020b3d01ff) (WD 60 (nR6 0x260c3f76a8241f34406c277e7124f7f04927bf9ed84efc384981ee4ff808f364abefbf0d55b9fda493dffc) (jI 2905483 0x26087eed50107cd12c1703f0924f7f0124f7f3a7fc3e7460806f7efbfde5e16c277eafcedffe))) (jI 2778125 0x56314e10445b0d90bd768e804d573a121fc68487f01ff7aed18bd29e62e73adbbd29e6e37c26227047e53859852f)) (jI 2131212 0x578b381adaeae00dd4be1752fbdadae3727394f2eae5fe0dddcf755eeea5f079f)) (jI 2778381 0x2b0c5384108b61b20bd768d4026ab8e8487f0d090ff17a53cc2e73ad9de94f372bf09889f6538598ef5da309df))) (jI 2774283 0x4c31fbb54283e68820a68b500464f5829a2c610239b9df822aafb55b4ce6927bf87d29e7079f))) (WD 44 (WD 55 (WD 53 (nMw 0x202a7a0ea5f01d4befad0bce3fea467036a221712c50752f81ca1f7e9853b) (WD 57 (jI 2905356 0x130c3f76a8483e6881b09dfb8927bf84927bfbdb09df8e12607b99fc0479b3aab73f8924f7feabefbf075f) (nMw 0x202a799c4b109d4be03a97df5a179c6fd48ce16d4454752f81ca1f7e9853b))) (jI 2262540 0xc50770977c72b8019d4be09d4be7aef8e1887ee5a78cee47f0377553a97e1d30a76)) (WD 53 (jI 2290956 0xdadaceea5e0f52f3f5b587c9ccbb3afdcafc07023f0dc5f166b86ee0f4c2906df) (WD 57 (jI 2905356 0x130c3f76a8483e6881f9dbfb8927bf84927bfbdf9dbf8eee1a7b99fdbbedb3bd06bfb8927bfbbe3f3f075f) (WD 55 (nMw 0x202a799c4b109d4be03a97df5a179c6fd48ce16d4456e50fb0ea5f169853b) (jI 2290956 0xdadaca01c01f52f07a979fadac3e4e65d9d7ee47e1bb95f86e2f8b36f4c2906df)))))) (WD 41 (jI 2774284 0x2618fddaa141f344105345a8023271a49efe1493dfe610239bb9faada675f4a79c208aab8e0a68b06df) (WD 32 (jI 2262284 0xc296712534eae00cea5f09d4bf32485d6ffdbbadf8ea5f1d30a4a06ee8d29a706df) (jI 1971213 0xaf86e1adaf403827d4be3d4be047dd4bc7939ddd4bcfcbdddffbcbaa86ee9eb6b836f)))))) (WD 53 (jI 2004493 0x2d7406b6b9dd4be0f52f9fadae0f75583c9ce2bcba83dd56e67f702df2f7043777a) (WD 49 (WD 61 (nRS 0x30d1392cea2bc20d15e100b630985b184189c960b4c2905c9cf8ed30a432ad02e17f2d8c278726db4c138822c3b7a) (WD 42 (jI 2151183 0x65d8dca6629f3cd818a5818a699801bd76365fe8a5c9cf561da5fe8ae27d330097de2005fcf7141e7) (WD 57 (nR6 0x260c3f76a8241f34406c277e7124f7f04927bf9ed84efc384981ee67f808f363aab73f1c927bfceafbeffa) (jI 2233612 0x22ba9e2067f4540f9f8dd4bf0ba97ef67f446d01a94bb73727f0a665eea5fb7c88d0a9f)))) (jI 2000397 0x75c0b664cae007d4be0f52f9fb3260f6a683c4562b48683da9ae87ff03b9c3777a)))))
  ⟨⟨⟨⟨⟨q0,⟨q1,q2⟩⟩,⟨⟨q3,q4⟩,⟨q5,q6⟩⟩⟩,⟨⟨⟨q9,q10⟩,⟨q11,q14⟩⟩,⟨⟨q15,q16⟩,⟨q17,q18⟩⟩⟩⟩,⟨⟨⟨⟨q19,q20⟩,⟨q22,q23⟩⟩,⟨⟨q24,q25⟩,⟨q26,q27⟩⟩⟩,⟨⟨⟨q28,q29⟩,⟨q30,q31⟩⟩,⟨⟨q32,q35⟩,⟨extra36,extra37⟩⟩⟩⟩⟩,⟨⟨⟨⟨extra39,⟨extra40,extra44⟩⟩,⟨⟨extra45,extra49⟩,⟨extra50,uiW⟩⟩⟩,⟨⟨⟨ukR,extra54⟩,⟨extra55,extra56⟩⟩,⟨⟨extra57,extra59⟩,⟨uig,extra63⟩⟩⟩⟩,⟨⟨⟨⟨extra65,extra66⟩,⟨extra67,extra68⟩⟩,⟨⟨uj4,extra72⟩,⟨extra73,extra74⟩⟩⟩,⟨⟨⟨extra75,extra76⟩,⟨extra77,extra78⟩⟩,⟨⟨extra79,extra80⟩,⟨extra81,extra82⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
theorem uBRd {i b v k r e w g a z u n D m t xx0 yn:ℤ}
 (ft:Frame 3 0 i b v k r e w g a z u n D)
 (ml: -i<=m) (tl: -i<=t) (rt:t+2*xx0=r) (xx:0<=xx0)
 (yn₀:0<=yn) (yn₁:yn<=1) (factor:a+m=2*t+yn)
 (special:g=8-> r=6-> w=10-> k=5-> i=0-> a=0-> e=0-> 3<=m)
 (par:(m-w)%2=0) (pay:z+a+2*g-w-r-e-1<=D+u):
 0<=92000*i-108053*v+30000*k+59300*r-29300*e-3400*w-55225*g+30000*D+2000*(g-g%16):=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 norm_num at gd zd ord cs
 by_contra! bd73
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·refine uDxr (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear*-ii;omega
  ·clear*-bn;omega
  ·clear*-iv;omega
  ·clear*-eu;omega
  ·clear*-rn;omega
  ·clear*-ki;omega
  ·clear*-so;omega
  ·clear*-an;omega
  ·clear*-ord;omega
  ·clear*-lo;omega
  ·clear*-;omega
  ·clear*-gd;omega
  ·clear*-g0;omega
  ·clear*-wi;omega
  ·clear*-zero;omega
  ·clear*-z3 vn iv ii;omega
  ·clear*-z3 vn iv ii;omega
  ·clear*-zl;omega
  ·clear*-pay;omega
  ·clear*-bd73;omega
  ·clear*-er gd zd par;omega
  ·clear*-er gd zd par;omega
  ·clear*-er gd zd par;omega
  ·clear*-er gd zd par;omega
 ·refine uDxs (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear*-ii;omega
  ·clear*-bn;omega
  ·clear*-iv;omega
  ·clear*-eu;omega
  ·clear*-so;omega
  ·clear*-an;omega
  ·clear*-ord;omega
  ·clear*-lo;omega
  ·clear*-;omega
  ·clear*-gd;omega
  ·clear*-ge gd;omega
  ·clear*-far;omega
  ·clear*-far;omega
  ·clear*-pay;omega
  ·clear*-bd73;omega
 ·refine uDxt (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear*-ii;omega
  ·clear*-bi;omega
  ·clear*-bn;omega
  ·clear*-vn;omega
  ·clear*-iv;omega
  ·clear*-eu;omega
  ·clear*-rn;omega
  ·clear*-so;omega
  ·clear*-an;omega
  ·clear*-zn;omega
  ·clear*-ml;omega
  ·clear*-tl;omega
  ·clear*-xx;omega
  ·clear*-yn₀;omega
  ·clear*-yn₁;omega
  ·clear*-rt;omega
  ·clear*-factor;omega
  ·clear*-ord;omega
  ·clear*-gd;omega
  ·clear*-ge gd;omega
  ·clear*-zz;omega
  ·clear*-near;omega
  ·clear*-near;omega
  ·clear*-near iv ii;omega
  ·clear*-pay;omega
  ·clear*-bd73;omega
  ·clear*-er gd zd par;omega
  ·clear*-er gd zd par;omega
  ·clear*-er gd zd par;omega
  ·clear*-er gd zd par;omega
  ·clear*-er gd zd par;omega
  ·clear*-er gd zd par;omega
  ·clear*-er gd zd par;omega
  ·clear*-er gd zd par;omega
  ·clear*-er gd zd par;omega
  ·clear*-er gd zd par;omega
  ·clear*-er gd zd par;omega
  ·clear*-er gd zd par;omega
  ·clear*-er gd zd par;omega
  ·clear*-er gd zd par;omega
 ·refine uDxu (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear*-ii;omega
  ·clear*-bi;omega
  ·clear*-bn;omega
  ·clear*-vn;omega
  ·clear*-iv;omega
  ·clear*-en;omega
  ·clear*-eu;omega
  ·clear*-so;omega
  ·clear*-an;omega
  ·clear*-zn;omega
  ·clear*-xx;omega
  ·clear*-yn₀;omega
  ·clear*-yn₁;omega
  ·clear*-rt;omega
  ·clear*-factor;omega
  ·clear*-ord;omega
  ·clear*-lo;omega
  ·clear*-;omega
  ·clear*-gd;omega
  ·clear*-gd;omega
  ·clear*-special;by_contra! nope;have lim:=special (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega);omega
  ·clear*-ge gd;omega
  ·clear*-zz;omega
  ·clear*-ve iv ii;omega
  ·clear*-high;omega
  ·clear*-high;omega
  ·clear*-high;omega
  ·clear*-high iv ii;omega
  ·clear*-bd73;omega
  ·clear*-er gd zd par;omega
  ·clear*-er gd zd par;omega
  ·clear*-er gd zd par;omega
  ·clear*-er gd zd par;omega
  ·clear*-er gd zd par;omega
  ·clear*-er gd zd par;omega
  ·clear*-er gd zd par;omega
  ·clear*-er gd zd par;omega
  ·clear*-er gd zd par;omega
  ·clear*-er gd zd par;omega
  ·clear*-er gd zd par;omega
  ·clear*-er gd zd par;omega
  ·clear*-er gd zd par;omega
  ·clear*-er gd zd par;omega
  ·clear*-er gd zd par;omega
  ·clear*-er gd zd par;omega
  ·clear*-er gd zd par;omega
  ·clear*-er gd zd par;omega
  ·clear*-er gd zd par;omega
  ·clear*-er gd zd par;omega
  ·clear*-er gd zd par;omega
  ·clear*-er gd zd par;omega
  ·clear*-er gd zd par;omega
  ·clear*-er gd zd par;omega
  ·clear*-er gd zd par;omega
  ·clear*-er gd zd par;omega
  ·clear*-er gd zd par;omega
  ·clear*-er gd zd par;omega
  ·clear*-er gd zd par;omega
  ·clear*-er gd zd par;omega
  ·clear*-er gd zd par;omega
  ·clear*-er gd zd par;omega
  ·clear*-er gd zd par;omega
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
 exact ugQ.sumFalse
  (jYG i b v k r e w g a z u n D m t xx0 yn remG remU H oddM)
  jNM
  (WD 20 (nN 0x3dd029) (WD 16 (WD 14 (WD 21 (WD 22 (jI 2421644 0x7078464f4595ae0a21bb8c9ec61a7cf4f707e042643ee399656b32cd84077) (jI 2413451 0x383d51f1b82886f8464fb53fbe7a7b83c213203ee3d9656b32cd84077)) JG) (WD 15 (jI 2278031 0x383c7078026211a8a21b810998b2b58b2b59c1e0b2b58fb8f4b2b52679f3e1bd11243d8a03b) (jI 2544524 0x383c1c1ea2886e21324e0f30fb8f0966c265d564f7f1656b04b4ae0f199c077))) (WD 14 (WD 21 (WD 13 (WD 22 JH (jI 2413451 0x383d8a21bd595af1099f9e9ee0f084c80fb8f6595accb36102327c06f)) (WD 22 JH (jI 2413451 0x383d8a21bd47c6f14fef9e9ee0f084c80fb8f6595accb36102327c06f))) JG) (WD 24 (nI 0x83081cc06) (jI 2282639 0x383c0e0f2a886e109902728e09ca38383c064639b20820646387efc279fcfb8f7b08853947e)))))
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
 exact ugQ.sumFalse
  (jYG i b v k r e w g a z u n D m t xx0 yn remG remU H oddM)
  jNN
  (WD 17 (jI 2282257 0xdc1e2e0f58d35c9e13e61322b2b59595ac58449c1e361113231c9f71e59041264639fdf85eefb088117) (WD 17 (jI 2278031 0xf078e0f0211ad3a73810998b2b58b2b5bc1e4b2b50fb8f1e8890b2b5273993ddbb91e047) (WD 17 (jI 2408976 0x7f00800f4299e8d09741099a595ad2cad6707ae0f3c1e46062a3ee3d360928c0c560bf4bddf83c08b) (WD 17 (WD 19 (WD 20 (nBw 0xe7bbf4) (jI 2556557 0xf7a753281644264595a8b2b521c1e8aa4c259b0b0e4ba7af53331656a41c1c047)) (jI 2290318 0x17739fca666084c8595ac595ad1c1e7d3a8fb8e37ec0f4ea2b4d53d9c23521c1c047)) (WD 13 (jI 2421391 0x2383c0e0f487b14da8c084c82cad61656b47079b2b43ee383d112595a1140a4f968468037) (jI 2425742 0x32f2a1e03705a3b010990b2b50b2b53595a08bd70f4440595a08a0527bb870798707806f))))))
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
 exact ugQ.sumFalse
  (jYG i b v k r e w g a z u n D m t xx0 yn remG remU H oddM)
  jNO
  (WD 15 (WD 19 (nN 0x3df027) (WD 20 (WD 21 (jI 2421390 0x415178545e61821908d531cd0c734aa2f2d722d846a5ae459ebc8119a9b90c01f4fe803f) (jI 2368142 0x402a2f8fe715860862f2af831cd818e6d7f38aa256957957a895a4f5e5b03c74aca013b08fa03f)) (WD 22 (WD 24 (jI 2687885 0x343137ca717ce08a75aba1ac3a1ace0b03648a75a0ddd420b0367a3a34285e26f825b8c409f) (jI 2417678 0x270794d5dd808c9f64264284c823272464eb664b6f3fc8f8d9c64e3383c23ee3de59b081ef)) (jI 2151311 0x1c1e54c07196316588426421320cb125fb3b5fb38a9eb9e9ecb1170783ee3ded70407f)))) (WD 23 (nI 0x82e81ec06) (WD 20 (jI 2507406 0x481193f234285df6371b794e14c0705301d8d0a169a9156de531562eca6a453d397aa5cf6ec2053) (WD 12 (jI 2151565 0xe0f1595ac1962284c8213235fb38b2c42bf6709d399e8f71159383cfb5c1c) (WD 25 (jI 2561292 0x196958ab2b501656a3042641084c9a966c2382c0d79bf8f8d87307d165a567acad58) (WD 26 (jI 2544907 0x38b2b580595acd099061326a59b08e0b035e5fc9695c2e0f0c983eea2cad78) (jI 2552716 0x31ce2f98692275d0d43a1a9c160696922706ee820b034f3780bc1189bc53b180bf)))))))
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
 exact ugQ.sumFalse
  (jYG i b v k r e w g a z u n D m t xx0 yn remG remU H oddM)
  jNP
  (WD 33 (nAz 0xc383c4383eaa5cdac32cc4264ecad46cad421c270383c61c246a5cc6737c5f71d467386737ce296ddefc384842f) (WD 33 (nRZ 0xc6e0fc2e0fd27a22437ec1b2a6b9c2671d95af1b2b5fae0fc7bf602b2b5c5f71fbacad737d746ef7e6994842f) (WD 33 (WD 35 (WD 36 (WD 37 (WD 38 (jI 2548497 0x2010ee6dbf9d193c734e4be3cc97c78553ab019ea2f1553ab2e6dbe5307dc97957d4edb92983eeedfa7fa5b56797b5178217) (WD 21 JI (WD 21 JJ (WD 21 (WD 40 (WD 41 JK (jI 2544915 0xf4de170141df90595ac27868e384c8a3031611656b0383c2e0f86e0f1c99e7c61f71e5ec4fd767f1818b08383f95c1e3b83d784147055f)) (WD 41 JK (jI 2966545 0x4da4b5fc1bc0742efb1b9576233af87bb877d8dc4c061fd980c3f888c9f9d47684ee7fc3ddc380c3fd4464fc6b0b15cc464fc05fd3391582af))) (WD 21 (nBw 0x1eff81b5) (WD 21 (jI 1541 0x336f1ff76a) (WD 21 (WD 39 (WD 42 (WD 43 (nCq 0x49c33aff401b6d5) (WD 45 (WD 46 (WD 47 (jI 525319 0x9195e6fc3a0a2b04ef) (jI 525448 0x18f9ceafa82049231823f)) (WD 24 (WD 48 (nNf 0x20d127ccc47be6b9a2dcc395690cc90cb099219607e8f31fa3c17e8f1cccac94ed6cdcffcd8deb49ef9af37e8f46a4e71061f) (nEC 0x4810a679ae7b0f1cd0d0c10c2860860a8bcca8bc1a8bd1e45e773ff4b9c31a4f99948533ce5e55eba8bd1e1a25061f)) JL)) (jI 2147601 0x414436a10998ecad61b2b58383cce0f0783c3c9129f2a6a1c9128d708e97fa2bf1a886cefb8f5f07af73c055f))) (jI 2278672 0x7a44dab595ac6b2b585656b070799c1e0f078660629ed96d09818aebfeae9b94fb8f3a886e3e0f5d0a67055f)) (WD 40 (WD 41 (jI 2417428 0x21ce0f6b2e4d099378cce93e8d9383c9c1f3383d53e8db3e28647dc7b1eb66603b093e286ec7bc6673c1f99656b013ce0f017ed754c157) (WD 42 (WD 46 (jI 2814996 0x1b4d754f2707e4af833d7a89ef5b1453c6be0cf0707e2e0fe3707e912cd8644b36174febec78bfbd8aa3628a788383fe2b7e2f9cd773e7d028f9b83f042f) (WD 43 (nOO 0x4c967a3e604108edb15) (WD 48 (nNt 0x46da87502a939c41312099bf47e213433e72ad38d921978b2432f07e8fc2fd1f8bf47f1bf47eb31b1d77aa6a6dcffb637af9445f26a3f47ff5fa3f042f) (WD 49 (jI 2548754 0x2010f214cf6b9ec78e68cf6f8c50c10caa2f10545f9d45eb2f2afbe9a4773bfc344a2b6dc669e726a380de751784545ff6a2f042f) (jI 2540818 0xf4de170707950d87e31494b08b2b58b83c20383f1f07961f71eea7fd89fa50b2b54f07820e0fe773f130c25858f83d747fc1055f))))) (jI 2417683 0x4d10a6633258c2a2f2430435b38a6b2128c618218545e21517e7517acf423ad0b69763fcdb7c6425189517f5a8bc74e2dcea2f042f))) (WD 50 (jI 2688276 0x11217f7a5760be3b2b506cad400e0f0885fde042fefa08981e10e0f0d818817dc70f60903606239ff90bfbe70bfbf3fac482b8f2b18707ae417e9055f) (WD 51 (jI 2229776 0x1bea9187d52307aa4604c1f4c070783307d0de33209f71c339e883e08805e332e77f9136bfc4890c1c1ebe9e86a) (WD 41 (nW 0x19defc90e5) (WD 28 (WD 46 (jI 2692115 0x23fe9d71cc1f4a90ccb59f468660fa1f4eb8112b4e5e9d719dc8c3f7e739f71cebfc7dc699f46862569ea8bd71a3ae5cc1c1e9259b0838f) (WD 47 (jI 2680082 0xcf259b080510dea042678ca4a5e12cad78b83f05bc7fa67627e9442fde3a1ec0ba7ff07e2c13d0422cad74f07e0ef1fedbc1fae12219055f) JM)) (WD 47 (jI 3101715 0x9b44b5fc15e03a15bec6e5bb11995e1eee16fb1b870187e06030ff2c061f9724afe760c5ef75bead15576f0f770e030ffa8464fc76162b18464fd380c3f038f) JM))))))) (WD 21 (WD 42 (jI 2409745 0x41226d8f83c268afe30426632cad612cad60e0f3383c3489b6163b4e11f71e5f867a163b4eebff25bfe3c1ebcb9c3055f) (WD 51 (nF3 0x4152e71a1c2621be8c70990e575f0caebe04384d8e0f0d52e70a737e13ee3cb9ce0539bf73bf3c7ce28a5bc5c1e085f) (WD 39 (jI 2286736 0x769e848ee472b60436c082d8101dc8ea70789dc81db2da0ee40e77a14cf133cf91f71e6e7384e0f021f) (WD 40 (WD 41 JN (jI 2421524 0x7f491220707a21407a4b4aea302728501c0e0f2383e6383c027ee401fb8ebf83b4ee403b1e8c09cb83f5caba642fdd8e0f017e99e7c157)) (WD 41 JN (jI 3097363 0x5601bf758384ced4d6c9fc9ddac1f07b319d7664fe4eccd13481344d3a9a2695c0d2939a2693bdf319d765344d3cb06de9adb015ba66a1764d57e02fd5a2aac157)))))) (WD 21 (WD 24 (WD 48 (WD 52 (jI 2540560 0x1a0fb8e249a1e07d257447c6e62cad622cad61c1ece0f0f0784fa4ae520375cefb5a01bc1ac7819f21d033e0f042f) (WD 53 JO (jI 2414095 0x6d6b449274f0e1320cb2b582595ac07078c7078170785149ae5be92b72bf9976b058c7bcae0f232cd870))) (WD 43 (jI 2409744 0x446c65a58b818cb2b584b2b58383cce0f0783c51f71eb983eee7fec769d23632debd73c7c1e8cb3612c9f33055f) (WD 39 (jI 2409743 0x3415adb5096d8cb2b584b2b58383cce0f0783d17d256e7fe65dae22935ce7c69c7c1e8cb3612b18f7055f) (WD 42 (WD 47 (WS 14 7 0xc0cc12185e30da856a152c33) (nW 0x793f1c2023)) (nEC 0x19e966c2015031524c688d656bc2b2b5e0e0fcce0fc1e0fc53ee3f76bf150310f2a3eac68e142828023e0fd76062f055f))))) (WD 28 (WD 48 (WD 52 (jI 3085584 0x99a1ca8fa11780e90271bb7a88f6a8c637d8de11bec6f0464fcc8c9f83193f0538ddbdd3fdac2c6cf12541792142931c64fd10901bb061f) (WD 53 JO (nNB 0x1b5ad49274f384c8cb2b589656b0707b1c1e170794526bdbe92b72be65dac58c7b825f707a659b0838f))) (WD 43 (jI 2409744 0x446c65a58b818cb2b584b2b58383cce0f0783c51f71eb983eee7fec769d23632debd73c7c1e4cb3616c9f33055f) (WD 42 (WD 47 (WS 14 7 0xc0cc12185e30da854a15ac33) (nDo 0x3c9f50158)) (nEC 0x19e966c2015031524c688d656bc2b2b5e0e0fcce0fc1e0fc53ee3f76bf150310f2a3eac68e142828023e0fd76062f055f)))) (WD 42 (WD 47 (jI 394759 0x5260eb7f44c2e9f38) (nDo 0x3c9f50158)) (jI 2548752 0xc03fd2cd840540c6926344d656bc5656bc383f6707e1e0fca7dc7eedff951f6c68e14505004f83f48a818eb031782af)))) (WD 21 (WD 51 (jI 2283025 0x82a5ce30df461c2641caebe0caebe021c266383c0a1c260aa5ce0a737e09f71e2e7380a737ee77f3c7ce370797452dea) (WD 40 (WD 41 JP (jI 2417683 0x26885331992c61517921821ad9c5359094630c10c2a2f10a8bf3a8bd67a11d685b4bb3f909462545fd6a2f1d38b73a8bc05ff9b6f82af)) (WD 41 JP (jI 2831123 0x700ff2cd8465afe9d95af5780d5ee062f1b2b5e34d1b014d1b354d1b16d276187e6e37dc7e773f03178d346cf4383f9b9f36ec383f80bf490084157)))) (WD 21 JQ (WD 21 (WD 54 (WD 55 (jI 2229777 0x82a5cc61be88610990e575e0caebc0438498986b050e121a737c13ee38a19ce0539bee57f3c7c828a5ba41c1ebaa5cea) (jI 2962960 0x46367e160150a86205b42908b93abc522217e3ae4eaf2e78f558a3f47c0fb7c50e3f47ce57f64865e0cb2a2b97195b833f47e5eda14aa)) (WD 42 (WD 45 (WD 46 (WD 47 (jI 525064 0x49f1bcdea58ede053dc157) (jI 525448 0x18f9ceafa82049231823f)) (WD 24 (WD 39 (WD 48 (nNf 0x20d127ccc47be6b9a2dcc395690cc90cb099219607e8f39fa3c7332b254b2d3727f7e8f2cd8debebf47a35273894f7cd7055f) (nEC 0x4810a679ae7b0f1cd0d0c10c2860860a8bcea8bd1e9a47727fa8bcb4b9c31a4f99b4bcabd7517a3c344a5214cf055f)) (WD 47 JR (nW 0x793f1c2023))) (WD 47 JR (nDo 0x3c9f50158)))) (jI 263690 0x50c83e08ea7f458b811b2a)) (WD 55 (nF3 0x4152e730df46384c872baf86575f021c26e4384c69cdf84fb8f2e73814e6fdcafcf1f30b83d74c35e2e0f5d52e7055f) (jI 2962704 0x466cfc2c0542a1882da1488b93abca4442fceb93abe23f47c1f6f8a38fd1f395fb2432f09fa3f5e78f55b7195b867e8fd7b6852055f)))) (WD 21 JS (WD 21 (WD 42 (WD 47 (nCA 0x2432ed06ceb7f0940a9f) (nDo 0x3c9f501b5)) (WD 51 (nF3 0x4152e71a1c2621be8c70990e575f0caebe04384d8e0f0d52e70a737e13ee3cb9ce0539bf73bf3c7ce28a5bc5c1e085f) (WD 40 (WD 41 JP (jI 2417683 0x4d10a6633258c2a2f2430435b38a6b2128c618218545e21517e7517acf423ad0b69763fcdb7c6425189517f5a8bc74e2dcea2f042f)) (WD 41 JP (jI 2831123 0xe01fe59b08cb5fd3b2b5eaf01abdc0c5e3656bc69a36029a366a9a362da4ec30fcdc6fb8fcedfa48042703178d346cf4383f9b9f36ec383f8217))))) (WD 21 JT (WD 39 (WD 51 (nF3 0x4152e730df46384c872baf86575f021c26e4384c2a9738539bf3e73814e6fc6986bb99f9e3e773ee3d6e0f5dc1e055f) (WD 42 (WD 45 (WD 46 (WD 56 (WD 47 (nCA 0x2432ed1d8fe1285609df) (nNb 0x1140478e67b1000cba015f)) (WD 57 (WD 47 (nAU 0x6762774ff921609df) (jI 3085587 0x4cd0ec4fd08bc07482327e5294db38c6fb1bc237d8de08c9f83193f081193fc7193f16327e3c4f737b97f8464ffce002ecc29c6ede1ba8dcf9a801ab8e327e085f)) (jI 3085587 0x4cd0ec4fd08bc07482327e5294db38c6fb1bc237d8de08c9f83193f05ee9acc9193f16327e384f15db97ffba6b386002ece69c6ede1ba8dcf9a801ab8e327e085f))) (WD 24 (WD 48 (nEC 0x47a4f99808533cd73d878e686860861430430545e7545e090a67a518aa4b3f626e7fe9094712f2af5d45ebd45e055f) (nEC 0x4810a679ae7b0f1cd0d0c10c2860860a8bcea8bc1214cf7f4d23b9ffa5ce18d27ccda5e55eba8bd1e1a252d45e055f)) JL)) (jI 2548879 0x235b0233dbe3216c0f33dbe384f39335b42904f39339de86086b3258e440f0e44794e6210e63517aea2f015f)) (nF8 0x23d519880ee479a06b0f1cd0dedf185edf1c4ee47850c109e6994850c10b9dfd45e8daeaf2af2af5d45ebd45e055f))) (WD 42 (WD 47 (nCA 0x2432ed06ceb7f0940a9f) (nW 0x793f1c2023)) (WD 51 (nF3 0x4152e71a1c2621be8c70990e575f0caebe04384e0a9738539bf09f71e5ce7029cdfb9df9e3e714c35e2e0f5dc1e055f) (WD 41 JP (jI 2962704 0x119b4d1b01549ce209a652232432f2c899ef2b637af0b2432f7cd3290fa3a29dbfe8705585b1bd79cfd1f870fba7c67e8fd73f47e055f)))))))))))))))))))) (WD 45 (WD 21 JI (WD 21 JJ (WD 21 (jI 2544911 0x3d307dc07d256668e1f1c264670798e0f05c1e09f4958c3ee3cbca8faeafe30316f1656b3b83d79a6b3055f) (WD 21 (nBw 0x1eff81b5) (WD 21 (jI 1541 0x336f1ff76a) (WD 21 (WD 43 (jI 2540815 0xf4c1f70adec3a7381ecdc1e670783c1e287dc797951f5d5fc6062c6b7b0eb1656b1e5fa38f83d79a6b3055f) (WD 24 (nNP 0x11a2f2ae1665405077f35cf61e39a3545e6545e0d45e8b5a01ba5fa42518d41dfd6860867a8bd1d4d75061f) (WD 46 (jI 3220495 0x3b68abf5e448d057a07f9b336e86bc7f20b9b4bbf66977e1d2efced7cd61636330730733fcd99d94f153df4bbf011f0d8299830f) (WD 49 (jI 2548752 0x268bcab9283bfb5cf63c734d517b2a2f0d45ed6e72f16e72f73ffc344aacca850792cd41dfed0c10dea2f042f) (jI 2540559 0x3fd307dc0fa4ae8ce71db83d9c1e1e0f287dc7ba9fe547d71818b33e92bb1656b19a6b31318933e0f042f))))) (WD 21 (jI 3085583 0x13343951f422f01d204e376f324e4438e980e3464fcc8c9f83193f0538ddbca120376ebff125416f1bec6f3c64fd76b0b1b055f) (WD 21 (WD 28 (WD 48 (jI 2958351 0x236c62a81549ce2086fc4da2dcf1cab4e67e8fd8fd1f85fa3f0a1bf1333535d77ac2c6dcffb637af02bec90cbddfa3f042f) (jI 2409486 0xd056b7a84b6db83d9c1e1e0f28a4d7b7d256e7fccbb5815f2cad667c69cf83d32cd8758c7b82af)) (WD 49 (jI 2814992 0x86863b4e43fa8dd123a66dfa3d9fa3c3fa3ca14e5fbb67ade2d9eb7b9ffa939c40bf99219663f92f9fe8f48fea37a6c6f582af) JU)) (WD 21 (jI 2958607 0x233631540552738810df899a2dcf0e55a719fa3f31fa3f05fa3f050df898cd4d75bb1fb637af7b2432f3bf47ebeb0b1b055f) (WD 21 JQ (WD 21 (WD 24 (nNP 0x11a2f2ae1665405077f35cf61e39a3545e6545e0d45e8b5a01ba5fa4251bd0c10cf517a3a9aea55077f055f) (WD 46 (jI 3220751 0x3b3455faf2123415e80ff36666e86bc3f905c6d2efccd2efc1d2efced7e6b0b1b0cc1cc1de53c54f3e977e886c14cca7f9b33055f) (WD 49 (nRt 0x83425ce1115f06668b730e55a467e8f31fa3c17e8f1441e4b5be029ae77f52738946c6f5899219677e8f5caf833055f) (jI 2540815 0xf4c1f701f495a8ce71cdc1e670783c1e287dc7ba9ff2a3e9c6062de2cad619a6b3098c498f83d73e92b055f)))) (WD 21 JS (WD 21 (WD 46 (WD 47 (jI 2954255 0x9b472a3e89780e909c6eded27221ce980e68c9fb2327e18c9f8671bb79e2095f75bfac2c6ccf0f7780ff37d8def193f042f) (jI 3085582 0x266872a3e845e03a56aa7cce68c9f99193f06327e767f7f9b330a71bb786ea373de37d8de352a6571c64fd7889cef055f)) (WD 28 (WD 48 (nRt 0x41a24f9988f7cd7345b9872ad233f4798fd1e0bf47827be6bbd3b5b373ff3637aea648659dfa3c9a939c5a6656055f) (nNP 0x2408533cd73d878e68d5179951783517824299e32f2af5f22f3b9ffa5ce18d27cce2860867a8bc9e1a25071f)) (WD 49 (jI 2819087 0x8684b9c2457c19b45b98e55a4cfd1ec7e8f0bf479441e4bb7c0535cefd49ce2a3637a811f32432ddfa3d257c19838f) JU))) (WD 21 (nG 0x82ac0a) (WD 39 (nF8 0x23d2e70810a679ae7b0f1cd1aa2f3aa2f050a678521289e31548521288ebb37bb1faf2af1c30433d45ebd45e055f) (WD 46 (WD 47 (jI 2954511 0x99a3b13f425e03a4141a7bcd31ae1c74c071a327e7464fc1a0d3de3ca39beeb7fbbfe6c6787bbde6fb1bcf193f5e327e055f) (jI 3085326 0x4da1d89fa22f01d36ae00ced193f7464fcecfe08f8cc541a7bc6fbcb3ee3083bcc6fb1bcd51a15ce327e02ff193f02af)) (WD 28 (WD 48 (nRt 0x41a24f9988f7cd7345b9872ad233f479cfd1e09ef9aef52cb4dcffcd8deb8999586648659dfa3c9a939c5afd1e055f) (nNP 0x2408533cd73d878e68d5179d517824299e32f2af5f4d23b9ffa5ce18d27cce2860867a8bc9e1a256d45e055f)) (nRt 0xb3ce1a25010a67e6b9ef0f1cdc6a8bf3aa2fc52f2afd76277cba3f88c55212534ede860879ea2fc9214cfdb517e055f)))))))))))))))))) (nF8 0x2410a679ae7b0f1cd1aa2f32a2f06a2f050a67864f99857957963154864f998f4253a5fcb9c37c30433d45e085f))) (WD 28 (jI 2278416 0x693324da333084ccd656b1595ac383d9c1e1e0f19818a278f9b9818a733cfbb7f8c68d783d2d824838f) (WD 44 (WD 45 (WD 49 (nNB 0x1b5ad49274f384c8cb2b589656b0707b1c1e170794526bdbe92b73bf2cd85cc0c5811f631eeae0f042f) (WD 58 (WD 59 (nB8 0x347aa6391fed39255f38) (jI 2807059 0xdad69a8197f8c1656b082cad607078444e46811391b111391a522e2b42e0f140a4d718966c2e47f1391b84e2023c9f435f340472c6e0f2489c8d071f)) (jI 2553360 0x21e63b4e049a10c3bd061b1cd06860860a182180a8bc62a2f02a8bc297957863470a3e65e2b8bfd2128f1545e264d0b8))) (nE5 0x340a81898f9168c42678ecad786cad78383f3383f0783f0e59b085f71f9e59b08e76dcba5fb60938c62a92f07e495031071f)) (WD 45 (WD 37 (WD 49 (jI 2413587 0x370fa2707988b379c2646595ac4b2b58383c2e0f3383cae0f28999777d2562fa4adcffcb3617303163c1f00ff5ccaeae0f042f) (WD 51 (jI 2544914 0x2078cce61a9631c26436049f0b024f812ed4c2e0f19c1e2a5da9943ee3c6966c2799179733f49f335b105f8783eab83c93aa47071f) (WD 41 (nW 0x19defc90e5) (jI 2282640 0x769e848ee472595ac45b030595ac0ee4757078bb9003ee3cfb90199e7ce77db2dae8533aa886e2e0f021f)))) (jI 2552849 0xc03fd2cd840540c587c8b4e13399c1f85c1f99c1f95c1f94fb8fefb13f5d2fb03178f07f6acad78a3154ab83f4efd8038f)) (nNF 0x340a81898f9168e13387656bc3656bc0e0fc1707e3383f15c1f872cd842fb8fcf2cd847578e5d2fdb0498783f9f18aa4ae0fc9dfb0071f))))) (WD 45 (WD 39 (nHm 0x803fd2e708214cfa0d4470c10c618218545eca8bc3517850a678a425178c552290944e9107bb1f5e55ef73d8ea2f042f) (WD 46 (WD 60 (jI 2954512 0x133472a3e84bc0748271bb7b23983b84df63784df63782327e6464fc18c9f8338ddbc788257dc9ff5858df4f0f77ce4e4438e327e085f) (WD 61 (WD 62 (jI 3085583 0x4cd0e547d08bc074bc6fb1bc237d8de08c9f99193f06327e72bf553e670a9532b85fe6ccf69c6ede1ba8dcf5c44e77ae327e085f) (WD 63 (jI 2954256 0x4da3951f44bc07484e376fe37d8de26fb1bc2327ec8c9f86327e19c6ede788257dc6feb0b1b18e60ee087cf0f77813f93910e7193f042f) (jI 3085327 0x4da1ca8fa22f01d36aa7cce637d8de237d8de1193f6464fc3193f393f7f9b33352a65703be9c6ede3751b9f71139df7193f042f))) (jI 3220496 0x76d157ebc891a0af40ff3667421338ca78a9e253c54f0d2efd9a5df874bbf09fe6ccdcaff435e03be6b0b1b1983983d86c14cef4bbf042f))) (WD 28 (jI 2814992 0x21a12e70915f067427d466486589921961fa3d9fa3c3fa3c257c199883c976f80a6ba3f1b1bd40af822dce7fa3d352738838f) (nNf 0x59e70d12808533f506a38686087850c10f0545f99517e0d45f8a5e55faeafd79747f118aa424a69dcee7bc3a8bf248533f071f)))) (nE5 0x2410a67a83510e182186182182a2f32a2f06a2f050a67864f99857957963154864f998f4253a5fcb9c39dcf61d45e085f))) (WD 33 (WD 35 (WD 51 (WD 64 (WD 28 (jI 2233871 0x84a5d631d13a1842661acad60acad668383e1ca5d609656a09f71e39656a1d378adfffa5487d0383c97a2278) (jI 2422287 0x104a5d63744e06426419656b04b2b59a383c2d95a03f71c19e8890ecad039089edfff52a43e87071294baf8)) (WD 21 JI (WD 21 JJ (WD 21 (jI 398861 0x28704e3c0c0482820aa0e8239dfeee6a) (WD 21 (WD 49 (jI 2278542 0xcd3c65f90c5656b0595adb83c4595a81c2266595a8cb31e73bde889d5743c5c1d70ef9815f) (nNO 0x128a6f166206bf1cb3e78659f3c0a6f16c0545f2a59f384bcabce967cee0fee195f95378b1a5abcec68c8c60545f71c137055f)) (WD 21 (nI 0x82a880c2c) (WD 21 (jI 2229776 0x1494ba8dce1b0fb8560f70ac094ba980e0f15dc2a09f71c3382683cef405dc2ae77f94babfbd810c0e0ebe7456a) (WD 21 (WD 38 (nJ1 0x14233791a91ce25879c618e68f61090ec21205239d815178e33790cb3e615e55cb2d5e0659f376ff5239d20a8bdd52dd055f) (WD 65 (jI 132618 0xc107020081c6ff6ddaa) JV)) (WD 21 (WD 44 (WD 49 (jI 2409743 0x512975991f1b8ddc2b85dc2b812975b383c71f71eb967cedffe577ff294bac72cd8768740c6e0ebbb857055f) (jI 529169 0x9587184a75a952c707d2067ce20279c08f0237)) (jI 2549011 0xd0e0fc38db2f31ea7e8f9c37c3ce1be08db2f0f07e3707e4a59b084fb8fce966c23525f96fff94a61cc6d97b4383fe26a05a3707d750a1b055f)) (WD 21 (WD 38 (nF3 0x414a771a10e621918c70990e6ddf0cdbbe0421cd8e0f0d4a770a6dde13ee3cb42e0536ef76ff421cd27075d0f17055f) (WD 65 (jI 2545168 0x81dc2b8695a8610cda98709906c255e0b09578095a866383c19dc2b861f71e1a59b0b85fd84abdb4ad438ce0e5e59d26a) JV)) (WD 21 JQ (WD 21 (WD 44 (WD 66 (nRP 0x483df661b195a112d2a18639a1f499e0f499e03195a60545e2cb3e60af2ae2cb5780cb3e6dfff21e2dd632b630545d77becea) (WD 38 (nF3 0x414a771a10e621918c70990e6ddf0cdbbe0421cd8e0f1536ef09f71e5a17032303850f1776bf421cd27075d4a77055f) (WD 36 (jI 398603 0xa38c0e0c09ce7cedd909b5055f) (WD 49 (jI 2364304 0x474b4ae4b2b58336a641099b2cad612d2b94b4ae52cc784eceec7dc79d4f2cd8670e3fa595ace12af40383c10f) (nMv 0x1494ba98620a3ee1587b856094bab01c1e5770a84fb8e338268ddc2ae0ff9d15cca5d47cef4d881ac60707085f))))) (WD 66 (jI 2417939 0x241efb38d8cad8896958f1cd0fa4cf87a4cf818cad86a2f1aa2f2668038579579692fc866803b7ff92b37eb195b68a8bfaaa2ebb8b07055f) (WD 36 (jI 398603 0xa38c0e0c09ce7cedd909b5055f) (nRh 0xd0707e19e889886e7b47099c3966c30cb36180f444c2e0fc6707e4a59b084fb8fcf3b2b61525f9703f44045c9e889b783f9ea14365383e085f)))) (WD 21 JS (WD 21 (WD 42 (WD 47 (nCA 0x2432ed06ceb7f0940a9f) (WD 49 (jI 2278542 0xcd3c65f90c5656b0595adb83c4595aa1656a32cc79cef7a22461df3b5743c5c1d69e6f815f) (jI 2557200 0x2514de2cc40d7e3967cf0cb3e7814de2d8545e2a59f38662ec74b3e7707f70cafca9bc58d2d5e47c136be8c8862a2e085f))) (WD 38 (nRD 0x43d4a773421cc86463384c8e6ddf19b77c10873c7078d4a7714dbbc4fb8f5a170536ef75fe878bba10e72707042f) (WD 65 (jI 2544912 0x81dc2b8d2b50c4336a6384c86c255e1612af0256a1b1c1e19dc2b8c3ee3c6966c2e17ec255fb4ad438cb3a4c4e0e085f) JV))) (WD 21 JT (WD 66 (WD 42 JW (nF3 0x414a771a10e621918c70990e6ddf0cdbbe0421ce0a53b8536ef09f71e5a17029b77b9dfa10e714acde27075dc1e055f)) (WD 56 (WD 40 (jI 529676 0x28e11cf060444acae2fe4d29ab30a1f) (jI 2696468 0xd1af53427a22464e00c8d2cd8614b36181e8890abd4d015ea6e2af534b966c017dc7c7966c03a4bf0dffea2b61cbd112ad7a9bd293b4918383ebdeb1a055f)) (WD 39 (nRh 0xd0529df1a10e7886463c7099c39b77f0cdbbf810873c2e0fc6707e3a5caf852cd852966c23525f96f7f285c9f07f250873ee7dc7eb383e085f) (WD 47 (jI 398347 0xacef0c1742a72e1fc03bf3c85ef) (jI 2549011 0xd0e0fca3d4fd1cb3618659b0c07a2261e0fc6e0fc53d1131a59b0a52cd846a4bf2dffe8808af0e0ff49e8899d4286de237b673502d1b83e085f)))))))))))))))))))) (WD 21 JI (WD 21 JJ (WD 21 (WD 37 (WD 40 (WD 41 JX (jI 2544914 0x1e9a00e0275af20b2b584f0d1c709914595ac22cad6070785c1f0dc1e392cc78c3ee3cbd197aecfe2cad610707f69c1d782527055f)) (WD 41 JX (nNj 0xcf966c0196bf83b2b5c53a44acb656b83656b832d7f009691d8a5afe0c9663f0d267c3bee3e773fb2b5c19691dd27062d8c1c1f5c8a1a1055f))) (jI 2553102 0x794de2809663cc7160e3213298e0f0c9663c365681fb8e2c434686cad1dcfc595ace1c1d753e2f055f)) (WD 21 (WD 28 (jI 2278286 0x669e65f90cacad61656bdc1e4595a83844d9656a6598f3b9d5d0f2e0e8f444e877cc0af) (WD 44 (WD 49 (nRe 0x209695c4595ac92623cc595ac12cf9c52cf9c93401cc3ee3ce978b2b58a59b0a4b3e7c23bad880707a12cc7b30957815f) (WD 67 (nRe 0x104b4ae22cad60f5c0620426662cad604b4ae24b4ae5d37ae61f71e3fbcfe703f0957c07f8b2b58d958ea25a57d3105f821f) (WD 59 (nAg 0x83b216183882a) (jI 2831890 0x71f2cd840cb5fd07656bc2a5afee3d95af034d1b0029a36615346c0b4d1b03bee3f0e990908299090b7bfc383f8fa68d9cfb2b5e7d1ce57343f3738)))) (WD 37 (WD 29 (jI 2278286 0x334f32fc865656b0b2b5ee0f22cad41c226cb2b532cc79dceae87970737a22403f877cc0af) (WD 49 (jI 2413841 0x452d2b8cb2b5964c479cb2b581c1e3383cb1f71e79a00e19a00ee6fe595ac72cd853c1f463bad8ce0e3a76777e12af055f) (WD 41 JX (jI 2552850 0x803fd84abc7f158d0c10d57524d50c10c50c10c151799517acbcabde1759c61759dcffd184ccd45f2a1821dab87b9951738a85b83af)))) (jI 2552848 0xc03fc7a22437ec28d972e1c1f99c1fa4b2b5c4fb8fdcb2b5ce3dc35d3ff07f6acad799707d99c1f4b7986a4d7482af)))) (WD 21 (jI 2545166 0x81dc2b882cad60bd701870990e2cad65b83c19dc2b861f71e1a59b08f2ce92e67f1656b8ce0e5d84abea) (WD 21 (WD 37 (WD 47 (WD 40 (WD 41 JX (jI 2544658 0xff4d0070275af41656b13c347384c94595ac4595ac1c1e2e0f8dc1e72598f3920b75e8cbd74ff04a4f62cad620e0ffa707042f)) (WD 41 JX (nKI 0xc03fe59b00cb5fc3b2b5ca74895ad95ae1b2b5c32d7f012d23b296bf864b31f8d267c7323f85d6f9143437656b865a477938316cc1c1f042f))) (WD 44 (WD 54 (jI 2499726 0x19c7a2255494bc5656bc1656bda3dc348b2b5c46316c8b2b5ce5fc4346b2bd4dda502f881c1fd86fd8815f) (WD 42 (WD 45 (WD 24 (nJ6 0x10f4ea4666463656a0b2b50bd3a85e9d4eec6cd268039c9f888534ad431b2b507a75a188f788383a259b0818f) (jI 132490 0x92023adf182a2a095)) (jI 263309 0x5344550f00e5fb086337b015f)) (jI 2557070 0x33fa2215494bc5656bc1656be4b2b5c718b44595ae72fce0fccaf53691ee1ac940be2383eb6fd8015f))) (WD 66 (WD 45 (nSE 0x26d0e8cbd11780e908c9fa93e1f9cc6fb1bc46fb1bca327e68c9fb5f924bdc2fa575d7825f74d6f33b1c3cf10464ff023e99dfae68c9f042f) (nE5 0x12151794ccc8c70c10c30c10c55178d517933401c65eebc7497e433401dbffcce71825fc6e5f1a360308a8bf8acf871aa2e085f)) (WD 68 (WD 39 (WD 45 (WD 24 (jI 2831888 0x206a56a105d8c0c30371306255a41e486503921941763030dd8c0c68413b129f6f9b77ff7239adc90ca05d8c0f541fa391a939c70) JL) (nHm 0x4021e739fd925b1e39a38608630c10c8e73fb1ce7f995a86f26ba4656a19e84a6efe5e87c16fd2a431739ff2bcabed517042f)) (WD 29 (jI 2278417 0x1b2dc2e0f52b9066b2b58acad65c1e6e0f49656b2595a9cb31ee87deb5350e0fe5157f74ed3cdc1cef44483af) (nK 0x83a60fa221831058))) (WD 45 (WD 24 (WD 46 (jI 2540941 0xc1ecce6522eb08b2b580595ad710c5e703fc1ea3ca7780f6c6c1237469501b70b8390966c38) (WD 48 (nF6 0x6c3e8c834ec2595ac0595ad696b3c8f6c6cddfdc1e99656b02f46759ec0709c1c8966c38) (jI 2426253 0x6d25283656a0595a96d2ee24d007377f0e0f4d08d40e73f01e9d4a940b041c1c8966c38))) (WD 29 (nF6 0x6c3e8c834ec2595ac0595ae0f6c6cddfdc1ea2f46709656b49ec0709c1c3966c244b59f8) (nLZ 0x24f27cb944095))) (nRR 0x66d252f0d95af0595af4cb36124b3610d25f9377f0e0fe118c5b27dc7e1abade9940be10707eb34bbf5)))))) (WD 42 (WD 43 (nCq 0x49c33aff401b6d5) (WD 44 (WD 45 (WD 46 (WD 47 (jI 525064 0x93e379bd4b1d6e782a7) (jI 525448 0x18f9ceafa82049231823f)) (WD 49 (jI 2823181 0x21b4a901152b86c37131a55a404fcfd1e7eb72add697d73bf52738a8c90caa54ae1d992196e3f47042f) (jI 263051 0x338952763f336c06f80af))) (jI 2143502 0x20940b5084ce61c1f2e48942fb8f2e54d439225753fdf6f8d281612884d95acfc1d792c055f)) (WD 45 (WD 46 (WD 47 (jI 2954255 0x26d1d197a25e03a4268f17b48e7873a603a2327e68c9faf13cefbadfd7d83666fb1bc42327f8caebafb37d8dee8c9f042f) (jI 3085327 0x9b43a32f445e03a42327ea4f87e788c9f9a327ed7e492f757ee9ade6295d75e363879e208c9ffa37d8de699dfae68c9f042f)) (WD 49 (jI 2823183 0x436952022a570d86e2634ab4a0fd1e63f47afadcab799a75cefd49ce2a324329bf47c24cc51d992196e3f47042f) (jI 2233485 0x1ddc2b55252e41c1f33ee3ced7bb0b5eece7fd7a9a6b2b5bacad62940b881c1f6739f815f))) (jI 2147600 0x104a05a842668e0f1b83c9c91285f71e5ca9a8757761cca3a7fefb7c2383f09dfad7656b3b83ae92c055f)))) (jI 2233485 0x1d297555252e41c1f22cad40fb8f2af5340b2b53afeb927a2cad62940b881c1f6739f815f))) (WD 21 (WD 37 (WD 41 JX (jI 529803 0xa2c09008e0b803b1f873cf5)) (jI 2233614 0x1e5239810a0331d7de3084ce60e0f8d0a030ab4f613ee3cba42e855a7b773f595ace0707dd4f8b055f)) (WD 21 (WD 24 (WD 48 (WD 39 (WD 52 (nRg 0x1e967ce03befb519ce38c595ac22cad6de0f0cefbed3c387ae77f2dce67ad3df887dc79cc624c6e0e085f) (nE6 0x23cd1f5c1a448c314463c7343430430a1821b6a2f0f4893eb4f7dcbfd0c10f25e55eb545d10fac5061f)) (WD 52 (nRg 0x1e967ce03befb519ce38c595ac22cad6de0f0cefbec61f71e5e1c3d73bf96e733d69efe4c624c6e0e085f) (WD 53 (WD 58 (jI 3097614 0x26d70e1e0de03a012baebe8912c8cf7d8dc3bec6ed1193f1a575d7b9bf67f79b983e40b037e8913a721b313308c9f042f) (nCT 0x206b47d60be5750d279a83255a41992196099219668fd1e0fe5750692178767afbc167afbdc6fe64865e21fa391a939c70)) (jI 2413966 0x361f44210be184c82595ac0595acce0f0c4ccb8ddf7d81df7d9cbf98efb02f46791c1c8966c38)))) (WD 39 (WD 44 (nJ6 0x10f4ea4666463656a0b2b50bd3a85e9d45110a977df673fda3eb9fa7591f71c6c47bc41c1d12cd84a56a1815f) (WD 68 (WD 45 (jI 2819600 0x206895a8611d8c0e31b898395690664865826486584763038c76303869f6f9928276703fc36db769921960bb181ea9fa391a939c70) (jI 2413709 0x361f4c834ec4b2b581656b6707a5df7d9d2f31df6a2665ccf60389c1d12cd8497a33815f)) (WD 46 (jI 2557326 0x11a52e867386f09656b80b2b5d34594096f285459437bf1c1f554ac2d4dec0e10e0f21141ac552b875) (jI 2426253 0x1b494a0d95a81656a84d007377f0e0f4d297585e9d467dc70e502c107072259b08b9cfd5)))) (WD 47 (nBw 0x1d5f8335) (jI 2413709 0x361f4c834ec4b2b581656b6707a5df7d9d0f31df6e3d58ccf60389c1d12cd848b2b5815f)))) (WD 28 (WD 48 (WD 52 (nRg 0x1e967ce03befb519ce38c595ac22cad6de0f0cefbec61f71e5e1c3d73bf96e733d69efe4c624c6e0e085f) (WD 53 (WD 58 (jI 3098126 0x98d70e1e03780e8012baebca244b230f7d8dc0efb1b8d1193f0695d75ee6ff67f79b260f902e321b3130c2327c8a244eb0) (nGF 0x86b47d62f95d4d279a8c9569199219626486590fd1e61fa3c27e8f9766e51a485e763bb3c58eecf71be64865831f0fd1d352738838f)) (jI 2413454 0x361f50842f984c89656b0595af383cc4ccbb77df61df7d9cbe63bec2f467025ce0e92cd840e7))) (WD 47 (nBw 0x1d5f8335) (jI 2413709 0x361f4c834ec4b2b581656b6707a5df7d9d0f31df767b01c4e0e4966c263d58c8b2b5815f))) (WD 44 (WD 45 (WD 49 (WD 54 (jI 2819342 0x59b707c09c344a027462d58e6e1a1821e143043db239e19c8e9c373ff8c890e27f25fdd517c927462dadc4e055f) (WD 47 (jI 2954510 0x2668e8cbd09780e904d1e2f348e7871d301c337d8de137d8df5c4f3bee7ff193f375f60d8cdf637dd193e4cd1e2f071f) (nGB 0x83d3a9333221595a81656a14b3e714b3e724d0073b1e966c2295a862b2b504b3e7c623dc20707277df47d8d9018f))) (WD 67 (nRe 0x104b4ae22cad60f5c0620426662cad604b4ae24b4ae5d37ae61f71e3fbcfe703f0957c07f8b2b58d958ea25a57d3105f821f) (WD 59 (nB8 0x347aa6391fed39255f38) (nKF 0x33e59b0065afe0ecad7152d7f67b2b5c196bf805346c8a5afe0d41dfe196bf877dc7ce17e1c1f9f4d1b37d95ae6a4488628e72b08df)))) (jI 2647186 0xcf00096bfa2595af247dbd99656bc096bfa24b5fd22933e912cc7c07dc7e64b31f39de595af59cb6c825afee10ed5620383fb5184c815f)) (WD 49 (WD 45 (WD 69 (WD 47 (jI 2954256 0x9b47465e89780e909a3c5ed239e1ce980e337d8de26fb1bca327e68c9faf13cefbadfd7d83666fb1bc42327f815f464fa6575d7838f) (jI 3085840 0x131a1d197a08bc07481193f149f0fce18df6378237d8de1464fc3464fce37f4aebafadd35bcc3b1c3cf041193fd14cefd70d193e45f924bf0)) (WD 48 (nNf 0x20d12b50c47630398dc4c395690cc90cb099219627e8f19fa3d74fb7cdcefea4e7109921967fd1f54fd1c937239ce8276061f) (nE7 0x1101ce7f1925b078e68343043050c10c2a8bc3545e2cbcabcbe70176ebfa56a1cfc344a0a95218e1517eaaa2e245e87f8))) (jI 2413710 0x1b0fa641a762595ac0b2b5b383c62665cddf7d83befb39ff2cd84cc77dc9ec071383ad7a33815f)) (WD 37 (WD 41 JP (WD 29 (nG 0x83a862) (jI 2552975 0x11d84abc3f15850c10c97524c90c10c10c10d55178cbcabd60241ce77d184cba1821aab87b895171fe2b01df))) (jI 2417680 0x1007fa9521039cfec92d8f1cd4545e6a8bd28608457957bfaab11b251ee7fe4d74c8a8bfd86086ea8ba4bd0f838f)))))) (WD 21 (WD 37 (WD 47 (WD 40 (WD 41 JX (nJ4 0x3d7731804a0590b2b59509914b2b584b2b580e0f09c1f0ce0f1fbf50dbde5978316ba7fa803b59656b0f07e68e0eb9e1a3055f)) (WD 41 JX (nKI 0xc03fe59b00cb5fc3b2b5ca74895ad95ae1b2b5c32d7f012d23b296bf864b31f8d267c7323f85d6f9143437656b865a477938316cc1c1f042f))) (jI 2688144 0x1ce4b0c52dfb11222bec52d7f6096bfb0dfb12b83f8896bfa2318b7225afe9cefdfb11abd4decf02b62707eb9663f815f)) (nE4 0x23d4a9080e73f9925b0f1cd4ea2f0ce73f850c10857957964d74850c10bb9fc30433aa2ebd3e2f055f)) (WD 21 JQ (WD 21 (WD 44 (WD 37 (WD 39 (WD 54 (jI 2368783 0x23d4a9080e73f98125b8c31cd8e1821861821b6c947950c109e4d74850c10b97fd3e2feaf2af582a2fb9ce7f055f) (WD 66 (WD 42 (nCQ 0x1e006fff17aa) (nJ3 0x23d4a9080e73f9925b0f1cd0e1821861821cd0c109e4d74850c10b97fd45ebd928f2af2af5aa2eb9ce7f055f)) (WD 45 (WD 47 (jI 2954254 0x4da3a32f44bc07484d1e2f691cf0e74c0719bec6f137d8deed7e327edd7d83666fb1bef13cefda327c05fe68f1782af) (WD 24 (nJ6 0x10f4ea4666463656a0b2b50bd3a85e9d4eec6cd268039c9f888534ad431b2b507a75a188f788383a259b0818f) JL)) (jI 398221 0x22a86a231cae00bf25b21f29011f)))) (WD 65 (WD 55 (WD 54 (jI 2496016 0x20770ae30cda986042661b095782c255e0256a199306d20a56a18a1f71e1a59b0b85fd84abd34ad430659d26900e0f5cee15ea) (WD 42 (WD 45 (WD 49 (jI 2413840 0x83b857319b531c2643c255e1c255e095a86e95a8651f71eb9a00ee47f2b50c2e0f2659b09f0957dce0ebbb857055f) (WD 67 (jI 2696337 0x67966c012d7f06cad702faa1c442671d95ae096bf832d7f19f71f1c5c2208b8446f7e8c2679987b12b2b5cc96bfba5346c821f) (WD 59 (jI 2688527 0x1e4de17007d25631a387c3109907656a06cad42a77bccf7dc7385fc383c7cef79d37627e8f656a053bde768fa4aea) (jI 2831889 0x71f2cd840cb5fd07656bc2a5afee3d95af034d1b0029a36615346c1afb8fc5bb13f6de7f0e0fe3e9a367269a3605b2b5e7d1ce576c3f372a)))) (nH7 0x9483409343601cbe52b032a22011f)) (jI 2544912 0x81dc2b9866d4c70990d84abc2c255e04ad437256a1943ee3c6966c2e17ec255f34ad430b83d79836989c1d73b857055f))) (WD 45 (WD 66 (jI 3221006 0x763454a972091a0af403c65b98cb79783f905c194f153c129e2a79ba5df9c7fe67f79ba647690e5866ceccb6977cb9e32dcea) (WD 54 (nRx 0x2cf3868941ce7f8c24b786639b8686087850c10f6d74c7272f2afdc3fe4d745ea54b98f8b3ab8a8bebf39fe055f) (WD 47 (nKQ 0x266ba32f03780e802d8a3399934fdc62980e1efb1b83bec6eac62e43b87fb7d8dae2327e6cae761ec2327d75b1467055f) (jI 2499728 0x19d2cd8412d7f45656bca3edecd656bc12d7f452d7f49499f66598fce47acad7bd184c94b5fda3212c9c3b55881c1f821f)))) (WD 29 (jI 2544529 0x131675f947d8d9e79a3fddf7679e611f628fb2066573a5ecf3cc04f70caf11f742aacf2e195e4e690cd45cf868940ef) (jI 2765711 0x2312ce9253036f3e9fa2a534cf5fa7e8b408c9fabc0749ccfe9fa2809fb2214d37930cec8852542d39202327b4c0dbc0ef)))) (jI 2556815 0x263f153430435a44e6860874a8bc9260ac7d958911d3866a31093056703c982b80de8608603fd02c88a8b810f))) (WD 54 (jI 2778638 0x8c68935d20a259b203dc7a6303713e189569e9f351d62b2432e0b454d63b2432ee5ffd6d1ae1c90cbc707e8fd77b8f4ea) (WD 45 (WD 46 (WD 47 (jI 2954509 0x2668e8cbd09780e904d1e2f348e7871d301dbc4f3bee7ff193f375f60d8cdf637bcdf6379d193ebcd1e2f055f) (jI 3036300 0x9983a32f405e03a554fb39fa1382bce7781193fb3db7398268f1785b1467b8df6378a8aa6b8808c9f821f)) (WD 49 (jI 2823437 0x83695201152b8661b898695696fadca5bccd3ae4fe7e8f26a4e7128c90cb132432ce3f475ca95c3055f) (nE4 0x23d4a9080e73f9925b0f1cd4ea2f150c108579579fab28869f17b9ffc9ae9bc30433aa2eb9ce7f055f))) (nE4 0x240e73f9925b0f1cd4ea2f1656a1857957964d748656a18c9f53a5fd2a437c30433aa2eb9ce7f055f)))) (WD 45 (WD 46 (WD 47 (jI 2954512 0x13347465e84bc0748268f179a473c38e980e19bec6f09bec6f1464fc68c9f9789e77dd6ff5f60d8cdf637842327fd5193ebcaebaf055f) (nSE 0x4da1d197a22f01d21193f527c3f398df63788df6379464fcd193f6bf2497babf74d6f314aebaf1b1c3cf10464ff023e99dfae68c9f042f)) (WD 24 (WD 39 (WD 48 (WD 52 (nSJ 0x1335d19781bc074013478bd44b39463df637077d8dc21193f18464fcd4b91d3a1fb5f60d9e1f622ce464fe89182498c2327d74aebaf055f) (nHx 0x20d68fac2f95d4693cd43255a4332432c264865887e8f187e8f4dae90f0b5d21ee67e64865bcfd1f25242f2c3f4746a4e712ecdca055f)) (nEC 0x901ce7f324b61e39a1a1821850c10c55178d517afce02ee7fea548634ad4318545fa4bcabd6a8ba3c344a517a1f055f)) (WD 69 (WD 47 JY (nSE 0x4da1d197a22f01d21193f527c3f398df63788df6379464fcd193f38df4aebaf057ee9ade6763879e208c9ff2fc925ee99dfae68c9f042f)) (WD 48 (nGE 0x106895a8623b181cc6e261cab4866486584c90cb13f478cfd1e9a7dbe614fb7cdd0fcc90cb3fe8f92827659fa3a35273894dc8e7055f) (nE7 0x1101ce7f1925b078e68343043050c10c2a8bc3545e2cbcabcbe70176ebfa56a1d2a548638545faaa8b91e1a25145e87ea)))) (WD 49 (WD 69 (WD 47 JY (jI 3085840 0x131a1d197a08bc07481193f149f0fce18df6378237d8de1464fc3464fce37f4aebafadd35bcc3b1c3cf041193fd14cefd70d193e45f924bf0)) (WD 48 (nGE 0x106895a8623b181cc6e261cab4866486584c90cb13f478cfd1e9a7dbe614fb7cdcffea4e7109921967fd1f54fd1d1413b14dc8e7055f) (nE7 0x1101ce7f1925b078e68343043050c10c2a8bc3545e2cbcabcbe70176ebfa56a1cfc344a0a95218e1517eaaa2e5c5e87ea))) (WD 37 (WD 41 JX (WD 29 (nG 0x83a862) (jI 2552976 0x11d84abc3f15850c10c97524c90c10c10c10d55178cbcabce0241c20241ce7fd184cba1821aab87b895171fe2b01df))) (nEC 0x8f4ad4300e73f9925b0f1cd22a2f1aa2f2cbcabcf385a619c2d373ff49ae93a1821842a2fda860867545d717a1f055f))))) (WD 37 (WD 42 (WD 68 (WD 36 (nNY 0x1440c48f88defc05be8a75c2046f) (nHo 0x686fd818dcf68e13387656bc3656bc5bf606dfb04cb3610bee3f3cb3611d25f96eff6f3005bf7a226137ec6f935d25383e085f)) (WD 39 (jI 2290832 0x15ce7c4c4142fc540fc541ce7d0ee159d7a9a0ee159bdf1c1e021fce7cb9d159623d17dc71a06b08707021f) (WD 70 (nH6 0x9483402386c0377c812eac4a22011f) (WD 36 (jI 525320 0x4944e6fd01bfa28ac09046f) (jI 2422031 0x3437ec0c6e7b47099c3b2b5e1b2b5f3966c217dc7e7966c23a4bf2dcffbf603707e05bf7a2271935d25383e085f))))) (WD 65 (WD 39 (nE5 0x23d4a9080e73f9925b0f1cd0e18218618218aa2f1aa2f250c109e4d74850c10babf8a8bf1d928f2af2af5aa2eb97a1f055f) (WD 55 (jI 2544914 0x20770ae619b531c2643612af0b0957812b50c2e0f19c1e2a56a1943ee3c6966c2e17ec255f34ad43af07c39836989c1d739c37055f) (jI 2409745 0x3473868b83c46e47252761276e4720e0f1b83cf966c2e67edc8e668333420e0fc74008ca34a2c6833346467546e0e085f))) (nNR 0x11aa85a1151788860865d2271d0c10c0545e3151792833361d0fb0e4d0c1372d10a0ccdb81fc199bed0c10daa8be8d02c862a2e085f))) (nF8 0x240e73f9925b0f1cd22a2f1aa2f2656a1857957964d748656a18f4253a5fd2a4308a8bf6c30433aa2eb97a1f055f)))) (WD 21 JS (WD 21 (WD 66 (WD 42 JW (WD 37 (WD 40 (WD 41 JX (WD 45 (nRE 0x3fdae4502502d254c584c8d401d1595ac654c07078b83e37079c77eb33ee3d605b5757ea00eae438232a608e0ffa707042f) (nNi 0x3db7ac6863fe801c1fe47d514d68bd2f57d514c5f54530383fc4e0ff8ce0ff49c9b6a2f8b19ce4db5753f2cc7fbbea8a63c1ff948fd9339aa7bcc707f042f))) (WD 41 JX (jI 2831122 0xe01fe59b08cb5fd3b2b5eae912bdb2b5e3656bc68c26028c266a8c262d88cc30c49c6fb8fcedfa40fc26cad78d184ce027b8316ec1c1f8217))) (nE4 0x23d4a9080e73f9925b0f1cd4ea2f0ce73f850c10857957964d74850c10baffd3e2f4c30433aa2e085f))) (WD 47 (jI 2544910 0xf4b3e70238d899eed2c70990c595ac22cad6d707868e3623c82252f0e1eb81f8595a825fdc34aece0e085f) (WD 28 (jI 2278286 0x334f32fc865656b0b2b5ee0f22cad61656a6598f3a1e1df3017d5d0f2e0e8f444e4f37c0af) (WD 44 (WD 49 (nM9 0x212d2b12cad4a4c4732cad412d2b14b4ac93b3b74b31c12cc739be595a8cb360384ab94b4af11dd6880e0f745c7815f) (WD 67 (nRe 0x104b4ae22cad60f5c0620426662cad604b4ae24b4ae5d37ae61f71e3fbcfe703f0957c07f8b2b58d958ea25a57d3105f821f) (WD 59 (nGv 0x3a5fac2595) (jI 2831889 0x71f2cd840cb5fd07656bc2a5afee3d95af034d1b0029a36615346c0b4d1b03bee3f1699090b79fc383f8fa68d9cfb2b5e7d1ce57343f3738)))) (WD 37 (WD 29 (jI 2278542 0xcd3c65f90c5656b0595adb83c4595aa1656a32cc79d0f877ced5d0f17071bd112e9e6f815f) (WD 41 (nW 0x19defc90e5) (jI 2549010 0xcf4b3610a5afe8d656bcbd22565595af0acad78383f1b83f4fa32f43d197ae8ff4613250e0ff2acad7af8316c6e0f8ea4cfaf64259055f))) (jI 2552848 0xc03fc7a22437ec28d972e1c1f99c1fa4b2b5e4b2b5ce3dc35d0fa4d74af07f6acad799707d99c1f4b7986d65402af)))))) (WD 21 JT (WD 45 (WD 46 (WD 56 (WD 47 (jI 2544910 0x1e9a00e03db1b33470f8e13218b2b584595ae27b6363abe632f465eba7fce1698c595aee7075dc1e055f) (nNb 0x1140478e67b1000cba015f)) (WD 57 (WD 42 (WD 47 (nCA 0x2432ed06ceb7f0940a9f) (nGJ 0x4cd7465e06f01d001193f293e1f9c7bec6e0efb1b842327e11193f862327e6c15717b97fa327fa6f277e614aebaf0d8e1e7cd33bf5c61193e085f)) (nNQ 0x23d3960c040d7e695361b1cd0d0c10c2860862545e1545f0d5178e364be32f2af2abdf4b93f8a8bfdd0c10cb3152712a2e085f)) (jI 3097871 0x266ba32f03780e85a9f6738f7d8dc1df63711edb9ce49723a72fff6dce70bdb739cd3478bc36c519f35154d718464fae2327e055f))) (WD 24 (WD 48 (WD 39 (WD 52 (nRg 0x1e9a00e03db1b51aaf38c595ac22cad713db1b4f465eb9dfce1699eca0fe21f71e7334b31b83afc1e055f) (nE6 0x23cd1f5c1a448c314463c7343430430a1821c74893eca0fdcbfd0c10f25e55eb545d10fac52d45e055f)) (WD 52 (nKQ 0x1335d19781bc074013478bd44b39463df637077d8dd14d1e2f74ff6bec1b3c3ec45c52e474723049318464fae2327e055f) (WD 53 (WD 58 (nKQ 0x1335d19781bc074013478bd44b39463df637077d8dd14d1e2f737f6bec1b4c3ec45ed2e474723049318464fae2327e055f) (nCT 0x206b47d60be5750d279a83255a4199219609921968fcaea0d242f0ed748782d7487b8dfcc90cbc43f4723527388a3f47aa)) (nF6 0x361f44210be184c82595ac0595ad42665caf6c6ce57cc77d817a33c8e0e44b3611383d5)))) (WD 37 (WD 56 (WD 55 (jI 2413840 0x83b857319b531c2643c255e1c255e095a86e95a861770ae31f71eb9a00ee47f2b50e784abee7074659b095c1e055f) (jI 398477 0x8548350863a9ee0ad224289b015f)) (WD 55 (jI 2413842 0x20ee15cc66d4c70990f09578709578256a185c1e3383c595a8617386e31f71eb9a00ee3ffc1f0656a1cf0957dce0e8cb361061f) (WD 39 (jI 2422159 0x15ce7c2620a0bf1501f8a81ce7cf9a00e723fce7c66745613b8566fb8e1a06b04383912cd844383d5) (WD 47 (nNX 0x3206f8e757d3102e7) (jI 2425998 0xc78763b2b51716f8ecad5a9d6bc13ad79c9fb2b53f59d9f97ac7a48a1070744b36120e0f015f))))) (jI 2549005 0x240739fcc92d878e6ae39cfe32f2af5f380bb9ffa95218d2b50e2860867545d1e1a252d45e055f))) (WD 28 (WD 48 (WD 52 (nKQ 0x1335d19781bc074013478bd44b39463df637077d8dd14d1e2f74ff6bec1b3c3ec45e48c124c61193e8a5c8e8a2327e055f) (WD 53 (WD 58 (jI 3098126 0x98d7465e03780e8013478bca259ca30f7d8dc0efb1b914d1e2f737fb5f60d930fb1171918249861193e452e474288c9faa) (jI 2827790 0x206b47d60be5750d279a83255a4199219609921968fcaea0d242f16d7487b8bfcc90cbc43f4713527389a3f47aa)) (jI 2413966 0x361f44210be184c82595ac0595ad42665c6f6c6c0f6c6ce5fcc77d817a33c8e0e24b3613383d5))) (WD 47 (nNX 0x3206f8e757d3102e7) (nF6 0x6c3e8c834ec2595ac0595ae0f6c6ce87d7a3384b2b5a4f60384e0e24b3611a5acf1383d5))) (WD 49 (WD 47 (nKQ 0x266ba32f03780e802d8a3399934fdc62980e1efb1b83bec6eac62e43badfcae76185bec6d908c9f256c519da2327e055f) (nF6 0x6c3e8c834ec2595ac0595ae0f6c6ce77e59b0857a3384b2b5a4f60384e0e425acf1383d5)) (WD 37 (WD 40 (WD 41 JX (jI 2290964 0x7b483a01c1e26c9715110b1c61d05656b0ec970070784707c31c1e4a30e07ee38e8c3839663dcefef58d7ec9705c1f93dfac30e0e085f)) (jI 2561297 0x465a561acad454988f3acad41c25580c255e2c2559a7dc70d2cd84f306d2e67eb2b5570957d28eeb63038392577f372576055f)) (nE4 0x23d4a9080e73f9925b0f1cd650c108579579fd55886c947b9ffc9ae9bc30433aa2e49ce7f6d45e055f)))))) (WD 66 (WD 42 JW (WD 37 (WD 39 (nJ3 0x23d4a9080e73f9925b0f1cd0e1821861821c4e73f850c109e4d74850c10baffd928f2af2af5aa2ebd45e055f) (WD 56 (WD 41 JX (jI 3097746 0x4cce8cbc0bc07407b37a85afb06ca4622fc9afb06c1afb06c3d9bd43ecdea3a9e7b37af49fff566d7d83629723a14fffab18ef0af108c9f5908035815f)) (WD 57 (WD 41 JX (nNi 0x1edbd63431ff400e0ff23ea8a6b45e97abea8a62faa2981c1fe2707fc6707fa4e4db517c58ce726dab91fe0ffc05fe598ff77d514dc8fd9339aa7bcc707f042f)) (jI 2409744 0xd69e34bf218cb2b584b2b5910ef9b8595a8470898cf4448c595ab91fc3be70a1df3dc5e39695d0f1b83afc1e055f)))) (nE4 0x240e73f9925b0f1cd5ce73f8656a1857957964d748656a1ba9fd2a432e84a4c30433aa2ebd45e055f))) (WD 37 (WD 70 (jI 394378 0x22881a393e4c7258e84023f) (jI 2688527 0xb20739ff1925bc1e39b8386087830c10f4dc344a0af2afc770d1286f71ed6e7f9ce7fc724d74d34a90f5d517cbd45faa)) (jI 2561167 0x12ab5be249888eb5be84d0070bcab89497e413401cdff988f5d5adf2cd741baf5042614308545d62a2f015f))))))))))))))))))) (WD 45 (WD 39 (WD 37 (WD 46 (WD 72 (nNq 0x26d1c387a25e03a42575d7e43ac77137d8de26fb1bf41193f9caebaf6fff9fde6c1af9bec6fbbeccbef19121cc08c9f842f) (WD 61 (WD 62 (nSI 0x26670e1e05e03a1f7d8dc1bec6e61193f240ae579bcf78cb739522ae704f92d7e4aebaf0b1c3cfb08c9f021f) (WD 73 (nIB 0x11c8121c8096fbfd1567c0184dc6) (jI 2827407 0x106c5b4405b779935545652251d93554560d5515a8fd1e47066c2db570dcfb55457718fb3f70cae838657cc3f47021f))) (WD 62 (jI 2548750 0x401fe95a86039cffc86086286087b5178c739fe526ba565b9cdc1fbee21496c07fd0c10ecbcabed517042f) (WD 74 (nNq 0x1368e1c3d12f01d212baebf8df63789bec6fd0464fe72baebdbdfe7f79b02ff0eb1dc63224381ff37d8df77d997ec08c9f842f) (WD 75 (jI 3097485 0x4d9c38782f01d1548ab9cefb1b86fb1bb08c9fa40ae579b9e9f25ae1e32dcc0df4aebaf163879e02f8464f810f) (jI 2814991 0x1001fe3dfb280ad6ff579546648658992197bfa3c62b5bf8970d2af164be8970d2adb7db8981cf8a7c5fa46c07dbf47042f)))))) (WD 24 (WD 48 (nE6 0x47a56a180739fd4fb886860861430436d45e18e73fa526ba4b2dce6e7fe8608712f2af3a4b61aa2e085f) (nE6 0x480e73fa9f710d0c10c286086da8bc31ce7f7f0ddbb9ffa95218d2b50da5e55e7496c3545d1e1a25061f)) JL)) (jI 2413838 0x47a952101ce7f57dc530a8be339cfe1430427935d21430423a7c5eec7ebcabc70c10c725b0ea2e085f)) (WD 46 (WD 60 (nNr 0x133470e1e84bc07482575d7b21d63b84df63784df637b41193f8e575d78efb32fb93fe7f79be9bec6f9c64487181193f085f) (WD 61 (WD 62 (nSI 0x26670e1e05e03a1f7d8dc1bec6e61193f1cbf522ae704f92d7078cb73d4aebaf0b1c3cf5815caf508c9f021f) (WD 63 (nNq 0x1368e1c3d12f01d212baebf8df63789bec6fd0464fe72baebcefb32fb8dfcfef3630eb1dc10f9bec6f027f19121cc08c9f842f) (jI 3097485 0x9b3870f05e03a2a915739df6370df63761193f1caef196e653e4b5c0774aebaf163879f60572be8464f810f))) (WD 37 (WD 77 (jI 393739 0x406614a100ed25bae80fe00ee1816b) (WD 43 (WD 42 (WD 75 (WD 62 (jI 668812 0x4030d3564e6d7e84b0807fa130425025f) (WD 76 (nNr 0x99a3870f425e03a412baebdc6fb1bc26fb1bda08c9fc72baebc77d997db9ff3fbcdee1d63b863224381ff9bec6fb81193f085f) (nED 0x44e3f820738123813f))) (WD 78 (nNq 0x1368e1c3d12f01d212baebf21d63b89bec6f137d8dfa08c9fce575d79df665f6dff9fde6d63224383bf37d8de05fc08c9f842f) (WD 79 (WD 62 (nT 0x727f408f4f004103a7) (WD 80 (nB7 0x790a05c84b6ff5200cf803fe0605af) (jI 656012 0x221631401f137fc42820d104c4962097))) (WD 62 (jI 3094031 0x106348b25f419455c025443eceb84baf06e12ebcde807e0e5443ec191da4304f08d0c791da436cbfb27cf4359e5cf9ada35b2e807c10bf) (WD 81 (nIM 0x244480d9b4ff806a8553a54) (WD 82 (nED 0x44e0f4408b8123813f) (jI 3220494 0x1db454a97224682bd03c65b9d4e9ce329e2a7894f153f74bbf19e32dcdb5fade5e08fe67f79b191da43d866ceceda5df042f))))))) (nE6 0x23d2b50c039cfea7dc43430430a1821b6a2f0c739fc65e55e549ae9717f496c07fe86086596e738aa2e085f)) (jI 3220494 0x1db454a97224682bd03c65b9d4e9ce329e2a7894f153f74bbf399f5bcbc077ccfef36323b48733c65b9b866ceceda5df042f))) (WD 62 (jI 3093774 0x10669164be865157012a21f7ee807e1ca887d8647690c2784686791da4370ffacf2e0b27cf74d6d1ae370975e77403e085f) (WD 76 (jI 2905357 0x99a3870f425e03a412baebfc08c9fc72baebc77d997db9ff3fbcdee1d63b863224381ff9bec6f79bec6f381193f085f) (WD 75 (jI 3036044 0x26c1c387a05e03a6a91573809e0464fe6f7bc65b984f92d7039d2baebc58e1e7d815caf237d8dec0464fc10f) (jI 3220493 0x76d152a5c891a0af40f196e753a73809fe977e33c65b9b79f5bcbc0e7ccfef36323b487b0cd9d9994f153dda5df042f))))))) (WD 28 (WD 48 (WD 83 (WD 60 (nNr 0x133470e1e84bc07482575d7b21d63b84df63784df637b41193f8e575d78efb32fb93fe7f79bb9bec6fcc64487181193f085f) (WD 61 (WD 62 (nSI 0x1333870f02f01d0fbec6e0df637308c9f8db7a575d7814f522ae704f92d7078cb73bb1c3cf8815caf508c9f021f) (WD 63 (nNr 0x133470e1e84bc07482575d7b8df63784df637b41193f8e575d78efb32fb8dfe7f79b0c3ac77d9bec6fcc64487181193f085f) (nSI 0x1333870f02f01d0aa455ce3bec6e0df637308c9f8db7a575d7813f78cb7314f92d7cb1c3cf8815caf508c9f021f))) (WD 62 (jI 3220750 0x7668a952e424682bd01e32dcdc53c54f094f153dba5df8678cb736d3f33fbcd829fce9ce0ade5ecc8ed21e219b3b35b4bbe085f) (WD 76 (nNr 0x133470e1e84bc07482575d7b8df63784df637b41193f8e575d78efb32fb73fe7f79bdc3ac770c64487c9bec6fe81193f085f) (WD 75 (jI 3097485 0x4d9c38782f01d1548ab9cefb1b86fb1bb08c9f8db74aebafcf196e613e4b5c0d7b1c3cf011e0572be8464f810f) (jI 3220750 0x7668a952e424682bd01e32dcd53a738653c54f094f153dba5df8678cb736d3f33fbcdbd6f2f035fc8ed21e219b3b35b4bbe085f)))))) (WD 53 (jI 2815248 0x106895a8623b181d57954332432c2648658bf478dfa3c107e8fca6e473bd1f3b372bf32432f704ec76e261bf4726a4e71071f) (nE7 0x1101ce7f29f7106860860a18218551786a8bc08545f8a2f43e19795797b8eaed67f4ad43ed4a90e3496c1aa2e27868978))) (WD 69 (WD 84 (nNQ 0x12040d7ec319a0a1821850c10c4a8bc2a8be1aa2f1c6c97c65e55ebe70176aff1517f08ff59ac31a72c1d654d86545c9e1a25071f) (WD 61 (WD 62 (jI 2954767 0xa1b72b3223d6e8c11eb7462253fef1929ff7829aaf0e14117db1ff29ff7ddfd388d3377c60984ea77cba2b5ae4d5712ced4d78) (WD 63 (jI 3097614 0x136b870f06f01d00b1c3cfdbec6e1df637688c9f8d63879ce25241dc6fc8ed218afcc7381ff6fb1b015f6230f7308c9f042f) (jI 2540429 0x307863e50c6b22cad60595af7078e273befbaee65e53acdc07f8e363b0b25f5c1d12cd840e7))) (WD 62 (nE6 0x480e73fb90c10c286086da8bc31ce7f197957af86eddc1fdf710525b654a90c695a879545c9e1a25071f) (WD 85 (jI 2553361 0x881035f9c860860a182184a8bc1545f06a8bc38d92f865e55e5f380bb55fc545fed319a0654d9959ac30d3960d92a2e27868978) (nJ4 0x202502d484c86595ac2595ac47078249688707832a68bdfa863ee3cf215ac3215adabfd25b049f9ac831988f7c8e0e4cb361071f))))) (jI 2549262 0x22039cfe53ee20d0c10c14304336a2f0639cfe19795797c376edd7f4ad43a54a90d9496c1aa2e27868978))) (WD 44 (WD 49 (WD 62 (jI 2815246 0x41a14a9088a95c37192196132432dbfa3c70eb72d6eb4beb83fde5566a4e7128c90cb56e261bf4724a95c3071f) (WD 54 (jI 2815246 0x1679c344a01ce7fd5f71c343043c286087b6ba639397957ee7ff52a5cbc49ae908f1677392de1d45f24739ff071f) (WD 69 (WD 63 (nKQ 0x1335d19781bc074016c519ddbec6e0efb1bab18b90ee37f2b9d861623be7788c9f9edf636ab269fb8c2327c95b1467071f) (WD 61 (jI 2831248 0x600fd2cd8070e1e48576acacad70595ae3c38787870f17465e1c4fdf7dd718eb9306c6d80ff1c6c7870e1ee5b40f340e0f810f) (jI 2815246 0x41a14a9088a95c355e550cc90cb0992196dfd1e3875b96b75a5f5c2fdb89af527389464865cbf4724a95c3071f))) (jI 2815502 0x206852a421152b8655e55066486582648659bfa3c3875b965bad2fadd7f1921967a939c5b6e260dfa3892a570f8)))) (WD 62 (jI 2413839 0x47a952101ce7f7430430c304368545f2a18210af2af3a18211d3e2f707ffb8b326ba7725b0ea2e49ce7f071f) (WD 86 (WD 87 (WD 61 (nB8 0x143e359fd731791d6138) (jI 2815503 0x2078f7eca00ad6fe55e55066486582648659bfa3c2970d2a091b01e3970d2ad5ff14f8bf16e265e2c97d7dfa38915adff8)) (nGB 0xf2bcd04b894cb2b502cad432e250cb89453c3519f71c6bbe38d8c3befa02ff70bf625586a25c4bc6056420707021f)) (nNP 0x4794a9080739fd4fb886860861430435fa61986a2f1cbcabc678b3ad6fe4304214ffe98671496c3545c91ce7f071f)))) (WD 49 (WD 62 (jI 2815248 0x41a14a9088a95c37192196132432c5fa3c6fd1e5875b96b799a75c1fef2ab3527389464865183f47f16e261bf4724998a3071f) (WD 69 (WD 63 (jI 2954768 0x4c68e8cbd04bc074813478bce37d8de09bec6f0a327e1a327e2f13cefb8dff5f60d83193dde137d8de08464ff46473c3868c9f132baebf8) (WD 68 (jI 2561296 0x11a6b200b68a650c7343430430a18218b68a636d14cb43c5974819addff8a23243712df0d129618201b68a7d42a2e085f) (WD 61 (jI 2540429 0x307b33e522eb22cad60595ace5f3db1b1c1e8f29de5406dc05f4b3617237476218beb83810f) (jI 2815249 0x20d0a5484454ae1aaf2a866486584c90cb17e8f1bf47961d6e59de669d0bccd3ae1fedc4d7a939c4a324328c1fa3fabf4724998a3071f)))) (jI 2815504 0x81a14a908454ae19579541992196099219617e8f0dfa3c5875b965bccd3add7f1921967a939c4907e8fd16e260dfa38926628f8))) (WD 62 (nE5 0x23d4a9080e73fba18218618218aa2f1aa2f250c108579579fd55886c947b85fbee2cc9ae948a8bf8a4b61aa2e497a1f071f) (WD 86 (WD 87 (WD 61 (nB8 0x143e359fd731791d6138) (jI 2815505 0x81e3dfb2802b5bf9579541992196099219617e8f0dfa3c497b5ea091b01e397b5ead5ff164a3f16e265e41afd241fa3f55fa38911b97f8)) (jI 2549265 0xc7a36cb81c1f8e595af05656bc2e0fc3707e262e4027dc7e3c5c80f804a5a8febd0fe0ef30bc6913e30e0ff448a47c3707c10bf)) (nEC 0x4794a9080739fd4fb886860861430431545e3545e5979578cf1674ff4126d4fe4304214fe1517f1496c3545c917a1f071f)))))))) (WD 37 (WD 65 (WD 39 (nNB 0x2010f39cff5f711c3043186087a1517cce73f8cad437935d232b50cd3ea74bf4a90ed7957bc96c7517042f) (WD 46 (WD 88 (nDX 0x4c00a05008e4096bffab64a15011bf) (WD 62 (jI 2418193 0x440e09b884fa89838ae0c1c57049f517517833826e0cb3e70579578b2d5e41967ced4ff27d59c58686a5bba678483545c10bf) (WD 89 (nDX 0x4e40a011c812d77f57c143e15011bf) (WD 42 (WD 44 (WD 90 (jI 263054 0xc170f01a7f800d7008782681011f) (WD 61 (nN7 0x26901483046bff60c7e780ef8f054f) (jI 2417425 0x80439ce7f015df7138608661821aa8bdaa2f11517f4bd0f995a8657957d935d2656a1b89e92d80ffa54876039011ea8b8217))) (WD 43 (WD 61 (nCu 0x85080d200d801a8fad87c09022204bf) (nE5 0x240e73fa9f710e18218618218aa2f1aa2f1cbd0f8668038579579692fc866803b89fa4b6ea2c20d2a4308a8bfaaa2e085f)) (jI 2151187 0x8740d7c92dac264e81666816664b60e0f6707804fcda997dc7ddcf69cda9b51f25b057ff5f33c1f132c7907c808f3838217))) (WD 63 (nNq 0x26d1c387a25e03a42575d7f1bec6f137d8dfa08c9fce575d79df665f713e6fb1bcf3fbcd8c3ac7706bf19121cc08c9f842f) (WD 61 (jI 2544525 0x361f58834ec8b2b581656bce0f54b361385c595ac97a3391ec07025e1c97512d67d383810f) (nE6 0x23d2b50c039cfea7dc43430430a1821b6a2f0c739fc65e55e549ae9707f430433a4b604bf96e738aa2e085f))))))) (WD 28 (nE6 0x480e73fa9f710d0c10c286086da8bc31ce7f197957af86eddd1fd2b50c2a54873496c3545c9e1a25071f) (jI 2684175 0x1681ce7fd5f71c386087861821ed0a8bf95c344a15e55f9dc344a371036ba3f926ba434a90f9c96f0ea2f92739ff071f)))) (nNB 0x100879ce7fafb88e18218c3043d0a8be6739fc656a18af2af5935d232b50cd3ea6fbf4a90c1dfc96c7517042f)) (jI 2413838 0x240e73fabee298545f19ce7f0cad430af2af2c9ae90cad431a7d4e97f4a90df0c10c725b0ea2e085f)))) (WD 35 (WD 42 (WD 45 (WD 21 JI (WD 21 JJ (WD 21 (jI 263687 0x32d84eec7f29aa) (WD 21 (WD 28 (nNC 0x6ed3427079481e6c6595ac2595aea2a9dd6f342dd2fcb2b5ccf3338dc1e4cb3616b0817055f) (WD 49 (nNC 0x6ed3427079481e6c6595ac2595aea2a9dd6f342dcefe59b09cb2b5ccf3338dc1ebb0817055f) (WD 41 (nNO 0x1a0d27b66816d71842678ed27642b2b5e05b42972da148d2cd8428bd7e74b3611aaf1cba5f8f18a9d6d0a5e0e0fe96235b071f) (nJy 0x7b5d5201c1e2701b152d2b1c29905656b0f01b450a6028bd79d0a60733cfb9dfe235afe0365a17ee31c1e085f)))) (WD 21 (jI 2557197 0x103fea7335c8b8c42643b2b506cad513e2871c5eb86966c279917974bfb2b55c383d74f393055f) (WD 21 (WD 43 (nCq 0x49c33aff401b6d5) (WD 24 (WD 47 (nCV 0x48194fb3adff01d00a54) (nNC 0x6ed3427079481e6c6595ac2595aee9767d2f342dd0fd840b8cb2b5ccf3338dc1e8cb361061f)) (WD 46 (nFE 0x53d6fd41b0e0663b0) (WD 49 (WD 47 (jI 3097869 0x99aec4fc0de03a00b85b4e663f2f718a60387bec6e0efb1bab15350eeb7f24958616fb1b1567ec9e62327e085f) (nF7 0xdda6827078a40f3619656b04b2b5c2f342dceff2cd8436102e19656b4cf33386e0f229767f0)) (jI 2233614 0x1e9f46801c1f525a563595ac2b2b5ccb2b50a2f5e72cad46c3b3b9dfe235bb42fdc60e0fdce037055f))))) (WD 21 (nBZ 0x4832b6828baffe054a62a) (WD 21 (WD 48 (WD 47 (nCA 0x2432ed06ceb7f0940a9f) (jI 2499853 0x33d2cd8401bf62a3d64b1acad785656be20de625155694f627eb9ffacad7856d0a6e6a2f630707f085f)) (WD 28 (WD 39 (nF7 0xdda6827078a40f3619656b04b2b5c2f342dcffe68aad1154ee39e6670dc1e2659b09ac205ea) (WD 47 (nBw 0x1d5f8335) (nRU 0x3769a2707a903cd99656b12cad6087de685ba1f6102e6595aed2ecfb9e6673707a659b0838f))) (WD 49 (WD 39 (nF7 0xdda6827078a40f3619656b04b2b5c2f342dceff2cd8413455688aa771cf33386e0f2ec205ea) (WD 47 (nBw 0x1d5f8335) (nRU 0x3769a2707a903cd99656b12cad6087de685b9df966c26c205ccb2b5da5d9f73ccce6e0f042f))) (WD 41 (nNO 0x1a0d27b66816d71842678ed27642b2b5e05b42972da148d2cd8428bd7e7a119b0aaf1cba7f8f18a9d6d0a5e0e0fe96235b071f) (nMv 0xf1eb6001c1e4380d952d2a3214c85656a1380dc57668145eb9d7668e87f88d60ccf3da701b5a17ec60e0f085f))))) (WD 21 (nG 0x82a854) (WD 21 JQ (WD 21 (WD 24 (WD 47 (nKq 0x120cafb3adfe094a52a) (nNC 0x6ed3427079481e6c6595ac2595aee9767d2f342dd0fd840b8cb2b5ccf3338dc1e8cb361061f)) (WD 48 (WD 49 (jI 2819597 0x20689e7261204b2e345b983956906648658264865c298679b9dfea4e7104c90cb75fa3c8847d853ca1dea) (jI 2549005 0x47a79c9808533cd73d878e68686086143043a9a387ae69acdcefd6d0a4286087da8bd71c06f055f)) (WD 49 (WD 47 (nKq 0x120cafb3adfe094a52a) (nF7 0xdda6827078a40f3619656b04b2b5c2f342dceff2cd8436102e19656b4cf33386e0f229767f0)) (WD 41 (nNO 0x1a0d27b66816d71842678ed27642b2b5e05b42972da148d2cd8428bd7e7a119b0aaf1cba7f8f18a9d6d0a5e0e0ff76235b055f) (nMv 0xf1eb6001c1e4380d952d2a3214c85656a1380dc57668145eb9d7668e87f88d60ccf3da701b5a17ec60e0f085f))))) (WD 21 JS (WD 21 (WD 47 JZ (WD 28 (nF7 0xdda6827078a40f3619656b04b2b5c2f342dd0fec205c32cad699e6670dc1e2659b09a9767ea) (WD 49 (nF7 0xdda6827078a40f3619656b04b2b5c2f342dceff2cd8436102e19656b4cf33386e0f2e9767ea) (WD 41 (nNO 0x1a0d27b66816d71842678ed27642b2b5e05b42972da148d2cd8428bd7e74b3611aaf1cba5f8f18a9d6d0a5e0e0fe96235b071f) (nJy 0x7b5d5201c1e2701b152d2b1c29905656b0f01b450a6028bd79d0a60733cfb9dfe235afe0365a17ee31c1e085f))))) (WD 21 JT (WD 56 (WD 47 JZ (WD 24 (nJ6 0x43d3a91a7a18d95a82cad43110a188853bdbe349bc2e71fd110bc4f3931b2b54b2e0f10e0f44b36128885015f) (jI 2557072 0x21e9d4869e863656a0b2b50c4428622150966c27322f271fc8885e13ce4c6cad5265c1e21c1e83dbe328885015f))) (WD 57 (WD 47 JZ (WD 24 (nNC 0x6ed3427079481e6c6595ac2595aee9767d2f342dd0fd840b8cb2b5ccf3338dc1e8cb361061f) (WD 91 (WD 29 (nF7 0xdda6827078a40f3619656b04b2b5c2f342dd0fec205c32cad699e6670dc1e1e59b0929767f0) (WD 49 (nF6 0x6c3e8c8a56c2595ac0595ae0fa4ace77e59b0859d5b84b2b5a5041385c1e1b83c4509ff8) (WD 41 (jI 263695 0x28191d0904090c156b7f810ffd303476130) (jI 2233742 0x1dc06f0133ce1595ac54c9d89656b02cad6fc769ce77e4e5d0a2f5e5595acb3c03841c1f196c0fd)))) (WD 28 (nF7 0xdda6827078a40f3619656b04b2b5c2f342dd0fec205c32cad699e6670dc1e2659b08e9767f0) (WD 92 (WD 49 (nF6 0xb83c4ad68c84b6c2595ac0595ae10152cd27dc1e053f966c21631ee12cad693e34ea4e83f8) (WD 41 (jI 2552853 0x63707e1707ea693db6816d7384ce3b49d91595af05b4291707e2e0fe3707e55b42934b36113ee3f74b361355e3968fe383fe177c78c55d6d0a40cfb11ad838f) (jI 2282640 0xb83cadad89214ce4b2b588b6060b2b58214cf16c001f71e76c00d3fbe693dc1e053f6cb6ba14ceaa21b823f))) (WD 41 (jI 2499855 0xcf4b3610349ed9a05b5c61099e3b49d90acad7816d0a5cb6852545ebf5f627eba5fda4ec9d6d0a5e0e0fe96235b071f) (jI 2622483 0xee5267ce966c224457c6b2b5eb3b65aab2b5e2b2b5e25267c0a4cfa45267da19d457d89fad1fe933ec4a4cf82bf9c80e5acad7dcab2e98383f842f))))))) (WD 28 (WD 43 (jI 2557199 0x8bd3a9269e863b2b506cad444f393845eb969bc2ee37f3ce4e14f393ad95a87110a7997078c383c94b361071f) (WD 39 (jI 2413839 0x6ed3427079481e6c6595ac2595ac8c205f8f342dc6ff081785840bd4b2b5ac553b9cf3338dc1e4cb361071f) (WD 47 (nCV 0x48194fb3adff01d00a54) (nRU 0x3769a2707a903cd99656b12cad6087de685ba1f6102e6595aed2ecfb9e6673707a659b0838f)))) (WD 49 (WD 39 (nNB 0xdda689c1ea40f366595ac4b2b5a30817039ef342dc6fe102f16102fb2cd85cb2b5d8aa7773ccce6e0f042f) (WD 47 (nKq 0x120cafb3adfe0946d38) (nRU 0x3769a2707a903cd99656b12cad6087de685b9df966c26c205ccb2b5da5d9f73ccce6e0f042f))) (WD 40 (WD 71 (WD 41 (jI 263694 0x52363c140812182ce0ff338781d738) (nJy 0x7b5d5201c1e2701b152d2b1c29905656b0f01b450a6028bd79d0a60733cfb9dfe235afe0365a17ee31c1e085f)) (WD 41 (jI 2499855 0xcf4b3610349ed9a05b5c61099e3b49d90acad7816d0a5cb6852545ebf5f627eba5fda4ec9d6d0a5e0e0fe96235b071f) (jI 2831379 0x59ed2761f868904b6078d0c10f559c53d50c10f143043c6d27601693b32b49d8dd1c3ebb13be5b8fda4ec01bfb49d9c0ffa1821f6a716f98a8bf4b901c038f))) (jI 2499855 0xcf4b361006fd8a8f592c6b2b5e1595af22da14c117afd7d89fae3feb68535595af4db429a4d45ec60e0fe906f31071f)))))))))))))))))))) (WD 38 (jI 2229264 0x21eba5362020984264e89fe344ff04924f24924558862a27f145eba8c138544fe6878b767e924990707842f) (WD 39 (nE4 0x2410a679ae7b0f1cd0e1821861821c4e0378679c99eda148679c9ba9fdb6e32c0722b470f5d45e085f) (WD 47 (nCA 0x2432ed06ceb7f0940a9f) (nF8 0x34383f137981622be8e933e86933e877984659b0a659b08eaf1cba1fe235b1c404559c49b0ef302bc0ad1f07e085f))))) (WD 37 (WD 51 (nMv 0x105d299880823084c8e89fe1a27f812492e49248558861513f8517ae518270544fee77e92498a1e2e20e0f085f) (WD 41 JX (jI 2368526 0x4d10a6633258c02a2fa430435b38a6b0c10c61821813f4794eb42da5d8ff36df18608774e2dcc2a2f842f))) (jI 2368781 0x23d6db8810a67982e7b8c31cddce037850c1085a38796da14850c10baffd766f4c304338545f085f))) (WD 42 (WD 45 (WD 39 (jI 2368782 0x23d6db8810a67a803518e1821861821c4e037850c109eda14850c108ebb37bb1fb470f385cf718545f085f) (WD 60 (nIM 0x2418a5501b393ff08d06ac6) (WD 28 (WD 46 (WD 61 (WD 62 (jI 524936 0x77330c501ba1324e09f) (WD 63 (nIM 0x244480d9c6ff802a9d06ac6) (jI 3097613 0x136bb13f06f01d002327ea529b673df6370efb1b9d1fbdd3599a801ab81df4c04ef1b3f64fb8356efb1193f042f))) (jI 3093774 0x1066937b1e86353701530076a1242e1dc25d786e12ebe335ff761924ac30a125219e492b0dc4fffea7ba6c49d79e807e085f)) (jI 2831629 0x834b6dc057eaa4a013ea1e4865072432a35f064341e4a5bb0b3ae8fec90c95116e6187e8f26a4e71071f)) (jI 2958605 0x2336da1405527388123109a827d70d921978592197d4df635af4340dba5fb2432f9c5b9e1bf47e4a06d93071f)))) (nE4 0x2410a67a83510e1821861821c4e0378679c985a38796da148679c9ba9fdb6e32c0726dcf61d45e085f)) (jI 2368782 0x23d6db8810a67a803518e1821861821c4e037850c1085a38796da14850c10baffd766f685cf718545f085f)))))))
  ⟨⟨⟨⟨⟨⟨q0,q1⟩,⟨q2,⟨q3,q4⟩⟩⟩,⟨⟨q5,⟨q6,q9⟩⟩,⟨q10,⟨q11,q12⟩⟩⟩⟩,⟨⟨⟨q13,⟨q15,q16⟩⟩,⟨q17,⟨q18,q19⟩⟩⟩,⟨⟨q20,⟨q22,q23⟩⟩,⟨q24,⟨q25,q26⟩⟩⟩⟩⟩,⟨⟨⟨⟨q27,q28⟩,⟨q29,⟨q30,q31⟩⟩⟩,⟨⟨q32,⟨q33,q34⟩⟩,⟨q35,⟨q36,q37⟩⟩⟩⟩,⟨⟨⟨q38,⟨extra39,extra40⟩⟩,⟨extra41,⟨extra42,extra43⟩⟩⟩,⟨⟨extra44,⟨extra45,extra46⟩⟩,⟨extra47,⟨extra48,extra49⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨extra50,uiW⟩,⟨ukR,⟨uey,extra54⟩⟩⟩,⟨⟨extra55,⟨extra56,extra57⟩⟩,⟨extra58,⟨extra59,uig⟩⟩⟩⟩,⟨⟨⟨extra61,⟨extra62,extra63⟩⟩,⟨extra65,⟨extra66,extra67⟩⟩⟩,⟨⟨extra68,⟨extra69,uj4⟩⟩,⟨uju,⟨extra72,extra73⟩⟩⟩⟩⟩,⟨⟨⟨⟨extra74,⟨extra75,extra77⟩⟩,⟨extra78,⟨extra79,extra80⟩⟩⟩,⟨⟨extra81,⟨extra82,extra83⟩⟩,⟨extra84,⟨extra85,extra86⟩⟩⟩⟩,⟨⟨⟨extra87,⟨extra88,extra89⟩⟩,⟨extra90,⟨extra91,extra92⟩⟩⟩,⟨⟨extra93,⟨extra94,extra95⟩⟩,⟨extra96,⟨extra97,extra98⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
theorem uBRe {i b v k r e w g a z u n D m t xx0 yn H:ℤ}
 (ft:Frame 3 0 i b v k r e w g a z u n D)
 (ml: -i<=m) (tl: -i<=t) (rt:t+2*xx0=r) (xx:0<=xx0)
 (yn₀:0<=yn) (yn₁:yn<=1) (factor:a+m=2*t+yn)
 (special:g=8-> r=6-> w=10-> k=5-> i=0-> a=0-> e=0-> 3<=m)
 (floor:m-(m-w)%2<=H)
 (fee:0<u-> r+i<2*g-> min (min (m+u-1) (m+g-(r+i)/2-1)) (2*r-e-a)<=H):
 0<=159500*i-154033*v+45750*k+77950*r-32200*e-31350*w-45750*g+45750*D+4250*(g-g%16)+3600*H:=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 norm_num at gd zd ord cs
 by_contra! bd73
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·refine uDxv (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) (H:=H) (oddM:=((m-w)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear*-ii;omega
  ·clear*-bn;omega
  ·clear*-iv;omega
  ·clear*-eu;omega
  ·clear*-rn;omega
  ·clear*-ki;omega
  ·clear*-so;omega
  ·clear*-ml;omega
  ·clear*-lo;omega
  ·clear*-;omega
  ·clear*-gd;omega
  ·clear*-g0;omega
  ·clear*-wi;omega
  ·clear*-zero;omega
  ·clear*-z3 vn iv ii;omega
  ·clear*-z3 vn iv ii;omega
  ·clear*-zl;omega
  ·clear*-;omega
  ·clear*-floor;omega
  ·clear*-bd73;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
 ·refine uDxw (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) (H:=H) (oddM:=((m-w)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear*-ii;omega
  ·clear*-bn;omega
  ·clear*-iv;omega
  ·clear*-eu;omega
  ·clear*-so;omega
  ·clear*-zn;omega
  ·clear*-ml;omega
  ·clear*-ord;omega
  ·clear*-lo;omega
  ·clear*-;omega
  ·clear*-gd;omega
  ·clear*-ge gd;omega
  ·clear*-far;omega
  ·clear*-far;omega
  ·clear*-far;omega
  ·clear*-;omega
  ·clear*-floor;omega
  ·clear*-fee;by_contra! nope;have lim:=fee (by omega) (by omega);omega
  ·clear*-bd73;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
 ·refine uDxx (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) (H:=H) (oddM:=((m-w)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear*-ii;omega
  ·clear*-bn;omega
  ·clear*-iv;omega
  ·clear*-eu;omega
  ·clear*-rn;omega
  ·clear*-so;omega
  ·clear*-zn;omega
  ·clear*-ml;omega
  ·clear*-ord;omega
  ·clear*-gd;omega
  ·clear*-ge gd;omega
  ·clear*-zz;omega
  ·clear*-ve iv ii;omega
  ·clear*-near;omega
  ·clear*-near;omega
  ·clear*-near iv ii;omega
  ·clear*-;omega
  ·clear*-floor;omega
  ·clear*-bd73;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
 ·refine uDxy (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) (H:=H) (oddM:=((m-w)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear*-ii;omega
  ·clear*-bi;omega
  ·clear*-bn;omega
  ·clear*-vn;omega
  ·clear*-iv;omega
  ·clear*-en;omega
  ·clear*-eu;omega
  ·clear*-so;omega
  ·clear*-an;omega
  ·clear*-zn;omega
  ·clear*-ml;omega
  ·clear*-tl;omega
  ·clear*-yn₀;omega
  ·clear*-yn₁;omega
  ·clear*-rt;omega
  ·clear*-factor;omega
  ·clear*-ord;omega
  ·clear*-lo;omega
  ·clear*-;omega
  ·clear*-gd;omega
  ·clear*-gd;omega
  ·clear*-special;by_contra! nope;have lim:=special (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega);omega
  ·clear*-ge gd;omega
  ·clear*-zz;omega
  ·clear*-ve iv ii;omega
  ·clear*-high;omega
  ·clear*-high;omega
  ·clear*-high;omega
  ·clear*-high iv ii;omega
  ·clear*-high iv ii;omega
  ·clear*-;omega
  ·clear*-;omega
  ·clear*-floor;omega
  ·clear*-fee;by_contra! nope;have lim:=fee (by omega) (by omega);omega
  ·clear*-bd73;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
  ·clear*-er gd zd;omega
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsF3PayNon73
end
section
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
noncomputable section
open ube ufC BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1600000
local notation "K" =>BinaryIRSProfile.Field
local notation "L" =>AlgebraicClosure K
local notation "E" =>FractionRing K[X]
local notation "EL" =>FractionRing L[X]
local notation "ext" =>extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
private theorem uCc8 (x:L) {a b c P Q Z₀ J₀:EL}
 (an:a≠0) (qn:Q≠0) (jn:J₀≠0) (ha:ord x a=3) (hb:1<=ord x b)
 (hc:c=0\/3<=ord x c) (hq:ord x Q=7) (hj:ord x J₀=8)
 (rel:a*Z₀^2=b*P^2+c*Q^2) (det:P^2+J₀^2=Q*Z₀):
 P=0\/6<=ord x P:=by
 by_cases pn:P=0
 ·exact .inl pn
 right
 by_contra! hh
 obtain ⟨nz,od⟩:=uiJ x (pow_ne_zero 2 pn) (pow_ne_zero 2 jn)
  (by rw[ord_pow x pn,ord_pow x jn,hj];norm_num;(first|lia|omega))
 rw[det] at nz od
 have zn:=right_ne_zero_of_mul nz
 rw[ord_mul x qn zn,ord_pow x pn,hq] at od
 have ne:b*P^2+c*Q^2≠0:=rel ▸ mul_ne_zero an (pow_ne_zero 2 zn)
 have lo:=uhn x ne (u:=1+2*ord x P) (v:=17)
  (by
   by_cases bn:b=0
   ·left;rw[bn,zero_mul]
   right;rw[ord_mul x bn (pow_ne_zero 2 pn),ord_pow x pn];norm_num;(first|lia|omega))
  (by
   by_cases cn:c=0
   ·left;rw[cn,zero_mul]
   have cl:=hc.resolve_left cn
   right;rw[ord_mul x cn (pow_ne_zero 2 qn),ord_pow x qn,hq];norm_num;(first|lia|omega))
 rw[<-rel,ord_mul x an (pow_ne_zero 2 zn),ord_pow x zn,ha] at lo
 norm_num at lo od
 (first|lia|omega)
theorem uDLP (data:A.TerminalData B r) (input:NativeInputs A r)
 (i:BinaryIRSProfile.Index) (two:D.k i=2) (x:L) (atNode:x=(algebraMap K L) (BinaryIRSProfile.domain i))
 (ha:ord x (ext (planeMap (D.gj 2)))=3)
 (hb:1<=ord x (ext (planeMap (D.gj 1))))
 (hq:ord x (ext (planeMap q))=7)
 (hk:ord x (ext A.terminalK)=7):
 let M:=ext (planeMap Ndom)
 let V:=ext (planeValue s+planeMap (C (D.y i)))
 let a:=ext (planeMap (D.gj 2))
 let Q:=ext (planeMap q)
 let R0:=ext R
 let c:=ext (planeMap (C A.gamma))
 let rem:=a*V + (M/Q)*(c*a*R0)^2
 rem=0\/2<=ord x rem:=by
 intro M V a Q R0 c rem
 let y:=C (D.y i)
 let P:=ext (planeMap (p+q*y))
 let Z₀:=ext (planeMap (r+q*y^2))
 let d:=D.f1.eval y
 let J₀:=M*(ext A.terminalK)
 have nz (f:K[X]) (fn:f≠0):ext (planeMap f)≠0:=by
  apply (_root_.map_ne_zero _).mpr
  exact fun h=>fn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using h))
 have an:=nz _ D.ucc
 have qn:Q≠0:=nz _ input.qn
 have mn:M≠0:=nz _ (fun h=>by have t:=ucP.udu;rw[h,natDegree_zero] at t;(first|lia|omega))
 have kn:ext A.terminalK≠0:=(_root_.map_ne_zero _).mpr data.root_ne
 have jn:J₀≠0:=mul_ne_zero mn kn
 have hj:ord x J₀=8:=by
  rw[ord_mul x mn kn,hk,ulo x ⟨i,atNode⟩];decide
 have dc:ext (planeMap d)=0\/3<=ord x (ext (planeMap d)):=by
  by_cases dn:d=0
  ·left;rw[dn,map_zero,map_zero]
  right
  have low:2*D.k i-1<=d.rootMultiplicity (BinaryIRSProfile.domain i):=
   (le_rootMultiplicity_iff dn).mpr (uqS i)
  rw[atNode,ucj,<-eq_rootMultiplicity_map (algebraMap K L).injective]
  (first|lia|omega)
 obtain ⟨ps,rs⟩:=urZ p q r y input.p2 input.q2 input.r2
 have eq:=uAWM (D.gj 2) (D.gj 1) d (p+q*y) q (r+q*y^2) ps input.q2 rs
 rw[add_assoc,CharTwo.add_eq_zero] at eq
 have rel:=congrArg (fun v:K[X]=>ext (planeMap v)) eq
 simp only[map_add,map_mul,map_pow] at rel
 have det:P^2+J₀^2=Q*Z₀:=by
  have dd:=congrArg (fun v:E=>ext v) data.det
  simp only[udG,map_div₀,map_add,map_pow,map_mul] at dd
  rw[div_eq_iff (pow_ne_zero 2 mn)] at dd
  unfold P J₀ Z₀ Q M
  rw[mul_pow,mul_comm _ ((ext A.terminalK)^2),<-dd]
  simp only[map_add,map_mul,map_pow,add_pow_char _ _ 2]
  linear_combination (ext (planeMap p))^2*CharTwo.two_eq_zero (R:=EL)
 have pay:=uCc8 x (P:=P) (Z₀:=Z₀) an qn jn ha hb dc hq hj (by simpa only[P,Z₀,Q,map_add,map_mul,map_pow] using rel) det
 have remeq:rem=a*P/Q:=by
  unfold rem V P
  rw[A.line]
  simp only[map_add,map_mul,map_div₀,map_pow]
  change a * (ext (planeMap p)/Q+c^2*M*a*R0^2/Q+ext (planeMap y))+
   M/Q*(c*a*R0)^2=a*(ext (planeMap p)+Q*ext (planeMap y))/Q
  field_simp[qn]
  linear_combination M*(c*a*R0)^2*CharTwo.two_eq_zero (R:=EL)
 rw[remeq]
 by_cases pn:P=0
 ·left;rw[pn,mul_zero,zero_div]
 right
 rw[ord_div x (mul_ne_zero an pn) qn,ord_mul x an pn,ha,hq]
 have:=pay.resolve_left pn
 (first|lia|omega)
end
end ProximityPrize.SubmissionBinaryLower.T60
end
section
section ProofsPureAt72
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
noncomputable section
open ube ufC BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1600000
local notation "K" =>BinaryIRSProfile.Field
local notation "L" =>AlgebraicClosure K
local notation "E" =>FractionRing K[X]
local notation "EL" =>FractionRing L[X]
local notation "ext" =>extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
open ucn in
private theorem odd72 (D:ubN) (x:K):
  (D.f0.map (evalRingHom x)).coeff 3=(D.gj 1).derivative.eval x/\
  (D.f0.map (evalRingHom x)).coeff 5=(D.gj 2).derivative.eval x:=by
 have a3:D.f0.coeff 3=(D.gj 1).derivative:=(D.uqE 1).trans (ucP.ulj D 1).symm
 have a5:D.f0.coeff 5=(D.gj 2).derivative:=(D.uqE 2).trans (ucP.ulj D 2).symm
 rw[coeff_map,coeff_map,a3,a5]
 exact ⟨rfl,rfl⟩
private theorem uB7a (v:K[X]) (x:K) (n:v≠0) (h:2<= v.rootMultiplicity x):
  v.eval x=0/\v.derivative.eval x=0:=by
 refine ⟨(rootMultiplicity_pos n).mp (by (first|lia|omega)),?_⟩
 by_cases z:v.derivative=0
 ·rw[z,eval_zero]
 have r:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero v x z
 exact (rootMultiplicity_pos z).mp (by (first|lia|omega))
noncomputable def jPj (D:ubN):Finset L:=
 (uo7 D).map
  ⟨fun i =>(algebraMap K L) (BinaryIRSProfile.domain i),fun _ _ h =>
   BinaryIRSProfile.domain.injective ((algebraMap K L).injective h)⟩
noncomputable def wzO (D:ubN) (x:L):ℤ:=
 if x∈jPj D then 1 else 0
theorem uDAh (S:Finset L):
  ((∑ x∈S,wzO D x:ℤ):ℚ)<=terminalCoordinates A B r 24:=by
 unfold wzO
 rw[<- Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
 have sub:S.filter (·∈jPj D)⊆jPj D:=
  fun _ h =>(Finset.mem_filter.mp h).2
 have le:=Finset.card_le_card sub
 have eq:(jPj D).card=(uo7 D).card:=by
  rw[jPj,Finset.card_map]
 rw[eq] at le
 change _ <= ((uo7 D).card:ℚ)
 exact_mod_cast le
private theorem uBlz {m q d g h f t c:EL}
 (loc:m*d^4=c^4*t+g^4) (fact:q=f^2*t*h^2)
 (qn:q≠0) (dn:d≠0):
 m/q=(c^2/(d^2*f*h))^2+g^4/(d^4*q):=by
 have fh:=qn
 rw[fact] at fh
 have hn:h≠0:=fun z=>fh (by rw[z,zero_pow (by decide),mul_zero])
 have fn:f≠0:=fun z=>fh (by rw[z,zero_pow (by decide),zero_mul,zero_mul])
 field_simp
 linear_combination f^2*h^2*loc - c^4*fact
private theorem uDdi (x:L) {F c h:EL}
 (r:F+c^2+h=0\/2<=ord x (F+c^2+h)) (hn:h≠0) (ho:2<=ord x h):
 rationalDerivative F=0\/2<=ord x (rationalDerivative F):=by
 have u:F+c^2=0\/2<=ord x (F+c^2):=by
  by_cases ne:F+c^2=0
  ·exact .inl ne
  right
  have eq:F+c^2+h+h=F+c^2:=by rw[add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have z:=uhn x (eq.symm ▸ ne:F+c^2+h+h≠0) r (.inr ho)
  rwa[eq,min_self] at z
 have ds:rationalDerivative (F+c^2)=rationalDerivative F:=by
  rw[ufR,uhJ,add_zero]
 rw[<-ds]
 by_cases dn:rationalDerivative (F+c^2)=0
 ·exact .inl dn
 have fn:F+c^2≠0:=fun z=>dn (by rw[z,umm])
 exact .inr (usS x fn dn 2 (u.resolve_left fn))
private theorem uDz5 (data:A.TerminalData B r) (input:NativeInputs A r)
 (i:BinaryIRSProfile.Index) (two:D.k i=2) (x:L) (atNode:x=(algebraMap K L) (BinaryIRSProfile.domain i))
 (ha:ord x (ext (planeMap (D.gj 2)))=3)
 (hb:1<=ord x (ext (planeMap (D.gj 1))))
 (hq:ord x (ext (planeMap q))=7)
 (hk:ord x (ext A.terminalK)=7)
 (hg:ord x (ext (planeMap (A.secondG B)))=8)
 (hd:ord x (ext (planeMap B.den))=0)
 (hr:ord x (ext R)= -4):
 let a:=ext (planeMap (D.gj 2))
 let V:=ext (planeValue s+planeMap (C (D.y i)))
 rationalDerivative (a*V)=0\/2<=ord x (rationalDerivative (a*V)):=by
 intro a V
 let M:=ext (planeMap Ndom)
 let d:=ext (planeMap B.den)
 let Q:=ext (planeMap q)
 let g:=ext (planeMap (A.secondG B))
 let h:=ext (planeMap A.G)
 let f:=ext B.next
 let t:=ext (planeMap (alphaY (C A.eta) B.num B.den))
 let c:=ext (planeMap (C A.gamma))
 let R0:=ext R
 have nz (v:K[X]) (vn:v≠0):ext (planeMap v)≠0:=by
  apply (_root_.map_ne_zero _).mpr
  exact fun e=>vn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using e))
 have qn:Q≠0:=nz _ input.qn
 have dn:d≠0:=nz _ B.den_ne
 have gn:g≠0:=nz _ data.secondG_ne
 have an:a≠0:=nz _ D.ucc
 have cn:c≠0:=nz _ (C_ne_zero.mpr A.gamma_ne)
 have rn:R0≠0:=by intro he;change ord x R0= -4 at hr;rw[he,uli] at hr;(first|lia|omega)
 have fact:Q=f^2*t*h^2:=by
  have wf:planeMap q=A.layer.next*(planeMap A.G)^2:=A.layer.wronskian
  rw[B.factor] at wf
  simpa only [Q,f,t,h,map_mul,map_pow] using congrArg ext wf
 have loc:M*d^4=c^4*t+g^4:=by
  have lo:Ndom*B.den^4=(C A.gamma)^4*alphaY (C A.eta) B.num B.den+(A.secondG B)^4:=B.locator
  simpa only [M,d,c,t,g,map_mul,map_pow,map_add] using congrArg (fun v:K[X]=>ext (planeMap v)) lo
 have rem:=uDLP data input i two x atNode ha hb hq hk
 change a*V+M/Q*(c*a*R0)^2=0\/2<=ord x (a*V+M/Q*(c*a*R0)^2) at rem
 rw[uBlz loc fact qn dn,add_mul,<-mul_pow,<-add_assoc] at rem
 have n1:=pow_ne_zero 4 gn
 have n2:=mul_ne_zero (pow_ne_zero 4 dn) qn
 have n3:=mul_ne_zero cn an
 have n4:=mul_ne_zero n3 rn
 have co:ord x c=0:=uiZ x _
 apply uDdi x rem (mul_ne_zero (div_ne_zero n1 n2) (pow_ne_zero 2 n4))
 rw[ord_mul x (div_ne_zero n1 n2) (pow_ne_zero 2 n4),ord_div x n1 n2,ord_pow x gn,
  ord_mul x (pow_ne_zero 4 dn) qn,ord_pow x dn,ord_pow x n4,ord_mul x n3 rn,ord_mul x cn an,co]
 change ord x a=3 at ha
 change ord x d=0 at hd
 change ord x Q=7 at hq
 change ord x g=8 at hg
 change ord x R0= -4 at hr
 rw[ha,hd,hq,hg,hr]
 norm_num
open ucn ubi ucP ujA
local notation (priority:=high) "X" =>Polynomial.X
private theorem u1D {F:Type*} [Field F] (f:BiPoly F) (x y:F) (j:ℕ):
  ((taylor (C y) f).coeff j).comp (C x+X)=(shiftBi x y f).coeff j:=by
 let j₀:=compRingHom (C x+X)
 have inside:(X+C (C y):BiPoly F).map j₀=C (C y)+X:=by
  rw[Polynomial.map_add,Polynomial.map_X,Polynomial.map_C]
  change X+C ((C y).comp (C x+X))=C (C y)+X
  rw[C_comp,add_comm]
 have e:(taylor (C y) f).map j₀=shiftBi x y f:=by
  rw[taylor_apply,Polynomial.map_comp,inside]
  rfl
 have h:=congrArg (fun p:BiPoly F=>p.coeff j) e
 rw[coeff_map] at h
 exact h
private theorem u5W (D:ubN) (y:K):
  (taylor (C y) D.f0).coeff 2=(D.Pj 1).comp (X^2)+(D.gj 1).derivative*C y/\
  (taylor (C y) D.f0).coeff 4=(D.Pj 2).comp (X^2)+(D.gj 2).derivative*C y:=by
 have noShift (j:ℕ):(taylor (C y) D.f0).coeff j=(shiftBi 0 y D.f0).coeff j:=by
  have e:=u1D D.f0 0 y j
  simpa only [map_zero,zero_add,comp_X] using e
 rw[noShift 2,noShift 4,D.uwD,Fin.sum_univ_three]
 constructor <;>
  simp only[Fin.val_zero,Fin.val_one,Fin.val_two,coeff_add,coeff_C_mul_X_pow] <;>
  norm_num[ulj,ubN.A0sh,ubN.Bsh,add_comp,mul_comp,C_comp]<;>ring
private theorem uDjb (s:ubh D) (x:L) (i:BinaryIRSProfile.Index)
 (atNode:x=(algebraMap K L) (BinaryIRSProfile.domain i))
 (d:rationalDerivative (ext (planeMap (D.gj 2))*ext (planeValue s+planeMap (C (D.y i))))=0\/
  2<=ord x (rationalDerivative (ext (planeMap (D.gj 2))*ext (planeValue s+planeMap (C (D.y i)))))):
 (taylor (D.y i) (D.f0.map (evalRingHom (BinaryIRSProfile.domain i)))).coeff 4=0:=by
 let u:=(taylor (C (D.y i)) D.f0).coeff 4
 have eq:rationalDerivative (ext (planeMap (D.gj 2))*ext (planeValue s+planeMap (C (D.y i))))=ext (planeMap u):=by
  rw[<-map_mul,uh8,mul_add,ufR,us8,
   <-map_mul,ufU,derivative_mul,derivative_C,mul_zero,add_zero,<-map_add]
  unfold u;rw[(u5W D (D.y i)).2]
 rw[eq] at d
 have mapEq:(taylor (C (D.y i)) D.f0).map (evalRingHom (BinaryIRSProfile.domain i))=
   taylor (D.y i) (D.f0.map (evalRingHom (BinaryIRSProfile.domain i))):=by rw[map_taylor];simp
 rw[<-mapEq,coeff_map]
 change u.eval (BinaryIRSProfile.domain i)=0
 by_cases un:u=0
 ·rw[un,eval_zero]
 have up:ext (planeMap u)≠0:=by
  apply (_root_.map_ne_zero _).mpr
  exact fun e=>un ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using e))
 have od:=d.resolve_left up
 rw[atNode,ucj,<-eq_rootMultiplicity_map (algebraMap K L).injective] at od
 exact (rootMultiplicity_pos un).mp (by (first|lia|omega))
private theorem p72 {n:TerminalPointNumbers} (p:TerminalPointRows .exception n)
 (hr:2*n.terminalDenominator+n.finalSource=7) (he:n.finalSource=1)
 (hg:n.secondNumerator=8):n.secondDenominator=0/\n.wronskianOrder=7/\0<=n.middle:=by
 have cn:=p.coprime_second
 have c:0<=n.firstCoefficient:=by simpa [TerminalSiteKind.lowAllowance] using p.uiX
 have d:=p.D_eq
 have e:=p.second_factor
 have f:=p.wronskian
 have s:=p.first_denominator_nonneg
 have a:=p.cross_low
 have b:=p.cross_upper_first
 have m:0<=n.middle:=by simpa [TerminalSiteKind.lowAllowance] using p.middle_lower
 (first|lia|omega)
theorem jZk (data:A.TerminalData B r) (input:NativeInputs A r) (x:L)
  (hk:ord x (ext A.terminalK)=7)
  (hr:2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B))=7)
  (he:ord x (ext (A.terminalY B))=1)
  (hw:ord x (ext (planeMap (A.secondG B)))-ord x (ext R)=12)
  (hg:ord x (ext (planeMap (A.secondG B)))=8)
  (ha:ord x (ext (planeMap (D.gj 2)))=3)
  (hi:ucY D x=0) (hv:udQ D x=0):1<=wzO D x:=by
 obtain ⟨kind,atSite⟩:=ujT D input.cap x
 obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.cap input.primitive x atSite
 obtain ⟨me,ai,av⟩:=atSite.site_values
 rw[ai] at hi
 rw[av] at hv
 cases atSite with
 | exterior away =>
  have no:ord x (ext (A.terminalY B))=0:=pr.exteriorY1 rfl (by change 0<ord x (ext (planeMap (A.secondG B)));(first|lia|omega))
  exact False.elim (zero_ne_one (no.symm.trans he))
 | high i atNode two reg =>
  have no:ord x (ext (planeMap (D.gj 2)))=0:=pr.high_leading rfl
  (first|lia|omega)
 | exception i atNode ex =>
  obtain ⟨hd,hq,hb⟩:=p72 pr hr he hg
  change ord x (ext (planeMap Ndom))=1 at me
  change 0<=ord x (ext (planeMap (D.gj 1)))-ord x (ext (planeMap Ndom)) at hb
  have native:i∈ujU D:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,ex⟩
  rw[urY] at native
  obtain ⟨two,bad⟩:=(Finset.mem_filter.mp native).2
  have d:=uDz5 data input i two x atNode ha (by (first|lia|omega)) hq hk hg hd (by (first|lia|omega))
  have z:=uDjb s x i atNode d
  have lead:2<=(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i):=by
   rw[atNode,ucj,<-eq_rootMultiplicity_map (algebraMap K L).injective] at ha
   (first|lia|omega)
  have cond:i∈uo7 D:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,two,bad,
    Or.inr ((odd72 D _).2.trans (uB7a _ _ D.ucc lead).2),z⟩
  have mem:x∈jPj D:=Finset.mem_map.mpr ⟨i,cond,atNode.symm⟩
  simp only[wzO,if_pos mem,le_refl]
 | one i atNode one =>exact False.elim (one_ne_zero (show (1:ℤ)=0 from hi))
 | zero i atNode zero =>exact False.elim (one_ne_zero (show (1:ℤ)=0 from hi))
 | three i atNode three =>exact False.elim (one_ne_zero (show (1:ℤ)=0 from hv))
end
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsPureAt72
section ProofsLightExact72
namespace ProximityPrize.SubmissionBinaryLower.T60
set_option maxHeartbeats 3800000
set_option maxRecDepth 9000
variable {i b v k r e w g a z u n D y:ℤ}
theorem uCST (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%4 <= 1) (zr:(e+u)%2=0\/(e+u-1)%8=0)
 (yl: -((e+u)%8) <= y)
 (ny:u=0-> 0<n-> 0<g-> n-n%2 <= D/\D+e-4 <= y/\(g-e <= y\/2*D-g+3*e <= y))
 (no:0<g-> i<=e)
 (mid:Middle69 i v k r e w g a):
 0 <= 24*k+18*r-8*e-3*w-23*g+72*i-36*v+10*D+14*y:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord cs gd zd
 have shift:=mid.shift
 have three:=mid.three
 have small:=mid.small
 have yl1:-4<=y:=by clear*-tw zr yl;omega
 have dl:-1<=D:=by clear*-lo;omega
 have bad':24*k+18*r-8*e-3*w-23*g+72*i-36*v+10*D+14*y < 0-> False:=by
  intro hx
  have bad:24*k+18*r-8*e-3*w-23*g+72*i-36*v+10*D+14*y<=-1:=by clear*-hx;omega
  rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,cs⟩
  ·have p5:r-e=2*((r-e)/2):=by clear*-er;omega
   have p8:4*v-3*i<=2*k-w:=by clear*-so bn;omega
   have p16:0<=w∨-w<=k:=by clear*-zero;omega
   have p17:v=0\/(2<=r/\w<=0):=by clear*-vn iv ii z3;omega
   have p19:v=0\/k=1-2*w\/2+r-2*w<=2*k:=by clear*-vn iv ii g0 three;omega
   have p20:r<=0\/2<=r\/w<=0\/2<=w:=by by_contra! h;exact small g0 (by (first|lia|omega)) (by (first|lia|omega))
   have p22:(k-r+w+e-8*((k-r+w+e)/8))<=4:=by clear*-tw zr yl ord zd en eu lo;omega
   have p23: -(k-r+w+e-8*((k-r+w+e)/8))<=y:=by clear*-tw zr yl ord zd en eu lo;omega
   have p24:((k-r+w+e-8*((k-r+w+e)/8))=0∧-e<=D)\/((k-r+w+e-8*((k-r+w+e)/8))=1/\e-1<=D)\/((k-r+w+e-8*((k-r+w+e)/8))=4∧-e<=D):=by clear*-tw zr yl ord zd en eu lo;omega
   rcases p24 with ⟨u0p0,u0p1⟩|⟨u0p0,u0p1⟩|⟨u0p0,u0p1⟩
   ·rcases zl with u1p0|u1p0
    ·rcases p17 with u2p0|⟨u2p0,u2p1⟩
     ·have u3p:e<=0\/1<=e:=by clear*-i v k r w D e a g n y;omega
      rcases u3p with u3p0|u3p0
      ·linarith only[ii,rn,p8,bad,g0,wi,p23,u0p0,u1p0,u2p0,u3p0]
      ·have u4p:i<=0\/1<= i:=by clear*-i v k r w D e a g n y;omega
       rcases u4p with u4p0|u4p0
       ·obtain u5p0|u5p0|u5p0|u5p0:=p20
        ·have u6p:((r-e)/2)<=-1\/0<=((r-e)/2):=by clear*-i v k r w D e a g n y;omega
         rcases u6p with u6p0|u6p0
         ·linarith only[eu,p5,rn,u3p0,u6p0]
         ·linarith only[ii,p5,rn,p8,bad,g0,wi,p23,u0p0,u1p0,u2p0,u3p0,u6p0]
        ·linarith only[ii,eu,p8,bad,g0,wi,p23,u0p0,u1p0,u2p0,u3p0,u5p0]
        ·have u6p:((r-e)/2)<=-1\/0<=((r-e)/2):=by clear*-i v k r w D e a g n y;omega
         rcases u6p with u6p0|u6p0
         ·linarith only[eu,p5,rn,u3p0,u6p0]
         ·linarith only[ii,p5,rn,p8,bad,g0,wi,p23,u0p0,u1p0,u2p0,u3p0,u6p0]
        ·linarith only[ii,eu,p8,bad,g0,wi,p23,u0p0,u1p0,u2p0,u3p0,u5p0]
       ·linarith only[eu,rn,p8,bad,g0,wi,p23,u0p0,u1p0,u2p0,u3p0,u4p0]
     ·linarith only[ii,eu,p8,bad,g0,p23,u0p0,u0p1,u1p0,u2p0]
    ·obtain u2p0|u2p0:=p16
     ·have u3p:e<=0\/1<=e:=by clear*-i v k r w D e a g n y;omega
      rcases u3p with u3p0|u3p0
      ·linarith only[ii,rn,ki,p8,bad,g0,p23,u0p0,u1p0,u2p0,u3p0]
      ·rcases p17 with u4p0|⟨u4p0,u4p1⟩
       ·have u5p:i<=0\/1<= i:=by clear*-i v k r w D e a g n y;omega
        rcases u5p with u5p0|u5p0
        ·obtain u6p0|u6p0|u6p0|u6p0:=p20
         ·have u7p:((r-e)/2)<=-1\/0<=((r-e)/2):=by clear*-i v k r w D e a g n y;omega
          rcases u7p with u7p0|u7p0
          ·linarith only[eu,p5,rn,u3p0,u7p0]
          ·linarith only[ii,p5,ki,p8,bad,g0,p23,u0p0,u1p0,u2p0,u3p0,u6p0,u7p0]
         ·linarith only[ii,eu,ki,p8,bad,g0,p23,u0p0,u1p0,u2p0,u3p0,u6p0]
         ·have u7p:((r-e)/2)<=-1\/0<=((r-e)/2):=by clear*-i v k r w D e a g n y;omega
          rcases u7p with u7p0|u7p0
          ·linarith only[eu,p5,rn,u3p0,u7p0]
          ·linarith only[ii,eu,p5,ki,p8,bad,g0,p23,u0p0,u1p0,u2p0,u3p0,u7p0]
         ·linarith only[ii,vn,eu,p8,bad,g0,wi,p23,u0p0,u1p0,u3p0,u6p0]
        ·linarith only[eu,rn,ki,bad,g0,p23,u0p0,u1p0,u2p0,u3p0,u4p0,u5p0]
       ·linarith only[ii,eu,ki,p8,bad,g0,p23,u0p0,u1p0,u2p0,u3p0,u4p0]
     ·have u3p:e<=0\/1<=e:=by clear*-i v k r w D e a g n y;omega
      rcases u3p with u3p0|u3p0
      ·linarith only[ii,rn,p8,bad,g0,p23,u0p0,u1p0,u2p0,u3p0]
      ·have u4p:i<=0\/1<= i:=by clear*-i v k r w D e a g n y;omega
       rcases u4p with u4p0|u4p0
       ·obtain u5p0|u5p0|u5p0|u5p0:=p20
        ·rcases p17 with u6p0|⟨u6p0,u6p1⟩
         ·have u7p:((r-e)/2)<=-1\/0<=((r-e)/2):=by clear*-i v k r w D e a g n y;omega
          rcases u7p with u7p0|u7p0
          ·linarith only[eu,p5,rn,u3p0,u7p0]
          ·linarith only[ii,p5,p8,bad,g0,p23,u0p0,u1p0,u2p0,u3p0,u5p0,u7p0]
         ·linarith only[eu,u3p0,u5p0,u6p0]
        ·linarith only[ii,eu,p8,bad,g0,p23,u0p0,u1p0,u2p0,u3p0,u5p0]
        ·rcases p17 with u6p0|⟨u6p0,u6p1⟩
         ·have u7p:((r-e)/2)<=-1\/0<=((r-e)/2):=by clear*-i v k r w D e a g n y;omega
          rcases u7p with u7p0|u7p0
          ·linarith only[eu,p5,rn,u3p0,u7p0]
          ·linarith only[ii,eu,p5,p8,bad,g0,p23,u0p0,u1p0,u2p0,u3p0,u7p0]
         ·linarith only[ii,eu,p8,bad,g0,p23,u0p0,u1p0,u2p0,u3p0,u6p0]
        ·linarith only[ii,vn,eu,p8,bad,g0,wi,p23,u0p0,u1p0,u3p0,u5p0]
       ·linarith only[eu,rn,p8,bad,g0,p23,u0p0,u1p0,u2p0,u3p0,u4p0]
   ·rcases p17 with u1p0|⟨u1p0,u1p1⟩
    ·have u2p:i<=0\/1<= i:=by clear*-i v k r w D e a g n y;omega
     rcases u2p with u2p0|u2p0
     ·have u3p:((k-r+w+e)/8)<=-1\/0<=((k-r+w+e)/8):=by clear*-i v k r w D e a g n y;omega
      rcases u3p with u3p0|u3p0
      ·obtain u4p0|u4p0:=p16
       ·linarith only[ii,en,ki,dl,bad,g0,p23,u0p0,u1p0,u3p0,u4p0]
       ·linarith only[ii,en,ki,dl,bad,g0,p23,u0p0,u1p0,u3p0,u4p0]
      ·obtain u4p0|u4p0|u4p0|u4p0:=p20
       ·have u5p:e<=0\/1<=e:=by clear*-i v k r w D e a g n y;omega
        rcases u5p with u5p0|u5p0
        ·linarith only[ii,rn,dl,bad,g0,wi,p23,u0p0,u1p0,u3p0,u5p0]
        ·have u6p:((r-e)/2)<=-1\/0<=((r-e)/2):=by clear*-i v k r w D e a g n y;omega
         rcases u6p with u6p0|u6p0
         ·linarith only[eu,p5,rn,u0p0,u5p0,u6p0]
         ·linarith only[ii,p5,dl,bad,g0,wi,p23,u0p0,u1p0,u3p0,u4p0,u5p0,u6p0]
       ·linarith only[ii,eu,p8,bad,g0,p23,u0p0,u0p1,u3p0,u4p0]
       ·have u5p:e<=0\/1<=e:=by clear*-i v k r w D e a g n y;omega
        rcases u5p with u5p0|u5p0
        ·linarith only[ii,rn,dl,bad,g0,wi,p23,u0p0,u1p0,u3p0,u5p0]
        ·have u6p:((r-e)/2)<=-1\/0<=((r-e)/2):=by clear*-i v k r w D e a g n y;omega
         rcases u6p with u6p0|u6p0
         ·linarith only[eu,p5,rn,u0p0,u5p0,u6p0]
         ·linarith only[ii,en,p5,bad,g0,p23,u0p0,u0p1,u1p0,u3p0,u4p0,u5p0,u6p0]
       ·linarith only[ii,vn,p8,bad,g0,wi,p23,u0p0,u0p1,u3p0,u4p0]
     ·linarith only[rn,ki,p8,dl,bad,g0,p23,u0p0,u0p1,u1p0,u2p0]
    ·obtain u2p0|u2p0:=p16
     ·linarith only[ii,ki,p8,dl,bad,g0,p23,u0p0,u0p1,u1p0,u2p0]
     ·linarith only[ii,p8,dl,bad,g0,p23,u0p0,u0p1,u1p0,u2p0]
   ·rcases p17 with u1p0|⟨u1p0,u1p1⟩
    ·have u2p:((k-r+w+e)/8)<=-1\/0<=((k-r+w+e)/8):=by clear*-i v k r w D e a g n y;omega
     rcases u2p with u2p0|u2p0
     ·obtain u3p0|u3p0:=p16
      ·linarith only[ii,ki,yl1,bad,g0,p22,u0p0,u0p1,u1p0,u2p0,u3p0]
      ·linarith only[ii,ki,yl1,bad,g0,p22,u0p0,u0p1,u1p0,u2p0,u3p0]
     ·have u3p:((r-e)/2)<=-1\/0<=((r-e)/2):=by clear*-i v k r w D e a g n y;omega
      rcases u3p with u3p0|u3p0
      ·linarith only[eu,p5,rn,p22,u0p0,u3p0]
      ·linarith only[ii,eu,p5,bad,g0,wi,p23,u0p0,u0p1,u1p0,u2p0,u3p0]
    ·obtain u2p0|u2p0|u2p0:=p19
     ·have u3p:i<=0\/1<= i:=by clear*-i v k r w D e a g n y;omega
      rcases u3p with u3p0|u3p0
      ·have u4p:((k-r+w+e)/8)<=-1\/0<=((k-r+w+e)/8):=by clear*-i v k r w D e a g n y;omega
       rcases u4p with u4p0|u4p0
       ·obtain u5p0|u5p0:=p16
        ·linarith only[ii,ki,yl1,bad,g0,p22,u0p0,u0p1,u2p0,u4p0,u5p0]
        ·linarith only[ii,ki,yl1,bad,g0,p22,u0p0,u0p1,u2p0,u4p0,u5p0]
       ·linarith only[ii,eu,dl,yl1,bad,g0,p22,u0p0,u1p0,u1p1,u2p0,u4p0]
      ·linarith only[eu,ki,yl1,bad,g0,p22,u0p0,u0p1,u1p0,u1p1,u2p0,u3p0]
     ·have u3p:i<=0\/1<= i:=by clear*-i v k r w D e a g n y;omega
      rcases u3p with u3p0|u3p0
      ·have u4p:v<=0\/1<=v:=by clear*-i v k r w D e a g n y;omega
       rcases u4p with u4p0|u4p0
       ·have u5p:e<=0\/1<=e:=by clear*-i v k r w D e a g n y;omega
        rcases u5p with u5p0|u5p0
        ·linarith only[ii,yl1,bad,g0,p22,u0p0,u0p1,u1p0,u1p1,u2p0,u4p0,u5p0]
        ·have u6p:((r-e)/2)<=0\/1<=((r-e)/2):=by clear*-i v k r w D e a g n y;omega
         rcases u6p with u6p0|u6p0
         ·linarith only[eu,p5,p22,u0p0,u1p0,u2p0,u5p0,u6p0]
         ·linarith only[ii,eu,p5,dl,yl1,bad,g0,p22,u0p0,u1p1,u2p0,u4p0,u5p0,u6p0]
       ·have u5p:((r-e)/2)<=1\/2<=((r-e)/2):=by clear*-i v k r w D e a g n y;omega
        rcases u5p with u5p0|u5p0
        ·have u6p:((k-r+w+e)/8)<=-1\/0<=((k-r+w+e)/8):=by clear*-i v k r w D e a g n y;omega
         rcases u6p with u6p0|u6p0
         ·linarith only[ii,iv,p5,p8,p22,u0p0,u2p0,u4p0,u5p0,u6p0]
         ·linarith only[ii,iv,eu,rn,dl,bad,g0,p23,u0p0,u1p0,u2p0,u4p0,u6p0]
        ·linarith only[ii,iv,p5,p8,yl1,bad,g0,p22,u0p0,u0p1,u2p0,u4p0,u5p0]
      ·linarith only[iv,eu,yl1,bad,g0,p22,u0p0,u0p1,u1p0,u1p1,u2p0,u3p0]
     ·have u3p:i<=0\/1<= i:=by clear*-i v k r w D e a g n y;omega
      rcases u3p with u3p0|u3p0
      ·have u4p:v<=0\/1<=v:=by clear*-i v k r w D e a g n y;omega
       rcases u4p with u4p0|u4p0
       ·linarith only[ii,eu,yl1,bad,g0,p22,u0p0,u0p1,u1p0,u1p1,u2p0,u4p0]
       ·have u5p:((r-e)/2)<=1\/2<=((r-e)/2):=by clear*-i v k r w D e a g n y;omega
        rcases u5p with u5p0|u5p0
        ·have u6p:((k-r+w+e)/8)<=-1\/0<=((k-r+w+e)/8):=by clear*-i v k r w D e a g n y;omega
         rcases u6p with u6p0|u6p0
         ·linarith only[ii,iv,p5,p22,u0p0,u1p0,u2p0,u4p0,u5p0,u6p0]
         ·linarith only[ii,iv,eu,dl,yl1,bad,g0,p22,u0p0,u1p0,u1p1,u4p0,u6p0]
        ·linarith only[ii,iv,en,p5,yl1,bad,g0,p22,u0p0,u0p1,u1p1,u2p0,u4p0,u5p0]
      ·linarith only[iv,eu,yl1,bad,g0,p22,u0p0,u0p1,u1p0,u1p1,u2p0,u3p0]
  have gp:32<=g:=by clear*-gd ge;omega
  specialize no (by (first|lia|omega))
  rcases cs with ⟨gr,g1,g2,g3,g4⟩|⟨kr,gd1,vr,hu,hn,alt⟩|⟨wr,wl,ww,va⟩
  ·have p8:4*v-3*i<=2*k-w:=by clear*-so bn;omega
   have p16:v=0\/e=1:=by clear*-ve vn iv ii;omega
   have p18:2*g<=w+r\/2*g-i<=r:=by clear*-g1;omega
   obtain u0p0|u0p0:=p16
   ·obtain u1p0|u1p0:=p18
    ·linarith only[ii,vn,eu,p8,dl,yl1,bad,gp,gr,u1p0]
    ·linarith only[ii,eu,ki,p8,dl,yl1,bad,gp,u0p0,u1p0]
   ·obtain u1p0|u1p0:=p18
    ·linarith only[ii,vn,eu,p8,dl,yl1,bad,gp,gr,u0p0,u1p0]
    ·linarith only[ii,iv,eu,ki,p8,dl,yl1,bad,gp,u0p0,u1p0]
  ·obtain ⟨nd,ne,ng⟩:=ny hu hn (by (first|lia|omega))
   have p8:4*v-3*i<=2*k-w:=by clear*-so bn;omega
   have p16:v=0\/e=1:=by clear*-ve vn iv ii;omega
   have p19:v=0\/2<=r:=by clear*-vr vn iv ii;omega
   have p21:a+2*g-w-r<=n\/2*g-r-i<=2*n:=by clear*-alt;omega
   have p23:n-2*(n/2)<=1:=by clear*-hn;omega
   have p24:2*(n/2)<=D:=by clear*-nd;omega
   have p27: -e<=y:=by clear*-yl hu en eu;omega
   obtain u0p0|u0p0:=p16
   ·obtain u1p0|u1p0:=p21
    ·linarith only[ii,vn,eu,p8,an,bad,gp,kr,p23,p24,ne,p27,u1p0]
    ·rcases ng with u2p0|u2p0
     ·linarith only[ii,eu,rn,p8,bad,gp,kr,gd1,u2p0]
     ·linarith only[ii,en,p8,bad,gp,kr,gd1,p23,p24,u1p0,u2p0]
   ·obtain u1p0|u1p0:=p21
    ·linarith only[ii,vn,eu,p8,an,bad,gp,kr,p23,p24,ne,p27,u0p0,u1p0]
    ·obtain u2p0|u2p0:=p19
     ·rcases ng with u3p0|u3p0
      ·linarith only[ii,eu,rn,ki,p8,bad,gp,gd1,u0p0,u2p0,u3p0]
      ·linarith only[ii,en,p8,bad,gp,kr,gd1,p23,p24,u0p0,u1p0,u3p0]
     ·rcases ng with u3p0|u3p0
      ·linarith only[ii,eu,rn,p8,bad,gp,kr,gd1,u0p0,u2p0,u3p0]
      ·linarith only[ii,p8,bad,no,gp,kr,gd1,p23,p24,u0p0,u1p0,u3p0]
  ·have p5:r-e=2*((r-e)/2):=by clear*-er;omega
   have p8:4*v-3*i<=2*k-w:=by clear*-so bn;omega
   have p10:g=32*(g/32):=by clear*-gd;omega
   have p16:v=0\/e=1:=by clear*-ve vn iv ii;omega
   have p20:v=0\/a=1:=by clear*-va vn iv ii;omega
   have p22:(k-r+w+e-8*((k-r+w+e)/8))<=4:=by clear*-tw zr yl ord zd en eu lo;omega
   have p23: -(k-r+w+e-8*((k-r+w+e)/8))<=y:=by clear*-tw zr yl ord zd en eu lo;omega
   have p24:((k-r+w+e-8*((k-r+w+e)/8))=0∧-e<=D)\/((k-r+w+e-8*((k-r+w+e)/8))=1/\e-1<=D)\/((k-r+w+e-8*((k-r+w+e)/8))=4∧-e<=D):=by clear*-tw zr yl ord zd en eu lo;omega
   have u0p:((r-e)/2)<=11\/12<=((r-e)/2):=by clear*-i v k r w D e a g n y;omega
   rcases u0p with u0p0|u0p0
   ·have u1p:i<=0\/1<= i:=by clear*-i v k r w D e a g n y;omega
    rcases u1p with u1p0|u1p0
    ·rcases p24 with ⟨u2p0,u2p1⟩|⟨u2p0,u2p1⟩|⟨u2p0,u2p1⟩
     ·linarith only[ii,vn,eu,p8,an,bad,gp,wr,wl,p23,u2p0,u2p1]
     ·linarith only[ii,vn,p8,an,dl,bad,gp,wr,wl,p23,u2p0,u2p1]
     ·obtain u3p0|u3p0:=p16
      ·have u4p:((r-e)/2)<=10\/11<=((r-e)/2):=by clear*-i v k r w D e a g n y;omega
       rcases u4p with u4p0|u4p0
       ·linarith only[vn,eu,p5,an,gp,wr,wl,p22,u1p0,u2p0,u4p0]
       ·have u5p:((k-r+w+e)/8)<=4\/5<=((k-r+w+e)/8):=by clear*-i v k r w D e a g n y;omega
        rcases u5p with u5p0|u5p0
        ·linarith only[vn,eu,p5,p8,an,gp,wr,p22,u0p0,u1p0,u2p0,u4p0,u5p0]
        ·have u6p:e<=0\/1<=e:=by clear*-i v k r w D e a g n y;omega
         rcases u6p with u6p0|u6p0
         ·have u7p:(g/32)<=1\/2<=(g/32):=by clear*-i v k r w D e a g n y;omega
          rcases u7p with u7p0|u7p0
          ·linarith only[ii,p5,p10,yl1,bad,gp,ww,p22,u0p0,u2p0,u2p1,u3p0,u4p0,u5p0,u6p0,u7p0]
          ·linarith only[vn,p5,an,p10,wr,wl,p22,u0p0,u1p0,u2p0,u4p0,u6p0,u7p0]
         ·have u7p:(g/32)<=1\/2<=(g/32):=by clear*-i v k r w D e a g n y;omega
          rcases u7p with u7p0|u7p0
          ·linarith only[ii,eu,p5,p8,p10,dl,yl1,bad,gp,p22,u2p0,u4p0,u5p0,u6p0,u7p0]
          ·linarith only[eu,p5,an,p10,wr,ww,p22,u0p0,u1p0,u2p0,u4p0,u6p0,u7p0]
      ·obtain u4p0|u4p0:=p20
       ·have u5p:((r-e)/2)<=10\/11<=((r-e)/2):=by clear*-i v k r w D e a g n y;omega
        rcases u5p with u5p0|u5p0
        ·linarith only[vn,eu,p5,an,gp,wr,wl,p22,u1p0,u2p0,u3p0,u5p0]
        ·have u6p:(g/32)<=1\/2<=(g/32):=by clear*-i v k r w D e a g n y;omega
         rcases u6p with u6p0|u6p0
         ·have u7p:((k-r+w+e)/8)<=4\/5<=((k-r+w+e)/8):=by clear*-i v k r w D e a g n y;omega
          rcases u7p with u7p0|u7p0
          ·linarith only[vn,eu,p5,p8,an,gp,wr,p22,u0p0,u1p0,u2p0,u3p0,u5p0,u7p0]
          ·linarith only[ii,eu,p5,p8,p10,dl,yl1,bad,gp,p22,u2p0,u3p0,u5p0,u6p0,u7p0]
         ·linarith only[eu,p5,an,p10,wr,ww,p22,u0p0,u1p0,u2p0,u3p0,u5p0,u6p0]
       ·have u5p:v<=0\/1<=v:=by clear*-i v k r w D e a g n y;omega
        rcases u5p with u5p0|u5p0
        ·have u6p:((r-e)/2)<=10\/11<=((r-e)/2):=by clear*-i v k r w D e a g n y;omega
         rcases u6p with u6p0|u6p0
         ·linarith only[eu,p5,gp,wr,ww,p22,u1p0,u2p0,u3p0,u4p0,u6p0]
         ·have u7p:(g/32)<=1\/2<=(g/32):=by clear*-i v k r w D e a g n y;omega
          rcases u7p with u7p0|u7p0
          ·have u8p:((k-r+w+e)/8)<=4\/5<=((k-r+w+e)/8):=by clear*-i v k r w D e a g n y;omega
           rcases u8p with u8p0|u8p0
           ·linarith only[vn,eu,p5,p8,gp,wr,p22,u0p0,u1p0,u2p0,u3p0,u4p0,u6p0,u8p0]
           ·linarith only[ii,eu,p5,p10,dl,yl1,bad,gp,wr,p22,u0p0,u2p0,u3p0,u4p0,u5p0,u6p0,u7p0,u8p0]
          ·linarith only[eu,p5,p10,wr,ww,p22,u0p0,u1p0,u2p0,u3p0,u4p0,u6p0,u7p0]
        ·have u6p:((k-r+w+e)/8)<=4\/5<=((k-r+w+e)/8):=by clear*-i v k r w D e a g n y;omega
         rcases u6p with u6p0|u6p0
         ·linarith only[ii,eu,p5,p8,dl,yl1,bad,gp,wr,p22,u0p0,u2p0,u3p0,u4p0,u5p0,u6p0]
         ·linarith only[ii,iv,eu,p5,dl,yl1,bad,wr,wl,p22,u0p0,u2p0,u3p0,u4p0,u5p0,u6p0]
    ·have u2p:((k-r+w+e)/8)<=4\/5<=((k-r+w+e)/8):=by clear*-i v k r w D e a g n y;omega
     rcases u2p with u2p0|u2p0
     ·linarith only[vn,eu,p5,p8,an,dl,yl1,bad,gp,wr,p22,u0p0,u1p0,u2p0]
     ·have u3p:((r-e)/2)<=10\/11<=((r-e)/2):=by clear*-i v k r w D e a g n y;omega
      rcases u3p with u3p0|u3p0
      ·linarith only[vn,iv,eu,p5,p8,an,dl,bad,gp,wr,wl,p23,u1p0,u2p0,u3p0]
      ·have u4p:(g/32)<=1\/2<=(g/32):=by clear*-i v k r w D e a g n y;omega
       rcases u4p with u4p0|u4p0
       ·linarith only[p5,p8,p10,dl,yl1,bad,no,gp,wl,ww,p23,u0p0,u1p0,u2p0,u3p0,u4p0]
       ·linarith only[vn,iv,eu,p5,an,p10,wr,wl,u0p0,u1p0,u3p0,u4p0]
   ·rcases p24 with ⟨u1p0,u1p1⟩|⟨u1p0,u1p1⟩|⟨u1p0,u1p1⟩
    ·linarith only[ii,vn,eu,p5,p8,an,bad,gp,wr,wl,p23,u0p0,u1p0,u1p1]
    ·linarith only[ii,vn,p5,p8,an,dl,bad,gp,wr,wl,p23,u0p0,u1p0,u1p1]
    ·obtain u2p0|u2p0:=p16
     ·have u3p:(g/32)<=1\/2<=(g/32):=by clear*-i v k r w D e a g n y;omega
      rcases u3p with u3p0|u3p0
      ·have u4p:e<=0\/1<=e:=by clear*-i v k r w D e a g n y;omega
       rcases u4p with u4p0|u4p0
       ·linarith only[ii,vn,p5,p8,an,p10,yl1,bad,gp,wr,p22,u0p0,u1p0,u1p1,u3p0,u4p0]
       ·have u5p:((k-r+w+e)/8)<=3\/4<=((k-r+w+e)/8):=by clear*-i v k r w D e a g n y;omega
        rcases u5p with u5p0|u5p0
        ·linarith only[ii,vn,eu,p5,p8,an,yl1,bad,gp,wr,p22,u0p0,u1p0,u1p1,u4p0,u5p0]
        ·linarith only[ii,eu,p5,p8,p10,dl,yl1,bad,gp,p22,u0p0,u1p0,u3p0,u4p0,u5p0]
      ·have u4p:((r-e)/2)<=20\/21<=((r-e)/2):=by clear*-i v k r w D e a g n y;omega
       rcases u4p with u4p0|u4p0
       ·linarith only[vn,eu,p5,p8,an,p10,dl,yl1,bad,wr,wl,p22,u1p0,u3p0,u4p0]
       ·have u5p:i<=0\/1<= i:=by clear*-i v k r w D e a g n y;omega
        rcases u5p with u5p0|u5p0
        ·have u6p:((r-e)/2)<=21\/22<=((r-e)/2):=by clear*-i v k r w D e a g n y;omega
         rcases u6p with u6p0|u6p0
         ·have u7p:((k-r+w+e)/8)<=10\/11<=((k-r+w+e)/8):=by clear*-i v k r w D e a g n y;omega
          rcases u7p with u7p0|u7p0
          ·linarith only[vn,eu,p5,p8,an,p10,wr,p22,u1p0,u3p0,u4p0,u5p0,u6p0,u7p0]
          ·linarith only[ii,vn,eu,p5,an,yl1,bad,wr,wl,p22,u1p0,u1p1,u4p0,u6p0,u7p0]
         ·have u7p:(g/32)<=2\/3<=(g/32):=by clear*-i v k r w D e a g n y;omega
          rcases u7p with u7p0|u7p0
          ·linarith only[ii,vn,eu,p5,p8,an,p10,yl1,bad,wr,p22,u1p0,u1p1,u3p0,u6p0,u7p0]
          ·linarith only[ii,vn,eu,p8,an,p10,yl1,bad,wr,wl,p22,u1p0,u1p1,u7p0]
        ·linarith only[vn,eu,p5,p8,an,yl1,bad,wr,wl,p22,u1p0,u1p1,u4p0,u5p0]
     ·obtain u3p0|u3p0:=p20
      ·have u4p:i<=0\/1<= i:=by clear*-i v k r w D e a g n y;omega
       rcases u4p with u4p0|u4p0
       ·have u5p:(g/32)<=1\/2<=(g/32):=by clear*-i v k r w D e a g n y;omega
        rcases u5p with u5p0|u5p0
        ·have u6p:((k-r+w+e)/8)<=3\/4<=((k-r+w+e)/8):=by clear*-i v k r w D e a g n y;omega
         rcases u6p with u6p0|u6p0
         ·linarith only[ii,vn,eu,p5,p8,an,yl1,bad,gp,wr,p22,u0p0,u1p0,u1p1,u2p0,u6p0]
         ·linarith only[ii,eu,p5,p8,p10,dl,yl1,bad,gp,p22,u0p0,u1p0,u2p0,u5p0,u6p0]
        ·have u6p:((r-e)/2)<=20\/21<=((r-e)/2):=by clear*-i v k r w D e a g n y;omega
         rcases u6p with u6p0|u6p0
         ·linarith only[eu,p5,an,p10,wr,ww,p22,u1p0,u2p0,u4p0,u5p0,u6p0]
         ·have u7p:(g/32)<=2\/3<=(g/32):=by clear*-i v k r w D e a g n y;omega
          rcases u7p with u7p0|u7p0
          ·have u8p:((k-r+w+e)/8)<=10\/11<=((k-r+w+e)/8):=by clear*-i v k r w D e a g n y;omega
           rcases u8p with u8p0|u8p0
           ·have u9p:((r-e)/2)<=21\/22<=((r-e)/2):=by clear*-i v k r w D e a g n y;omega
            rcases u9p with u9p0|u9p0
            ·linarith only[vn,eu,p5,p8,an,p10,wr,p22,u1p0,u2p0,u4p0,u5p0,u6p0,u8p0,u9p0]
            ·linarith only[ii,vn,eu,p5,p8,an,p10,yl1,bad,wr,p22,u1p0,u1p1,u2p0,u5p0,u7p0,u9p0]
           ·linarith only[ii,eu,p5,p10,dl,yl1,bad,ww,p22,u1p0,u2p0,u3p0,u5p0,u6p0,u7p0,u8p0]
          ·linarith only[ii,vn,eu,p8,an,p10,dl,yl1,bad,wr,wl,p22,u1p0,u2p0,u7p0]
       ·have u5p:(g/32)<=1\/2<=(g/32):=by clear*-i v k r w D e a g n y;omega
        rcases u5p with u5p0|u5p0
        ·linarith only[vn,eu,p5,p8,an,p10,dl,yl1,bad,gp,wr,p22,u0p0,u1p0,u2p0,u4p0,u5p0]
        ·linarith only[vn,eu,p8,an,p10,dl,yl1,bad,wr,wl,p22,u1p0,u2p0,u4p0,u5p0]
      ·have u4p:i<=0\/1<= i:=by clear*-i v k r w D e a g n y;omega
       rcases u4p with u4p0|u4p0
       ·have u5p:v<=0\/1<=v:=by clear*-i v k r w D e a g n y;omega
        rcases u5p with u5p0|u5p0
        ·have u6p:(g/32)<=1\/2<=(g/32):=by clear*-i v k r w D e a g n y;omega
         rcases u6p with u6p0|u6p0
         ·linarith only[ii,vn,eu,p5,p8,p10,dl,yl1,bad,gp,wr,p22,u0p0,u1p0,u2p0,u3p0,u6p0]
         ·linarith only[ii,vn,eu,p8,p10,dl,yl1,bad,wr,ww,p22,u1p0,u2p0,u3p0,u6p0]
        ·have u6p:(g/32)<=1\/2<=(g/32):=by clear*-i v k r w D e a g n y;omega
         rcases u6p with u6p0|u6p0
         ·linarith only[ii,iv,eu,p5,p8,p10,dl,yl1,bad,gp,wr,p22,u0p0,u1p0,u2p0,u3p0,u5p0,u6p0]
         ·linarith only[ii,iv,eu,p8,p10,dl,yl1,bad,wr,wl,p22,u1p0,u2p0,u3p0,u5p0,u6p0]
       ·linarith only[vn,eu,p5,p8,dl,yl1,bad,wr,ww,p22,u0p0,u1p0,u2p0,u3p0,u4p0]
 exact le_of_not_gt bad'
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsLightExact72
section ProofsTLocalLong64
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 13000000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ} {j l:ℕ}
theorem uCG3 (ft:Frame j l i b v k r e w g a z u n D) (hj:4<=j) (hl:1<=l) (lj:l+3<=j) (h:l=1):
  0<=7*k+8*r-4*e-2*w-7*g+20*i-1*b-19*v+7*((2:ℤ)^l*D):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have dv16:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by (first|lia|omega))) zd
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st;subst l;norm_num at ord cs ⊢;clear hj hl lj gd zd;rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 have h0:0<= i:=by (first|lia|omega)
 have h1:0<= i-b:=by (first|lia|omega)
 have h2:0<= b:=by (first|lia|omega)
 have h4:0<= 1-i-v:=by (first|lia|omega)
 have h6:0<= 1-e:=by (first|lia|omega)
 have h7:0<= r:=by (first|lia|omega)
 have h8:0<= k+i:=by (first|lia|omega)
 have h9:0<= 2*k-w-4*v+3*i-b:=by (first|lia|omega)
 have h11:0<= r-e-2*((r-e)/2)/\0<= -(r-e-2*((r-e)/2)):=by (first|lia|omega)
 have h17:0<= D+1:=by (first|lia|omega)
 have h18:0<= g/\0<= -(g):=by (first|lia|omega)
 have h19:0<= r+i-w:=by (first|lia|omega)
 have h20:0<= w\/0<= w+k:=by (first|lia|omega)
 have h21:0<= -v\/0<= r-2/\0<= -w:=by (first|lia|omega)
 have h22:0<= -v\/0<= w\/0<= k+w-1:=by (first|lia|omega)
 have h23:0<= 2*D+k-r+w\/0<= 2*D-k+r-w:=by (first|lia|omega)
 have h24:0<= k-r+w-1\/0<= -1-k+r-w\/0<= D:=by (first|lia|omega)
 have h25:0<= k-r+w-2\/0<= -2-k+r-w\/0<= D:=by (first|lia|omega)
 by_contra! bad64
 have bad:0<= -1-((7)*k+(8)*r+(-4)*e+(-2)*w+(-7)*g+(20)*i+(-1)*b+(-19)*v+(7)*(2*D)):=by (first|lia|omega)
 obtain hh1|hh1:=lt_or_ge ((r-e)/2) 0;linarith only[h11,h6,h7,hh1];obtain h23|h23:=h23;obtain h21|h21:=h21;linarith only[bad,h0,h1,h11,h18,h19,h21,h23,h7,hh1];linarith only[bad,h0,h1,h18,h21,h23,h4,h6];obtain hh3|hh3:=lt_or_ge i 1;obtain h20|h20:=h20;obtain hh6|hh6:=lt_or_ge e 1;linarith only[bad,h0,h18,h19,h2,h20,h23,h8,h9,hh6];obtain h24|h24|h24:=h24;linarith only[bad,h0,h11,h18,h2,h20,h23,h24,h9,hh1,hh6];obtain hh8|hh8:=lt_or_ge r 3;obtain h25|h25|h25:=h25;linarith only[h24,h25];obtain hh10|hh10:=lt_or_ge ((r-e)/2) 1;linarith only[h11,h20,h25,h6,h8,hh10,hh3];linarith only[h11,hh10,hh6,hh8];linarith only[bad,h0,h11,h18,h2,h20,h24,h25,h8,h9,hh1];linarith only[bad,h0,h17,h18,h2,h20,h23,h6,h9,hh8];linarith only[bad,h0,h11,h18,h2,h20,h23,h24,h9,hh1,hh6];obtain h25|h25|h25:=h25;linarith only[bad,h0,h11,h18,h2,h23,h25,h4,h7,h9,hh1];obtain hh7|hh7:=lt_or_ge ((r-e)/2) 1;linarith only[h11,h20,h25,h6,hh7];obtain h22|h22|h22:=h22;linarith only[bad,h0,h11,h17,h18,h2,h20,h22,h23,h9,hh7];linarith only[bad,h0,h11,h17,h18,h2,h20,h22,h23,h9,hh7];linarith only[bad,h0,h18,h2,h22,h23,h25,h4,h6,h9];obtain h21|h21:=h21;linarith only[bad,h0,h11,h18,h2,h20,h21,h23,h25,h9,hh1];linarith only[bad,h0,h18,h2,h20,h21,h25,h4,h6,h9];linarith only[bad,h1,h11,h17,h18,h23,h4,h7,h8,hh1,hh3]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 have h0:0<= i:=by (first|lia|omega)
 have h2:0<= b:=by (first|lia|omega)
 have h4:0<= 1-i-v:=by (first|lia|omega)
 have h6:0<= 1-e:=by (first|lia|omega)
 have h8:0<= k+i:=by (first|lia|omega)
 have h9:0<= 2*k-w-4*v+3*i-b:=by (first|lia|omega)
 have h19:0<= D+1:=by (first|lia|omega)
 have h20:0<= g-16:=by (first|lia|omega)
 have h23:0<= r-g:=by (first|lia|omega)
 have h24:0<= w+r-2*g\/0<= r+i-2*g:=by (first|lia|omega)
 by_contra! bad64
 have bad:0<= -1-((7)*k+(8)*r+(-4)*e+(-2)*w+(-7)*g+(20)*i+(-1)*b+(-19)*v+(7)*(2*D)):=by (first|lia|omega)
 obtain h24|h24:=h24;linarith only[bad,h0,h19,h2,h20,h23,h24,h4,h6,h9];linarith only[bad,h0,h19,h2,h20,h24,h4,h6,h8,h9]
 have h0:0<= i:=by (first|lia|omega)
 have h2:0<= b:=by (first|lia|omega)
 have h4:0<= 1-i-v:=by (first|lia|omega)
 have h6:0<= 1-e:=by (first|lia|omega)
 have h7:0<= r:=by (first|lia|omega)
 have h9:0<= 2*k-w-4*v+3*i-b:=by (first|lia|omega)
 have h12:0<= r-e-2*((r-e)/2)/\0<= -(r-e-2*((r-e)/2)):=by (first|lia|omega)
 have h22:0<= -v\/0<= e-1:=by (first|lia|omega)
 have h26:0<= -v\/0<= r-2:=by (first|lia|omega)
 have h28:0<= r+i-g+2*D:=by (first|lia|omega)
 have h30:0<= i-e\/0<= r+i-g+2*D-1:=by (first|lia|omega)
 have h31:0<= 3*k-r+3*i-b-4*v:=by (first|lia|omega)
 by_contra! bad64
 have bad:0<= -1-((7)*k+(8)*r+(-4)*e+(-2)*w+(-7)*g+(20)*i+(-1)*b+(-19)*v+(7)*(2*D)):=by (first|lia|omega)
 obtain hh0|hh0:=lt_or_ge ((r-e)/2) 0;linarith only[h12,h6,h7,hh0];obtain h30|h30:=h30;obtain h22|h22:=h22;linarith only[bad,h2,h22,h28,h30,h31,h7,h9];linarith only[bad,h12,h2,h22,h28,h30,h31,h4,h9,hh0];obtain h26|h26:=h26;linarith only[bad,h0,h12,h2,h26,h30,h31,h6,h9,hh0];linarith only[bad,h0,h2,h26,h30,h31,h4,h6,h9]
 have h0:0<= i:=by (first|lia|omega)
 have h1:0<= i-b:=by (first|lia|omega)
 have h2:0<= b:=by (first|lia|omega)
 have h3:0<= v:=by (first|lia|omega)
 have h4:0<= 1-i-v:=by (first|lia|omega)
 have h5:0<= e:=by (first|lia|omega)
 have h6:0<= 1-e:=by (first|lia|omega)
 have h9:0<= 2*k-w-4*v+3*i-b:=by (first|lia|omega)
 have h10:0<= a:=by (first|lia|omega)
 have h11:0<= z:=by (first|lia|omega)
 have h12:0<= r-e-2*((r-e)/2)/\0<= -(r-e-2*((r-e)/2)):=by (first|lia|omega)
 have h13:0<= g-16*(g/16)/\0<= -(g-16*(g/16)):=by (first|lia|omega)
 have h14:0<= a-2*(a/2)/\0<= 1+2*(a/2)-a:=by (first|lia|omega)
 have h16:0<= 2*u-z-k+r-w/\0<= -(2*u-z-k+r-w):=by (first|lia|omega)
 have h17:0<= D+u-2*(u/2):=by (first|lia|omega)
 have h18:0<= u-2*(u/2)/\0<= 1-u+2*(u/2):=by (first|lia|omega)
 have h19:0<= D+1:=by (first|lia|omega)
 have h20:0<= g-16:=by (first|lia|omega)
 have h21:0<= z/\0<= -(z):=by (first|lia|omega)
 have h22:0<= -v\/0<= e-1:=by (first|lia|omega)
 have h23:0<= w-2*g-a+r/\0<= -(w-2*g-a+r):=by (first|lia|omega)
 have h24:0<= 2*r+i-4*v-w:=by (first|lia|omega)
 have h25:0<= 4*g+4*r-2*e+5*i+2-5*w:=by (first|lia|omega)
 have h26:0<= -v\/0<= a-1/\0<= 1-a:=by (first|lia|omega)
 by_contra! bad64
 have bad:0<= -1-((7)*k+(8)*r+(-4)*e+(-2)*w+(-7)*g+(20)*i+(-1)*b+(-19)*v+(7)*(2*D)):=by (first|lia|omega)
 obtain hh0|hh0:=lt_or_ge r 11;linarith only[h10,h20,h23,h24,h3,h4,hh0];obtain hh1|hh1:=lt_or_ge ((r-e)/2) 6;obtain hh2|hh2:=lt_or_ge (u/2) 5;linarith only[bad,h10,h11,h12,h16,h18,h19,h2,h20,h23,h3,h6,h9,hh1,hh2];obtain hh3|hh3:=lt_or_ge (g/16) 2;obtain hh4|hh4:=lt_or_ge (a/2) 1;obtain hh5|hh5:=lt_or_ge k 12;obtain hh6|hh6:=lt_or_ge D 0;obtain hh7|hh7:=lt_or_ge i 1;linarith only[h12,h13,h16,h17,h21,h25,hh0,hh1,hh2,hh3,hh5,hh6,hh7];linarith only[bad,h13,h14,h16,h17,h19,h21,h23,h4,h6,h9,hh0,hh2,hh3,hh4,hh7];linarith only[bad,h0,h10,h2,h23,h24,h25,h6,h9,hh0,hh6];obtain h26|h26:=h26;obtain hh7|hh7:=lt_or_ge w 22;linarith only[bad,h0,h1,h10,h19,h23,h26,h6,hh0,hh5,hh7];linarith only[bad,h1,h12,h13,h19,h25,h26,h6,hh1,hh3,hh5,hh7];linarith only[bad,h1,h12,h19,h20,h23,h24,h25,h26,h6,hh1,hh5];linarith only[bad,h12,h14,h16,h17,h19,h20,h21,h23,h24,h25,h6,h9,hh1,hh2,hh4];linarith only[h10,h12,h13,h23,h25,h3,h4,h6,hh1,hh3];obtain hh2|hh2:=lt_or_ge k 11;linarith only[bad,h0,h10,h12,h19,h2,h23,h3,h5,h9,hh1,hh2];obtain hh3|hh3:=lt_or_ge w 22;obtain h22|h22:=h22;linarith only[bad,h0,h1,h10,h12,h19,h22,h23,h5,hh1,hh2,hh3];obtain h26|h26:=h26;linarith only[bad,h0,h1,h10,h12,h19,h22,h23,h26,hh1,hh2,hh3];obtain hh6|hh6:=lt_or_ge (u/2) 5;linarith only[bad,h0,h11,h12,h16,h18,h19,h2,h20,h23,h26,h6,h9,hh1,hh6]
 linarith only[bad,h0,h1,h12,h16,h17,h21,h22,h23,h26,h4,hh1,hh3,hh6];obtain hh4|hh4:=lt_or_ge (g/16) 2;linarith only[bad,h0,h12,h13,h19,h2,h24,h5,h9,hh1,hh3,hh4];obtain hh5|hh5:=lt_or_ge k 21;linarith only[bad,h10,h13,h19,h2,h23,h24,h3,h6,h9,hh4,hh5];obtain hh6|hh6:=lt_or_ge i 1;obtain hh7|hh7:=lt_or_ge r 22;linarith only[h10,h13,h23,h24,h3,hh4,hh6,hh7];obtain hh8|hh8:=lt_or_ge ((r-e)/2) 11;linarith only[h12,h6,hh7,hh8];obtain hh9|hh9:=lt_or_ge k 22;linarith only[bad,h0,h10,h12,h19,h2,h23,h3,h9,hh7,hh8,hh9];obtain hh10|hh10:=lt_or_ge (u/2) 11;obtain h26|h26:=h26;linarith only[bad,h0,h10,h11,h16,h18,h19,h23,h26,h6,h9,hh10,hh9];linarith only[bad,h0,h11,h12,h16,h18,h19,h2,h23,h24,h26,h6,h9,hh10,hh8];obtain hh12|hh12:=lt_or_ge w 46;linarith only[bad,h0,h1,h10,h12,h16,h17,h21,h23,h24,h6,hh10,hh12,hh8];obtain hh13|hh13:=lt_or_ge g 35;linarith only[bad,h0,h19,h2,h24,h25,h6,h9,hh12,hh13];obtain hh14|hh14:=lt_or_ge (g/16) 3;linarith only[h13,hh13,hh14];obtain hh15|hh15:=lt_or_ge ((r-e)/2) 16;linarith only[h10,h12,h13,h23,h25,h6,hh14,hh15,hh6];obtain hh16|hh16:=lt_or_ge w 66;linarith only[bad,h0,h10,h12,h19,h2,h23,h24,h6,h9,hh15,hh16];obtain hh17|hh17:=lt_or_ge (g/16) 4;linarith only[bad,h0,h13,h19,h2,h24,h25,h6,h9,hh16,hh17];linarith only[bad,h0,h10,h13,h19,h2,h23,h24,h25,h6,h9,hh17]
 linarith only[bad,h10,h19,h2,h23,h24,h3,h6,h9,hh5,hh6]
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTLocalLong64
end
section
open ProximityPrize.SubmissionBinaryLower.CutSumF
private abbrev wrP:_F:=(_p (_s (_s (_n 1) _v4) _v5))
private abbrev wrA:_F:=(_p (_s (_a (_s (_s (_m 2 _v3) _v7) (_m 4 _v5)) (_m 3 _v4)) _v8))
private abbrev wtk:_F:=(_p (_s (_n 1) _v6))
private abbrev zii:_F:=(_p (_s (_s _v0 _v6) (_m 2 _v9)))
private abbrev zix:_F:=(_p (_g (_s (_s _v0 _v6) (_m 2 _v9))))
private abbrev zpg:_F:=(_p (_a _v3 _v4))
private abbrev zya:_F:=(_p (_a _v2 (_m 8 _v1)))
private abbrev zyv:_F:=(_p (_a (_s (_s _v7 (_m 2 _v2)) _v10) _v0))
private abbrev zwp:_F:=(_p (_g (_a (_s (_s _v7 (_m 2 _v2)) _v10) _v0)))
private abbrev zvV:_F:=(_p (_s (_s (_a (_m 2 _v0) _v4) (_m 4 _v5)) _v7))
private abbrev zm0:_F:=(_p (_s (_a (_a (_s (_a (_m 4 _v2) (_m 4 _v0)) (_m 2 _v6)) (_m 5 _v4)) (_n 2)) (_m 5 _v7)))
private abbrev zmq:_F:=(_al (_p (_a _v2 (_m 24 _v1))) (_al (_bo (_p (_a (_m 8 _v1) _v2)) (_bo (_p (_s (_m (-8) _v1) _v2)) (_p (_s (_s _v2 (_m 3 _v11)) (_n 1))))) (_bo (_p (_a (_m 16 _v1) _v2)) (_bo (_p (_s (_m (-16) _v1) _v2)) (_p (_s (_s _v2 (_m 3 _v11)) (_n 1)))))))
private abbrev zmM:_F:=(_al (_p (_a _v2 (_m 24 _v1))) (_al (_p (_s (_a (_m 8 _v1) _v2) (_n 1))) (_al (_p (_s (_s (_m (-8) _v1) _v2) (_n 1))) (_al (_p (_s (_m 9 _v2) (_m 8 (_a (_s _v3 _v0) _v7)))) (_p (_s (_m 8 (_a (_s _v3 _v0) _v7)) (_m 11 _v2)))))))
private abbrev znJ:_F:=(_al (_p (_s (_s (_a (_s (_s (_m 3 _v0) (_m 2 _v2)) _v10) (_m 2 _v4)) (_m 3 _v5)) (_n 1))) (_p (_s (_m 3 _v11) _v2)))
private abbrev zwY:_F:=(_p (_s (_s (_a (_a _v1 _v0) (_m 2 _v4)) _v2) _v6))
private abbrev zwK:_F:=(_al (_p (_g _v5)) (_bo (_p (_s _v10 (_n 1))) (_p (_s (_n 1) _v10))))
private abbrev zxF:_F:=(_al (_p (_g _v4)) (_p (_g _v6)))
private abbrev zwQ:_F:=(_al (_p (_g _v5)) (_p (_g _v6)))
private abbrev zyD:_F:=(_p (_s (_a _v0 _v4) _v7))
private abbrev zvM:_F:=(_al (_p (_g _v5)) (_bo (_p (_s _v0 (_n 2))) (_p (_g _v7))))
private abbrev zyd:_F:=(_al (_p (_a (_s (_a _v1 _v3) _v0) _v7)) (_p (_s (_a (_s _v1 _v3) _v0) _v7)))
private abbrev zvS:_F:=(_p (_s (_a (_a _v7 (_m 2 _v3)) (_m 3 _v4)) _v6))
private abbrev zxd:_F:=(_p (_s (_a (_a _v7 (_m 2 _v3)) (_m 3 _v4)) (_m 3 _v5)))
private abbrev zwg:_F:=(_p (_s _v0 (_m 2 _v5)))
private abbrev zLw:_F:=(_p (_s (_a _v3 _v4) (_m 3 _v5)))
private abbrev zIo:_F:=(_al (_p (_g _v5)) (_p (_s _v6 (_n 1))))
private abbrev zHX:_F:=(_p (_s (_a (_a _v3 _v7) _v4) _v5))
private abbrev zLv:_F:=(_p (_a (_s (_a _v0 _v4) _v2) _v1))
private abbrev zIA:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_m 31 _v3) (_m 31 _v0)) (_m (-14) _v6)) (_m (-6) _v7)) (_m (-31) _v2)) (_m 63 _v4)) (_m (-75) _v5)) (_m 31 _v1))))
private abbrev zLF:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_m 30 _v3) (_m 30 _v0)) (_m (-13) _v6)) (_m (-6) _v7)) (_m (-30) _v2)) (_m 62 _v4)) (_m (-73) _v5)) (_m 30 _v1))))
private abbrev qmm:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_m 16 _v3) (_m 16 _v0)) (_m (-17) _v6)) (_m (-3) _v7)) (_m (-16) _v2)) (_m 40 _v4)) (_m (-64) _v5)) (_m 16 _v1))))
private abbrev qlF:_F:=(_p (_s (_s (_s (_a (_m 3 _v3) (_m 3 _v4)) _v0) (_m 4 _v5)) _v8))
private abbrev qjb:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_m 24 _v3) (_m 23 _v0)) (_m (-12) _v6)) (_m (-5) _v7)) (_m (-23) _v2)) (_m 50 _v4)) (_m (-64) _v5)) (_m 23 _v1))))
private abbrev qh9:_F:=(_al (_p (_a (_s _v1 _v2) _v0)) (_al (_p (_g _v4)) (_p (_s _v0 (_n 3)))))
section ProofsTLongWide69
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ} {j l:ℕ}
private theorem uCUS (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g-> -g<=8*d))
  (g0:g=0) (wi:w<=r+i) (zero:w<0-> -w<=k) (z3:v=1-> 2<=r/\w<=0/\(w<0-> 1-w<=k)) (zl: -(k-r+w)<=d\/k-r+w<=d) (node:(i=1\/v=1)-> e=0) (sharp:r=1-> w=1-> k<=1) (db:-128<=d) (gp:1024∣g) (pd:128∣d) (pt:128∣k-r+w):
  0<=16*k+16*r-32*e-3*w-16*g+40*i-64*v+16*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have low:i=0-> r=1-> w<=0:=by
  intro i0 r0
  clear*-i0 r0 wi sharp te so bn vn
  (first|lia|omega)
 clear*-ii bi bn vn iv en eu er rn k0 so te g0 wi zero z3 zl node low
 have ne:i=0/\v=0\/e=0:=by (first|lia|omega)
 clear node
 subst g
 rcases zl with y|y
 ·rcases ne with ⟨ii0,vv0⟩|e0
  ·by_cases h:r=1<;>(first|lia|omega)
  ·(first|lia|omega)
 ·by_cases h:w<0
  ·rcases ne with ⟨ii0,vv0⟩|e0<;>(first|lia|omega)
  ·rcases ne with ⟨ii0,vv0⟩|e0
   ·have he:e<=k:=by by_cases z:k=0<;>(first|lia|omega)
    (first|lia|omega)
   ·by_cases n:k<0
    ·have pw:1<=w:=by (first|lia|omega)
     (first|lia|omega)
    ·(first|lia|omega)
private theorem uCUT (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g-> -g<=8*d))
  (ge:4<=g) (ve:v=1->e=1) (gr:g<=r) (far:2*g<=w+r\/2*g-i<=r) (fd:5*g<=4*r\/2*g<=w+r) (wf:w<=r+i\/w=2*g+a-r) (wc:w<=2*r+i) (db:-128<=d) (gp:1024∣g) (pd:128∣d) (pt:128∣k-r+w):
  0<=16*k+16*r-17*e-3*w-16*g+40*i-64*v+16*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0:0 <= i:=by clear*-ii;omega
 have h2:0 <= b:=by clear*-bn;omega
 have h4:0 <= 1-i-v:=by clear*-iv;omega
 have h6:0 <= 1-e:=by clear*-eu;omega
 have h8:0 <= k+i:=by clear*-k0;omega
 have h9:0 <= 2*k-w-4*v+3*i-b:=by clear*-so;omega
 have h16:0 <= g+8*d:=by clear*-dp ge;omega
 have h18:0 <= g-1024:=by (first|lia|omega)
 have h20:0 <= r-g:=by (first|lia|omega)
 have h21:0 <= w+r-2*g\/0 <= r+i-2*g:=by (first|lia|omega)
 by_contra! bad65
 have bad:0 <= -1-((16)*k+(16)*r+(-17)*e+(-3)*w+(-16)*g+(40)*i+(-64)*v+(16)*d):=by clear*-bad65;omega
 obtain h21|h21:=h21
 ·linarith only[bad,h0,h16,h18,h2,h20,h21,h4,h6,h9]
 ·linarith only[bad,h0,h16,h18,h2,h21,h4,h6,h8,h9]
private theorem uCUU (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g-> -g<=8*d))
  (ge:4<=g) (ve:v=1-> e=1) (kn:k=r-w) (vr:v=1-> 2<=r) (lg:g-d<=r+i) (db:-128<=d) (gp:1024∣g) (pd:128∣d) (pt:128∣k-r+w):
  0<=16*k+16*r-17*e-3*w-16*g+40*i-64*v+16*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0:0 <= i:=by clear*-ii;omega
 have h2:0 <= b:=by clear*-bn;omega
 have h4:0 <= 1-i-v:=by clear*-iv;omega
 have h6:0 <= 1-e:=by clear*-eu;omega
 have h9:0 <= 2*k-w-4*v+3*i-b:=by clear*-so;omega
 have h20:0 <= k-r+w/\0 <= -(k-r+w):=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h21:0 <= -v\/0 <= r-2:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h23:0 <= d+r+2*i-g-e:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h24:0 <= r-3*v:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h25:0 <= k+i-3*v:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h30:0 <= r-1\/0 <= -e:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h34:0 <= d-g\/0 <= r-15:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h36:0 <= 3*k+3*i-r-4*v-b:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 by_contra! bad65
 have bad:0 <= -1-((16)*k+(16)*r+(-17)*e+(-3)*w+(-16)*g+(40)*i+(-64)*v+(16)*d):=by clear*-bad65;omega
 exact _go 13 (_B 4 (_B 2 (_B 1 (_L r) (_L d)) (_B 3 (_L g) (_L k))) (_B 6 (_B 5 (_L i) (_L v)) (_B 7 (_L e) (_B 8 (_L w) (_L b))))) (_B 7 (_B 3 (_B 1 (_L qmm) (_B 2 (_L (_p _v4)) (_L (_p _v8)))) (_B 5 (_B 4 (_L (_p (_a (_s _v3 _v0) _v7))) (_L (_p (_g (_a (_s _v3 _v0) _v7))))) (_B 6 (_L (_al (_p (_g _v5)) (_p (_s _v0 (_n 2))))) (_L zwY)))) (_B 11 (_B 9 (_B 8 (_L (_p (_s _v0 (_m 3 _v5)))) (_L zLw)) (_B 10 (_L (_al (_p (_s _v0 (_n 1))) (_p (_g _v6)))) (_L (_al (_p (_s _v1 _v2)) (_p (_s _v0 (_n 15))))))) (_B 13 (_B 12 (_L qlF) (_L wrP)) (_B 14 (_L wtk) (_L wrA))))) (_J 10 (_J 5 (_J 9 (_V 9 0x120e270d140b210a35093f06e80526020600) (_V 9 0x10e160a1a0949080b072a060b0401020400)) (_V 8 0x330d300a39080707200509043f010300)) (_V 9 0x90e030d740c0a0b0a0a3006130253010300)) 15 ⟨⟨⟨bad,⟨h0,h2⟩⟩,⟨⟨h20.1,h20.2⟩,⟨h21,h23⟩⟩⟩,⟨⟨⟨h24,h25⟩,⟨h30,h34⟩⟩,⟨⟨h36,h4⟩,⟨h6,h9⟩⟩⟩⟩ (by decide +kernel)
private theorem uCUV (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g-> -g<=8*d))
  (ge:4<=g) (ve:v=1->e=1) (wm:w=2*g+a-r) (wv:w<=2*r+i-4*v) (va:v=1->a=1) (wp:5*w<=4*g+4*r-2*e+5*i+2)
  (bl:24*d < -g-> (8*d = -g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w)))\/
   (16*d = -g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w)))\/
   (d = -2/\g<=40/\(k-r+w)%4=2)) (db:-128<=d) (gp:1024∣g) (pd:128∣d) (pt:128∣k-r+w):
  0<=16*k+16*r-17*e-3*w-16*g+40*i-64*v+16*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0:0 <= i:=by clear*-ii;omega
 have h2:0 <= b:=by clear*-bn;omega
 have h4:0 <= 1-i-v:=by clear*-iv;omega
 have h6:0 <= 1-e:=by clear*-eu;omega
 have h9:0 <= 2*k-w-4*v+3*i-b:=by clear*-so;omega
 have h10:0 <= a:=by clear*-an;omega
 have h11:0 <= r-e-2*((r-e)/2)/\0 <= -(r-e-2*((r-e)/2)):=by clear*-er;omega
 have h16:0 <= g+8*d:=by clear*-dp ge;omega
 have h17:0 <= d+128:=by (first|lia|omega)
 have h18:0 <= g-1024:=by (first|lia|omega)
 have h20:0 <= w-2*g-a+r/\0 <= -(w-2*g-a+r):=by (first|lia|omega)
 have h21:0 <= 2*r+i-4*v-w:=by (first|lia|omega)
 have h22:0 <= 4*g+4*r-2*e+5*i+2-5*w:=by (first|lia|omega)
 have h23:0 <= -v\/0 <= a-1/\0 <= 1-a:=by (first|lia|omega)
 have h25:0 <= g+24*d\/0 <= 8*d+g/\0 <= -8*d-g/\0 <= g-3*(g/3)-1\/0 <= 16*d+g/\0 <= -16*d-g/\0 <= g-3*(g/3)-1:=by clear*-bl pd;omega
 have h26:0 <= g+24*d\/0 <= 8*d+g-1\/0 <= -8*d-g-1\/0 <= 9*g-8*(k-r+w)\/0 <= 8*(k-r+w)-11*g:=by clear*-bl pd;omega
 have h31:0 <= 3*r-2*g-a+2*i-3*v-1\/0 <= 3*(g/3)-g:=by
  by_cases cap:0 <= 3*r-2*g-a+2*i-3*v-1
  ·exact Or.inl cap
  have ie:i=0/\v=0/\w=2*r:=by clear*-cap wm wv ii vn;omega
  have small:a+e<=1:=by clear*-wp wm ie;omega
  have par:3*(r-e)=2*g+a-3*e:=by clear*-wm ie;omega
  have eq:a=e:=by clear*-er par small an en;omega
  have ze:a=0/\e=0:=by clear*-eq small an en;omega
  right
  clear*-ze wm ie
  (first|lia|omega)
 by_contra! bad65
 have bad:0 <= -1-((16)*k+(16)*r+(-17)*e+(-3)*w+(-16)*g+(40)*i+(-64)*v+(16)*d):=by clear*-bad65;omega
 exact _go 18 (_B 6 (_B 3 (_B 1 (_L r) (_B 2 (_L d) (_L g))) (_B 4 (_L k) (_B 5 (_L i) (_L v)))) (_B 9 (_B 7 (_L e) (_B 8 (_L w) (_L b))) (_B 10 (_L ((r-e)/2)) (_B 11 (_L a) (_L (g/3)))))) (_B 12 (_B 6 (_B 3 (_B 1 (_L qmm) (_B 2 (_L (_p _v4)) (_L (_p _v10)))) (_B 4 (_L zii) (_B 5 (_L zix) (_L zya)))) (_B 9 (_B 7 (_L (_p (_a _v1 (_n 128)))) (_B 8 (_L (_p (_s _v2 (_n 1024)))) (_L (_p _v8)))) (_B 10 (_L zyv) (_B 11 (_L zwp) (_L zvV))))) (_B 18 (_B 15 (_B 13 (_L zm0) (_B 14 (_L zwK) (_L zmq))) (_B 16 (_L zmM) (_B 17 (_L znJ) (_L wrP)))) (_B 21 (_B 19 (_L wtk) (_B 20 (_L wrA) (_L _0))) (_B 23 (_B 22 (_L _0) (_L _0)) (_B 24 (_L _0) (_L _0)))))) (_J 14 (_V 11 0x181333123411020e0b0b1a09180802071a0259010300) (_J 14 (_J 16 (_J 15 (_V 3 0x10f03140207) (_J 15 (_Z 20 15) (_J 15 (_Z 5 15) (_J 15 (_V 11 0x3304c055029201d00a442c3fa0273020141ca017a0080a302811400) (_J 13 (_C 3 725 (_V 10 0x181634123c100b0f4c0d080c3c0a110708050400) (_V 10 0x181644123410050f0914640d340a880638010400)) (_C 6 0 (_V 9 0x11170410020f02160d0b060a020513010100) (_C 9 341 (_V 11 0x72188e1260100a0f090d080b570a26070a0539040500) (_V 11 0x19860885d0044083c80504c584c280440286330368010100)))))))) (_Z 21 16)) (_V 11 0x181333123411030e0b0b1a09180801071a0259010300))) 20 ⟨⟨⟨⟨bad,⟨h0,h10⟩⟩,⟨h11.1,⟨h11.2,h16⟩⟩⟩,⟨⟨h17,⟨h18,h2⟩⟩,⟨h20.1,⟨h20.2,h21⟩⟩⟩⟩,⟨⟨⟨h22,⟨h23,h25⟩⟩,⟨h26,⟨h31,h4⟩⟩⟩,⟨⟨h6,⟨h9,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uCG8 (node:g=0-> (i=1\/v=1)-> e=0) (sharp:g=0-> r=1-> w=1-> k<=1) (ft:Frame j l i b v k r e w g a z u n D) (hj:4<=j) (hl:1<=l) (lj:l+3<=j) (h:2<=l) (mid:l=7):
  0<=16*k+16*r-32*e-3*w-16*g+40*i-64*v+16*((2:ℤ)^l*D)+15*(if 0<g then e else 0):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have dv16:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have dv8:g%8=0:=by (first|lia|omega)
 have dv16:=Int.dvd_iff_emod_eq_zero.mp dv16
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by (first|lia|omega))) zd
 have de:=upM j l g (2^l) u D z (k-r+w) (.inl lj) rfl gd zd (by linarith only[ord]) lo
 have dp:=de.2 h
 have par:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have te:(k-r+w)%2=0:=by
  have he:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm:(2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left he _
  (first|lia|omega)
 have gp:1024∣g:=dvd_trans (show (2:ℤ)^10∣2^j from pow_dvd_pow _ (by (first|lia|omega))) gd
 have zp:1024∣z:=dvd_trans (show (2:ℤ)^10∣2^j from pow_dvd_pow _ (by (first|lia|omega))) zd
 have pd:128∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^7∣2^l from pow_dvd_pow _ (by (first|lia|omega))) _
 have pt:128∣k-r+w:=by
  have hu:128∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^7∣2^l from pow_dvd_pow _ (by (first|lia|omega))) _
  rw[ord] at hu
  (first|lia|omega)
 have db:-128<=(2:ℤ)^l*D:=by rw[mid];norm_num;(first|lia|omega)
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·rw[if_neg (by (first|lia|omega): ¬0<g),mul_zero,add_zero]
  exact uCUS st an dv16 te par dp g0 wi zero z3 zl (node g0) (sharp g0) db gp pd pt
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have pay:=uCUT st an dv16 te par dp ge ve gr far fd wf wc db gp pd pt
  rw[if_pos (by (first|lia|omega):0<g)]
  linarith only[pay]
 ·have pay:=uCUU st an dv16 te par dp ge ve kn vr lg db gp pd pt
  rw[if_pos (by (first|lia|omega):0<g)]
  linarith only[pay]
 have bl:24*((2:ℤ)^l*D) < -g-> (8*((2:ℤ)^l*D) = -g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w)))\/
   (16*((2:ℤ)^l*D) = -g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w)))\/
   (((2:ℤ)^l*D) = -2/\g<=40/\(k-r+w)%4=2):=by
  intro bad
  have hb:=upK j l g (2^l) u D (by (first|lia|omega)) (.inl lj) rfl gd (by (first|lia|omega)) lo bad
  rw[zz,zero_add] at ord
  rw[ord] at hb
  rcases hb with h|h|⟨h1,hg,h2⟩
  ·exact Or.inl h
  ·exact Or.inr (Or.inl h)
  ·exact Or.inr (Or.inr ⟨h1,by (first|lia|omega),h2⟩)
 have pay:=uCUV st an dv16 te par dp ge ve wm wv va wp bl db gp pd pt
 rw[if_pos (by (first|lia|omega):0<g)]
 linarith only[pay]
end ProximityPrize.SubmissionBinaryLower.T60
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ} {j l:ℕ}
private theorem uCUu (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g-> -g<=8*d))
  (g0:g=0) (wi:w<=r+i) (zero:w<0-> -w<=k) (z3:v=1-> 2<=r/\w<=0/\(w<0-> 1-w<=k)) (zl: -(k-r+w)<=d\/k-r+w<=d) (node:(i=1\/v=1)-> e=0) (sharp:r=1-> w=1-> k<=1) (db:-128<=d) (gp:1024∣g) (pd:128∣d) (pt:128∣k-r+w):
  0<=13*k+13*r-26*e-2*w-13*g+15*i-31*v+13*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have low:i=0-> r=1-> w<=0:=by
  intro i0 r0
  clear*-i0 r0 wi sharp te so bn vn
  (first|lia|omega)
 clear*-ii bi bn vn iv en eu er rn k0 so te g0 wi zero z3 zl node low
 have ne:i=0/\v=0\/e=0:=by (first|lia|omega)
 clear node
 subst g
 rcases zl with y|y
 ·rcases ne with ⟨ii0,vv0⟩|e0
  ·by_cases h:r=1<;>(first|lia|omega)
  ·(first|lia|omega)
 ·by_cases h:w<0
  ·rcases ne with ⟨ii0,vv0⟩|e0<;>(first|lia|omega)
  ·rcases ne with ⟨ii0,vv0⟩|e0
   ·have he:e<=k:=by by_cases z:k=0<;>(first|lia|omega)
    (first|lia|omega)
   ·by_cases n:k<0
    ·have pw:1<=w:=by (first|lia|omega)
     (first|lia|omega)
    ·(first|lia|omega)
private theorem uCUv (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g-> -g<=8*d))
  (ge:4<=g) (ve:v=1->e=1) (gr:g<=r) (far:2*g<=w+r\/2*g-i<=r) (fd:5*g<=4*r\/2*g<=w+r) (wf:w<=r+i\/w=2*g+a-r) (wc:w<=2*r+i) (db:-128<=d) (gp:1024∣g) (pd:128∣d) (pt:128∣k-r+w):
  0<=13*k+13*r+11*e-2*w-13*g+15*i-31*v+13*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0:0 <= i:=by clear*-ii;omega
 have h2:0 <= b:=by clear*-bn;omega
 have h4:0 <= 1-i-v:=by clear*-iv;omega
 have h5:0 <= e:=by clear*-en;omega
 have h8:0 <= k+i:=by clear*-k0;omega
 have h9:0 <= 2*k-w-4*v+3*i-b:=by clear*-so;omega
 have h16:0 <= g+8*d:=by clear*-dp ge;omega
 have h18:0 <= g-1024:=by (first|lia|omega)
 have h20:0 <= r-g:=by (first|lia|omega)
 have h21:0 <= w+r-2*g\/0 <= r+i-2*g:=by (first|lia|omega)
 by_contra! bad65
 have bad:0 <= -1-((13)*k+(13)*r+(11)*e+(-2)*w+(-13)*g+(15)*i+(-31)*v+(13)*d):=by clear*-bad65;omega
 obtain h21|h21:=h21
 ·linarith only[bad,h0,h16,h18,h2,h20,h21,h4,h5,h9]
 ·linarith only[bad,h0,h16,h18,h2,h21,h4,h5,h8,h9]
private theorem uCUw (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g-> -g<=8*d))
  (ge:4<=g) (ve:v=1-> e=1) (kn:k=r-w) (vr:v=1-> 2<=r) (lg:g-d<=r+i) (db:-128<=d) (gp:1024∣g) (pd:128∣d) (pt:128∣k-r+w):
  0<=13*k+13*r+11*e-2*w-13*g+15*i-31*v+13*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h2:0 <= b:=by clear*-bn;omega
 have h3:0 <= v:=by clear*-vn;omega
 have h4:0 <= 1-i-v:=by clear*-iv;omega
 have h5:0 <= e:=by clear*-en;omega
 have h7:0 <= r:=by clear*-rn;omega
 have h8:0 <= k+i:=by clear*-k0;omega
 have h9:0 <= 2*k-w-4*v+3*i-b:=by clear*-so;omega
 have h22:0 <= r+i-g+d:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h24:0 <= r-3*v:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h34:0 <= d-g\/0 <= r-15:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h36:0 <= 3*k+3*i-r-4*v-b:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 by_contra! bad65
 have bad:0 <= -1-((13)*k+(13)*r+(11)*e+(-2)*w+(-13)*g+(15)*i+(-31)*v+(13)*d):=by clear*-bad65;omega
 obtain h34|h34:=h34
 ·linarith only[bad,h2,h24,h34,h5,h7,h8,h9]
 ·linarith only[bad,h2,h22,h3,h34,h36,h4,h5,h9]
private theorem uCUx (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g-> -g<=8*d))
  (ge:4<=g) (ve:v=1->e=1) (wm:w=2*g+a-r) (wv:w<=2*r+i-4*v) (va:v=1->a=1) (wp:5*w<=4*g+4*r-2*e+5*i+2)
  (bl:24*d < -g-> (8*d = -g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w)))\/
   (16*d = -g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w)))\/
   (d = -2/\g<=40/\(k-r+w)%4=2)) (db:-128<=d) (gp:1024∣g) (pd:128∣d) (pt:128∣k-r+w):
  0<=13*k+13*r+11*e-2*w-13*g+15*i-31*v+13*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h2:0 <= b:=by clear*-bn;omega
 have h3:0 <= v:=by clear*-vn;omega
 have h4:0 <= 1-i-v:=by clear*-iv;omega
 have h5:0 <= e:=by clear*-en;omega
 have h9:0 <= 2*k-w-4*v+3*i-b:=by clear*-so;omega
 have h10:0 <= a:=by clear*-an;omega
 have h16:0 <= g+8*d:=by clear*-dp ge;omega
 have h18:0 <= g-1024:=by (first|lia|omega)
 have h20:0 <= w-2*g-a+r/\0 <= -(w-2*g-a+r):=by (first|lia|omega)
 have h21:0 <= 2*r+i-4*v-w:=by (first|lia|omega)
 by_contra! bad65
 have bad:0 <= -1-((13)*k+(13)*r+(11)*e+(-2)*w+(-13)*g+(15)*i+(-31)*v+(13)*d):=by clear*-bad65;omega
 linarith only[bad,h10,h16,h18,h2,h20,h21,h3,h4,h5,h9]
theorem uCG9 (node:g=0-> (i=1\/v=1)-> e=0) (sharp:g=0-> r=1-> w=1-> k<=1) (ft:Frame j l i b v k r e w g a z u n D) (hj:4<=j) (hl:1<=l) (lj:l+3<=j) (h:2<=l) (mid:l=7):
  0<=13*k+13*r-26*e-2*w-13*g+15*i-31*v+13*((2:ℤ)^l*D)+37*(if 0<g then e else 0):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have dv16:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have dv8:g%8=0:=by (first|lia|omega)
 have dv16:=Int.dvd_iff_emod_eq_zero.mp dv16
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by (first|lia|omega))) zd
 have de:=upM j l g (2^l) u D z (k-r+w) (.inl lj) rfl gd zd (by linarith only[ord]) lo
 have dp:=de.2 h
 have par:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have te:(k-r+w)%2=0:=by
  have he:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm:(2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left he _
  (first|lia|omega)
 have gp:1024∣g:=dvd_trans (show (2:ℤ)^10∣2^j from pow_dvd_pow _ (by (first|lia|omega))) gd
 have zp:1024∣z:=dvd_trans (show (2:ℤ)^10∣2^j from pow_dvd_pow _ (by (first|lia|omega))) zd
 have pd:128∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^7∣2^l from pow_dvd_pow _ (by (first|lia|omega))) _
 have pt:128∣k-r+w:=by
  have hu:128∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^7∣2^l from pow_dvd_pow _ (by (first|lia|omega))) _
  rw[ord] at hu
  (first|lia|omega)
 have db:-128<=(2:ℤ)^l*D:=by rw[mid];norm_num;(first|lia|omega)
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·rw[if_neg (by (first|lia|omega): ¬0<g),mul_zero,add_zero]
  exact uCUu st an dv16 te par dp g0 wi zero z3 zl (node g0) (sharp g0) db gp pd pt
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have pay:=uCUv st an dv16 te par dp ge ve gr far fd wf wc db gp pd pt
  rw[if_pos (by (first|lia|omega):0<g)]
  linarith only[pay]
 ·have pay:=uCUw st an dv16 te par dp ge ve kn vr lg db gp pd pt
  rw[if_pos (by (first|lia|omega):0<g)]
  linarith only[pay]
 have bl:24*((2:ℤ)^l*D) < -g-> (8*((2:ℤ)^l*D) = -g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w)))\/
   (16*((2:ℤ)^l*D) = -g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w)))\/
   (((2:ℤ)^l*D) = -2/\g<=40/\(k-r+w)%4=2):=by
  intro bad
  have hb:=upK j l g (2^l) u D (by (first|lia|omega)) (.inl lj) rfl gd (by (first|lia|omega)) lo bad
  rw[zz,zero_add] at ord
  rw[ord] at hb
  rcases hb with h|h|⟨h1,hg,h2⟩
  ·exact Or.inl h
  ·exact Or.inr (Or.inl h)
  ·exact Or.inr (Or.inr ⟨h1,by (first|lia|omega),h2⟩)
 have pay:=uCUx st an dv16 te par dp ge ve wm wv va wp bl db gp pd pt
 rw[if_pos (by (first|lia|omega):0<g)]
 linarith only[pay]
end ProximityPrize.SubmissionBinaryLower.T60
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ} {j l:ℕ}
private theorem uCVI (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g-> -g<=8*d))
  (g0:g=0) (wi:w<=r+i) (zero:w<0-> -w<=k) (z3:v=1-> 2<=r/\w<=0/\(w<0-> 1-w<=k)) (zl: -(k-r+w)<=d\/k-r+w<=d) (node:(i=1\/v=1)-> e=0) (sharp:r=1-> w=1-> k<=1) (db:-128<=d) (gp:1024∣g) (pd:128∣d) (pt:128∣k-r+w):
  0<=7000*k+7000*r-14000*e-1322*w-7000*g+12008*i-17061*v+7000*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have low:i=0-> r=1-> w<=0:=by
  intro i0 r0
  clear*-i0 r0 wi sharp te so bn vn
  (first|lia|omega)
 clear*-ii bi bn vn iv en eu er rn k0 so te g0 wi zero z3 zl node low
 have ne:i=0/\v=0\/e=0:=by (first|lia|omega)
 clear node
 subst g
 rcases zl with y|y
 ·rcases ne with ⟨ii0,vv0⟩|e0
  ·by_cases h:r=1<;>(first|lia|omega)
  ·(first|lia|omega)
 ·by_cases h:w<0
  ·rcases ne with ⟨ii0,vv0⟩|e0<;>(first|lia|omega)
  ·rcases ne with ⟨ii0,vv0⟩|e0
   ·have he:e<=k:=by by_cases z:k=0<;>(first|lia|omega)
    (first|lia|omega)
   ·by_cases n:k<0
    ·have pw:1<=w:=by (first|lia|omega)
     (first|lia|omega)
    ·(first|lia|omega)
private theorem uCVJ (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g-> -g<=8*d))
  (ge:4<=g) (ve:v=1->e=1) (gr:g<=r) (far:2*g<=w+r\/2*g-i<=r) (fd:5*g<=4*r\/2*g<=w+r) (wf:w<=r+i\/w=2*g+a-r) (wc:w<=2*r+i) (db:-128<=d) (gp:1024∣g) (pd:128∣d) (pt:128∣k-r+w):
  0<=7000*k+7000*r+5678*e-1322*w-7000*g+12008*i-17061*v+7000*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0:0 <= i:=by clear*-ii;omega
 have h2:0 <= b:=by clear*-bn;omega
 have h4:0 <= 1-i-v:=by clear*-iv;omega
 have h5:0 <= e:=by clear*-en;omega
 have h8:0 <= k+i:=by clear*-k0;omega
 have h9:0 <= 2*k-w-4*v+3*i-b:=by clear*-so;omega
 have h16:0 <= g+8*d:=by clear*-dp ge;omega
 have h18:0 <= g-1024:=by (first|lia|omega)
 have h20:0 <= r-g:=by (first|lia|omega)
 have h21:0 <= w+r-2*g\/0 <= r+i-2*g:=by (first|lia|omega)
 by_contra! bad65
 have bad:0 <= -1-((7000)*k+(7000)*r+(5678)*e+(-1322)*w+(-7000)*g+(12008)*i+(-17061)*v+(7000)*d):=by clear*-bad65;omega
 obtain h21|h21:=h21
 ·linarith only[bad,h0,h16,h18,h2,h20,h21,h4,h5,h9]
 ·linarith only[bad,h0,h16,h18,h2,h21,h4,h5,h8,h9]
private theorem uCVK (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g-> -g<=8*d))
  (ge:4<=g) (ve:v=1-> e=1) (kn:k=r-w) (vr:v=1-> 2<=r) (lg:g-d<=r+i) (db:-128<=d) (gp:1024∣g) (pd:128∣d) (pt:128∣k-r+w):
  0<=7000*k+7000*r+5678*e-1322*w-7000*g+12008*i-17061*v+7000*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0:0 <= i:=by clear*-ii;omega
 have h2:0 <= b:=by clear*-bn;omega
 have h4:0 <= 1-i-v:=by clear*-iv;omega
 have h5:0 <= e:=by clear*-en;omega
 have h7:0 <= r:=by clear*-rn;omega
 have h9:0 <= 2*k-w-4*v+3*i-b:=by clear*-so;omega
 have h22:0 <= r+i-g+d:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h24:0 <= r-3*v:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h34:0 <= d-g\/0 <= r-15:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h36:0 <= 3*k+3*i-r-4*v-b:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 by_contra! bad65
 have bad:0 <= -1-((7000)*k+(7000)*r+(5678)*e+(-1322)*w+(-7000)*g+(12008)*i+(-17061)*v+(7000)*d):=by clear*-bad65;omega
 obtain h34|h34:=h34
 ·linarith only[bad,h2,h22,h24,h34,h36,h5,h7,h9]
 ·linarith only[bad,h0,h2,h22,h34,h36,h4,h5,h9]
private theorem uCVL (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g-> -g<=8*d))
  (ge:4<=g) (ve:v=1->e=1) (wm:w=2*g+a-r) (wv:w<=2*r+i-4*v) (va:v=1->a=1) (wp:5*w<=4*g+4*r-2*e+5*i+2)
  (bl:24*d < -g-> (8*d = -g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w)))\/
   (16*d = -g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w)))\/
   (d = -2/\g<=40/\(k-r+w)%4=2)) (db:-128<=d) (gp:1024∣g) (pd:128∣d) (pt:128∣k-r+w):
  0<=7000*k+7000*r+5678*e-1322*w-7000*g+12008*i-17061*v+7000*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0:0 <= i:=by clear*-ii;omega
 have h2:0 <= b:=by clear*-bn;omega
 have h3:0 <= v:=by clear*-vn;omega
 have h4:0 <= 1-i-v:=by clear*-iv;omega
 have h5:0 <= e:=by clear*-en;omega
 have h6:0 <= 1-e:=by clear*-eu;omega
 have h9:0 <= 2*k-w-4*v+3*i-b:=by clear*-so;omega
 have h10:0 <= a:=by clear*-an;omega
 have h11:0 <= r-e-2*((r-e)/2)/\0 <= -(r-e-2*((r-e)/2)):=by clear*-er;omega
 have h12:0 <= a-2*(a/2)/\0 <= 1+2*(a/2)-a:=by clear*-an;omega
 have h16:0 <= g+8*d:=by clear*-dp ge;omega
 have h17:0 <= d+128:=by (first|lia|omega)
 have h18:0 <= g-1024:=by (first|lia|omega)
 have h19:0 <= -v\/0 <= e-1:=by (first|lia|omega)
 have h20:0 <= w-2*g-a+r/\0 <= -(w-2*g-a+r):=by (first|lia|omega)
 have h21:0 <= 2*r+i-4*v-w:=by (first|lia|omega)
 have h22:0 <= 4*g+4*r-2*e+5*i+2-5*w:=by (first|lia|omega)
 have h23:0 <= -v\/0 <= a-1/\0 <= 1-a:=by (first|lia|omega)
 have h25:0 <= g+24*d\/0 <= 8*d+g/\0 <= -8*d-g/\0 <= g-3*(g/3)-1\/0 <= 16*d+g/\0 <= -16*d-g/\0 <= g-3*(g/3)-1:=by clear*-bl pd;omega
 have h26:0 <= g+24*d\/0 <= 8*d+g-1\/0 <= -8*d-g-1\/0 <= 9*g-8*(k-r+w)\/0 <= 8*(k-r+w)-11*g:=by clear*-bl pd;omega
 have h31:0 <= 3*r-2*g-a+2*i-3*v-1\/0 <= 3*(g/3)-g:=by
  by_cases cap:0 <= 3*r-2*g-a+2*i-3*v-1
  ·exact Or.inl cap
  have ie:i=0/\v=0/\w=2*r:=by clear*-cap wm wv ii vn;omega
  have small:a+e<=1:=by clear*-wp wm ie;omega
  have par:3*(r-e)=2*g+a-3*e:=by clear*-wm ie;omega
  have eq:a=e:=by clear*-er par small an en;omega
  have ze:a=0/\e=0:=by clear*-eq small an en;omega
  right
  clear*-ze wm ie
  (first|lia|omega)
 by_contra! bad65
 have bad:0 <= -1-((7000)*k+(7000)*r+(5678)*e+(-1322)*w+(-7000)*g+(12008)*i+(-17061)*v+(7000)*d):=by clear*-bad65;omega
 exact _go 29 (_B 7 (_B 3 (_B 1 (_L r) (_B 2 (_L d) (_L g))) (_B 5 (_B 4 (_L k) (_L i)) (_B 6 (_L v) (_L e)))) (_B 10 (_B 8 (_L w) (_B 9 (_L b) (_L ((r-e)/2)))) (_B 12 (_B 11 (_L a) (_L (g/3))) (_B 13 (_L (0:ℤ)) (_L (a/2)))))) (_B 17 (_B 8 (_B 4 (_B 2 (_B 1 (_L (_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_m 7000 _v3) (_m 7000 _v0)) (_m 5678 _v6)) (_m (-1322) _v7)) (_m (-7000) _v2)) (_m 12008 _v4)) (_m (-17061) _v5)) (_m 7000 _v1))))) (_L (_p _v4))) (_B 3 (_L (_p _v10)) (_L zii))) (_B 6 (_B 5 (_L zix) (_L (_p (_s _v10 (_m 2 _v13))))) (_B 7 (_L (_p (_s (_a (_n 1) (_m 2 _v13)) _v10))) (_L zya)))) (_B 12 (_B 10 (_B 9 (_L (_p (_a _v1 (_n 128)))) (_L (_p (_s _v2 (_n 1024))))) (_B 11 (_L zIo) (_L (_p _v8)))) (_B 14 (_B 13 (_L zyv) (_L zwp)) (_B 15 (_L zvV) (_B 16 (_L zm0) (_L zwK)))))) (_B 25 (_B 21 (_B 19 (_B 18 (_L zmq) (_L zmM)) (_B 20 (_L (_p _v5)) (_L znJ))) (_B 23 (_B 22 (_L wrP) (_L (_p _v6))) (_B 24 (_L wtk) (_L wrA)))) (_B 29 (_B 27 (_B 26 (_L _0) (_L _0)) (_B 28 (_L _0) (_L _0))) (_B 31 (_B 30 (_L _0) (_L _0)) (_B 32 (_L _0) (_B 33 (_L _0) (_L _0))))))) (_J 17 (_V 11 0x19a280e600baaa83965cea0a5488b829128a30a3d09cc28e020cde0e300668a038b20b20a240833783821e00) (_J 17 (_J 20 (_C 0 682 (_V 6 0x31b02150114051302090102) (_C 10 2 (_J 18 (_V 3 0x11203190209) (_J 18 (_Z 25 18) (_J 18 (_Z 7 18) (_J 18 (_V 11 0xae640a637730296361c0a5554e8293096b0a4b186028cae640a2c0f3c289222e0a1f18602820a00) (_C 13 0 (_C 7 1365 (_C 9 341 (_V 11 0x2c5c0a7c243829e1df60a6c5dd029403b70a4c0dac29217740a341b58289036b0a1c58b82840100) (_J 10 (_V 10 0x1b58029f20820a793378296036b0a490a9428a06d60a240dac28736b00a0cbba02810100) (_V 12 0x6d6829f06e00a781b5829d16370a500dac29219a20a348f6c28a036b0a1c0dac2860dad0a0c09e82810100))) (_C 4 0 (_V 9 0x21f031e041d011403130419030d20080206) (_C 9 341 (_V 12 0x1c63429f41040a75b58029b2c5c0a810a94295036b0a48db0c29920820a340745c038820820a1858b82840100) (_V 12 0x1c63429f41040a76b9902a06d600a590a94295036b0a48db0c29920820a340745c038820820a195cc82830100)))) (_C 9 341 (_V 12 0x124fd839e032a6e0e77dfec297014d390e54445c292718d0a3c0654dc38c0186680e24445c2870195370e140927ec3840500) (_J 10 (_V 11 0xae640a78820829c6d600a580dac29236c30a64820828d42a50a280745c038857320a0cbba02810100) (_V 11 0x291a0a78292c29c16370a500dac2920a550a64820828d2abb0a29b800288148d0a0c09e82810100)))))))) (_C 13 1 (_J 18 (_V 3 0x11203190209) (_J 18 (_Z 25 18) (_J 18 (_Z 7 18) (_J 18 (_V 11 0xc6180a72b990298ddcc0a58d870295553a0a4c25ac292c6180a32b99028b03cf0a2488b82870a00) (_C 9 342 (_J 16 (_C 6 0 (_C 0 683 (_V 8 0x51c0920021605150513010f050c0609) (_C 4 0 (_V 8 0x121e051c0521071f010f050c06090904) (_V 11 0x41040a74bba02a157320a8058b8296036b0a48db0c29942a50a40820828d01d1700e2082082860100))) (_V 10 0x23da029c0176020e7c37482951ec30a480927ec39057320a3e3da028c03900a2079442870900)) (_Z 31 28)) (_V 12 0x2b99029e41040a75b58029642a50a540dac29236c30a64820828d01d1700e20820828657320a0dc6342810100)))))) (_C 0 684 (_V 9 0x91e0a1d021605150513010f050c06090505) (_J 16 (_J 18 (_V 3 0x11203190209) (_J 18 (_Z 25 18) (_J 18 (_Z 7 18) (_J 18 (_V 11 0xc6180a72b990298ddcc0a58d870295553a0a4c25ac292c6180a32b99028b03cf0a2488b82870a00) (_V 9 0x8f680a7abfa829611170a493b0c299014d390e40820828f02fed00e211ff82810500))))) (_Z 31 28)))))) (_Z 26 20)) (_V 11 0x19a280e600baaa83965cea0a54cd1429128a30a3d09cc28e020cde0e300668a038b0f9b0a240833783821e00))) 25 ⟨⟨⟨⟨⟨bad,h0⟩,⟨h10,h11.1⟩⟩,⟨⟨h11.2,h12.1⟩,⟨h12.2,h16⟩⟩⟩,⟨⟨⟨h17,h18⟩,⟨h19,h2⟩⟩,⟨⟨h20.1,h20.2⟩,⟨h21,⟨h22,h23⟩⟩⟩⟩⟩,⟨⟨⟨⟨h25,h26⟩,⟨h3,h31⟩⟩,⟨⟨h4,h5⟩,⟨h6,h9⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uCHA (node:g=0-> (i=1\/v=1)-> e=0) (sharp:g=0-> r=1-> w=1-> k<=1) (ft:Frame j l i b v k r e w g a z u n D) (hj:4<=j) (hl:1<=l) (lj:l+3<=j) (h:2<=l) (mid:l=7):
  0<=7000*k+7000*r-14000*e-1322*w-7000*g+12008*i-17061*v+7000*((2:ℤ)^l*D)+19678*(if 0<g then e else 0):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have dv16:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have dv8:g%8=0:=by (first|lia|omega)
 have dv16:=Int.dvd_iff_emod_eq_zero.mp dv16
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by (first|lia|omega))) zd
 have de:=upM j l g (2^l) u D z (k-r+w) (.inl lj) rfl gd zd (by linarith only[ord]) lo
 have dp:=de.2 h
 have par:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have te:(k-r+w)%2=0:=by
  have he:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm:(2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left he _
  (first|lia|omega)
 have gp:1024∣g:=dvd_trans (show (2:ℤ)^10∣2^j from pow_dvd_pow _ (by (first|lia|omega))) gd
 have zp:1024∣z:=dvd_trans (show (2:ℤ)^10∣2^j from pow_dvd_pow _ (by (first|lia|omega))) zd
 have pd:128∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^7∣2^l from pow_dvd_pow _ (by (first|lia|omega))) _
 have pt:128∣k-r+w:=by
  have hu:128∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^7∣2^l from pow_dvd_pow _ (by (first|lia|omega))) _
  rw[ord] at hu
  (first|lia|omega)
 have db:-128<=(2:ℤ)^l*D:=by rw[mid];norm_num;(first|lia|omega)
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·rw[if_neg (by (first|lia|omega): ¬0<g),mul_zero,add_zero]
  exact uCVI st an dv16 te par dp g0 wi zero z3 zl (node g0) (sharp g0) db gp pd pt
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have pay:=uCVJ st an dv16 te par dp ge ve gr far fd wf wc db gp pd pt
  rw[if_pos (by (first|lia|omega):0<g)]
  linarith only[pay]
 ·have pay:=uCVK st an dv16 te par dp ge ve kn vr lg db gp pd pt
  rw[if_pos (by (first|lia|omega):0<g)]
  linarith only[pay]
 have bl:24*((2:ℤ)^l*D) < -g-> (8*((2:ℤ)^l*D) = -g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w)))\/
   (16*((2:ℤ)^l*D) = -g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w)))\/
   (((2:ℤ)^l*D) = -2/\g<=40/\(k-r+w)%4=2):=by
  intro bad
  have hb:=upK j l g (2^l) u D (by (first|lia|omega)) (.inl lj) rfl gd (by (first|lia|omega)) lo bad
  rw[zz,zero_add] at ord
  rw[ord] at hb
  rcases hb with h|h|⟨h1,hg,h2⟩
  ·exact Or.inl h
  ·exact Or.inr (Or.inl h)
  ·exact Or.inr (Or.inr ⟨h1,by (first|lia|omega),h2⟩)
 have pay:=uCVL st an dv16 te par dp ge ve wm wv va wp bl db gp pd pt
 rw[if_pos (by (first|lia|omega):0<g)]
 linarith only[pay]
set_option maxHeartbeats 3200000
private theorem uD0N (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g-> -g<=8*d))
  (g0:g=0) (wi:w<=r+i) (zero:w<0-> -w<=k) (z3:v=1-> 2<=r/\w<=0/\(w<0-> 1-w<=k)) (zl: -(k-r+w)<=d\/k-r+w<=d) (node:(i=1\/v=1)-> e=0) (sharp:r=1-> w=1-> k<=1) (gp:128∣g) (pd:16∣d) (pt:16∣k-r+w) {cash:ℤ} (pos:0<=cash) (floor:8*k-4*w-34-31*i<=cash):
  0<=13*k+20*r-33*e-20*g+50*i-36*v+20*d+2*cash:=by
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩:=st
 have h1:2*v+e<=k+i:=by (first|lia|omega)
 have h2:e+v<=k+w:=by by_cases hv:v=1<;>by_cases hz:i=1<;>(first|lia|omega)
 by_cases lg:k-r+w<=0
 ·have bd:k-r+w<=d:=by (first|lia|omega)
  linarith only[bd,h1,h2,g0,ii,vn,pos]
 have big:16<=k-r+w:=by (first|lia|omega)
 have bd:-(k-r+w)<=d:=by (first|lia|omega)
 have rh:e<=r:=by (first|lia|omega)
 have t:i+e+v<=1:=by (first|lia|omega)
 linarith only[bd,big,wi,t,ii,vn,eu,en,rn,rh,floor,g0]
private theorem uD0O (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g-> -g<=8*d))
  (ge:4<=g) (ve:v=1->e=1) (gr:g<=r) (far:2*g<=w+r\/2*g-i<=r) (fd:5*g<=4*r\/2*g<=w+r) (wf:w<=r+i\/w=2*g+a-r) (wc:w<=2*r+i) (gp:128∣g) (pd:16∣d) (pt:16∣k-r+w) {cash:ℤ} (pos:0<=cash) (floor:8*k-4*w-34-31*i<=cash):
  0<=13*k+20*r-33*e-20*g+50*i-36*v+20*d+2*cash:=by
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩:=st
 rcases far with ff|ff<;>(first|lia|omega)
private theorem uD0P (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g-> -g<=8*d))
  (ge:4<=g) (ve:v=1-> e=1) (kn:k=r-w) (vr:v=1-> 2<=r) (lg:g-d<=r+i) (gp:128∣g) (pd:16∣d) (pt:16∣k-r+w) {cash:ℤ} (pos:0<=cash) (floor:8*k-4*w-34-31*i<=cash):
  0<=13*k+20*r-33*e-20*g+50*i-36*v+20*d+2*cash:=by
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩:=st
 by_cases hv:g<=d<;>by_cases ht:r<=1<;>by_cases he:e=0<;>(first|lia|omega)
private theorem uD0Q (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g-> -g<=8*d))
  (ge:4<=g) (ve:v=1->e=1) (wm:w=2*g+a-r) (wv:w<=2*r+i-4*v) (va:v=1->a=1) (wp:5*w<=4*g+4*r-2*e+5*i+2)
  (bl:24*d < -g-> (8*d = -g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w)))\/
   (16*d = -g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w)))\/
   (d = -2/\g<=40/\(k-r+w)%4=2)) (gp:128∣g) (pd:16∣d) (pt:16∣k-r+w) {cash:ℤ} (pos:0<=cash) (floor:8*k-4*w-34-31*i<=cash):
  0<=13*k+20*r-33*e-20*g+50*i-36*v+20*d+2*cash:=by
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩:=st
 have h:128<=g:=by (first|lia|omega)
 by_cases hi:24*d < -g
 ·rcases bl hi with hh|hh|hh
  ·obtain ⟨d0,_,dl|dl⟩:=hh
   ·linarith only[h,d0,dl,wm,so,an,bn,iv,ii,vn,eu,pos]
   ·by_cases u:g=128
    ·by_cases ti:i=1<;>by_cases te:e=1<;>(first|lia|omega)
    linarith only[h,d0,dl,wm,an,so,bn,iv,ii,vn,eu,en,pos,floor,wv,wp,show 256<=g by (first|lia|omega)]
  ·(first|lia|omega)
  ·(first|lia|omega)
 (first|lia|omega)
theorem uCG7 (node:g=0-> (i=1\/v=1)-> e=0) (sharp:g=0-> r=1-> w=1-> k<=1) (ft:Frame j l i b v k r e w g a z u n D) (hj:4<=j) (hl:1<=l) (lj:l+3<=j) (h:2<=l) (mid:4<=l) {cash:ℤ} (pos:0<=cash) (floor:8*k-4*w-34-31*i<=cash):
  0<=13*k+20*r-33*e-20*g+50*i-36*v+20*((2:ℤ)^l*D)+2*cash:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have dv16:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have dv8:g%8=0:=by (first|lia|omega)
 have dv16:=Int.dvd_iff_emod_eq_zero.mp dv16
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by (first|lia|omega))) zd
 have de:=upM j l g (2^l) u D z (k-r+w) (.inl lj) rfl gd zd (by linarith only[ord]) lo
 have dp:=de.2 h
 have par:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have te:(k-r+w)%2=0:=by
  have he:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm:(2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left he _
  (first|lia|omega)
 have gp:128∣g:=dvd_trans (show (2:ℤ)^7∣2^j from pow_dvd_pow _ (by (first|lia|omega))) gd
 have zp:128∣z:=dvd_trans (show (2:ℤ)^7∣2^j from pow_dvd_pow _ (by (first|lia|omega))) zd
 have pd:16∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by (first|lia|omega))) _
 have pt:16∣k-r+w:=by
  have hu:16∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by (first|lia|omega))) _
  rw[ord] at hu
  (first|lia|omega)
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·exact uD0N st an dv16 te par dp g0 wi zero z3 zl (node g0) (sharp g0) gp pd pt pos floor
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·exact uD0O st an dv16 te par dp ge ve gr far fd wf wc gp pd pt pos floor
 ·exact uD0P st an dv16 te par dp ge ve kn vr lg gp pd pt pos floor
 have bl:24*((2:ℤ)^l*D) < -g-> (8*((2:ℤ)^l*D) = -g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w)))\/
   (16*((2:ℤ)^l*D) = -g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w)))\/
   (((2:ℤ)^l*D) = -2/\g<=40/\(k-r+w)%4=2):=by
  intro bad
  have hb:=upK j l g (2^l) u D (by (first|lia|omega)) (.inl lj) rfl gd (by (first|lia|omega)) lo bad
  rw[zz,zero_add] at ord
  rw[ord] at hb
  rcases hb with h|h|⟨h1,hg,h2⟩
  ·exact Or.inl h
  ·exact Or.inr (Or.inl h)
  ·exact Or.inr (Or.inr ⟨h1,by (first|lia|omega),h2⟩)
 exact uD0Q st an dv16 te par dp ge ve wm wv va wp bl gp pd pt pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTLongWide69
section ProofsTLongShort69
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ} {j l:ℕ}
private theorem uCUO (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g-> -g<=8*d))
  (g0:g=0) (wi:w<=r+i) (zero:w<0-> -w<=k) (z3:v=1-> 2<=r/\w<=0/\(w<0-> 1-w<=k)) (zl: -(k-r+w)<=d\/k-r+w<=d) (node:(i=1\/v=1)-> e=0) (db:-8<=d):
  0<=24*k+23*r-14*e-5*w-23*g+50*i-64*v+23*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have ne:i≠1/\v≠1\/e=0:=by by_cases h:i=1\/v=1;exact Or.inr (node h);push Not at h;exact Or.inl h
 have h0:0 <= i:=by clear*-ii;omega
 have h2:0 <= b:=by clear*-bn;omega
 have h4:0 <= 1-i-v:=by clear*-iv;omega
 have h6:0 <= 1-e:=by clear*-eu;omega
 have h8:0 <= k+i:=by clear*-k0;omega
 have h9:0 <= 2*k-w-4*v+3*i-b:=by clear*-so;omega
 have h17:0 <= -i\/0 <= -e:=by (first|lia|omega)
 have h18:0 <= -v\/0 <= -e:=by (first|lia|omega)
 have h19:0 <= g/\0 <= -(g):=by (first|lia|omega)
 have h20:0 <= r+i-w:=by (first|lia|omega)
 have h22:0 <= -v\/0 <= r-2/\0 <= -w:=by (first|lia|omega)
 have h24:0 <= d+k-r+w\/0 <= d-k+r-w:=by (first|lia|omega)
 have h25:0 <= w+2*k+3*i-e:=by (first|lia|omega)
 have h26:0 <= w+2*k+3*i-3*v:=by (first|lia|omega)
 have h27:0 <= r-e:=by (first|lia|omega)
 have h28:0 <= r-2*v:=by (first|lia|omega)
 have h31:0 <= k+w+i-v:=by (first|lia|omega)
 by_contra! bad65
 have bad:0 <= -1-((24)*k+(23)*r+(-14)*e+(-5)*w+(-23)*g+(50)*i+(-64)*v+(23)*d):=by clear*-bad65;omega
 exact _go 14 (_B 4 (_B 2 (_B 1 (_L r) (_L d)) (_B 3 (_L g) (_L k))) (_B 6 (_B 5 (_L i) (_L v)) (_B 7 (_L e) (_B 8 (_L w) (_L b))))) (_B 10 (_B 5 (_B 2 (_B 1 (_L (_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_m 24 _v3) (_m 23 _v0)) (_m (-14) _v6)) (_m (-5) _v7)) (_m (-23) _v2)) (_m 50 _v4)) (_m (-64) _v5)) (_m 23 _v1))))) (_L (_p _v4))) (_B 3 (_L zxF) (_B 4 (_L zwQ) (_L (_p _v2))))) (_B 7 (_B 6 (_L (_p (_g _v2))) (_L (_p _v8))) (_B 8 (_L zyD) (_B 9 (_L zvM) (_L zyd))))) (_B 15 (_B 12 (_B 11 (_L zvS) (_L zxd)) (_B 13 (_L (_p (_s _v0 _v6))) (_B 14 (_L zwg) (_L zHX)))) (_B 17 (_B 16 (_L wrP) (_L wtk)) (_B 18 (_L zpg) (_B 19 (_L wrA) (_L _0)))))) (_J 9 (_J 8 (_V 10 0x112090d1c0c2e096a08370701062e052a010200) (_V 10 0x1121c103e0d2e0937131e0801062e0561010200)) (_J 2 (_J 3 (_V 9 0xb121b0b380a5c090b065c05830352020400) (_V 9 0x2112d40b250a01140a24841804502858303f6020c00)) (_C 4 0 (_V 9 0xf6132112d40b250a01140a248418045028583020c00) (_V 8 0x31131d112e0f120e170917050e020100)))) 19 ⟨⟨⟨⟨bad,h0⟩,⟨h17,⟨h18,h19.1⟩⟩⟩,⟨⟨h19.2,h2⟩,⟨h20,⟨h22,h24⟩⟩⟩⟩,⟨⟨⟨h25,h26⟩,⟨h27,⟨h28,h31⟩⟩⟩,⟨⟨h4,h6⟩,⟨h8,⟨h9,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem uCUP (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g-> -g<=8*d))
  (ge:4<=g) (ve:v=1->e=1) (gr:g<=r) (far:2*g<=w+r\/2*g-i<=r) (fd:5*g<=4*r\/2*g<=w+r) (wf:w<=r+i\/w=2*g+a-r) (wc:w<=2*r+i) (db:-8<=d):
  0<=24*k+23*r-12*e-5*w-23*g+50*i-64*v+23*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0:0 <= i:=by clear*-ii;omega
 have h2:0 <= b:=by clear*-bn;omega
 have h4:0 <= 1-i-v:=by clear*-iv;omega
 have h6:0 <= 1-e:=by clear*-eu;omega
 have h8:0 <= k+i:=by clear*-k0;omega
 have h9:0 <= 2*k-w-4*v+3*i-b:=by clear*-so;omega
 have h16:0 <= g+8*d:=by (first|lia|omega)
 have h18:0 <= g-32:=by (first|lia|omega)
 have h20:0 <= r-g:=by (first|lia|omega)
 have h21:0 <= w+r-2*g\/0 <= r+i-2*g:=by (first|lia|omega)
 by_contra! bad65
 have bad:0 <= -1-((24)*k+(23)*r+(-12)*e+(-5)*w+(-23)*g+(50)*i+(-64)*v+(23)*d):=by clear*-bad65;omega
 obtain h21|h21:=h21
 ·linarith only[bad,h0,h16,h18,h2,h20,h21,h4,h6,h9]
 ·linarith only[bad,h0,h16,h18,h2,h21,h4,h6,h8,h9]
private theorem uCUQ (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g-> -g<=8*d))
  (ge:4<=g) (ve:v=1-> e=1) (kn:k=r-w) (vr:v=1-> 2<=r) (lg:g-d<=r+i) (db:-8<=d):
  0<=24*k+23*r-12*e-5*w-23*g+50*i-64*v+23*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0:0 <= i:=by clear*-ii;omega
 have h2:0 <= b:=by clear*-bn;omega
 have h4:0 <= 1-i-v:=by clear*-iv;omega
 have h5:0 <= e:=by clear*-en;omega
 have h6:0 <= 1-e:=by clear*-eu;omega
 have h9:0 <= 2*k-w-4*v+3*i-b:=by clear*-so;omega
 have h11:0 <= r-e-2*((r-e)/2)/\0 <= -(r-e-2*((r-e)/2)):=by clear*-er;omega
 have h20:0 <= k-r+w/\0 <= -(k-r+w):=by (first|lia|omega)
 have h22:0 <= r+i-g+d:=by (first|lia|omega)
 have h23:0 <= d+r+2*i-g-e:=by (first|lia|omega)
 have h25:0 <= k+i-3*v:=by (first|lia|omega)
 have h30:0 <= r-1\/0 <= -e:=by (first|lia|omega)
 have h33:0 <= d-g+r\/0 <= -i\/0 <= r-3:=by (first|lia|omega)
 by_contra! bad65
 have bad:0 <= -1-((24)*k+(23)*r+(-12)*e+(-5)*w+(-23)*g+(50)*i+(-64)*v+(23)*d):=by clear*-bad65;omega
 exact _go 13 (_B 5 (_B 2 (_B 1 (_L r) (_L d)) (_B 3 (_L g) (_B 4 (_L k) (_L i)))) (_B 7 (_B 6 (_L v) (_L e)) (_B 8 (_L w) (_B 9 (_L b) (_L ((r-e)/2)))))) (_B 10 (_B 5 (_B 2 (_B 1 (_L qjb) (_L (_p _v4))) (_B 3 (_L zii) (_B 4 (_L zix) (_L (_p _v8))))) (_B 7 (_B 6 (_L (_p (_a (_s _v3 _v0) _v7))) (_L (_p (_g (_a (_s _v3 _v0) _v7))))) (_B 8 (_L zLv) (_B 9 (_L zwY) (_L zLw))))) (_B 15 (_B 12 (_B 11 (_L (_al (_p (_s _v0 (_n 1))) (_p (_g _v6)))) (_L qh9)) (_B 13 (_L wrP) (_B 14 (_L (_p _v6)) (_L wtk)))) (_B 18 (_B 16 (_L wrA) (_B 17 (_L _0) (_L _0))) (_B 19 (_L _0) (_B 20 (_L _0) (_L _0)))))) (_C 0 5 (_C 7 2 (_C 9 2 (_C 3 2 (_C 5 0 (_J 11 (_J 10 (_V 9 0x98143a0f090e4b0b1c0a3f081c053a040600) (_V 8 0x4140a0f190b030a1c0915080a040200)) (_J 11 (_V 8 0x214050f0e0b0e090c080b0705040100) (_V 9 0x2c140e11050f0e0b0c080b070e0505040100))) (_V 4 0x4140113010c0109)) (_V 9 0x15131412110c250922080c070a060a030200)) (_V 4 0x2120110010d0102)) (_V 8 0x7110c0f050e100c070810070c040100)) (_V 9 0xe101d0f4c0c240821070e051d0422010300)) 16 ⟨⟨⟨⟨bad,h0⟩,⟨h11.1,⟨h11.2,h2⟩⟩⟩,⟨⟨h20.1,h20.2⟩,⟨h22,⟨h23,h25⟩⟩⟩⟩,⟨⟨⟨h30,h33⟩,⟨h4,⟨h5,h6⟩⟩⟩,⟨⟨h9,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem uCUR (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g-> -g<=8*d))
  (ge:4<=g) (ve:v=1->e=1) (wm:w=2*g+a-r) (wv:w<=2*r+i-4*v) (va:v=1->a=1) (wp:5*w<=4*g+4*r-2*e+5*i+2)
  (bl:24*d < -g-> (8*d = -g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w)))\/
   (16*d = -g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w)))\/
   (d = -2/\g<=40/\(k-r+w)%4=2)) (db:-8<=d):
  0<=24*k+23*r-12*e-5*w-23*g+50*i-64*v+23*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0:0 <= i:=by clear*-ii;omega
 have h2:0 <= b:=by clear*-bn;omega
 have h3:0 <= v:=by clear*-vn;omega
 have h4:0 <= 1-i-v:=by clear*-iv;omega
 have h5:0 <= e:=by clear*-en;omega
 have h6:0 <= 1-e:=by clear*-eu;omega
 have h9:0 <= 2*k-w-4*v+3*i-b:=by clear*-so;omega
 have h10:0 <= a:=by clear*-an;omega
 have h11:0 <= r-e-2*((r-e)/2)/\0 <= -(r-e-2*((r-e)/2)):=by clear*-er;omega
 have h16:0 <= g+8*d:=by (first|lia|omega)
 have h17:0 <= d+8:=by (first|lia|omega)
 have h18:0 <= g-32:=by (first|lia|omega)
 have h19:0 <= -v\/0 <= e-1:=by (first|lia|omega)
 have h20:0 <= w-2*g-a+r/\0 <= -(w-2*g-a+r):=by (first|lia|omega)
 have h21:0 <= 2*r+i-4*v-w:=by (first|lia|omega)
 have h22:0 <= 4*g+4*r-2*e+5*i+2-5*w:=by (first|lia|omega)
 have h23:0 <= -v\/0 <= a-1/\0 <= 1-a:=by (first|lia|omega)
 have h25:0 <= g+24*d\/0 <= 8*d+g/\0 <= -8*d-g/\0 <= g-3*(g/3)-1\/0 <= 16*d+g/\0 <= -16*d-g/\0 <= g-3*(g/3)-1:=by (first|lia|omega)
 have h26:0 <= g+24*d\/0 <= 8*d+g-1\/0 <= -8*d-g-1\/0 <= 9*g-8*(k-r+w)\/0 <= 8*(k-r+w)-11*g:=by (first|lia|omega)
 have h28:0 <= 3*r-2*g-a+2*i-3*v-1\/0 <= -e:=by
  by_cases cap:0 <= 3*r-2*g-a+2*i-3*v-1
  ·exact Or.inl cap
  have ie:i=0/\v=0/\w=2*r:=by clear*-cap wm wv ii vn;omega
  have small:a+e<=1:=by clear*-wp wm ie;omega
  have par:3*(r-e)=2*g+a-3*e:=by clear*-wm ie;omega
  have eq:a=e:=by clear*-er par small an en;omega
  have ze:a=0/\e=0:=by clear*-eq small an en;omega
  right;clear*-ze;omega
 have h31:0 <= 3*r-2*g-a+2*i-3*v-1\/0 <= 3*(g/3)-g:=by
  by_cases cap:0 <= 3*r-2*g-a+2*i-3*v-1
  ·exact Or.inl cap
  have ie:i=0/\v=0/\w=2*r:=by clear*-cap wm wv ii vn;omega
  have small:a+e<=1:=by clear*-wp wm ie;omega
  have par:3*(r-e)=2*g+a-3*e:=by clear*-wm ie;omega
  have eq:a=e:=by clear*-er par small an en;omega
  have ze:a=0/\e=0:=by clear*-eq small an en;omega
  right
  clear*-ze wm ie
  (first|lia|omega)
 have h33:0 <= g-64\/0 <= 32-g:=by (first|lia|omega)
 by_contra! bad65
 have bad:0 <= -1-((24)*k+(23)*r+(-12)*e+(-5)*w+(-23)*g+(50)*i+(-64)*v+(23)*d):=by clear*-bad65;omega
 exact _go 18 (_B 6 (_B 3 (_B 1 (_L r) (_B 2 (_L d) (_L g))) (_B 4 (_L k) (_B 5 (_L i) (_L v)))) (_B 9 (_B 7 (_L e) (_B 8 (_L w) (_L b))) (_B 10 (_L ((r-e)/2)) (_B 11 (_L a) (_L (g/3)))))) (_B 16 (_B 8 (_B 4 (_B 2 (_B 1 (_L qjb) (_L (_p _v4))) (_B 3 (_L (_p _v10)) (_L zii))) (_B 6 (_B 5 (_L zix) (_L zya)) (_B 7 (_L (_p (_a _v1 (_n 8)))) (_L (_p (_s _v2 (_n 32))))))) (_B 12 (_B 10 (_B 9 (_L zIo) (_L (_p _v8))) (_B 11 (_L zyv) (_L zwp))) (_B 14 (_B 13 (_L zvV) (_L zm0)) (_B 15 (_L zwK) (_L zmq))))) (_B 24 (_B 20 (_B 18 (_B 17 (_L zmM) (_L (_al (_p (_s (_s (_a (_s (_s (_m 3 _v0) (_m 2 _v2)) _v10) (_m 2 _v4)) (_m 3 _v5)) (_n 1))) (_p (_g _v6))))) (_B 19 (_L (_p _v5)) (_L znJ))) (_B 22 (_B 21 (_L (_al (_p (_s _v2 (_n 64))) (_p (_s (_n 32) _v2)))) (_L wrP)) (_B 23 (_L (_p _v6)) (_L wtk)))) (_B 28 (_B 26 (_B 25 (_L wrA) (_L _0)) (_B 27 (_L _0) (_L _0))) (_B 30 (_B 29 (_L _0) (_L _0)) (_B 31 (_L _0) (_B 32 (_L _0) (_L _0))))))) (_J 15 (_V 11 0xd8029803200a5d143c8034048028c03b80a280d80289330703b80a0808c02814800) (_J 15 (_J 19 (_J 8 (_J 16 (_V 3 0x11003190207) (_J 16 (_Z 25 16) (_J 16 (_Z 5 16) (_J 16 (_C 6 0 (_V 11 0x78029b02600a6080400a6028a02600a260020141dcc140a60282b0012800) (_C 9 11 (_V 11 0x281c041814170c151c1201100c0a04090f0714040c02) (_J 20 (_C 9 23 (_V 11 0x281d041814170c150f141c1201100c0a040914040c02) (_V 12 0x201d041b0c180919070a0c0910085f06100307020e010100)) (_V 12 0x40029c201b60185f14380a6009800817058003380270010800)))) (_J 20 (_C 0 43 (_C 3 45 (_C 7 85 (_V 6 0x101d081c1b140110080a0802) (_C 9 21 (_C 4 0 (_V 10 0x2c1e1c1d201c411f05130f1204100b0d050b1604) (_C 3 44 (_V 9 0x320808056305004802923110300dc00c17050800) (_V 10 0x12081b47c905c344cac643c31742006742860d020300))) (_V 4 0x21e011b01160103))) (_V 10 0x1c80a70080029b04200a5c20c029302900a4b3c4020c028bfd05d0015800)) (_V 9 0x771b02170f1042191d0d01400a200a0c28669010500)) (_V 10 0xc817051401dc0a4d2040b034077028b6c0845051c011800)))))) (_J 14 (_J 16 (_V 3 0x11003190207) (_J 16 (_Z 25 16) (_J 16 (_Z 5 16) (_J 16 (_C 9 11 (_V 11 0x281b041814170c151c1201100c0a04090f0714040c02) (_J 20 (_C 9 23 (_V 11 0x281c041814170c150f141c1201100c0a040914040c02) (_V 12 0x201c0c180919100e070a0c0904085f06100307020e010100)) (_V 12 0x40029b60185f14800e380a6009200817058003380270010800))) (_J 20 (_C 0 43 (_C 3 45 (_C 0 42 (_V 6 0x31d02150214011305120102) (_C 4 0 (_V 9 0x181c1c1e111404130c120310040d040b0808) (_V 9 0x771d691e02170f10421901400a3874340a0c2860500))) (_V 10 0x1c80a70080029b04200a5c20c029302900a4b3c4020c028bfd05d0015800)) (_V 9 0x771b02170f10421901400a3874340a0c28669010500)) (_V 10 0xc817051401dc0a4d2041b038b034077028b45051c011800)))))) (_J 16 (_V 3 0x11003190207) (_J 16 (_Z 25 16) (_J 16 (_Z 5 16) (_J 16 (_V 11 0x2600a6007802978015201002980a380a6028a02600a24141dcc1404c02812800) (_J 20 (_C 0 43 (_C 3 44 (_V 9 0x481d5015331450120910080e100d080a2008) (_C 4 0 (_V 6 0x21e031c021401130312010e) (_V 10 0x328792074905d4054ac6434387030342806742860300))) (_V 10 0x241c2417401309101019171b570bc50616010300)) (_V 10 0x400297051402300a4e40492040e06c403409a028b45051800)))))))) (_Z 26 19)) (_J 17 (_V 10 0x2400a60090029701000a45143c054028a02400a242c1c0940282a0013000) (_V 11 0x2400a60040029202400a45143c040028c02500a2809002890b0702500a0806802813000)))) 25 ⟨⟨⟨⟨⟨bad,h0⟩,⟨h10,h11.1⟩⟩,⟨⟨h11.2,h16⟩,⟨h17,h18⟩⟩⟩,⟨⟨⟨h19,h2⟩,⟨h20.1,h20.2⟩⟩,⟨⟨h21,h22⟩,⟨h23,h25⟩⟩⟩⟩,⟨⟨⟨⟨h26,h28⟩,⟨h3,h31⟩⟩,⟨⟨h33,h4⟩,⟨h5,h6⟩⟩⟩,⟨⟨⟨h9,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uAv0 (node:g=0-> (i=1\/v=1)-> e=0) (ft:Frame j l i b v k r e w g a z u n D) (hj:4<=j) (hl:1<=l) (lj:l+3<=j) (h:2<=l) (small:l<=3):
  0<=24*k+23*r-14*e-5*w-23*g+50*i-64*v+23*((2:ℤ)^l*D)+2*(if 0<g then e else 0):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have dv16:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have dv8:g%8=0:=by (first|lia|omega)
 have dv16:=Int.dvd_iff_emod_eq_zero.mp dv16
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by (first|lia|omega))) zd
 have de:=upM j l g (2^l) u D z (k-r+w) (.inl lj) rfl gd zd (by linarith only[ord]) lo
 have dp:=de.2 h
 have par:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have te:(k-r+w)%2=0:=by
  have he:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm:(2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left he _
  (first|lia|omega)
 have db:-8<=(2:ℤ)^l*D:=by
  have up:(2:ℤ)^l<=2^3:=pow_le_pow_right₀ (by decide) small
  have w:=mul_le_mul_of_nonneg_left (show -1<=D by (first|lia|omega)) (show 0<=(2:ℤ)^l by positivity)
  rw[mul_neg_one] at w
  (first|lia|omega)
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·rw[if_neg (by (first|lia|omega): ¬0<g),mul_zero,add_zero]
  exact uCUO st an dv16 te par dp g0 wi zero z3 zl (node g0) db
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have pay:=uCUP st an dv16 te par dp ge ve gr far fd wf wc db
  rw[if_pos (by (first|lia|omega):0<g)]
  linarith only[pay]
 ·have pay:=uCUQ st an dv16 te par dp ge ve kn vr lg db
  rw[if_pos (by (first|lia|omega):0<g)]
  linarith only[pay]
 have bl:24*((2:ℤ)^l*D) < -g-> (8*((2:ℤ)^l*D) = -g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w)))\/
   (16*((2:ℤ)^l*D) = -g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w)))\/
   (((2:ℤ)^l*D) = -2/\g<=40/\(k-r+w)%4=2):=by
  intro bad
  have hb:=upK j l g (2^l) u D (by (first|lia|omega)) (.inl lj) rfl gd (by (first|lia|omega)) lo bad
  rw[zz,zero_add] at ord
  rw[ord] at hb
  rcases hb with h|h|⟨h1,hg,h2⟩
  ·exact Or.inl h
  ·exact Or.inr (Or.inl h)
  ·exact Or.inr (Or.inr ⟨h1,by (first|lia|omega),h2⟩)
 have pay:=uCUR st an dv16 te par dp ge ve wm wv va wp bl db
 rw[if_pos (by (first|lia|omega):0<g)]
 linarith only[pay]
end ProximityPrize.SubmissionBinaryLower.T60
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ} {j l:ℕ}
private theorem uCUq (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g-> -g<=8*d))
  (g0:g=0) (wi:w<=r+i) (zero:w<0-> -w<=k) (z3:v=1-> 2<=r/\w<=0/\(w<0-> 1-w<=k)) (zl: -(k-r+w)<=d\/k-r+w<=d) (node:(i=1\/v=1)-> e=0) (db:-8<=d):
  0<=31*k+31*r-14*e-6*w-31*g+63*i-75*v+31*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have ne:i≠1/\v≠1\/e=0:=by by_cases h:i=1\/v=1;exact Or.inr (node h);push Not at h;exact Or.inl h
 have h0:0 <= i:=by clear*-ii;omega
 have h2:0 <= b:=by clear*-bn;omega
 have h4:0 <= 1-i-v:=by clear*-iv;omega
 have h6:0 <= 1-e:=by clear*-eu;omega
 have h8:0 <= k+i:=by clear*-k0;omega
 have h9:0 <= 2*k-w-4*v+3*i-b:=by clear*-so;omega
 have h17:0 <= -i\/0 <= -e:=by (first|lia|omega)
 have h18:0 <= -v\/0 <= -e:=by (first|lia|omega)
 have h19:0 <= g/\0 <= -(g):=by (first|lia|omega)
 have h20:0 <= r+i-w:=by (first|lia|omega)
 have h22:0 <= -v\/0 <= r-2/\0 <= -w:=by (first|lia|omega)
 have h24:0 <= d+k-r+w\/0 <= d-k+r-w:=by (first|lia|omega)
 have h25:0 <= w+2*k+3*i-e:=by (first|lia|omega)
 have h26:0 <= w+2*k+3*i-3*v:=by (first|lia|omega)
 have h27:0 <= r-e:=by (first|lia|omega)
 have h28:0 <= r-2*v:=by (first|lia|omega)
 have h31:0 <= k+w+i-v:=by (first|lia|omega)
 by_contra! bad65
 have bad:0 <= -1-((31)*k+(31)*r+(-14)*e+(-6)*w+(-31)*g+(63)*i+(-75)*v+(31)*d):=by clear*-bad65;omega
 exact _go 12 (_B 4 (_B 2 (_B 1 (_L r) (_L d)) (_B 3 (_L g) (_L k))) (_B 6 (_B 5 (_L i) (_L v)) (_B 7 (_L e) (_B 8 (_L w) (_L b))))) (_B 10 (_B 5 (_B 2 (_B 1 (_L zIA) (_L (_p _v4))) (_B 3 (_L zxF) (_B 4 (_L zwQ) (_L (_p _v2))))) (_B 7 (_B 6 (_L (_p (_g _v2))) (_L (_p _v8))) (_B 8 (_L zyD) (_B 9 (_L zvM) (_L zyd))))) (_B 15 (_B 12 (_B 11 (_L zvS) (_L zxd)) (_B 13 (_L (_p (_s _v0 _v6))) (_B 14 (_L zwg) (_L zHX)))) (_B 17 (_B 16 (_L wrP) (_L wtk)) (_B 18 (_L zpg) (_B 19 (_L wrA) (_L _0)))))) (_J 9 (_J 8 (_V 8 0xb0d0e0c1f09350825071f051a010100) (_V 8 0x1c104b0d3e094a1331083e057e010200)) (_J 2 (_J 3 (_V 9 0x3120e0b0e0a1f0903061f0515031e020100) (_V 9 0x312150b070a1f0903061f0507031e020100)) (_C 4 0 (_V 9 0x1e130312150b070a1f0903061f0507020100) (_V 8 0x33132511320f190e1f091f050e020100)))) 19 ⟨⟨⟨⟨bad,h0⟩,⟨h17,⟨h18,h19.1⟩⟩⟩,⟨⟨h19.2,h2⟩,⟨h20,⟨h22,h24⟩⟩⟩⟩,⟨⟨⟨h25,h26⟩,⟨h27,⟨h28,h31⟩⟩⟩,⟨⟨h4,h6⟩,⟨h8,⟨h9,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem uCUr (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g-> -g<=8*d))
  (ge:4<=g) (ve:v=1->e=1) (gr:g<=r) (far:2*g<=w+r\/2*g-i<=r) (fd:5*g<=4*r\/2*g<=w+r) (wf:w<=r+i\/w=2*g+a-r) (wc:w<=2*r+i) (db:-8<=d):
  0<=31*k+31*r-14*e-6*w-31*g+63*i-75*v+31*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0:0 <= i:=by clear*-ii;omega
 have h2:0 <= b:=by clear*-bn;omega
 have h4:0 <= 1-i-v:=by clear*-iv;omega
 have h6:0 <= 1-e:=by clear*-eu;omega
 have h8:0 <= k+i:=by clear*-k0;omega
 have h9:0 <= 2*k-w-4*v+3*i-b:=by clear*-so;omega
 have h16:0 <= g+8*d:=by (first|lia|omega)
 have h18:0 <= g-32:=by (first|lia|omega)
 have h20:0 <= r-g:=by (first|lia|omega)
 have h21:0 <= w+r-2*g\/0 <= r+i-2*g:=by (first|lia|omega)
 by_contra! bad65
 have bad:0 <= -1-((31)*k+(31)*r+(-14)*e+(-6)*w+(-31)*g+(63)*i+(-75)*v+(31)*d):=by clear*-bad65;omega
 obtain h21|h21:=h21
 ·linarith only[bad,h0,h16,h18,h2,h20,h21,h4,h6,h9]
 ·linarith only[bad,h0,h16,h18,h2,h21,h4,h6,h8,h9]
private theorem uCUs (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g-> -g<=8*d))
  (ge:4<=g) (ve:v=1-> e=1) (kn:k=r-w) (vr:v=1-> 2<=r) (lg:g-d<=r+i) (db:-8<=d):
  0<=31*k+31*r-14*e-6*w-31*g+63*i-75*v+31*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h2:0 <= b:=by clear*-bn;omega
 have h4:0 <= 1-i-v:=by clear*-iv;omega
 have h6:0 <= 1-e:=by clear*-eu;omega
 have h8:0 <= k+i:=by clear*-k0;omega
 have h9:0 <= 2*k-w-4*v+3*i-b:=by clear*-so;omega
 have h20:0 <= k-r+w/\0 <= -(k-r+w):=by (first|lia|omega)
 have h22:0 <= r+i-g+d:=by (first|lia|omega)
 have h23:0 <= d+r+2*i-g-e:=by (first|lia|omega)
 have h25:0 <= k+i-3*v:=by (first|lia|omega)
 have h33:0 <= d-g+r\/0 <= -i\/0 <= r-3:=by (first|lia|omega)
 by_contra! bad65
 have bad:0 <= -1-((31)*k+(31)*r+(-14)*e+(-6)*w+(-31)*g+(63)*i+(-75)*v+(31)*d):=by clear*-bad65;omega
 exact _go 13 (_B 4 (_B 2 (_B 1 (_L r) (_L d)) (_B 3 (_L g) (_L k))) (_B 6 (_B 5 (_L i) (_L v)) (_B 7 (_L e) (_B 8 (_L w) (_L b))))) (_B 6 (_B 3 (_B 1 (_L zIA) (_B 2 (_L (_p _v8)) (_L (_p (_a (_s _v3 _v0) _v7))))) (_B 4 (_L (_p (_g (_a (_s _v3 _v0) _v7)))) (_B 5 (_L zLv) (_L zwY)))) (_B 9 (_B 7 (_L zLw) (_B 8 (_L qh9) (_L wrP))) (_B 11 (_B 10 (_L wtk) (_L zpg)) (_B 12 (_L wrA) (_L _0))))) (_C 4 0 (_V 8 0x130c060b020a11060e05110406010100) (_J 7 (_V 8 0x1a0c060b020a0e091f07110606010100) (_J 7 (_Z 7 12) (_V 9 0x140c250b4d0813072a053304130225010300)))) 12 ⟨⟨⟨bad,⟨h2,h20.1⟩⟩,⟨h20.2,⟨h22,h23⟩⟩⟩,⟨⟨h25,⟨h33,h4⟩⟩,⟨⟨h6,h8⟩,⟨h9,_r0⟩⟩⟩⟩ (by decide +kernel)
private theorem uCUt (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g-> -g<=8*d))
  (ge:4<=g) (ve:v=1->e=1) (wm:w=2*g+a-r) (wv:w<=2*r+i-4*v) (va:v=1->a=1) (wp:5*w<=4*g+4*r-2*e+5*i+2)
  (bl:24*d < -g-> (8*d = -g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w)))\/
   (16*d = -g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w)))\/
   (d = -2/\g<=40/\(k-r+w)%4=2)) (db:-8<=d):
  0<=31*k+31*r-14*e-6*w-31*g+63*i-75*v+31*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0:0 <= i:=by clear*-ii;omega
 have h2:0 <= b:=by clear*-bn;omega
 have h3:0 <= v:=by clear*-vn;omega
 have h4:0 <= 1-i-v:=by clear*-iv;omega
 have h6:0 <= 1-e:=by clear*-eu;omega
 have h9:0 <= 2*k-w-4*v+3*i-b:=by clear*-so;omega
 have h10:0 <= a:=by clear*-an;omega
 have h11:0 <= r-e-2*((r-e)/2)/\0 <= -(r-e-2*((r-e)/2)):=by clear*-er;omega
 have h16:0 <= g+8*d:=by (first|lia|omega)
 have h17:0 <= d+8:=by (first|lia|omega)
 have h18:0 <= g-32:=by (first|lia|omega)
 have h20:0 <= w-2*g-a+r/\0 <= -(w-2*g-a+r):=by (first|lia|omega)
 have h21:0 <= 2*r+i-4*v-w:=by (first|lia|omega)
 have h22:0 <= 4*g+4*r-2*e+5*i+2-5*w:=by (first|lia|omega)
 have h25:0 <= g+24*d\/0 <= 8*d+g/\0 <= -8*d-g/\0 <= g-3*(g/3)-1\/0 <= 16*d+g/\0 <= -16*d-g/\0 <= g-3*(g/3)-1:=by (first|lia|omega)
 have h26:0 <= g+24*d\/0 <= 8*d+g-1\/0 <= -8*d-g-1\/0 <= 9*g-8*(k-r+w)\/0 <= 8*(k-r+w)-11*g:=by (first|lia|omega)
 have h27:0 <= g+24*d\/0 <= 16*d+g-1\/0 <= -16*d-g-1\/0 <= 21*g-16*(k-r+w)\/0 <= 16*(k-r+w)-23*g:=by (first|lia|omega)
 have h31:0 <= 3*r-2*g-a+2*i-3*v-1\/0 <= 3*(g/3)-g:=by
  by_cases cap:0 <= 3*r-2*g-a+2*i-3*v-1
  ·exact Or.inl cap
  have ie:i=0/\v=0/\w=2*r:=by clear*-cap wm wv ii vn;omega
  have small:a+e<=1:=by clear*-wp wm ie;omega
  have par:3*(r-e)=2*g+a-3*e:=by clear*-wm ie;omega
  have eq:a=e:=by clear*-er par small an en;omega
  have ze:a=0/\e=0:=by clear*-eq small an en;omega
  right
  clear*-ze wm ie
  (first|lia|omega)
 have h33:0 <= g-64\/0 <= 32-g:=by (first|lia|omega)
 by_contra! bad65
 have bad:0 <= -1-((31)*k+(31)*r+(-14)*e+(-6)*w+(-31)*g+(63)*i+(-75)*v+(31)*d):=by clear*-bad65;omega
 exact _go 17 (_B 6 (_B 3 (_B 1 (_L r) (_B 2 (_L d) (_L g))) (_B 4 (_L k) (_B 5 (_L i) (_L v)))) (_B 9 (_B 7 (_L e) (_B 8 (_L w) (_L b))) (_B 10 (_L ((r-e)/2)) (_B 11 (_L a) (_L (g/3)))))) (_B 13 (_B 6 (_B 3 (_B 1 (_L zIA) (_B 2 (_L (_p _v4)) (_L (_p _v10)))) (_B 4 (_L zii) (_B 5 (_L zix) (_L zya)))) (_B 9 (_B 7 (_L (_p (_a _v1 (_n 8)))) (_B 8 (_L (_p (_s _v2 (_n 32)))) (_L (_p _v8)))) (_B 11 (_B 10 (_L zyv) (_L zwp)) (_B 12 (_L zvV) (_L zm0))))) (_B 20 (_B 16 (_B 14 (_L zmq) (_B 15 (_L zmM) (_L (_al (_p (_a _v2 (_m 24 _v1))) (_al (_p (_s (_a (_m 16 _v1) _v2) (_n 1))) (_al (_p (_s (_s (_m (-16) _v1) _v2) (_n 1))) (_al (_p (_s (_m 21 _v2) (_m 16 (_a (_s _v3 _v0) _v7)))) (_p (_s (_m 16 (_a (_s _v3 _v0) _v7)) (_m 23 _v2)))))))))) (_B 18 (_B 17 (_L (_p _v5)) (_L znJ)) (_B 19 (_L (_al (_p (_s _v2 (_n 64))) (_p (_s (_n 32) _v2)))) (_L wrP)))) (_B 23 (_B 21 (_L wtk) (_B 22 (_L wrA) (_L _0))) (_B 25 (_B 24 (_L _0) (_L _0)) (_B 26 (_L _0) (_L _0)))))) (_J 13 (_V 11 0x45c0a540cd02945d0d5e0cea0b056c0a2411702884b07056c0a0807902814800) (_J 13 (_J 17 (_J 14 (_V 3 0x10e03160207) (_J 14 (_Z 22 14) (_J 14 (_Z 5 14) (_J 14 (_C 6 0 (_V 11 0x8c029803180a56a040ac380e0028903180a20281e6c140e0028290012800) (_C 9 11 (_V 11 0x2819041514140c131c10010e0c0904080f0714040c02) (_J 18 (_V 11 0xc6029502300a50284aa040ac380e0028903180a226c140e0028290012800) (_V 12 0x5602993c187c1568137f124c097c081f05ac034c02ec010800)))) (_J 18 (_C 0 42 (_V 6 0x31802130212011105100102) (_C 4 0 (_C 3 45 (_V 10 0x3c0680480299a81201000a46a040f438e030040028a1f050800) (_V 9 0x18069c05320444c389c5b202808c028668010800)) (_V 9 0xba0299f01802180a4c7c3a0c58e030402c14402860800))) (_V 10 0x50140212d01138101f0e100c080bd00a1f050800)))))) (_Z 23 17)) (_J 15 (_V 3 0x20f03160107) (_J 15 (_Z 22 15) (_J 15 (_Z 13 15) (_J 15 (_V 11 0x18c029504600a5005402902b0f9b0d07000a2418c02882e0707000a0804802815000) (_V 10 0x48141f0f1f0d4c0c012c0a2d6024e81d600805202811000))))))) 22 ⟨⟨⟨⟨bad,⟨h0,h10⟩⟩,⟨h11.1,⟨h11.2,h16⟩⟩⟩,⟨⟨h17,⟨h18,h2⟩⟩,⟨⟨h20.1,h20.2⟩,⟨h21,h22⟩⟩⟩⟩,⟨⟨⟨h25,⟨h26,h27⟩⟩,⟨⟨h3,h31⟩,⟨h33,h4⟩⟩⟩,⟨⟨h6,⟨h9,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uCG4 (node:g=0-> (i=1\/v=1)-> e=0) (ft:Frame j l i b v k r e w g a z u n D) (hj:4<=j) (hl:1<=l) (lj:l+3<=j) (h:2<=l) (small:l<=3):
  0<=31*k+31*r-14*e-6*w-31*g+63*i-75*v+31*((2:ℤ)^l*D):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have dv16:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have dv8:g%8=0:=by (first|lia|omega)
 have dv16:=Int.dvd_iff_emod_eq_zero.mp dv16
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by (first|lia|omega))) zd
 have de:=upM j l g (2^l) u D z (k-r+w) (.inl lj) rfl gd zd (by linarith only[ord]) lo
 have dp:=de.2 h
 have par:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have te:(k-r+w)%2=0:=by
  have he:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm:(2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left he _
  (first|lia|omega)
 have db:-8<=(2:ℤ)^l*D:=by
  have up:(2:ℤ)^l<=2^3:=pow_le_pow_right₀ (by decide) small
  have w:=mul_le_mul_of_nonneg_left (show -1<=D by (first|lia|omega)) (show 0<=(2:ℤ)^l by positivity)
  rw[mul_neg_one] at w
  (first|lia|omega)
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·exact uCUq st an dv16 te par dp g0 wi zero z3 zl (node g0) db
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·exact uCUr st an dv16 te par dp ge ve gr far fd wf wc db
 ·exact uCUs st an dv16 te par dp ge ve kn vr lg db
 have bl:24*((2:ℤ)^l*D) < -g-> (8*((2:ℤ)^l*D) = -g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w)))\/
   (16*((2:ℤ)^l*D) = -g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w)))\/
   (((2:ℤ)^l*D) = -2/\g<=40/\(k-r+w)%4=2):=by
  intro bad
  have hb:=upK j l g (2^l) u D (by (first|lia|omega)) (.inl lj) rfl gd (by (first|lia|omega)) lo bad
  rw[zz,zero_add] at ord
  rw[ord] at hb
  rcases hb with h|h|⟨h1,hg,h2⟩
  ·exact Or.inl h
  ·exact Or.inr (Or.inl h)
  ·exact Or.inr (Or.inr ⟨h1,by (first|lia|omega),h2⟩)
 exact uCUt st an dv16 te par dp ge ve wm wv va wp bl db
end ProximityPrize.SubmissionBinaryLower.T60
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ} {j l:ℕ}
private theorem uCVE (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g-> -g<=8*d))
  (g0:g=0) (wi:w<=r+i) (zero:w<0-> -w<=k) (z3:v=1-> 2<=r/\w<=0/\(w<0-> 1-w<=k)) (zl: -(k-r+w)<=d\/k-r+w<=d) (node:(i=1\/v=1)-> e=0) (sharp:r=1-> w=1-> k<=1) (db:-4<=d) (gp:32∣g) (pd:4∣d) (pt:4∣k-r+w) {cash:ℤ} (pos:0<=cash) (floor:8*k-4*w-34-31*i<=cash):
  0<=30*k+30*r-13*e-6*w-30*g+62*i-73*v+30*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have ne:i≠1/\v≠1\/e=0:=by by_cases h:i=1\/v=1;exact Or.inr (node h);push Not at h;exact Or.inl h
 have h0:0 <= i:=by clear*-ii;omega
 have h2:0 <= b:=by clear*-bn;omega
 have h4:0 <= 1-i-v:=by clear*-iv;omega
 have h6:0 <= 1-e:=by clear*-eu;omega
 have h8:0 <= k+i:=by clear*-k0;omega
 have h9:0 <= 2*k-w-4*v+3*i-b:=by clear*-so;omega
 have h17:0 <= -i\/0 <= -e:=by clear*-ne ii iv vn;omega
 have h19:0 <= -v\/0 <= -e:=by clear*-ne ii iv vn;omega
 have h20:0 <= g/\0 <= -(g):=by clear*-g0;omega
 have h21:0 <= r+i-w:=by clear*-wi;omega
 have h23:0 <= -v\/0 <= r-2/\0 <= -w:=by clear*-vn ii iv z3;omega
 have h25:0 <= d+k-r+w\/0 <= d-k+r-w:=by clear*-zl;omega
 have h26:0 <= w+2*k+3*i-e:=by clear*-ii te er eu zero k0;omega
 have h27:0 <= w+2*k+3*i-3*v:=by clear*-ii vn iv z3 zero k0 so bn;omega
 have h28:0 <= r-e:=by clear*-er eu en rn;omega
 have h29:0 <= r-2*v:=by clear*-iv ii vn z3 rn;omega
 have h32:0 <= k+w+i-v:=by clear*-ii k0 zero z3 so bn vn iv;omega
 by_contra! bad65
 have bad:0 <= -1-((30)*k+(30)*r+(-13)*e+(-6)*w+(-30)*g+(62)*i+(-73)*v+(30)*d):=by clear*-bad65;omega
 exact _go 13 (_B 4 (_B 2 (_B 1 (_L r) (_L d)) (_B 3 (_L g) (_L k))) (_B 6 (_B 5 (_L i) (_L v)) (_B 7 (_L e) (_B 8 (_L w) (_L b))))) (_B 10 (_B 5 (_B 2 (_B 1 (_L zLF) (_L (_p _v4))) (_B 3 (_L zxF) (_B 4 (_L zwQ) (_L (_p _v8))))) (_B 7 (_B 6 (_L (_p _v2)) (_L (_p (_g _v2)))) (_B 8 (_L zyD) (_B 9 (_L zvM) (_L zyd))))) (_B 15 (_B 12 (_B 11 (_L zvS) (_L zxd)) (_B 13 (_L (_p (_s _v0 _v6))) (_B 14 (_L zwg) (_L zHX)))) (_B 17 (_B 16 (_L wrP) (_L wtk)) (_B 18 (_L zpg) (_B 19 (_L wrA) (_L _0)))))) (_J 9 (_J 8 (_V 8 0xb0d0d0c1e09330824071e061a010100) (_V 8 0x1a10490d3c0948132f083c067c010200)) (_J 2 (_J 3 (_V 9 0x3120e0b0d0a1e091e06030413031c020100) (_V 9 0x9123d0b140a5a095a060904130354020300)) (_C 4 0 (_V 9 0x541309123d0b140a5a095a06090413020300) (_V 8 0x33132411310f180e1e091e060d020100)))) 19 ⟨⟨⟨⟨bad,h0⟩,⟨h17,⟨h19,h2⟩⟩⟩,⟨⟨h20.1,h20.2⟩,⟨h21,⟨h23,h25⟩⟩⟩⟩,⟨⟨⟨h26,h27⟩,⟨h28,⟨h29,h32⟩⟩⟩,⟨⟨h4,h6⟩,⟨h8,⟨h9,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem uCVF (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g-> -g<=8*d))
  (ge:4<=g) (ve:v=1->e=1) (gr:g<=r) (far:2*g<=w+r\/2*g-i<=r) (fd:5*g<=4*r\/2*g<=w+r) (wf:w<=r+i\/w=2*g+a-r) (wc:w<=2*r+i) (db:-4<=d) (gp:32∣g) (pd:4∣d) (pt:4∣k-r+w) {cash:ℤ} (pos:0<=cash) (floor:8*k-4*w-34-31*i<=cash):
  0<=30*k+30*r-13*e-6*w-30*g+62*i-73*v+30*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0:0 <= i:=by clear*-ii;omega
 have h2:0 <= b:=by clear*-bn;omega
 have h4:0 <= 1-i-v:=by clear*-iv;omega
 have h6:0 <= 1-e:=by clear*-eu;omega
 have h8:0 <= k+i:=by clear*-k0;omega
 have h9:0 <= 2*k-w-4*v+3*i-b:=by clear*-so;omega
 have h16:0 <= g+8*d:=by clear*-dp ge;omega
 have h18:0 <= g-32:=by (first|lia|omega)
 have h20:0 <= r-g:=by (first|lia|omega)
 have h21:0 <= w+r-2*g\/0 <= r+i-2*g:=by (first|lia|omega)
 by_contra! bad65
 have bad:0 <= -1-((30)*k+(30)*r+(-13)*e+(-6)*w+(-30)*g+(62)*i+(-73)*v+(30)*d):=by clear*-bad65;omega
 obtain h21|h21:=h21
 ·linarith only[bad,h0,h16,h18,h2,h20,h21,h4,h6,h9]
 ·linarith only[bad,h0,h16,h18,h2,h21,h4,h6,h8,h9]
private theorem uCVG (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g-> -g<=8*d))
  (ge:4<=g) (ve:v=1-> e=1) (kn:k=r-w) (vr:v=1-> 2<=r) (lg:g-d<=r+i) (db:-4<=d) (gp:32∣g) (pd:4∣d) (pt:4∣k-r+w) {cash:ℤ} (pos:0<=cash) (floor:8*k-4*w-34-31*i<=cash):
  0<=30*k+30*r-13*e-6*w-30*g+62*i-73*v+30*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h2:0 <= b:=by clear*-bn;omega
 have h4:0 <= 1-i-v:=by clear*-iv;omega
 have h7:0 <= r:=by clear*-rn;omega
 have h8:0 <= k+i:=by clear*-k0;omega
 have h9:0 <= 2*k-w-4*v+3*i-b:=by clear*-so;omega
 have h19:0 <= -v\/0 <= e-1:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h22:0 <= r+i-g+d:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h23:0 <= d+r+2*i-g-e:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h24:0 <= r-3*v:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h34:0 <= d-g\/0 <= r-3:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h36:0 <= 3*k+3*i-r-4*v-b:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 by_contra! bad65
 have bad:0 <= -1-((30)*k+(30)*r+(-13)*e+(-6)*w+(-30)*g+(62)*i+(-73)*v+(30)*d):=by clear*-bad65;omega
 exact _go 12 (_B 4 (_B 2 (_B 1 (_L r) (_L d)) (_B 3 (_L g) (_L k))) (_B 6 (_B 5 (_L i) (_L v)) (_B 7 (_L e) (_B 8 (_L w) (_L b))))) (_B 6 (_B 3 (_B 1 (_L zLF) (_B 2 (_L zIo) (_L (_p _v8)))) (_B 4 (_L zLv) (_B 5 (_L zwY) (_L (_p (_s _v0 (_m 3 _v5))))))) (_B 9 (_B 7 (_L (_al (_p (_s _v1 _v2)) (_p (_s _v0 (_n 3))))) (_B 8 (_L qlF) (_L wrP))) (_B 10 (_L (_p _v0)) (_B 11 (_L zpg) (_L wrA))))) (_J 6 (_V 8 0x120b360a020933063105270412020300) (_J 1 (_V 9 0x60b1108060706060d0411030c0208010100) (_V 9 0x60b190806070606150409030c0208010100))) 12 ⟨⟨⟨bad,⟨h19,h2⟩⟩,⟨h22,⟨h23,h24⟩⟩⟩,⟨⟨h34,⟨h36,h4⟩⟩,⟨h7,⟨h8,h9⟩⟩⟩⟩ (by decide +kernel)
private theorem uCVH (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g-> -g<=8*d))
  (ge:4<=g) (ve:v=1->e=1) (wm:w=2*g+a-r) (wv:w<=2*r+i-4*v) (va:v=1->a=1) (wp:5*w<=4*g+4*r-2*e+5*i+2)
  (bl:24*d < -g-> (8*d = -g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w)))\/
   (16*d = -g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w)))\/
   (d = -2/\g<=40/\(k-r+w)%4=2)) (db:-4<=d) (gp:32∣g) (pd:4∣d) (pt:4∣k-r+w) {cash:ℤ} (pos:0<=cash) (floor:8*k-4*w-34-31*i<=cash):
  0<=30*k+30*r-13*e-6*w-30*g+62*i-73*v+30*d:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h0:0 <= i:=by clear*-ii;omega
 have h2:0 <= b:=by clear*-bn;omega
 have h3:0 <= v:=by clear*-vn;omega
 have h4:0 <= 1-i-v:=by clear*-iv;omega
 have h6:0 <= 1-e:=by clear*-eu;omega
 have h9:0 <= 2*k-w-4*v+3*i-b:=by clear*-so;omega
 have h10:0 <= a:=by clear*-an;omega
 have h11:0 <= r-e-2*((r-e)/2)/\0 <= -(r-e-2*((r-e)/2)):=by clear*-er;omega
 have h14:0 <= d-4*(d/4)/\0 <= -(d-4*(d/4)):=by clear*-pd;omega
 have h16:0 <= g+8*d:=by clear*-dp ge;omega
 have h17:0 <= d+4:=by (first|lia|omega)
 have h18:0 <= g-32:=by (first|lia|omega)
 have h20:0 <= w-2*g-a+r/\0 <= -(w-2*g-a+r):=by (first|lia|omega)
 have h21:0 <= 2*r+i-4*v-w:=by (first|lia|omega)
 have h22:0 <= 4*g+4*r-2*e+5*i+2-5*w:=by (first|lia|omega)
 have h23:0 <= -v\/0 <= a-1/\0 <= 1-a:=by (first|lia|omega)
 have h25:0 <= g+24*d\/0 <= 8*d+g/\0 <= -8*d-g/\0 <= g-3*(g/3)-1\/0 <= 16*d+g/\0 <= -16*d-g/\0 <= g-3*(g/3)-1:=by clear*-bl pd;omega
 have h26:0 <= g+24*d\/0 <= 8*d+g-1\/0 <= -8*d-g-1\/0 <= 9*g-8*(k-r+w)\/0 <= 8*(k-r+w)-11*g:=by clear*-bl pd;omega
 have h31:0 <= 3*r-2*g-a+2*i-3*v-1\/0 <= 3*(g/3)-g:=by
  by_cases cap:0 <= 3*r-2*g-a+2*i-3*v-1
  ·exact Or.inl cap
  have ie:i=0/\v=0/\w=2*r:=by clear*-cap wm wv ii vn;omega
  have small:a+e<=1:=by clear*-wp wm ie;omega
  have par:3*(r-e)=2*g+a-3*e:=by clear*-wm ie;omega
  have eq:a=e:=by clear*-er par small an en;omega
  have ze:a=0/\e=0:=by clear*-eq small an en;omega
  right
  clear*-ze wm ie
  (first|lia|omega)
 by_contra! bad65
 have bad:0 <= -1-((30)*k+(30)*r+(-13)*e+(-6)*w+(-30)*g+(62)*i+(-73)*v+(30)*d):=by clear*-bad65;omega
 exact _go 16 (_B 7 (_B 3 (_B 1 (_L r) (_B 2 (_L d) (_L g))) (_B 5 (_B 4 (_L k) (_L i)) (_B 6 (_L v) (_L e)))) (_B 11 (_B 9 (_B 8 (_L w) (_L b)) (_B 10 (_L ((r-e)/2)) (_L a))) (_B 13 (_B 12 (_L (g/3)) (_L (0:ℤ))) (_B 14 (_L (0:ℤ)) (_L (d/4)))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L zLF) (_B 2 (_L (_p _v4)) (_L (_p _v10)))) (_B 5 (_B 4 (_L zii) (_L zix)) (_B 6 (_L (_p (_s _v1 (_m 4 _v14)))) (_L (_p (_g (_s _v1 (_m 4 _v14)))))))) (_B 10 (_B 8 (_L zya) (_B 9 (_L (_p (_a _v1 (_n 4)))) (_L (_p (_s _v2 (_n 32)))))) (_B 12 (_B 11 (_L (_p _v8)) (_L zyv)) (_B 13 (_L zwp) (_L zvV))))) (_B 21 (_B 17 (_B 15 (_L zm0) (_B 16 (_L zwK) (_L zmq))) (_B 19 (_B 18 (_L zmM) (_L (_p _v5))) (_B 20 (_L znJ) (_L wrP)))) (_B 24 (_B 22 (_L wtk) (_B 23 (_L wrA) (_L _0))) (_B 26 (_B 25 (_L _0) (_L _0)) (_B 27 (_L _0) (_L _0)))))) (_J 16 (_V 11 0x3c162a150510050e0d0d4a0b3c0a03094a021e010400) (_J 16 (_J 19 (_J 17 (_V 3 0x11103170209) (_J 17 (_Z 23 17) (_J 17 (_Z 7 17) (_J 17 (_C 6 0 (_V 10 0x41029901800a593048544406c028b01800a292c1c06c028258011400) (_C 9 11 (_V 11 0x281a041614150c141c1201110c0b040a0f0914040c02) (_J 15 (_V 12 0x2a1a08190f160c170d0f090b0f0a7e081503090211010100) (_V 10 0x60029601040a553048544406c028f01b00a2c060028a4b0758011400)))) (_C 3 21 (_V 9 0x36064205006402923911340ef40d95091e070800) (_C 9 10 (_V 11 0x701a2819a015f813a0121911f80c05091e0738040800) (_J 15 (_V 11 0x1b06a8c4c7844285d7c3c643a8c30050028836032d010800) (_V 11 0x1380a68053029378122d114117641b01b00a300dc02889c0350010c00)))))))) (_Z 24 19)) (_J 19 (_C 14 (-1) (_V 12 0x8190f160d15071308120210090b0f0a0206100203010100) (_V 4 0x4019011701091005)) (_Z 24 19)))) 23 ⟨⟨⟨⟨bad,⟨h0,h10⟩⟩,⟨⟨h11.1,h11.2⟩,⟨h14.1,h14.2⟩⟩⟩,⟨⟨h16,⟨h17,h18⟩⟩,⟨⟨h2,h20.1⟩,⟨h20.2,h21⟩⟩⟩⟩,⟨⟨⟨h22,⟨h23,h25⟩⟩,⟨⟨h26,h3⟩,⟨h31,h4⟩⟩⟩,⟨⟨h6,⟨h9,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uCG5 (node:g=0-> (i=1\/v=1)-> e=0) (sharp:g=0-> r=1-> w=1-> k<=1) (ft:Frame j l i b v k r e w g a z u n D) (hj:4<=j) (hl:1<=l) (lj:l+3<=j) (h:2<=l) (mid:l=2) {cash:ℤ} (pos:0<=cash) (floor:8*k-4*w-34-31*i<=cash):
  0<=30*k+30*r-13*e-6*w-30*g+62*i-73*v+30*((2:ℤ)^l*D):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have dv16:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have dv8:g%8=0:=by (first|lia|omega)
 have dv16:=Int.dvd_iff_emod_eq_zero.mp dv16
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by (first|lia|omega))) zd
 have de:=upM j l g (2^l) u D z (k-r+w) (.inl lj) rfl gd zd (by linarith only[ord]) lo
 have dp:=de.2 h
 have par:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have te:(k-r+w)%2=0:=by
  have he:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm:(2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left he _
  (first|lia|omega)
 have gp:32∣g:=dvd_trans (show (2:ℤ)^5∣2^j from pow_dvd_pow _ (by (first|lia|omega))) gd
 have zp:32∣z:=dvd_trans (show (2:ℤ)^5∣2^j from pow_dvd_pow _ (by (first|lia|omega))) zd
 have pd:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ (by (first|lia|omega))) _
 have pt:4∣k-r+w:=by
  have hu:4∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ (by (first|lia|omega))) _
  rw[ord] at hu
  (first|lia|omega)
 have db:-4<=(2:ℤ)^l*D:=by rw[mid];norm_num;(first|lia|omega)
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·exact uCVE st an dv16 te par dp g0 wi zero z3 zl (node g0) (sharp g0) db gp pd pt pos floor
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·exact uCVF st an dv16 te par dp ge ve gr far fd wf wc db gp pd pt pos floor
 ·exact uCVG st an dv16 te par dp ge ve kn vr lg db gp pd pt pos floor
 have bl:24*((2:ℤ)^l*D) < -g-> (8*((2:ℤ)^l*D) = -g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w)))\/
   (16*((2:ℤ)^l*D) = -g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w)))\/
   (((2:ℤ)^l*D) = -2/\g<=40/\(k-r+w)%4=2):=by
  intro bad
  have hb:=upK j l g (2^l) u D (by (first|lia|omega)) (.inl lj) rfl gd (by (first|lia|omega)) lo bad
  rw[zz,zero_add] at ord
  rw[ord] at hb
  rcases hb with h|h|⟨h1,hg,h2⟩
  ·exact Or.inl h
  ·exact Or.inr (Or.inl h)
  ·exact Or.inr (Or.inr ⟨h1,by (first|lia|omega),h2⟩)
 exact uCVH st an dv16 te par dp ge ve wm wv va wp bl db gp pd pt pos floor
end ProximityPrize.SubmissionBinaryLower.T60
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 1800000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ} {j l:ℕ}
private theorem uCVM (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g-> -g<=8*d))
  (g0:g=0) (wi:w<=r+i) (zero:w<0-> -w<=k) (z3:v=1-> 2<=r/\w<=0/\(w<0-> 1-w<=k)) (zl: -(k-r+w)<=d\/k-r+w<=d) (node:(i=1\/v=1)-> e=0) (sharp:r=1-> w=1-> k<=1) (db:-8<=d) (gp:64∣g) (pd:8∣d) (pt:8∣k-r+w) {cash:ℤ} (pos:0<=cash) (floor:8*k-4*w-34-31*i<=cash):
  0<=135*k+150*r-75*e-21*w-150*g+276*i-350*v+150*d+4*cash:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have ne:i≠1/\v≠1\/e=0:=by by_cases h:i=1\/v=1;exact Or.inr (node h);push Not at h;exact Or.inl h
 have h0:0 <= i:=by clear*-ii;omega
 have h2:0 <= b:=by clear*-bn;omega
 have h3:0 <= v:=by clear*-vn;omega
 have h4:0 <= 1-i-v:=by clear*-iv;omega
 have h5:0 <= e:=by clear*-en;omega
 have h6:0 <= 1-e:=by clear*-eu;omega
 have h8:0 <= k+i:=by clear*-k0;omega
 have h9:0 <= 2*k-w-4*v+3*i-b:=by clear*-so;omega
 have h11:0 <= r-e-2*((r-e)/2)/\0 <= -(r-e-2*((r-e)/2)):=by clear*-er;omega
 have h15:0 <= k-r+w-8*((k-r+w)/8)/\0 <= -(k-r+w-8*((k-r+w)/8)):=by clear*-pt;omega
 have h16:0 <= d+8:=by clear*-db;omega
 have h17:0 <= -i\/0 <= -e:=by clear*-ne ii iv vn;omega
 have h19:0 <= -v\/0 <= -e:=by clear*-ne ii iv vn;omega
 have h20:0 <= g/\0 <= -(g):=by clear*-g0;omega
 have h21:0 <= r+i-w:=by clear*-wi;omega
 have h23:0 <= -v\/0 <= r-2/\0 <= -w:=by clear*-vn ii iv z3;omega
 have h25:0 <= d+k-r+w\/0 <= d-k+r-w:=by clear*-zl;omega
 have h26:0 <= w+2*k+3*i-e:=by clear*-ii te er eu zero k0;omega
 have h27:0 <= w+2*k+3*i-3*v:=by clear*-ii vn iv z3 zero k0 so bn;omega
 have h28:0 <= r-e:=by clear*-er eu en rn;omega
 have h29:0 <= r-2*v:=by clear*-iv ii vn z3 rn;omega
 have h31:0 <= k+w+i:=by clear*-ii k0 zero;omega
 have h34:0 <= cash:=by clear*-pos floor;omega
 have h35:0 <= cash-8*k+4*w+34+31*i:=by clear*-pos floor;omega
 by_contra! bad65
 have bad:0 <= -1-((135)*k+(150)*r+(-75)*e+(-21)*w+(-150)*g+(276)*i+(-350)*v+(150)*d+(4)*cash):=by clear*-bad65;omega
 exact _go 17 (_B 8 (_B 4 (_B 2 (_B 1 (_L r) (_L d)) (_B 3 (_L g) (_L k))) (_B 6 (_B 5 (_L i) (_L v)) (_B 7 (_L e) (_L w)))) (_B 12 (_B 10 (_B 9 (_L b) (_L ((r-e)/2))) (_B 11 (_L (0:ℤ)) (_L (0:ℤ)))) (_B 14 (_B 13 (_L cash) (_L (0:ℤ))) (_B 15 (_L (0:ℤ)) (_L ((k-r+w)/8)))))) (_B 15 (_B 7 (_B 3 (_B 1 (_L (_p (_s (_n (-1)) (_a (_a (_a (_a (_a (_a (_a (_a (_m 135 _v3) (_m 150 _v0)) (_m (-75) _v6)) (_m (-21) _v7)) (_m (-150) _v2)) (_m 276 _v4)) (_m (-350) _v5)) (_m 150 _v1)) (_m 4 _v12))))) (_B 2 (_L (_p _v4)) (_L zii))) (_B 5 (_B 4 (_L zix) (_L (_p (_s (_a (_s _v3 _v0) _v7) (_m 8 _v15))))) (_B 6 (_L (_p (_g (_s (_a (_s _v3 _v0) _v7) (_m 8 _v15))))) (_L (_p (_a _v1 (_n 8))))))) (_B 11 (_B 9 (_B 8 (_L zxF) (_L zwQ)) (_B 10 (_L (_p _v8)) (_L (_p _v2)))) (_B 13 (_B 12 (_L (_p (_g _v2))) (_L zyD)) (_B 14 (_L zvM) (_L zyd))))) (_B 23 (_B 19 (_B 17 (_B 16 (_L zvS) (_L zxd)) (_B 18 (_L (_p (_s _v0 _v6))) (_L zwg))) (_B 21 (_B 20 (_L (_p _v5)) (_L (_p (_a (_a _v3 _v7) _v4)))) (_B 22 (_L (_p _v12)) (_L (_p (_a (_a (_a (_s _v12 (_m 8 _v3)) (_m 4 _v7)) (_n 34)) (_m 31 _v4))))))) (_B 27 (_B 25 (_B 24 (_L wrP) (_L (_p _v6))) (_B 26 (_L wtk) (_L zpg))) (_B 29 (_B 28 (_L wrA) (_L _0)) (_B 30 (_L _0) (_L _0)))))) (_J 14 (_J 13 (_C 3 7 (_C 4 0 (_C 15 0 (_V 11 0x781e041536124b11960ef20d9c0c960b0f0578010100) (_V 5 0x81e011d011c010c0104)) (_V 10 0x781d041536124b11870ef20d9c0c960b0f060100)) (_V 10 0xd070105898492c45cc38044828d980c960b23060100)) (_V 10 0x9602990f16111505780a4812c028e05940a700fa028d04b00a2c1b3c2810800)) (_J 7 (_J 8 (_V 10 0x6c6c4057cc4004b028f02580a38096028b1b0902330a2009782870400) (_V 10 0x511b3015050c0a40054428f07080a381c2028b510902330a201c682870c00)) (_C 4 0 (_V 10 0x71a0a71446cc054143029001510a3c1c2028e07080a2d442408cc2870c00) (_C 15 (-1) (_C 9 3 (_V 8 0x21e081d011701140113010701050103) (_V 12 0x4b029e01820a70546d74692c6004282970415960b1509960696020100)) (_V 12 0x362029d01680a70b86c052829a0c1501b10a48070828e01c20a2cb827841c06c42840300))))) 28 ⟨⟨⟨⟨bad,⟨h0,h11.1⟩⟩,⟨⟨h11.2,h15.1⟩,⟨h15.2,h16⟩⟩⟩,⟨⟨⟨h17,h19⟩,⟨h2,h20.1⟩⟩,⟨⟨h20.2,h21⟩,⟨h23,h25⟩⟩⟩⟩,⟨⟨⟨⟨h26,h27⟩,⟨h28,h29⟩⟩,⟨⟨h3,h31⟩,⟨h34,h35⟩⟩⟩,⟨⟨⟨h4,h5⟩,⟨h6,h8⟩⟩,⟨⟨h9,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem uCVN (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g-> -g<=8*d))
  (ge:4<=g) (ve:v=1->e=1) (gr:g<=r) (far:2*g<=w+r\/2*g-i<=r) (fd:5*g<=4*r\/2*g<=w+r) (wf:w<=r+i\/w=2*g+a-r) (wc:w<=2*r+i) (db:-8<=d) (gp:64∣g) (pd:8∣d) (pt:8∣k-r+w) {cash:ℤ} (pos:0<=cash) (floor:8*k-4*w-34-31*i<=cash):
  0<=135*k+150*r-75*e-21*w-150*g+276*i-350*v+150*d+4*cash:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h2:0 <= b:=by clear*-bn;omega
 have h4:0 <= 1-i-v:=by clear*-iv;omega
 have h6:0 <= 1-e:=by clear*-eu;omega
 have h8:0 <= k+i:=by clear*-k0;omega
 have h9:0 <= 2*k-w-4*v+3*i-b:=by clear*-so;omega
 have h16:0 <= g+8*d:=by clear*-dp ge;omega
 have h18:0 <= g-64:=by (first|lia|omega)
 have h20:0 <= r-g:=by (first|lia|omega)
 have h21:0 <= w+r-2*g\/0 <= r+i-2*g:=by (first|lia|omega)
 have h25:0 <= cash:=by clear*-pos floor;omega
 have h26:0 <= cash-8*k+4*w+34+31*i:=by clear*-pos floor;omega
 by_contra! bad65
 have bad:0 <= -1-((135)*k+(150)*r+(-75)*e+(-21)*w+(-150)*g+(276)*i+(-350)*v+(150)*d+(4)*cash):=by clear*-bad65;omega
 obtain h21|h21:=h21
 ·linarith only[bad,h16,h18,h2,h20,h21,h25,h26,h4,h6,h9]
 ·linarith only[bad,h16,h18,h2,h21,h25,h26,h4,h6,h8,h9]
private theorem uCVO (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g-> -g<=8*d))
  (ge:4<=g) (ve:v=1-> e=1) (kn:k=r-w) (vr:v=1-> 2<=r) (lg:g-d<=r+i) (db:-8<=d) (gp:64∣g) (pd:8∣d) (pt:8∣k-r+w) {cash:ℤ} (pos:0<=cash) (floor:8*k-4*w-34-31*i<=cash):
  0<=135*k+150*r-75*e-21*w-150*g+276*i-350*v+150*d+4*cash:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h2:0 <= b:=by clear*-bn;omega
 have h4:0 <= 1-i-v:=by clear*-iv;omega
 have h6:0 <= 1-e:=by clear*-eu;omega
 have h7:0 <= r:=by clear*-rn;omega
 have h8:0 <= k+i:=by clear*-k0;omega
 have h9:0 <= 2*k-w-4*v+3*i-b:=by clear*-so;omega
 have h22:0 <= r+i-g+d:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h23:0 <= d+r+2*i-g-e:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h25:0 <= k+i-3*v:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h30:0 <= r-1\/0 <= -e:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h34:0 <= d-g\/0 <= r-7:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h36:0 <= 3*k+3*i-r-4*v-b:=by clear*-ii bn vn iv en eu er rn k0 so lg kn vr gp pd ve;omega
 have h37:0 <= cash:=by clear*-pos floor;omega
 by_contra! bad65
 have bad:0 <= -1-((135)*k+(150)*r+(-75)*e+(-21)*w+(-150)*g+(276)*i+(-350)*v+(150)*d+(4)*cash):=by clear*-bad65;omega
 obtain h34|h34:=h34
 ·obtain h30|h30:=h30
  ·linarith only[bad,h2,h23,h25,h30,h34,h36,h37,h6,h9]
  ·linarith only[bad,h2,h23,h25,h30,h34,h37,h7,h8,h9]
 ·first | linarith | (first|lia|omega)
private theorem uCVP (st:Site i b v k r e w) (an:0<=a) (dv16:g%16=0)
  (te:(k-r+w)%2=0)  (par:4∣d) (dp:32∣g/\(k-r+w)%4=0/\(0<g-> -g<=8*d))
  (ge:4<=g) (ve:v=1->e=1) (wm:w=2*g+a-r) (wv:w<=2*r+i-4*v) (va:v=1->a=1) (wp:5*w<=4*g+4*r-2*e+5*i+2)
  (bl:24*d < -g-> (8*d = -g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w)))\/
   (16*d = -g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w)))\/
   (d = -2/\g<=40/\(k-r+w)%4=2)) (db:-8<=d) (gp:64∣g) (pd:8∣d) (pt:8∣k-r+w) {cash:ℤ} (pos:0<=cash) (floor:8*k-4*w-34-31*i<=cash):
  0<=135*k+150*r-75*e-21*w-150*g+276*i-350*v+150*d+4*cash:=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have h2:0 <= b:=by clear*-bn;omega
 have h3:0 <= v:=by clear*-vn;omega
 have h4:0 <= 1-i-v:=by clear*-iv;omega
 have h5:0 <= e:=by clear*-en;omega
 have h6:0 <= 1-e:=by clear*-eu;omega
 have h9:0 <= 2*k-w-4*v+3*i-b:=by clear*-so;omega
 have h10:0 <= a:=by clear*-an;omega
 have h11:0 <= r-e-2*((r-e)/2)/\0 <= -(r-e-2*((r-e)/2)):=by clear*-er;omega
 have h16:0 <= g+8*d:=by clear*-dp ge;omega
 have h17:0 <= d+8:=by (first|lia|omega)
 have h18:0 <= g-64:=by (first|lia|omega)
 have h20:0 <= w-2*g-a+r/\0 <= -(w-2*g-a+r):=by (first|lia|omega)
 have h21:0 <= 2*r+i-4*v-w:=by (first|lia|omega)
 have h22:0 <= 4*g+4*r-2*e+5*i+2-5*w:=by (first|lia|omega)
 have h25:0 <= g+24*d\/0 <= 8*d+g/\0 <= -8*d-g/\0 <= g-3*(g/3)-1\/0 <= 16*d+g/\0 <= -16*d-g/\0 <= g-3*(g/3)-1:=by clear*-bl pd;omega
 have h26:0 <= g+24*d\/0 <= 8*d+g-1\/0 <= -8*d-g-1\/0 <= 9*g-8*(k-r+w)\/0 <= 8*(k-r+w)-11*g:=by clear*-bl pd;omega
 have h31:0 <= 3*r-2*g-a+2*i-3*v-1\/0 <= 3*(g/3)-g:=by
  by_cases cap:0 <= 3*r-2*g-a+2*i-3*v-1
  ·exact Or.inl cap
  have ie:i=0/\v=0/\w=2*r:=by clear*-cap wm wv ii vn;omega
  have small:a+e<=1:=by clear*-wp wm ie;omega
  have par:3*(r-e)=2*g+a-3*e:=by clear*-wm ie;omega
  have eq:a=e:=by clear*-er par small an en;omega
  have ze:a=0/\e=0:=by clear*-eq small an en;omega
  right
  clear*-ze wm ie
  (first|lia|omega)
 have h34:0 <= cash:=by clear*-pos floor;omega
 by_contra! bad65
 have bad:0 <= -1-((135)*k+(150)*r+(-75)*e+(-21)*w+(-150)*g+(276)*i+(-350)*v+(150)*d+(4)*cash):=by clear*-bad65;omega
 obtain h25|h25|h25:=h25
 ·first | linarith | (first|lia|omega)
 ·obtain h31|h31:=h31
  ·obtain h26|h26|h26|h26|h26:=h26
   ·linarith only[h18,h25,h26]
   ·linarith only[h25,h26]
   ·linarith only[h16,h26]
   ·first | linarith | (first|lia|omega)
   ·obtain hh4|hh4:=lt_or_ge r 43
    ·linarith only[h10,h18,h20,h21,h3,h4,hh4]
    ·obtain hh5|hh5:=lt_or_ge k 46
     ·obtain hh6|hh6:=lt_or_ge i 1
      ·linarith only[bad,h16,h18,h20,h22,h26,h3,h31,h34,hh5,hh6]
      ·obtain hh7|hh7:=lt_or_ge ((r-e)/2) 22
       ·obtain hh8|hh8:=lt_or_ge k 45
        ·linarith only[bad,h11,h16,h18,h22,h26,h34,h4,hh4,hh7,hh8]
        ·linarith only[bad,h17,h22,h25,h34,h4,h6,hh4,hh6,hh8]
       ·linarith only[bad,h11,h17,h22,h25,h26,h34,h4,h5,hh6,hh7]
     ·first | linarith | (first|lia|omega)
  ·linarith only[h25,h31]
 ·first | linarith | (first|lia|omega)
theorem uCG6 (node:g=0-> (i=1\/v=1)-> e=0) (sharp:g=0-> r=1-> w=1-> k<=1) (ft:Frame j l i b v k r e w g a z u n D) (hj:4<=j) (hl:1<=l) (lj:l+3<=j) (h:2<=l) (mid:l=3) {cash:ℤ} (pos:0<=cash) (floor:8*k-4*w-34-31*i<=cash):
  0<=135*k+150*r-75*e-21*w-150*g+276*i-350*v+150*((2:ℤ)^l*D)+4*cash:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have dv16:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have dv8:g%8=0:=by (first|lia|omega)
 have dv16:=Int.dvd_iff_emod_eq_zero.mp dv16
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by (first|lia|omega))) zd
 have de:=upM j l g (2^l) u D z (k-r+w) (.inl lj) rfl gd zd (by linarith only[ord]) lo
 have dp:=de.2 h
 have par:4∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^2∣2^l from pow_dvd_pow _ h) _
 have te:(k-r+w)%2=0:=by
  have he:(2:ℤ)∣2^l:=by simpa using pow_dvd_pow (2:ℤ) hl
  have hm:(2:ℤ)∣2^l*u:=dvd_mul_of_dvd_left he _
  (first|lia|omega)
 have gp:64∣g:=dvd_trans (show (2:ℤ)^6∣2^j from pow_dvd_pow _ (by (first|lia|omega))) gd
 have zp:64∣z:=dvd_trans (show (2:ℤ)^6∣2^j from pow_dvd_pow _ (by (first|lia|omega))) zd
 have pd:8∣(2:ℤ)^l*D:=dvd_mul_of_dvd_left (show (2:ℤ)^3∣2^l from pow_dvd_pow _ (by (first|lia|omega))) _
 have pt:8∣k-r+w:=by
  have hu:8∣(2:ℤ)^l*u:=dvd_mul_of_dvd_left (show (2:ℤ)^3∣2^l from pow_dvd_pow _ (by (first|lia|omega))) _
  rw[ord] at hu
  (first|lia|omega)
 have db:-8<=(2:ℤ)^l*D:=by rw[mid];norm_num;(first|lia|omega)
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·exact uCVM st an dv16 te par dp g0 wi zero z3 zl (node g0) (sharp g0) db gp pd pt pos floor
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·exact uCVN st an dv16 te par dp ge ve gr far fd wf wc db gp pd pt pos floor
 ·exact uCVO st an dv16 te par dp ge ve kn vr lg db gp pd pt pos floor
 have bl:24*((2:ℤ)^l*D) < -g-> (8*((2:ℤ)^l*D) = -g/\g%3≠0/\(8*(k-r+w)<=9*g\/11*g<=8*(k-r+w)))\/
   (16*((2:ℤ)^l*D) = -g/\g%3≠0/\(16*(k-r+w)<=21*g\/23*g<=16*(k-r+w)))\/
   (((2:ℤ)^l*D) = -2/\g<=40/\(k-r+w)%4=2):=by
  intro bad
  have hb:=upK j l g (2^l) u D (by (first|lia|omega)) (.inl lj) rfl gd (by (first|lia|omega)) lo bad
  rw[zz,zero_add] at ord
  rw[ord] at hb
  rcases hb with h|h|⟨h1,hg,h2⟩
  ·exact Or.inl h
  ·exact Or.inr (Or.inl h)
  ·exact Or.inr (Or.inr ⟨h1,by (first|lia|omega),h2⟩)
 exact uCVP st an dv16 te par dp ge ve wm wv va wp bl db gp pd pt pos floor
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTLongShort69
end
