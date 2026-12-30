import ProximityPrize.SubmissionBinaryLower.IntSum73
import ProximityPrize.SubmissionBinaryLower.F3Parity73
import ProximityPrize.SubmissionBinaryLower.F3Contact73
import ProximityPrize.SubmissionBinaryLower.Mid72
set_option Elab.async false
set_option linter.all false
private def _x0 (a s d:Nat):Nat:=Nat.xor a (Nat.shiftLeft d s)
private def _xL (a k s d:Nat):Nat:=Nat.xor (Nat.shiftLeft a k) (Nat.shiftLeft d s)
private def _h0:=0x2a848621b4b46a1219d5cd301c9ce151eec1b770815cd33a1fc462c2a121bc57e308bb1bd
private def _h1:=0x1a746d87f18c1f3cefedc6fedc12a1f12a1c6746c57f6c5c9ccc9a90d7f6dd2fa543cb738054f
private def _h2:=0x333fa2cea5fa1f3fe7abc0f9f03939c8ea5f1d30a40cfcfe
private def _h3:=0x202a799c4b109d4be03a97df5a179d7fd48ce93a97c0da88874c291b943f7
private def _h4:=0x1a746f0fe3307cf77f6e6fedc254380ce950ed7f6cb939b26a46bfb6db9c1d1f4a8704be746c1b7
private def _h5:=0x990fddaa107cd19b09dfd05c0fe6c277e3613bf0118204733c7b613bf91e21f88f10fc806f7e0231467b6053
private def _h6:=0x428b53f01f8e1082edf0a09df0209df00b53f3904ef02aeb71904ef0d5d6f399fc462e416a7f2ba17bb
private def _h7:=0xc35c3d23161da187cfe1f52fe0f52fe8e98520f273e3e98521aad02e67f5b1869bbb4c5b87a76
private def _h8:=0x65734ed2f774c07cf9bbe9725a86f8b50dc55cd398e4e7369852e97ddf4b98ea5f9c35d203fddf4b844f
private def _h9:=0x130c3f76a8483e6881b09dfb155b9f84927bf84927bfbdb09dfba7fc0479b8c24c0fc924f7f0abefbf075f
private def _ha:=0x260c3f76a8241f34406c277e62ab73f04927bf82493dfcf6c277e1c24c0f737fc0479bcc927bf82afbeffa
private def _hb:=0x2610fddaa041f345c927bf8124f7f3aff87ce8c201bdf8c1703f9bfde5e2d84efebf3b7f81ef
section ProofsF3PayNo73
set_option maxHeartbeats 18500000
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
open ProximityPrize.SubmissionBinaryLower.ugQ
private abbrev WD:=Proof.step
private abbrev WS:=Proof.sum
private abbrev JA:=(WD 22 (nI 0xc19c1682c) (nN 0x7d602b))
private abbrev JB:=(jI 2233741 _h0)
private abbrev JC:=(jI 2769550 0x7911392c205ae6843c8eb0c13e843c8c843c8c03e28cf682d8f3803c519ed3bfc21e4724d2463939fe566c9e077)
private abbrev JD:=(jI 2098191 _h1)
private abbrev JE:=(jI 2233741 _h0)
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
 (q0:0 ≤ i)
 (q2:0 ≤ b)
 (q4:0 ≤ 1-i-v)
 (q6:0 ≤ 1-e)
 (q7:0 ≤ r)
 (q8:0 ≤ k+i)
 (q9:0 ≤ 2*k-w-4*v+3*i-b)
 (q10:0 ≤ a)
 (q19:u ≤ z+k-r+w∧z+k-r+w ≤ u)
 (q20:0 ≤ D+remU)
 (q22:0 ≤ 1-remU)
 (q24:0 ≤ 8-remG)
 (q26:g ≤ 0∧0 ≤ g)
 (q27:0 ≤ r+i-w)
 (q28:0 ≤ w∨0 ≤ k+w)
 (q29:0 ≤ -v∨0 ≤ r-2)
 (q31:0 ≤ -v∨0 ≤ w∨0 ≤ k+w-1)
 (q32:0 ≤ D+k-r+w∨0 ≤ D-k+r-w)
 (q33:0 ≤ D+u-z-a-2*g+w+r+e+1)
 (q34:0 ≤ -1-(92000*i-108053*v+30000*k+59300*r-29300*e-3400*w-55225*g+30000*D+2000*(g-remG)))
 (extra35:0 ≤ (-2)-(r-e)∨0 ≤ (r-e)-(0))
 (extra36:0 ≤ (0)-(remG)∨0 ≤ (remG)-(8))
 (extra37:0 ≤ (-16)-(g-remG)∨0 ≤ (g-remG)-(0))
 (extra38:0 ≤ (0)-(r-e)∨0 ≤ (r-e)-(2)):False:=by
 exact ugQ.sumFalse
  (jYH i b v k r e w g a z u n D m t xx0 yn remG remU)
  jNI
  (WD 20 (nN 0x3dd029) (WD 15 (WD 17 (WD 21 (jI 2233737 0x2a09de067f44e67e78dc9cf3d5f03e7c0727388ea5f0e9852f) (WD 22 (nI 0xc19c1682c) (nN 0x7d602b))) (WD 14 (WD 21 (jI 2233481 _h2) JA) (WD 21 (jI 2233481 (_x0 _h2 129 0x341401303)) JA))) (WD 16 (jI 2101902 0x121f805eaea203e7c630f8c61f0487e090fc3187d09274c61e6963cf7fbfe939e8e03f) (WD 16 (WD 17 (jI 2499212 0x801b4df7500bb7c209df08277e104ef8abadc5d0bd0413bcb2e2d3dd85a9fac462e03f) (jI 2368140 0x180379fd1c07cfe0baab05d55cd30a67273eb4c290ab409eed77699742f489c9603f)) (WD 23 (nI 0x82ec0681e) (jI 2560908 0x1326fba80bb7857e3c2bf1e4827735d0bd082770b2e2d3d1eaeb6c5a9f0afc7807f))))))
  ⟨⟨⟨⟨q0,⟨q2,q4⟩⟩,⟨q6,⟨q7,q8⟩⟩⟩,⟨⟨q9,⟨q10,q19⟩⟩,⟨q20,⟨q22,q24⟩⟩⟩⟩,⟨⟨⟨q26,⟨q27,q28⟩⟩,⟨q29,⟨q31,q32⟩⟩⟩,⟨⟨q33,⟨q34,extra35⟩⟩,⟨extra36,⟨extra37,extra38⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 125000000 in
private theorem uDxs {i b v k r e w g a z u n D m t xx0 yn remG remU:ℤ}
 (q0:0 ≤ i)
 (q2:0 ≤ b)
 (q4:0 ≤ 1-i-v)
 (q6:0 ≤ 1-e)
 (q9:0 ≤ 2*k-w-4*v+3*i-b)
 (q10:0 ≤ a)
 (q19:u ≤ z+k-r+w∧z+k-r+w ≤ u)
 (q20:0 ≤ D+remU)
 (q22:0 ≤ 1-remU)
 (q24:0 ≤ 8-remG)
 (q26:0 ≤ g-8)
 (q29:0 ≤ r-g)
 (q30:0 ≤ w+r-2*g∨0 ≤ r+i-2*g)
 (q35:0 ≤ D+u-z-a-2*g+w+r+e+1)
 (q36:0 ≤ -1-(92000*i-108053*v+30000*k+59300*r-29300*e-3400*w-55225*g+30000*D+2000*(g-remG))):False:=by
 exact ugQ.sumFalse
  (jYH i b v k r e w g a z u n D m t xx0 yn remG remU)
  jNJ
  (WD 12 (jI 2290316 0x974a7228500f9e3a978ea5e9d4b8e4e6177691d4b8b9a64f9eb53c033) (jI 2285966 0x121f002c8e7a1f3c3187c630f921f121f31871092737fd2c61c658c4f9dcf47019))
  ⟨⟨⟨q0,⟨q2,q4⟩⟩,⟨⟨q6,q9⟩,⟨q10,q19⟩⟩⟩,⟨⟨⟨q20,q22⟩,⟨q24,q26⟩⟩,⟨⟨q29,q30⟩,⟨q35,q36⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 125000000 in
private theorem uDxt {i b v k r e w g a z u n D m t xx0 yn remG remU:ℤ}
 (q0:0 ≤ i)
 (q1:0 ≤ i-b)
 (q2:0 ≤ b)
 (q3:0 ≤ v)
 (q4:0 ≤ 1-i-v)
 (q6:0 ≤ 1-e)
 (q7:0 ≤ r)
 (q9:0 ≤ 2*k-w-4*v+3*i-b)
 (q10:0 ≤ a)
 (q11:0 ≤ z)
 (q12:0 ≤ m+i)
 (q13:0 ≤ t+i)
 (q14:0 ≤ xx0)
 (q15:0 ≤ yn)
 (q16:0 ≤ 1-yn)
 (q17:r ≤ t+2*xx0∧t+2*xx0 ≤ r)
 (q18:a+m ≤ 2*t+yn∧2*t+yn ≤ a+m)
 (q19:u ≤ z+k-r+w∧z+k-r+w ≤ u)
 (q24:0 ≤ 8-remG)
 (q26:0 ≤ g-8)
 (q27:z ≤ 0∧0 ≤ z)
 (q29:k ≤ r-w∧r-w ≤ k)
 (q33:u ≤ 0∧0 ≤ u)
 (q34:0 ≤ -v∨0 ≤ r-2)
 (q35:0 ≤ D+u-z-a-2*g+w+r+e+1)
 (q36:0 ≤ -1-(92000*i-108053*v+30000*k+59300*r-29300*e-3400*w-55225*g+30000*D+2000*(g-remG)))
 (extra38:0 ≤ (0)-(r-e)∨0 ≤ (r-e)-(2))
 (extra39:0 ≤ (-2)-(m-w)∨0 ≤ (m-w)-(0))
 (extra40:0 ≤ (0)-(xx0)∨0 ≤ (xx0)-(1))
 (extra41:0 ≤ (-4)-(m-w)∨0 ≤ (m-w)-(-2))
 (extra42:0 ≤ (0)-(m)∨0 ≤ (m)-(1))
 (extra43:0 ≤ (-2)-(r-e)∨0 ≤ (r-e)-(0))
 (extra44:0 ≤ (0)-(t)∨0 ≤ (t)-(1))
 (extra45:0 ≤ (0)-(m-w)∨0 ≤ (m-w)-(2))
 (extra46:0 ≤ (0)-(w)∨0 ≤ (w)-(1))
 (extra47:0 ≤ (0)-(i)∨0 ≤ (i)-(1))
 (extra48:0 ≤ (0)-(2*k-w)∨0 ≤ (2*k-w)-(1))
 (extra49:0 ≤ (-1)-(k-w)∨0 ≤ (k-w)-(0))
 (extra50:0 ≤ (0)-(v)∨0 ≤ (v)-(1))
 (uiW:0 ≤ (2)-(r-e)∨0 ≤ (r-e)-(4)):False:=by
 exact ugQ.sumFalse
  (jYH i b v k r e w g a z u n D m t xx0 yn remG remU)
  jNK
  (WD 26 (WD 27 (WD 28 (jI 2560785 0x10d7e3d56cd7d93d9042ede35f8f0afc792bf1fbafc7805fb66b8a9c5b956dd721067168c40db35cf2fd7e3f9afc781b7) (WD 29 (jI 2687761 0x10283d5fae452b7dc5c28c9e283d5f3022c02045b5022c00fca003ed27f1a4e452ae0930e64640ce452af278ff7c49022dc1c7) (jI 2687759 0x2ea5e013c69d841f3c5d4bc7de9c13f312bde9d4c35d345b35f53f312469852f37fbd38cfcc4da0a9041a7))) (WD 30 (WD 31 (nN 0x3cb03f) (WD 23 (nQ9 0x3a97e069da00f9f0752f808e752fdb3afc59d7e787b9e8e1ef4f4f7a7bd30a40bf) (nI 0x83482ec0a))) (WD 32 (WD 28 (WD 33 (WD 31 (nN 0x3cb03f) (jI 2561041 0x106bf1e359d7f527b2042ede0b79791675fed675fc6bf1e1b3af9d56801b3af9e0fd3c9c2b3afe2adbae34f271d9d7f838f)) (WD 23 (jI 2425616 0x2ea5e6ea5e0ea5e2ea5e434ec20f9e7ef4e7ef4eab3afead9af7cf463cf4678ffde9c756af811ed30a4177) (nAg 0x81c210183c82e))) (nHt 0x48b1579be1e6834f)) (WD 33 (nF5 0x855f8f3b66bd44f64105dbc17a1f157e3d95f8f7b66bcd6cd73b66bc4106713462056cd7783eafc78d7e3f61161834f) (WD 34 (WD 23 (jI 2233359 0x2752f99d4be0752f89d4be41a76881f3e8e7a3b73d1ee752fab9e8f3675fbbbf7bd3cdcf47023fa61482ef) (nI 0x82e834c0a)) (WD 35 (jI 263690 0x2122aa01a1e08ef7f818f74) (jI 2421777 0x1ea5e3ea5e0ea5e1ea5e234ec10f9e33de9e0f7a7c8f7a79fbd3f75b35eaf7a7c5a614bc1fc35d267bd3f507ab834f))))))) (WD 36 (jI 2507405 0x58afc7fbde9fd27b2702edfcafc7f011d7e3f93c8fafbd3fd3c8faa01c29dbc89cf404ec79be06b) (WD 37 (jI 2368141 0x30ea5fee7a3e8d3b701f3f8ea5fc046ea5fc69852f3d1f9a614a55a04ed78f37c6e1aa093) (WD 38 (jI 2290828 0x3a978bde984d3b003e783a97a3a978bde992cebf3b3fa61487bd356bcf01af) (WD 39 (WD 34 (jI 2422028 0x3d4bc3ea5e0752f10d3b021f3d1ea5e0f52f1da6149f0d74bbbf9ef4f79cf47069f) (jI 398602 0x2450860e0a8c76bf83a75089f)) (jI 2368141 0x20afc7e7bd3e89ec90176f8afc7c046afc7c3de9ebde9f1139ebad37498b1a76731e6e09f))))))
  ⟨⟨⟨⟨⟨q0,q1⟩,⟨q2,⟨q3,q4⟩⟩⟩,⟨⟨q6,q7⟩,⟨q9,⟨q10,q11⟩⟩⟩⟩,⟨⟨⟨q12,q13⟩,⟨q14,⟨q15,q16⟩⟩⟩,⟨⟨q17,q18⟩,⟨q19,⟨q24,q26⟩⟩⟩⟩⟩,⟨⟨⟨⟨q27,q29⟩,⟨q33,⟨q34,q35⟩⟩⟩,⟨⟨q36,extra38⟩,⟨extra39,⟨extra40,extra41⟩⟩⟩⟩,⟨⟨⟨extra42,extra43⟩,⟨extra44,⟨extra45,extra46⟩⟩⟩,⟨⟨extra47,extra48⟩,⟨extra49,⟨extra50,uiW⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

set_option maxHeartbeats 125000000 in
private theorem uDxu {i b v k r e w g a z u n D m t xx0 yn remG remU:ℤ}
 (q0:0 ≤ i)
 (q1:0 ≤ i-b)
 (q2:0 ≤ b)
 (q3:0 ≤ v)
 (q4:0 ≤ 1-i-v)
 (q5:0 ≤ e)
 (q6:0 ≤ 1-e)
 (q9:0 ≤ 2*k-w-4*v+3*i-b)
 (q10:0 ≤ a)
 (q11:0 ≤ z)
 (q14:0 ≤ xx0)
 (q15:0 ≤ yn)
 (q16:0 ≤ 1-yn)
 (q17:r ≤ t+2*xx0∧t+2*xx0 ≤ r)
 (q18:a+m ≤ 2*t+yn∧2*t+yn ≤ a+m)
 (q19:u ≤ z+k-r+w∧z+k-r+w ≤ u)
 (q20:0 ≤ D+remU)
 (q22:0 ≤ 1-remU)
 (q23:0 ≤ remG)
 (q24:0 ≤ 8-remG)
 (q25:0 ≤ 7-g∨0 ≤ g-9∨0 ≤ 5-r∨0 ≤ r-7∨0 ≤ 9-w∨0 ≤ w-11∨0 ≤ 4-k∨0 ≤ k-6∨0 ≤ i-1∨0 ≤ -i-1∨0 ≤ a-1∨0 ≤ -a-1∨0 ≤ e-1∨0 ≤ -e-1∨0 ≤ m-3)
 (q26:0 ≤ g-8)
 (q27:z ≤ 0∧0 ≤ z)
 (q28:0 ≤ -v∨0 ≤ e-1)
 (q29:w ≤ 2*g+a-r∧2*g+a-r ≤ w)
 (q30:0 ≤ 2*r+i-4*v-w)
 (q31:0 ≤ 4*g+4*r-2*e+5*i+2-5*w)
 (q32:0 ≤ -v∨0 ≤ a-1)
 (q35:0 ≤ -1-(92000*i-108053*v+30000*k+59300*r-29300*e-3400*w-55225*g+30000*D+2000*(g-remG)))
 (extra36:0 ≤ (0)-(g-remG)∨0 ≤ (g-remG)-(16))
 (extra37:0 ≤ (0)-(r-k)∨0 ≤ (r-k)-(1))
 (extra39:0 ≤ (-1)-(D)∨0 ≤ (D)-(0))
 (extra40:0 ≤ (0)-(v)∨0 ≤ (v)-(1))
 (extra44:0 ≤ (1)-(t)∨0 ≤ (t)-(2))
 (extra45:0 ≤ (8)-(u-remU)∨0 ≤ (u-remU)-(10))
 (extra49:0 ≤ (-6)-(m-w)∨0 ≤ (m-w)-(-4))
 (extra50:0 ≤ (1)-(xx0)∨0 ≤ (xx0)-(2))
 (uiW:0 ≤ (-2)-(m-w)∨0 ≤ (m-w)-(0))
 (ukR:0 ≤ (0)-(xx0)∨0 ≤ (xx0)-(1))
 (extra54:0 ≤ (0)-(a)∨0 ≤ (a)-(1))
 (extra55:0 ≤ (4)-(r-e)∨0 ≤ (r-e)-(6))
 (extra56:0 ≤ (0)-(2*k-w)∨0 ≤ (2*k-w)-(1))
 (extra57:0 ≤ (0)-(i)∨0 ≤ (i)-(1))
 (extra59:0 ≤ (0)-(e)∨0 ≤ (e)-(1))
 (uig:0 ≤ (-1)-(r-k)∨0 ≤ (r-k)-(0))
 (extra63:0 ≤ (-1)-(2*k-w)∨0 ≤ (2*k-w)-(0))
 (extra65:0 ≤ (-2)-(D+u-g)∨0 ≤ (D+u-g)-(-1))
 (extra66:0 ≤ (-1)-(D+u-g)∨0 ≤ (D+u-g)-(0))
 (extra67:0 ≤ (0)-(D+u-g)∨0 ≤ (D+u-g)-(1))
 (extra68:0 ≤ (1)-(r-k)∨0 ≤ (r-k)-(2))
 (uj4:0 ≤ (1)-(D+u-g)∨0 ≤ (D+u-g)-(2))
 (extra72:0 ≤ (-2)-(r-g)∨0 ≤ (r-g)-(-1))
 (extra73:0 ≤ (10)-(r-e)∨0 ≤ (r-e)-(12))
 (extra74:0 ≤ (0)-(remG)∨0 ≤ (remG)-(8))
 (extra75:0 ≤ (30)-(u-remU)∨0 ≤ (u-remU)-(32))
 (extra76:0 ≤ (16)-(g-remG)∨0 ≤ (g-remG)-(32))
 (extra77:0 ≤ (8)-(r-e)∨0 ≤ (r-e)-(10))
 (extra78:0 ≤ (14)-(r-e)∨0 ≤ (r-e)-(16))
 (extra79:0 ≤ (9)-(D+u-g)∨0 ≤ (D+u-g)-(10))
 (extra80:0 ≤ (32)-(g-remG)∨0 ≤ (g-remG)-(48))
 (extra81:0 ≤ (24)-(r-e)∨0 ≤ (r-e)-(26))
 (extra82:0 ≤ (5)-(D+u-g)∨0 ≤ (D+u-g)-(6)):False:=by
 exact ugQ.sumFalse
  (jYH i b v k r e w g a z u n D m t xx0 yn remG remU)
  jNL
  (WD 29 (WD 30 (WD 45 (jI 2421516 0xab3afc6b6b60ddc61f3cfa978f52f00ffadacf939afeed5757ceeab81df2943c1e7) (WD 40 (jI 2364172 0x15675f8652bfa5976b01f3ec752f91d4be03fb295f7f71fefeed5757c3a97809fbde5c287) (WD 23 (jI 2233483 0x4054f6712c44ea5f03a97e9ca1f4ad0bcebfd48cf2752f836a22ba614817f) (WD 27 (nMw _h3) (WD 32 (nMw (_x0 _h3 24 0xee99d82afa706f9383)) (WD 34 (jI 2364431 0x65734ecf4df4c07cf9bbe9711d4be0b50df16a1ba8e4e7369852786ba470d74bbdf5a86eeefa5d55cd3836f) (jI 2101901 0x103518e3bb9d4bf72806752f8ea5f019f273ce4e79d8daf3e017752fa42c5b74c2077))))))) (WD 31 (WD 46 (WD 27 (jI 2098191 (_xL _h1 11 0 0x8f2fe030200180000249653787b6f)) (jI 2097935 _h4)) (WD 20 (nG 0x828c2a) (WD 20 (nI 0xc2683a828) (WD 20 (WD 34 (nH8 0x9ab92384508543843bff206fe028f) (jI 2904717 _h5)) (WD 20 (WD 27 (nRR 0x428b53f1459150a09df0209df00b53f3904ef02aeb71904ef0d5d6f3a3f16a7f08546a1ba17a6c462f4) (jI 2237453 0xcd70f4d1f3e67d4bf8f52fe047f4c291e4e7df4c29355a05e1fddda625db99dc3d3ab630828f)) (WD 20 (WD 27 (jI 2421772 0x32b9a74ea5e197bba61f3cfd4bdaae69cf939ad675fba3fea5e04bed30a75df4b828f) (jI 2422284 0x32b9a713a978197bba187cf0fd4bc8f27306d30a47c35d2e8ffea5e955cd39aefa5e8)) (WD 20 (WD 40 (WD 34 (jI 398347 0x11591831a8e88ecfeb80dfa828f) (jI 2904717 (_x0 _h5 2 0x38f0f01f0f081924565facc2047a7f9e3c37e50232009))) (jI 2102412 0x207cf6e7588ba97c1d4bf0e28f31f0a838a3cecfb551e5b57e1bf1187787814f)) (WD 20 (WD 42 (jI 2552846 0xc5734e9d4bc297bba61f3cfd4bda5734e277d2e3c9ccb75c6a277d2ee9ffa979e1b41c15fbbe97828f) (WD 47 (jI 2503695 0x1cd43e12c5c89a60f9fe775c6a375c6a08b66b88b66a343e122d30a62e4e7eed30a6e97d16cd64ab40c15f8c138828f) (WD 49 (WD 34 (jI 132617 0x347043009d6ff74da8) (jI 2904717 (_x0 _h5 76 0xe9517))) JB))) (WD 20 (WD 27 (jI 2233227 0x80a9f9c4b12752f83a97c04f3691ed685e787b740e1b5113a614ea919c0a7) (jI 2368525 0xccb87a687cf99ba97f1752fe047da6148b939f769852655a05e1fc5b351176e66b87a74b630828f)) (WD 20 (WD 47 (jI 2097935 (_x0 _h4 4 0xb0b0016d4254d70f2fe0c6ac03000000203cdac0f)) (WD 49 (WD 34 (jI 2364686 0x195cd39a5eee8c07cf8ddf4b896a1bb16a1b855cd38c72738da614ba5fbbe9718ea5fcbbe97de1ae9051f) JC) JB)) (WD 20 (nG 0xc00828) (WD 20 (WD 48 (nRS 0x30d1392c6161da183e7f0e8af0834578402d8c2616c610da61482e4e7c76985219568173ff96c618cc138a71392e8) (WD 42 (jI 2233485 0x15424321b4b4d424375734c0e4e7289c9415cd33a3ea121aa8f7742bf186231602ec681df) (WD 50 (jI 2097935 (_xL _h4 11 0 0x1e332493a2b5655f6dd14b7947)) (jI 2634892 0x1c222725034c299421e448b212a708791816c799d3f843c8b9467b69269220934910289ca81df)))) (WD 20 (nG 0x828c10) (WD 20 (WD 42 (WD 51 (WD 40 (jI 525063 0x1265033d1b3b7e8e0287) (nDo 0x3bff52914)) (WD 27 (nRR _h6) (jI 2237965 _h7))) (WD 47 JD (WD 49 (WD 34 (jI 2364430 _h8) JC) JB))) (WD 20 (nG 0xc0a828) (WD 43 (WD 45 (WD 42 (nDP 0xf01d4e28157) (WD 48 (jI 2368527 0x669d1bec3f8dcc1f3f9dfdbf1bfb7e0950ff12a1f8ce8df1698532d30a5d1fa543f509a926e4e7c4ab40854f) (WD 40 (jI 2774028 0x2631fbb54507cd108f10fd124f7f16680fcc1387f7493dff63c43f75fe927bfcdff91eb6fc0d850f) (jI 2774155 0x9840c795041f344924f7f24a0efcd24f7f90858bcea7a49efeb1e21f8a4d24748a59f81df)))) (jI 2282765 0x21a8487353303bb7875f8f86bf1f7d090e1b3afceab4086cebf753f15d87575be6e94f079f)) (WD 42 (WD 51 (WD 40 (jI 525063 0x1265033d1b3b7e8e0287) (nDo 0x3bff3895d)) (WD 27 (nRR _h6) (jI 2237965 _h7))) (WD 47 JD (WD 33 (WD 49 (WD 34 (jI 2364430 _h8) (jI 2962065 0x265fbb5020f9a2519ed3011e6eabafef40479b2023cd9467b4d19ed005c811c8f1f011e6c28cf6eadf81b16fc0d9527ddc047467b4053)) JE) (WD 49 (WD 36 (WD 35 (WD 50 (jI 394256 0xb074281092664d4818e87d0a033fc4846f) (jI 2425872 0x339390c1ea823efc8ea5e527f03ba97823efc48fbfce3efda752e1a3da3a1f752f01bf8fbfe31f7eb202003af)) (WD 48 (jI 2364430 0xcae69d87fa2980f9f377d2e2efa5c16a1be2d43715734e63939cda614ba5f77d2e2b50def0d74854f) (WD 38 (WD 37 (WD 50 (jI 2695955 0x61c9c953e2ec73c5180f9e78b818e2e06150e98d3e2e4a7c5f74f8b9d43a66c5c0aa2ca3cc709d4b170273fea1d3017f4f8bf34f8b8257) (nCp 0x33939060f5408fbf11d4bc527f01dd4bc08fbf091f7f8e3efcd3a97068f68e87eea5ebc7dff0c7df9e4040075f)) (WD 34 JF (nR0 0x4d815680c816b96d5d40d8ed3aeb575025aba81240b5c840b5cd102d72e05ae7a41f3411e6a3403f20f9a1dcf205ae6b575035192c13107c998c62ac1d7))) (WD 34 JF (nDV 0x4cc0ab403205ae4daba8158ed3ad5aba8116aea044816b9040b5cc8816b9920f9a0479a8d720f9a1dbfc0b5cea40b5c8b57502a8c9608c41f26318c5583af))))) (jI 2421773 0x182a769c4b13ea5e1ea5e4548cfdb48c6d30a5d2ff52f6e0059ba919eaa919dcda8883af)) JE)))))))))))))))))))) (jI 2011916 0x14ae86b6beddc7f3c057eb6b9eeab3c9cf5e5d4f755bc5fd4be7cbdc1e7))) (WD 30 (WD 43 (WD 31 (WD 52 (jI 2905356 _h9) (WD 23 (WD 53 (jI 2102541 0x115d5220cfe8bba97e1ea5fbf3fa21752f9d76e61752f8fe79ae57e1f3f08a6663a0350adf) (WD 54 (jI 2233614 0xd5cd3bbbe9709d4be0b50dd96a1b86b9a77d9d7ee4ff6a1b87c3dd99c9cf9efa5c3e9beaf4c2905df) (WD 41 (WD 55 (jI 2638989 0x404517e60c88fb297c1f9656b44a5f07e12f83fba3b3a9cbfc671884be0fe85e87e255d6f955d6f81ff) (jI 2368781 0x214ba53814243a802a28d5f8f855f8fbd42438529439e9c20852943b95f82999baaeb718f2f70a5f)) (jI 2680334 0xe1484e2a019fd1c4a6642fcfe0cdff9609d4bfc1a664699fd1cf92774b93fe9992a7273f0c6ffcb1a713dee)))) (nG 0x82e856))) (jI 1971468 0xaf86e0d6d7500e0d75b5c2ea5e779750ba978fcbddd4ff939efd4be30ddd075f)) (WD 56 (nR6 _ha) (WD 27 (WD 41 (WD 55 (WD 53 (jI 2905227 _hb) (WD 57 (nR6 (_x0 _ha 59 0x271f08000000003922e6019d17ec1f4b680f0038d5e148f)) (jI 2905227 (_x0 _hb 93 0x54cfd004000001c5b3414ebe87107000a3c01)))) (WD 31 (WD 58 (jI 394507 0xb00505013104b9bfa28d8ac079f) (WD 39 (WD 42 (WD 59 (WD 53 (jI 668812 0x8061a6ab9ce3f9052154020b3d01ff) (WD 60 (nR6 (_x0 _ha 1 0x9c7c2000000000e48b9806745fb07c6da03c00db5d41260e3e102c7341803)) (jI 2905483 0x26087eed50107cd12c1703f0924f7f0124f7f3a7fc3e7460806f7efbfde5e16c277eafcedffe))) (jI 2778125 0x56314e10445b0d90bd768e804d573a121fc68487f01ff7aed18bd29e62e73adbbd29e6e37c26227047e53859852f)) (jI 2131212 0x578b381adaeae00dd4be1752fbdadae3727394f2eae5fe0dddcf755eeea5f079f)) (jI 2778381 0x2b0c5384108b61b20bd768d4026ab8e8487f0d090ff17a53cc2e73ad9de94f372bf09889f6538598ef5da309df))) (jI 2774283 0x4c31fbb54283e68820a68b500464f5829a2c610239b9df822aafb55b4ce6927bf87d29e7079f))) (WD 44 (WD 55 (WD 53 (nMw 0x202a7a0ea5f01d4befad0bce3fea467036a221712c50752f81ca1f7e9853b) (WD 57 (jI 2905356 (_x0 _h9 41 0x4e3e1000000001c9173019d17ec01f00000005b47d9820000007)) (nMw (_x0 _h3 2 0x4400000215f4e52be9c1a18d99431b3)))) (jI 2262540 0xc50770977c72b8019d4be09d4be7aef8e1887ee5a78cee47f0377553a97e1d30a76)) (WD 53 (jI 2290956 0xdadaceea5e0f52f3f5b587c9ccbb3afdcafc07023f0dc5f166b86ee0f4c2906df) (WD 57 (jI 2905356 (_x0 _h9 23 0x928c0138f840000000072d740066bd0f007c037f2816fe9560e36d18162ba1)) (WD 55 (nMw (_x0 _h3 2 0x4400000215f4e58fe1cde99d83431b3)) (jI 2290956 0xdadaca01c01f52f07a979fadac3e4e65d9d7ee47e1bb95f86e2f8b36f4c2906df)))))) (WD 41 (jI 2774284 0x2618fddaa141f344105345a8023271a49efe1493dfe610239bb9faada675f4a79c208aab8e0a68b06df) (WD 32 (jI 2262284 0xc296712534eae00cea5f09d4bf32485d6ffdbbadf8ea5f1d30a4a06ee8d29a706df) (jI 1971213 0xaf86e1adaf403827d4be3d4be047dd4bc7939ddd4bcfcbdddffbcbaa86ee9eb6b836f)))))) (WD 53 (jI 2004493 0x2d7406b6b9dd4be0f52f9fadae0f75583c9ce2bcba83dd56e67f702df2f7043777a) (WD 49 (WD 61 (nRS 0x30d1392cea2bc20d15e100b630985b184189c960b4c2905c9cf8ed30a432ad02e17f2d8c278726db4c138822c3b7a) (WD 42 (jI 2151183 0x65d8dca6629f3cd818a5818a699801bd76365fe8a5c9cf561da5fe8ae27d330097de2005fcf7141e7) (WD 57 (nR6 (_x0 _ha 30 0x4e3e10000000007245cc033a2fd83e96d01e0071abc29340000013)) (jI 2233612 0x22ba9e2067f4540f9f8dd4bf0ba97ef67f446d01a94bb73727f0a665eea5fb7c88d0a9f)))) (jI 2000397 0x75c0b664cae007d4be0f52f9fb3260f6a683c4562b48683da9ae87ff03b9c3777a)))))
  ⟨⟨⟨⟨⟨q0,⟨q1,q2⟩⟩,⟨⟨q3,q4⟩,⟨q5,q6⟩⟩⟩,⟨⟨⟨q9,q10⟩,⟨q11,q14⟩⟩,⟨⟨q15,q16⟩,⟨q17,q18⟩⟩⟩⟩,⟨⟨⟨⟨q19,q20⟩,⟨q22,q23⟩⟩,⟨⟨q24,q25⟩,⟨q26,q27⟩⟩⟩,⟨⟨⟨q28,q29⟩,⟨q30,q31⟩⟩,⟨⟨q32,q35⟩,⟨extra36,extra37⟩⟩⟩⟩⟩,⟨⟨⟨⟨extra39,⟨extra40,extra44⟩⟩,⟨⟨extra45,extra49⟩,⟨extra50,uiW⟩⟩⟩,⟨⟨⟨ukR,extra54⟩,⟨extra55,extra56⟩⟩,⟨⟨extra57,extra59⟩,⟨uig,extra63⟩⟩⟩⟩,⟨⟨⟨⟨extra65,extra66⟩,⟨extra67,extra68⟩⟩,⟨⟨uj4,extra72⟩,⟨extra73,extra74⟩⟩⟩,⟨⟨⟨extra75,extra76⟩,⟨extra77,extra78⟩⟩,⟨⟨extra79,extra80⟩,⟨extra81,extra82⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

theorem uBRd {i b v k r e w g a z u n D m t xx0 yn:ℤ}
 (ft:Frame 3 0 i b v k r e w g a z u n D)
 (ml: -i≤m) (tl: -i≤t) (rt:t+2*xx0=r) (xx:0≤xx0)
 (yn₀:0≤yn) (yn₁:yn≤1) (factor:a+m=2*t+yn)
 (special:g=8 → r=6 → w=10 → k=5 → i=0 → a=0 → e=0 → 3≤m)
 (par:(m-w)%2=0) (pay:z+a+2*g-w-r-e-1≤D+u) :
 0≤92000*i-108053*v+30000*k+59300*r-29300*e-3400*w-55225*g+30000*D+2000*(g-g%16):=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 norm_num at gd zd ord cs
 by_contra! bd73
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·refine uDxr (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear * - ii; omega
  ·clear * - bn; omega
  ·clear * - iv; omega
  ·clear * - eu; omega
  ·clear * - rn; omega
  ·clear * - ki; omega
  ·clear * - so; omega
  ·clear * - an; omega
  ·clear * - ord; omega
  ·clear * - lo; omega
  ·clear * - ; omega
  ·clear * - gd; omega
  ·clear * - g0; omega
  ·clear * - wi; omega
  ·clear * - zero; omega
  ·clear * - z3 vn iv ii; omega
  ·clear * - z3 vn iv ii; omega
  ·clear * - zl; omega
  ·clear * - pay; omega
  ·clear * - bd73; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
 ·refine uDxs (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear * - ii; omega
  ·clear * - bn; omega
  ·clear * - iv; omega
  ·clear * - eu; omega
  ·clear * - so; omega
  ·clear * - an; omega
  ·clear * - ord; omega
  ·clear * - lo; omega
  ·clear * - ; omega
  ·clear * - gd; omega
  ·clear * - ge gd; omega
  ·clear * - far; omega
  ·clear * - far; omega
  ·clear * - pay; omega
  ·clear * - bd73; omega
 ·refine uDxt (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear * - ii; omega
  ·clear * - bi; omega
  ·clear * - bn; omega
  ·clear * - vn; omega
  ·clear * - iv; omega
  ·clear * - eu; omega
  ·clear * - rn; omega
  ·clear * - so; omega
  ·clear * - an; omega
  ·clear * - zn; omega
  ·clear * - ml; omega
  ·clear * - tl; omega
  ·clear * - xx; omega
  ·clear * - yn₀; omega
  ·clear * - yn₁; omega
  ·clear * - rt; omega
  ·clear * - factor; omega
  ·clear * - ord; omega
  ·clear * - gd; omega
  ·clear * - ge gd; omega
  ·clear * - zz; omega
  ·clear * - near; omega
  ·clear * - near; omega
  ·clear * - near iv ii; omega
  ·clear * - pay; omega
  ·clear * - bd73; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
 ·refine uDxu (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear * - ii; omega
  ·clear * - bi; omega
  ·clear * - bn; omega
  ·clear * - vn; omega
  ·clear * - iv; omega
  ·clear * - en; omega
  ·clear * - eu; omega
  ·clear * - so; omega
  ·clear * - an; omega
  ·clear * - zn; omega
  ·clear * - xx; omega
  ·clear * - yn₀; omega
  ·clear * - yn₁; omega
  ·clear * - rt; omega
  ·clear * - factor; omega
  ·clear * - ord; omega
  ·clear * - lo; omega
  ·clear * - ; omega
  ·clear * - gd; omega
  ·clear * - gd; omega
  ·clear * - special; by_contra! nope; have lim:=special (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega); omega
  ·clear * - ge gd; omega
  ·clear * - zz; omega
  ·clear * - ve iv ii; omega
  ·clear * - high; omega
  ·clear * - high; omega
  ·clear * - high; omega
  ·clear * - high iv ii; omega
  ·clear * - bd73; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega
  ·clear * - er gd zd par; omega

end ProximityPrize.SubmissionBinaryLower.T60
end ProofsF3PayNo73

section ProofsF3PayNon73
set_option maxHeartbeats 18500000
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
open ProximityPrize.SubmissionBinaryLower.ugQ
set_option maxRecDepth 22000
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsF3PayNon73
