import ProximityPrize.SubmissionBinaryLower.IntSum73
import ProximityPrize.SubmissionBinaryLower.F3Parity73
import ProximityPrize.SubmissionBinaryLower.F3Contact73
import ProximityPrize.SubmissionBinaryLower.TMiddle69
set_option Elab.async false
set_option linter.all false
section ProofsHPayNon73
set_option maxHeartbeats 18500000
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
open ProximityPrize.SubmissionBinaryLower.ugQ
private abbrev WD:=Proof.step
private abbrev WS:=Proof.sum
private abbrev JA:=jI 3224592 0x56c583e10f700578fdc67e27ee33f439cd0639cd0162e58b98f70054c395b8726ee07f713ee734407fd5153af23f719fbe909e9a3c67f838f
private abbrev JB:=jI 3159054 0x11a1b292f1221eaf836d2fff8d37abe269bd5f023edb4bff3b685d7c97196fdc0fdf3f1bc13f861197c5fffed2e34deafb061197842f
private abbrev JC:=nNo 0x201fe22c1f407652ef2a4bbf154977e48f72b4409a22b48eda191eb47f293d5fdbff9a26ed347b95aa09a22cca8927825f2a4bbf6136b7e653683838f
private abbrev JD:=jI 3159054 0x11a1b292f1221eaf836d2fff8d37abe269bd5f023edb4bff3b685d7c97196fdbff861197c6f9f8de0a7dfffed2e34deafb061197842f
private abbrev JE:=nGG 0x34c1ef08aa04f72a4bbe154977c536b7904dadf96e2b70e52af1d785ef0d4015ee0ff36b7b219b02a54977ad36b7276977f071f
private abbrev JF:=nDU 0x68307be455027f2a4bbe2a92efe89b5bee252afca4f57e2e3067b8bf2a813c0ef80cd82e54977d84dadf3b4bbf838f
private abbrev JG:=nCT 0x21e623860cd802922e7e0aa4bbe0aa4bbe6cdade0fcc4707eb47878fd0bc1d9bbbdc5fe78f47a648b9fbe9b5b89da5dff8
private abbrev JH:=jI 2962446 0xd183de2aa04e6066c072a4bbe254977f6be997ba52af1b6977f524f57eea7e97c27cd49775936b74d5027038f
private abbrev JI:=nDU 0x68307be455027b00cd82ea92ef8aa4bbfa26d6fb894abeee30678ddb71edf7f6977fd2a4bbc19f84dadf255027838f
private abbrev JJ:=nB8 0xb2a637bfec79a5439d38
private abbrev JK:=nG 0x83a884
private abbrev JL:=nNU 0x1a183df25502781ef26d6f9aa813c5c60ce24a55f51150f991295dd5f819b05c73aee3525df9136b7842f
private abbrev JM:=nJ8 0x103cc47980cd82548b9fc49b5be33cc4785e3d1e13d68f94bc57e12db87852267eebfe9173f2d4977d226d6f085f
private abbrev JN:=nAs 0xc0421d8c0ee211c08
private abbrev JO:=nDU 0x68307be455027b00cd82ea92ef8aa4bbfa26d6fb894abeee30678ddb71edf7f6977fd2a4bbc19f84dadf255027838f
private abbrev JP:=nNn 0xd08ec1e236977c13808ff1525df12a4bbfa136b7cd3808f9c2364f924f57ee07e1baa7829f5abf42e2a4bbec136b7842f
private abbrev JQ:=nNn 0x684760f11b4bbe09c047d96afd0b9525df12a4bbfa136b7cd3808f9c2364f924f57ee2fc54977821f86ea9e047c136b7842f
private abbrev JR:=nNW 0x1e48b9f01e623cc066c1b936b7c67988f0aa4bbce5e2bf0a90abc322a7f6b7f3d68f859fd4977d226d6f085f
private abbrev JS:=nI 0x832836c22
private abbrev JT:=nG 0x81ac14
private abbrev JU:=nG 0x82ec1e
private abbrev JV:=nDo 0x208879bfe
private abbrev JW:=nDP 0xf01d6f1014f
private abbrev JX:=nG 0x836c24
private abbrev JY:=nKp 0x218654d4149460f9d6fad90a050f
private abbrev JZ:=WD 27 JX (nKz 0x1785190783fcebcc9b)
private abbrev Ja:=jI 2491922 0x445df88e18df884b8b07a0c6a1c36350e03400709a00383c583c1a16ce0bfb87168fca8342d9dc5fe215fa9df88e1993e715a0039a37e236
private abbrev Jb:=nE7 0x5854faff57abe006d05a8211af86846be29b4168291e5e0afc81ea6704160a91713f9a8e9c431c414faff367d7133ebb6
private abbrev Jc:=nE7 0xb0a9f5fe184fafa3d5f003682d4108d7c34235f14da0b4148f2f057e40f533820b0548b89fcd474e218e20a7d7fab3ebb8
private abbrev Jd:=nG 0x836878
private abbrev Je:=nK 0x1c0c42c706b09c864
private abbrev Jf:=nP 0x3844864c3061310b9c16
private abbrev Jg:=nK 0x1c0c42e706b09c866
private abbrev Jh:=nDg 0x5c28218ecfcfcb98fc
private abbrev Ji:=nG 0xc24836
private abbrev Jj:=nG 0x860828
private abbrev Jk:=nK 0x1c0ce0d61390c8858
private abbrev Jl:=nDg 0x5c28218f47cedb98fc
private abbrev Jm:=nDP 0xf01d6f1014f
private abbrev Jn:=nQY 0x17fbf9ff7012fbd871fdff0a9f9153f1bd863af8c59e94d5075f1badfd596bce47611dca9feff7036f
private abbrev Jo:=nDc 0x110b8a4a3070dd7c421f93a04af
private abbrev Jp:=jI 2549263 0x16153ebfd5eaf801b416909f5fe89b4168291e5e0afc81ea6704160a91713f9a8e9c431c434235f2e7d7133ebb6
private abbrev Jq:=jI 2549263 0x2c2a7d7f8613ebe8f57c00da0b484faff44da0b4148f2f057e40f533820b0548b89fcd474e218e21a11afa73ebb8
set_option maxRecDepth 22000
set_option maxHeartbeats 125000000 in
private theorem uDx7 {i b v k r e w g a z u n D m t xx0 yn remG remU H oddM remK:ℤ}
 (q0:0 <= i)
 (q1:0 <= i-b)
 (q2:0 <= b)
 (q3:0 <= v)
 (q4:0 <= 1-i-v)
 (q5:0 <= e)
 (q6:0 <= 1-e)
 (q7:0 <= r)
 (q8:0 <= k+i)
 (q9:0 <= 2*k-w-4*v+3*i-b)
 (q10:0 <= a)
 (q12:0 <= m+i)
 (q13:0 <= t+i)
 (q15:0 <= yn)
 (q16:0 <= 1-yn)
 (q17:r <= t+2*xx0/\t+2*xx0 <= r)
 (q18:a+m <= 2*t+yn/\2*t+yn <= a+m)
 (q20:0 <= D+remU)
 (q22:0 <= 1-remU)
 (q23:0 <= k-a-2*g+2*w\/0 <= 2*k-r+2*w)
 (q24:0 <= g-1\/0 <= -g-1\/0 <= -r\/0 <= r-2\/0 <= -w\/0 <= w-2)
 (q25:0 <= remK)
 (q26:0 <= 1-remK)
 (q28:g <= 0/\0 <= g)
 (q29:0 <= r+i-w)
 (q31:0 <= -v\/0 <= r-2)
 (q32:0 <= -v\/0 <= -w)
 (q34:0 <= D+k-r+w\/0 <= D-k+r-w)
 (q35:0 <= oddM)
 (q36:0 <= 1-oddM)
 (q37:0 <= H-m+oddM)
 (q39:0 <= -1-(2022304*i-605536*b-1788864*v+692976*k+626336*r-251536*e-246528*w-643743*g+692976*D+159088*H))
 (extra40:0 <= (-2)-(r-e)\/0 <= (r-e)-(0))
 (extra41:0 <= (-2)-(m-w-oddM)\/0 <= (m-w-oddM)-(0))
 (extra42:0 <= (0)-(r-k-remK)\/0 <= (r-k-remK)-(2))
 (extra44:0 <= (0)-(r-e)\/0 <= (r-e)-(2))
 (extra45:0 <= (0)-(xx0)\/0 <= (xx0)-(1))
 (extra46:0 <= (0)-(m-w-oddM)\/0 <= (m-w-oddM)-(2))
 (extra48:0 <= (-1)-(D)\/0 <= (D)-(0))
 (extra49:0 <= (-1)-(H)\/0 <= (H)-(0)):False:=by
 exact ugQ.sumFalse
  (jYC i b v k r e w g a z u n D m t xx0 yn remG remU H oddM remK)
  jNc
  (WD 27 (WD 32 (nN 0x3cb041) (WD 25 (WD 33 (WD 20 (nG 0x828c2e) (WD 20 (jI 2757516 0x136b7c136b7f2186bf019c9b5bf80785fc49eafceff136b7c0d78bf1525df3b4bbfc4e94f40a7) (WD 20 (jI 2757772 0x136b7c09b5bf4861afc13a53db26d6fe527abf3bfe26d6f80f5a3e8a92ef8ed2efe80785f814f) (WD 20 (jI 2757516 0x136b7c136b7f2186bf09d29e80be4dadfc1eb47e24f57e77f89b5bf5525df3b4bbfc1af17c0a7) (WD 20 (jI 2757772 0x136b7c0aa67f48257fc13a53db2a99fe527abf3bfe2e5cf80f5a3e8a92ef8ed2efe80f0bf814f) (jI 2757516 0x136b7c09b5bf28431f09d29e80be26d6fc1eb47c83c2fe927abf3cbd525df3a5affc2e5cfc0a7)))))) (jI 2757515 0x9b5bf57d0ff09d29e80fe4627fd49eafc26d6fe77b89b5be07ad1f8a92ef9da5dfc0cf)) (WD 26 (nHr 0x9b5be09b5bf674a7b263a7e263a7f49b5be531d3e8f5a3f11d83e2688be79388227c4173fc54977c0cf) (jI 2888588 0x4dadf0136b7e93a53d017c26d6fc0f5a3e5b4bbfa24f57e2e7c8f9e4e54977c1cabdf0a10c7c0cf)))) (WD 32 (nN 0x3cb041) (WD 19 (WD 33 (WD 20 (nG 0x828c2e) (WD 20 (nG 0xc2f828) (WD 20 (jI 3027982 0x18243f83e2a7e9ff422759a063d4fd3fc5357efc5b564fecdd01fcc5007fddff98fc6f89addefcca048fea1fc1f8a6afdf826f) (WD 20 (jI 3031950 0x1005763be25a57fed86796c895fbf112bf7f65a57fcbcd27fa45161f2097efe8b2aefceff6ae41fa69ea3f9dc487c0a7) (WD 20 (jI 3089423 0x66d6f0b0e9ffd1e7080d2089e14113d6c3a7fe250863efeb478cda5dfd449eafddffae7c8fd898e9fed0f40f894218f826f) (nHr 0x9b5be09b5bf674a7b08c6fe08c6ff49b5be65e83e8aa47eaa71fe00f2be787896b7e43097f70c1fc0a7)))))) (WD 34 (WD 25 (WD 38 (WD 35 (WD 36 (WD 37 (jI 398349 0x14e4b414628f1fe441735d901ff026f) (jI 2897165 0x404c232fb1e2424ea7a09f8610e5f958465fa4d247f869fa7fbb5f98465f18a2b1f7e9bd5f188827f5cf413f04df)) (jI 3367698 0x624dadf9c29af4027ea4bbf1a92efc614d7a06127b7d429af467fb479bd3cae04b5340555b797dffc3f6acd11f1dcfc24f6fca7053beeb033a01be9d29e8137)) (jI 2757518 0x4dadfc0953e884397c05f24f57e2eb13ed27abf159e3f9dcef82df884397c09b5bf5525df3b4bbfd24f57c09f)) (jI 2897165 0x404c232fb0102e4e990fff85c337fbd1ff5f873b03fbb3fb08cbf498465f0a6619f4b9309f1af597f5b21fff04df)) (WD 35 (nI 0x846832c0c) (WD 39 (nNn 0x163a37f85a9a068a92ef89525dfd2a4bbf6da5dfd493d5f8e1d3ff763eb3db7dc3d68f9b1d1bf01fe2dc07eca92ef826f) (jI 2757773 0x1d1347d454977c1525df604e17c09f6bf43af1fc8883ff0982dfcec789b5be63d68fc96e03ea09c2f813f)))) (jI 2626447 0x4dadfc8aa7d331d3f5525df1525dfc57d5f0da5df0779ff27ad1f6876bf0d4b9f3bde63a7e09b5be03795f57c09f))) (WD 25 (WD 33 (jI 3032205 0x400aec77c25a57fd6c33cb6e5a57fc5e693fc84acf7c412fdfc8b2aefceffb5720f819311fa5f2a6fba257ef813f) (jI 2892684 0x100e909fcebbee406f2fa1fe453fafd3f3e7e2909bf9dee3a427c17075f8fdc67cc4827fa9e827c09f)) (WD 35 (nI 0x846c0c832) (WD 39 (WD 33 (jI 3032205 0x400aec77c25a57fd6c33cb6e5a57fc5e693fc84acf7c412fdfc8b2aefceef99311f8b5720fadf2a6fba257ef813f) (jI 2888588 0x1cabdfc4e94f40976d2efe893d5f8c3a7fe76397d0ff61eb47c9cabdfa54977c8b701fa54977c09f)) (jI 2757771 0x1d3a53dd263a7d105cff223b07c287c3f3b1e26d6f98f5a3eea92ef883c2fea5cb9f813f)))))))
  ⟨⟨⟨⟨⟨q0,q1⟩,⟨q2,⟨q3,q4⟩⟩⟩,⟨⟨q5,q6⟩,⟨q7,⟨q8,q9⟩⟩⟩⟩,⟨⟨⟨q10,q12⟩,⟨q13,⟨q15,q16⟩⟩⟩,⟨⟨q17,q18⟩,⟨q20,⟨q22,q23⟩⟩⟩⟩⟩,⟨⟨⟨⟨q24,q25⟩,⟨q26,⟨q28,q29⟩⟩⟩,⟨⟨q31,q32⟩,⟨q34,⟨q35,q36⟩⟩⟩⟩,⟨⟨⟨q37,q39⟩,⟨extra40,⟨extra41,extra42⟩⟩⟩,⟨⟨extra44,extra45⟩,⟨extra46,⟨extra48,extra49⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 125000000 in
private theorem uDx8 {i b v k r e w g a z u n D m t xx0 yn remG remU H oddM remK:ℤ}
 (q0:0 <= i)
 (q1:0 <= i-b)
 (q2:0 <= b)
 (q4:0 <= 1-i-v)
 (q6:0 <= 1-e)
 (q8:0 <= k+i)
 (q9:0 <= 2*k-w-4*v+3*i-b)
 (q11:0 <= z)
 (q12:0 <= m+i)
 (q15:0 <= yn)
 (q16:0 <= 1-yn)
 (q17:r <= t+2*xx0/\t+2*xx0 <= r)
 (q18:a+m <= 2*t+yn/\2*t+yn <= a+m)
 (q19:u <= z+k-r+w/\z+k-r+w <= u)
 (q20:0 <= D+remU)
 (q22:0 <= 1-remU)
 (q28:0 <= g-16)
 (q29:z <= 0/\0 <= z)
 (q31:0 <= r-g)
 (q32:0 <= w+r-2*g\/0 <= r+i-2*g)
 (q34:0 <= r+i-w\/0 <= w+r-2*g-a)
 (q36:0 <= 2*r+i-w)
 (q38:0 <= 1-oddM)
 (q39:0 <= H-m+oddM)
 (q40:0 <= -u\/0 <= r+i-2*g\/0 <= H-m-u+1\/0 <= 2*H-2*m-2*g+r+i+2\/0 <= H-2*r+e+a)
 (q41:0 <= -1-(2022304*i-605536*b-1788864*v+692976*k+626336*r-251536*e-246528*w-643743*g+692976*D+159088*H))
 (extra42:0 <= (0)-(xx0)\/0 <= (xx0)-(1))
 (extra43:0 <= (0)-(v)\/0 <= (v)-(1))
 (extra45:0 <= (0)-(r-w)\/0 <= (r-w)-(1))
 (extra46:0 <= (8)-(u-remU)\/0 <= (u-remU)-(10))
 (extra47:0 <= (16)-(g)\/0 <= (g)-(32)):False:=by
 exact ugQ.sumFalse
  (jYC i b v k r e w g a z u n D m t xx0 yn remG remU H oddM remK)
  jNd
  (WD 19 (WD 24 (jI 2696208 0x736b7866d6f38b19e3b2fc03525df1a92ef8625dea9b5bc3897785b4bbe7eb47966a6f0ac577de7fe25de9622df826f) (WD 24 (nHr 0x49b5be09b5bf652a822a4bbe2a4bbf49b5be5525de4f5a3e18977e4fcf9e1aee5e79fc0413e0c33bc09f) (WD 24 (jI 2696207 0x35f68f1cf2601a92ef8d4977c26d6f54dade19b5bc2d005f3f5a3c2a57f8ebd2f0bbdb7de7fcdade952a9f826f) (WD 24 (jI 2626445 0x19b45be49e4c22a4bbe2a4bbf49b5be5525de4f5a3e18977e4fcf9e36341e79f89b5be0c33bc09f) (WD 26 (WD 27 (nHr 0x24dadf04dadf70104f2284f11525df1525dfa4dadf2a92ef27ad1f47e7cf113bbf3c9d8977e01f8c33bc09f) (WD 28 (WD 29 (jI 533003 0x4eb00cf2802eb53c9f297603f009b) (WD 20 (WD 30 (jI 2966415 0x24dade04dade6b973e1525de5525de1525de84dade67ad1e0da5dfcc9eaf8404d3f3c3d01bf82a4bbc023f2af780a7) (nHr 0x24dadf04dadf70104f5525df1525dfa4dadf2a92ef27ad1f0c4bbf27e7cf1d877f3c3c509e202b8c33bc09f)) (jI 2827026 0xe6d6f19b5bc4e6f755170fd94d9825525df2a92efa9b5bc89b5bf736b7a9525defd68f1312efdfe7ce304a37bcbe9b5bf80bf36b78147))) (nHr 0x24dadf04dadfa284f11525df1525dfa4dadf2a92ef27ad1f0c4bbf27e7cf1d877f3c7d0104e023ac545c09f))) (nRn 0x360209e6284f11a92ef8d4977cc9b5be09b5bf226d6f9936b7cd525de6c87ff1625df99f9f3c7b0efef2fe6d6fe64dadf918677826f)))))) (nHr 0x49b5be09b5bf652a822a4bbe2a4bbf49b5be4f0bfe0c33be0f5a3e30fefe55e97e2d3bfe7b3cc74fc09f))
  ⟨⟨⟨⟨q0,⟨q1,q2⟩⟩,⟨⟨q4,q6⟩,⟨q8,q9⟩⟩⟩,⟨⟨⟨q11,q12⟩,⟨q15,q16⟩⟩,⟨⟨q17,q18⟩,⟨q19,q20⟩⟩⟩⟩,⟨⟨⟨⟨q22,q28⟩,⟨q29,q31⟩⟩,⟨⟨q32,q34⟩,⟨q36,q38⟩⟩⟩,⟨⟨⟨q39,q40⟩,⟨q41,extra42⟩⟩,⟨⟨extra43,extra45⟩,⟨extra46,extra47⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 125000000 in
private theorem uDx9 {i b v k r e w g a z u n D m t xx0 yn remG remU H oddM remK:ℤ}
 (q0:0 <= i)
 (q1:0 <= i-b)
 (q2:0 <= b)
 (q4:0 <= 1-i-v)
 (q6:0 <= 1-e)
 (q9:0 <= 2*k-w-4*v+3*i-b)
 (q12:0 <= m+i)
 (q19:u <= z+k-r+w/\z+k-r+w <= u)
 (q20:0 <= D+remU)
 (q22:0 <= 1-remU)
 (q25:0 <= remK)
 (q26:0 <= 1-remK)
 (q28:0 <= g-16)
 (q29:z <= 0/\0 <= z)
 (q30:0 <= -v\/0 <= e-1)
 (q31:k <= r-w/\r-w <= k)
 (q32:0 <= r+i+D-g)
 (q35:u <= 0/\0 <= u)
 (q36:0 <= -v\/0 <= r-2)
 (q38:0 <= 1-oddM)
 (q39:0 <= H-m+oddM)
 (q41:0 <= -1-(2022304*i-605536*b-1788864*v+692976*k+626336*r-251536*e-246528*w-643743*g+692976*D+159088*H))
 (extra42:0 <= (-1)-(H)\/0 <= (H)-(0))
 (extra43:0 <= (0)-(v)\/0 <= (v)-(1))
 (extra44:0 <= (-3)-(k-w)\/0 <= (k-w)-(-2))
 (extra45:0 <= (-2)-(u-remU)\/0 <= (u-remU)-(0))
 (extra46:0 <= (0)-(r-g)\/0 <= (r-g)-(1))
 (extra47:0 <= (16)-(g)\/0 <= (g)-(32))
 (extra48:0 <= (0)-(D)\/0 <= (D)-(1))
 (extra49:0 <= (-10)-(m-w-oddM)\/0 <= (m-w-oddM)-(-8))
 (extra50:0 <= (-2)-(k-w)\/0 <= (k-w)-(-1))
 (uiW:0 <= (6)-(r-k-remK)\/0 <= (r-k-remK)-(8))
 (ukR:0 <= (-8)-(m-w-oddM)\/0 <= (m-w-oddM)-(-6))
 (uey:0 <= (-1)-(k-w)\/0 <= (k-w)-(0))
 (extra54:0 <= (-6)-(m-w-oddM)\/0 <= (m-w-oddM)-(-4))
 (extra55:0 <= (0)-(k-w)\/0 <= (k-w)-(1))
 (extra56:0 <= (-4)-(m-w-oddM)\/0 <= (m-w-oddM)-(-2))
 (extra57:0 <= (0)-(r-k-remK)\/0 <= (r-k-remK)-(2))
 (extra58:0 <= (0)-(r-e)\/0 <= (r-e)-(2))
 (extra59:0 <= (-2)-(m-w-oddM)\/0 <= (m-w-oddM)-(0))
 (uig:0 <= (2)-(r-e)\/0 <= (r-e)-(4)):False:=by
 exact ugQ.sumFalse
  (jYC i b v k r e w g a z u n D m t xx0 yn remG remU H oddM remK)
  jNe
  (WD 22 (WD 23 (jI 2695950 0xcdade336b792089e5525dfa82278980a0013d044f19b5bc531d3e7d68f13c2fcd1d83ef4fb9edfc177) (WD 14 (nG 0x81c82e) (WD 24 (WD 25 (nI 0xc23c12832) (WD 26 (WD 27 (jI 529032 0x13cac8f360253605f) (jI 2626316 0x19ab2f99ab2fda92ef81044f812f3565f298e9f27ad1f305cff68ec1f797c30142027b9edfc167)) (jI 2626448 0x9b5be09b5bee93bc26a4bbf2a4bbe2a4bbe09b5be191fc60f5a3e08afde23338e2f094679bce94f454977c1207940c7))) (WD 28 (jI 2958351 0x19b5bc336b78b67f7119ed2f5d9fdc391fc2767f70cdade3f5a3c2da5dfc6185f78d586af793f31d39c72af7830f) (WD 29 (jI 2950159 0x109b5be245ab0c90ff844e94f550ff9687fc122d58661eb47c5b4bbf8bcc3fd19e7d7af1fc647f18e0281ca4ef0830f) (WD 30 (jI 398728 0xe02a00f1fe005d016) (WD 31 (WD 32 (jI 2958222 0x9b5bc08390fa2a4bbecc05004113d08390f9f5a3c1b4bbf87877fe275b5f9e0e2e5cfc2089e04c74fc0f7) (WD 33 (jI 398728 0xe02a00f07e008d016) (WD 34 (jI 2962191 0x536b78f34bf22089e454977e9044f1180a0013c82278f34bf37ad1e2da5dfcbe449f342fd7ddef98e9e24c74fc217) (WD 35 (jI 398728 0xe02a00ef7e00ad016) (WD 36 (jI 2827023 0x336b789cd2fe9044f254977ea089e26028004f4113c4e697f7eb478ed2efed27abf3f224fbb7e4c74f94c74fc237) (WD 37 (WD 38 (WD 18 (nG 0x82482e) (nI 0x824c0884c)) (WD 39 (WD 40 (jI 533898 0x41a44000202c00ecfd023e77) (jI 2957966 0x136b789b5bd1525df3c2ff4602803957be0139b5bd36977f23e99f96937fcec64c74fe3957be05b16e03e03b)) (jI 2966798 0x1e55ef12a4bbc2a92ef16a4bbc10c05026a4bbc76d2efe393d5f066570fbb1ff2af78331d3e03ffbe87f3d6e03dc))) (jI 1544 0x840a2bc3fc16ec))))))) (jI 1032 0x12155e7f9e82cf)))))))) (jI 2626570 0x4d4977c04113ec180a1d4c74f89eb47c60b9fe68ec1f19ab2fbd3f26d6f82cf))
  ⟨⟨⟨⟨⟨q0,q1⟩,⟨q2,⟨q4,q6⟩⟩⟩,⟨⟨q9,q12⟩,⟨q19,⟨q20,q22⟩⟩⟩⟩,⟨⟨⟨q25,q26⟩,⟨q28,⟨q29,q30⟩⟩⟩,⟨⟨q31,q32⟩,⟨q35,⟨q36,q38⟩⟩⟩⟩⟩,⟨⟨⟨⟨q39,q41⟩,⟨extra42,⟨extra43,extra44⟩⟩⟩,⟨⟨extra45,extra46⟩,⟨extra47,⟨extra48,extra49⟩⟩⟩⟩,⟨⟨⟨extra50,uiW⟩,⟨ukR,⟨uey,extra54⟩⟩⟩,⟨⟨extra55,⟨extra56,extra57⟩⟩,⟨extra58,⟨extra59,uig⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 125000000 in
private theorem uDyA {i b v k r e w g a z u n D m t xx0 yn remG remU H oddM remK:ℤ}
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
 (q25:0 <= remK)
 (q26:0 <= 1-remK)
 (q27:0 <= -g\/0 <= -e-1\/0 <= e-1\/0 <= -a-1\/0 <= a-1\/0 <= r-2*g\/0 <= k-r\/0 <= -remK\/0 <= m-2)
 (q28:0 <= g-16)
 (q29:z <= 0/\0 <= z)
 (q30:0 <= -v\/0 <= e-1)
 (q31:w <= 2*g+a-r/\2*g+a-r <= w)
 (q32:0 <= 2*r+i-4*v-w)
 (q33:0 <= 4*g+4*r-2*e+5*i+2-5*w)
 (q34:0 <= -v\/0 <= a-1)
 (q35:0 <= -v\/0 <= 1-a)
 (q36:0 <= oddM)
 (q37:0 <= 1-oddM)
 (q38:0 <= H-m+oddM)
 (q39:0 <= -u\/0 <= r+i-2*g\/0 <= H-m-u+1\/0 <= 2*H-2*m-2*g+r+i+2\/0 <= H-2*r+e+a)
 (q40:0 <= -1-(2022304*i-605536*b-1788864*v+692976*k+626336*r-251536*e-246528*w-643743*g+692976*D+159088*H))
 (extra41:0 <= (2)-(r-k-remK)\/0 <= (r-k-remK)-(4))
 (extra42:0 <= (-1)-(D+u-g)\/0 <= (D+u-g)-(0))
 (extra43:0 <= (0)-(remK)\/0 <= (remK)-(1))
 (extra44:0 <= (-1)-(D)\/0 <= (D)-(0))
 (extra45:0 <= (0)-(2*k-w)\/0 <= (2*k-w)-(1))
 (extra46:0 <= (10)-(r-e)\/0 <= (r-e)-(12))
 (extra47:0 <= (0)-(r-k-remK)\/0 <= (r-k-remK)-(2))
 (extra48:0 <= (8)-(r-e)\/0 <= (r-e)-(10))
 (extra49:0 <= (16)-(g)\/0 <= (g)-(32))
 (extra50:0 <= (-1)-(m)\/0 <= (m)-(0))
 (uiW:0 <= (0)-(t)\/0 <= (t)-(1))
 (ukR:0 <= (0)-(i)\/0 <= (i)-(1))
 (uey:0 <= (6)-(D+u-g)\/0 <= (D+u-g)-(7))
 (extra54:0 <= (9)-(D+u-g)\/0 <= (D+u-g)-(10))
 (extra55:0 <= (-2)-(r-k-remK)\/0 <= (r-k-remK)-(0))
 (extra56:0 <= (32)-(g)\/0 <= (g)-(48))
 (extra57:0 <= (30)-(r-e)\/0 <= (r-e)-(32))
 (extra58:0 <= (48)-(g)\/0 <= (g)-(64))
 (extra59:0 <= (40)-(r-e)\/0 <= (r-e)-(42))
 (uig:0 <= (64)-(g)\/0 <= (g)-(80))
 (extra61:0 <= (25)-(D+u-g)\/0 <= (D+u-g)-(26))
 (extra62:0 <= (80)-(g)\/0 <= (g)-(96))
 (extra63:0 <= (-1)-(2*k-w)\/0 <= (2*k-w)-(0))
 (extra64:0 <= (0)-(a)\/0 <= (a)-(1))
 (extra65:0 <= (1)-(2*k-w)\/0 <= (2*k-w)-(2))
 (extra66:0 <= (5)-(xx0)\/0 <= (xx0)-(6))
 (extra67:0 <= (-20)-(m-w-oddM)\/0 <= (m-w-oddM)-(-18))
 (extra68:0 <= (11)-(H)\/0 <= (H)-(12))
 (extra69:0 <= (0)-(yn)\/0 <= (yn)-(1))
 (uj4:0 <= (20)-(r-e)\/0 <= (r-e)-(22))
 (uju:0 <= (0)-(m)\/0 <= (m)-(1))
 (extra72:0 <= (0)-(v)\/0 <= (v)-(1))
 (extra73:0 <= (4)-(D+u-g)\/0 <= (D+u-g)-(5))
 (extra74:0 <= (3)-(D+u-g)\/0 <= (D+u-g)-(4))
 (extra75:0 <= (4)-(2*k-w)\/0 <= (2*k-w)-(5))
 (extra76:0 <= (11)-(xx0)\/0 <= (xx0)-(12))
 (extra77:0 <= (-15)-(k-g)\/0 <= (k-g)-(-14))
 (extra78:0 <= (40)-(u-remU)\/0 <= (u-remU)-(42))
 (extra79:0 <= (2)-(D+u-g)\/0 <= (D+u-g)-(3))
 (extra80:0 <= (13)-(D+u-g)\/0 <= (D+u-g)-(14))
 (extra81:0 <= (8)-(D+u-g)\/0 <= (D+u-g)-(9))
 (extra82:0 <= (-1)-(t)\/0 <= (t)-(0))
 (extra83:0 <= (-3)-(2*k-w)\/0 <= (2*k-w)-(-2))
 (extra84:0 <= (0)-(b)\/0 <= (b)-(1))
 (extra85:0 <= (-2)-(2*k-w)\/0 <= (2*k-w)-(-1))
 (extra86:0 <= (2)-(2*k-w)\/0 <= (2*k-w)-(3))
 (extra87:0 <= (1)-(D+u-g)\/0 <= (D+u-g)-(2))
 (extra88:0 <= (6)-(xx0)\/0 <= (xx0)-(7))
 (extra89:0 <= (0)-(e)\/0 <= (e)-(1))
 (extra90:0 <= (0)-(r-k)\/0 <= (r-k)-(1))
 (extra91:0 <= (0)-(remU)\/0 <= (remU)-(1))
 (extra93:0 <= (62)-(u-remU)\/0 <= (u-remU)-(64))
 (extra94:0 <= (42)-(r-e)\/0 <= (r-e)-(44))
 (extra95:0 <= (16)-(u-remU)\/0 <= (u-remU)-(18))
 (extra96:0 <= (1)-(t)\/0 <= (t)-(2)):False:=by
 exact ugQ.sumFalse
  (jYC i b v k r e w g a z u n D m t xx0 yn remG remU H oddM remK)
  jNf
  (WD 33 (jI 2896913 0x20cc232f898465fa7ee33ec72a425f4deaf8e9bd5f040413f861197c50104f8bf719f189ddfe299867d41633f99776bf16c143eef7d0104f842f) (WD 33 (nJ7 0x326d6f8936b7e8619ded295417a92ef8d4977f49b5be630cef15497789eb47cd8977ea7e7cf16bb97bbdf80827842f) (WD 33 (jI 3032080 0x43407f27c41745fc1b2ff7d882f845ef9537c6f9537c0aec77f0aec77c4aec77c5b2ff7c5d40d7c504737e4c5357c57e9cfddef95d8ef842f) (WD 33 (WD 35 (WD 21 (nG 0x82ac2c) (WD 21 (nG 0xc0a82a) (WD 21 (WD 36 (jI 3097616 0x8021e70529ecb1908785031f185031f0da2df6611978768b7c270529e285031e24cc33e66ef3e335b10f14f953f773fb45be561197042f) (WD 37 (WD 38 (WD 39 (WD 40 (WD 41 (WD 42 (nGC 0x344760f136977c1c6e2f660e705d525df154977f44dadf371b8bce27d7f949eafdd6fc778fe2a92efbaa4bbee136b7842f) (WD 43 (WD 44 (jI 3159182 0x4301e17fe0d37abe069bd5f6dbb167ac43d5fc8b8cb7e753f3e38de0680bd504f8a3781a6f57ccd37abe60c232fb43df67815f) (WD 46 (jI 524936 0x7b348c52546407ee057) (jI 2758030 0x1cda5df3aa4bbe054977de93d5f9d2fb6525e1136b7c07652e816c9af042cb3e1187f7c30b2cf8c26d6f59e391f5))) (nGC 0x344760f136977c1c6e2fe54977c5525dfd136b7cdc6e2f389f5fe527abf757ec1ce09aa4bbe31de3faaa4bbee136b7842f))) (nJ7 0x10f57a5fb1c7c855f9f3e3525df1a92efe936b7cd5e97e327abf18e0d7984053c68a99eecfdf9f3e2a148fd136b7842f)) (WD 43 (jI 3028110 0x21822a1be1a6f57c1a6f57d861197c910f57d460a17ceafb64aca952f187824f4c78ba8adf8ba8adf8861197dc86927815f) (WD 47 (nB7 0x1e42817212ec7d387070e046f) (WD 41 (WD 48 (nB7 0x1e42817212ebfd483860e04af) (WD 46 (WD 50 (nSD 0x61c14a76bf459f97e8b3e826d6fa0da5dfa09a9be73b8fbd1695fa2cf3077daf8cb915c253e77c026d6f017cc1f0bc0af) (WD 51 (nCV 0x488901b3a5ff00543a5c) (WD 52 (nHy 0xc11d83c06d2efb9525df02a4bbec136b7e093d5f9ccf41453a0c6383e67011f89c6e2f19c047e609b5bed96687815f) (WD 53 (nCV 0x488901b3a1ff00545a5c) (WD 54 (nOO 0x1e4f9814c8490a065ef5) (WD 55 (nB7 0xf2140b909743e84019f860e04af) (WD 56 (jI 3019918 0x1870529cd7e8b3d97e8b3d4136b7c836977d413537ce478fbd1682fd167c41df6bb19722b8253e77a0136b7d983e17815f) (jI 2966543 0x11a8a86e26e975fda6f57c74deafee11978dba5d78c43d5f1a885f4e0a179c8f8807200ef99f978e53bbc667e5e761197042f)))))))) (jI 2696209 0xff7c2a886cb0a42688933f19919f8cc893444b9b5bc7b2c28fd68f2f7dc6393d5fba1f26888746edd99f8ccbcfc665d36b7042f))) (WD 57 (nKF 0x436585109a221d6321219f8cc867e332126888b9b5bc3d961418fd0b87d68f162a1be31014ce3fe9d31264d1116b19097a6d6e085f) (WD 58 (WD 50 (nN3 0x94e2475790304ac48137) (nB5 0x40f311ec48b9f86a4bbe1a92efb49b5be33cc4785b4bbe13d68f9d150de16bea7b8ff85e2bda066c18a45cfde26d6f085f)) (nKF 0x436585109a221d6321219f8cc867e332126888b9b5bc58fd0b87d68f162a1be31014ce37fb2c2aa4d1116b19091a74c45a6d6e085f))))))) (WD 28 (WD 41 (WD 59 (WD 60 (WD 49 (nNz 0x11a5c1d705036afc1bc3671949fc43fee33c1fdc67847484f09d213e19d213c7a3d8b92bf48fe3ddc0f9c4ffa427e0d8a8bd3981a5fbcc0d2f9c7484e085f) (WD 61 (WD 62 (jI 3024146 0x4819371f99716c14aa51dbe13f719f09fb8cf88c9b8fc4c9b8fe3326e3f58b83afa4ddc0fc2d0fcbee0fe47bb3e3c9b8ffaa9476fcd2400fd6326e3e9a3c67f071f) (WD 43 (nNx 0x85c9b8f2b26e3cc528edf09fb8cf84fdc67c59371e119371f8f26e3cbb83af1e06d5fc3724b7ee17ee909e0e4dc782c9b8ff5528edf5a205e0e92007f5a3c67f071f) (nDW 0x2168f62e397075c2de1b399dc3bf07f719e0fee33c2de1b384de1b3e3de1b3a681b57e1784aff70ffa3d8b83bc367f5ee1df96a4fe21fd7c8e58e909c9a3c67f071f))) (jI 3101968 0x10e7484f2207f6e3293f885463ff83fb8cf07f719e8c0fedc35c1d78ef4da5e1b1dd6f70ff3a427ae8c7ff4e880ce58e909c9a3c67f071f))) (WD 44 JA (WD 63 (WD 43 (jI 533771 0x14e016c0e47f0b70aec0e1e3e095f) (WD 64 JB (WD 50 (nHy 0xc11d83c06d2efb9525df02a4bbec136b7e093d5f9c0f631c1e871b8be10514ec4e023f39c047e609b5bed96687815f) (WD 49 (nGC 0x1a1eb4791e8b5fca92ef8aa4bbfa26d6f99e8b5f6861af8c67c3ee77c066c1137c07c09f8735be66f80fb84dadf3b4bbf838f) (nCr 0x43cc47309173f0aa4bbe154977db36b787e62387eb478f1fa178766eef73bf0cd801245cfe678f47ad36b7276977f071f))))) (WD 58 (WD 65 JC (WD 43 (jI 533515 0x809fc059490e37e4dc501ffc79f04af) (WD 64 JD (WD 50 (nCq 0x763f10007508d7d5) JE)))) (WD 43 (jI 533771 0x14e01628e87f70a08dc0e1e3e095f) JF))))) (WD 49 (nGC 0x1a2851792359dec03360baa4bbe2a92efe89b5be68d677d95827e2e9dffb9ff54977c0bfaa4bbee136b7ced2effa1339f82af) JG)) (nRv 0x10ff311cc19b0149173f154977c5525dfd9b5bc7e6238fd68f3c7e85e3b3777baff245cfccf1e8fb4dadd3b4bbf838f)) (WD 45 (WD 66 (WD 41 (WD 44 JH (WD 59 (WD 67 (nDX 0x8c0740a011c9c5fe8f11c1e2278) (WD 49 (jI 3028495 0x1068d949782887abe02e26978c0403923b4deaf82d37abefae32dfb8bfd28807d3fdfd9f2461197cdfdfd9f1c308cbc95c4d2f343fc2fea) (WD 43 (nH6 0x129c48124e4f4047c6c101808137) (nFB 0x68307be115409e72a4bbe0aa4bbea894abe3c2775e0e76cdedf7fda5dfeb136b7c1019b0472a4bbcb09b5bc92a813f8)))) JI)) (nCT 0x21e623860cd802922e7e0aa4bbe0aa4bbe6cdade1fd68f0f1fa1783b3777b7dff6977fc49173f0cf1e8f2d36b713e623b8)) (WD 41 (WD 68 (nNo 0x21e9756bd87c2a8bc2818f185031e0b56ebf026d6f8ad5baf50f5a3e6da5dfced45d78ed066f6f3eb56ebc1afc2818f785031ee09b5be52ead7838f) (WD 49 (nCT 0x3cf1e8f03cc470c19b00754977c154977cd9b5bc3fad1e1d4d59f067505f6fbfde2be85525df5d525df1d36b713e623b8) (WD 43 (nGN 0x4a69204946a37fd1c043a6c888137) (WD 69 (WD 70 JJ (WD 50 (jI 534029 0x49c0161416171bdff7050b1fc8e1f2238) (WD 71 (WD 52 (jI 398858 0x480aa18dd7f5275b15071138) (nRs 0xf9173c07988e3aa4bbe0d4977cd9b5bc2bed11c1f5a3c4ac6766effd2156174d03ed866c09536b713e623b8)) (nNv 0x78c5ff049a0b9aa4bbc1525de1934170c9a0b8ae861c67ad1e493d5f1b9f9c047e3c6e2e27cc3f00ffd33c0224d05fb136b7021f)))) (nKN 0x41e6238c9173e04a92ef8254977cd4dade1deb47836d2efe2927abf06d45d7b75ffc7a3a79173e2c19b01326d6e25e623b8))))) (nHs 0x207988f180cd822a45cfc1a92ef83525df349b5be2bc7a3c13d68f8e5b70f052267edf7f2f15fe29173f3c4dade49e623f8))) (WD 41 (WD 66 (WD 49 (jI 2831377 0x34f5a38bd16b9819b01d525df154977c936b79936b780afa4f57e2acf1fb7bfda5dfc10fef80f3cdadf59cd6f1ef80f3936b74d3567038f) (nGF 0x10ff311cc19b0149173f154977c5525df29b5bcd36b7afd68f4a4f57e346787b7bfda5dfc10f922e7ee4dadfd9e3d1f69b5ba55ed7038f)) (WD 68 (nR4 0x87a5d5af61f0aa2f0a063c6140c782d5baf109b5bec136b7d56add7a87ad1f36d2efea49eafc6fb347b77f5ab75e0b7c4dadfbc2818f785031ee09b5be507d67838f) (WD 29 JK (WD 49 (nRo 0x7bc7a3c03cc478c066c11ea4bbe0d4977c226d6f8c4dadf2cf5a3e4c9eafc1cd83fb7bfcbc57f0d4977c74dadf9f525df1c4dade48af6bf8) (WD 43 (nCt 0x10a1a125837ff41904504483d) (WD 72 (nR4 0x87a5d5af35ab75f50a063c4a92ef82d5baf109b5bec136b7ec3d68f9b6977f524f57e37d9a3db7fad5baf06be26d6fcde70809c2818f785031ee09b5be507d67838f) (WD 50 (nCu 0x10a1a0a0258377f458f604a483d) (nHw 0xf9173c07988e3aa4bbe0d4977c29b5bc34dade25525de0fad1e27f3e702f1d8f6f7fde2be7c3360129b5bf5d36b712af6bb8)))))))) (nRn 0x43cf311ec066c1548b9f8d4977c6a4bbe44dadf626d6fcb6977c4f5a3eed834f192c17ba7f4dadfba45cfcc2f15f626d6f915ed7838f))))) (WD 41 (WD 39 (WD 42 (nDU 0x688ec1e26d2ef838dc5ecc1ce0817f136b7cdc6e2f389f5fe527abf75bf1de3f8aa4bbeaa92ef8aa4bbee136b7842f) (WD 43 (nHz 0x304760f00da5df784dadf4127abf3abf41453a0631c1e09c047e138dc5e02a4bbe09c047e304dadeb659a1f5) JL)) (WD 28 (jI 2757645 0x1a0c1ef915409ec03360817f136b7ccaa04f312957ddc60cf1bb6e3dd9f9525de2a92efc84dadf3b4bbf838f) (nNU 0x1a07d8f1189778224ebd80cd8205fc9b5beaa92ef1358ffba51e3c625ebeed7ea4bbf226d6f9449d7838f))) JM)) (WD 41 (WD 38 (WD 59 (WD 73 (jI 393995 0x7071a28201dd12df7a037c023f0297) (WD 46 (WD 49 (nIA 0x895572e67f49d16626a) (WD 58 (WD 43 (nH9 0x4532806c01b8f5c621220882025f) (WD 39 (WD 64 (nCV 0x488901b38bff08d02ad6) (WD 50 (nCq 0x44e9fe28750848d5) (WD 74 (nB7 0x6a1a140b9096f7e817f8023f0c04ef) (WD 52 (nH9 0x2299403600dbfa01fe541424e82025f) (nB5 0x40f311eea92ef86a4bbed26d6f8cf311e18fd0b84f5a3e58a86f8c1014ee67e066c12a45cfe62db871a45cfce26d6f085f))))) (WD 28 (nRv 0x10ff311dca92ef8aa4bbfb36b78fcc471fad1e949eafc63f42f73be48b9fd866c073c7a3cc9173f74dadd3b4bbf838f) (nG 0x874838)))) (WD 45 (WD 68 (WD 66 (nR5 0x209756bcc3e154470a063c70a063c30a063c0b56ebd8136b7c2b56ebca1eb47d249eafc28fd0bdbbfd6add78db4bbfbd2ead7821fc2818f7826d6f085f) (nAs 0xc046170c0e21da084)) (WD 43 (nH7 0x4ac8125141b00def404bc5032221012f) (WD 39 (WD 75 (nB7 0x6a1a140b937bf4087c81df070c04ef) (WD 50 (nH7 0x4ac8125141b00db7406381140f21012f) (nB5 0x40f311eea92ef86a4bbed26d6f963f42e13d68f962a1be304053b8df9e623de066c10a45cfe62db871a45cfce26d6f085f))) (WD 66 (nCr 0x43cc4739525df0aa4bbed9b5bc7f5a3c949eafc31fa17b7bfed2efeff311d1245cfd619b00e78f478c9173f3a6d6e085f) JN)))) (WD 68 (WD 66 (jI 2888979 0x412ead7987c2a88e140c78e140c786140c7816add78426d6f9826d6f956add7943d68fa493d5f8546787b77fad5baf1b6977f7a0facfc89b5bf3c2818f7826d6f085f) JN) (WD 40 (jI 263053 0x2802381580def009795520812f) (WD 29 (WD 39 (WD 43 (nOO 0x1a4f2fd04619028122f5) (nKF 0x10f311cea92ef86a4bbe29b5bc69b5bc993d5f87d68f166a6fe57b31ce2feaf6ba29173f3a6d6fc619b00ed70b869173f3a6d6e085f)) (nNu 0xa1d94b8e54977e154977e29b5be34dadf2f897e1293d5fc346787dc5fd4527224583ece4dadfd22688813bacba322c1f674dade3ed2eff075f)) (WD 43 (jI 1419 0x26397f9144101cf5) (jI 2626833 0x40f311eea92ef86a4bbe226d6f989b5be978f4784f5a3e52f15f85523de16f70fb8df8af6be29173f3a6d6fc6066c15a45cfce26d6f085f)))))))) (WD 42 (jI 2888719 0x6921bef2a60b5ed3b4504ca92ef99525df12a4bbfa136b7ce982d79d914ff36d2efea49eafdd6ff59fbf12a4bbe03fc136b7842f) (WD 76 (WD 43 (jI 2966929 0x41e17f89525de0d497781525de09e17f82785fe1318378ada5dfc527abe369f785ff76982d78bbacb805ab75e0a92ef1c4dadcb4b5d1f5) (WD 77 (WD 72 (jI 394250 0x1a86897212dd7c4a073ece052f) (WD 50 (jI 668559 0x1018d5a1418b26a88e4daf41ce80afe017e8137) (jI 2827790 0x7c8b9e03cc471ca92ef82a92ef9b36b783f311c0a4f57e0fad1e0ec6770358777b6bfff3e76a19b0214dadc10bf))) (WD 78 (jI 2962447 0x3460f78aa813b8a92ef89525dfbcae61e29b5bc75409c694abc6da5dfdb5f927abf1a92ee1cae61e107c19b0009f936b7042f) (WD 79 (WD 75 (nB7 0xd4342817212dc7c3a07fe0e052f) (WD 49 (jI 2889231 0x1a486fbc257a0de563905f0ca92ef8254977cd09b5be1abd06f1db4bbf8a49eafdb1fe9cd4ffbc720be58066c14c136b7ae722afea) (WD 50 (jI 533136 0x26006e0952849226d30e2018c09015c12097) (nB5 0x207988f754977c3525df6936b7c67988f0c7e85c27ad1f2c5437c6080a76c7f16dc3839f819b0429173fba45cfce26d6f085f)))) (jI 2958607 0x1f22e781e6239c54977c254977d70f463c336b787e62387eb478691a3fca49eafdb1fc54977961e8c7841f866c09a6d6e085f))))) (WD 43 (WD 58 (nSC 0x89e17f89a92ef07525de06a4bbc1136b78626d6f1eda5dfc593d5f369fd36b7d1b183797becd1e2f7597015ab75e0d49778f136b72e96ba3ea) (WD 78 (jI 3159182 0x2180f0bfec69bd5f134deaf81a6f57d8308cbeb10f57f36be5c65bf03fffb822f23405ea827c51bc0d37abee0c232fb43df67815f) (WD 79 (WD 60 (jI 3163665 0x386815a73c224698f9d3d381f067a703e11234c7c248d31f8648d31f263ed6be3d2b33fdb3fe80cf4f0414743f1c8d31fe130ee40832d790f4448d31ebb149f3ea) (nH5 0x1a0f5a38e3ad6f4976627e65497784a92ef1c75ade040f86bca3ad6f2cc35beb6d2efca49eaf9b1fd305ae5ea57dc07fe07c35f043e566d2e9976627e03fc136b7042f)) (jI 2962702 0x1a307bc2aa04e3033601ca92ef84a92efb536b78e94abc36d2efe524f57ed8ff525dc0a7f5409d7a5f09f926d6e085f)))) (WD 49 (nRn 0xd03ec78b6977c11275f5525df3a92ef8d4977c89b5bec4dadf71dc6799ac7fe64f57eda7d36b7e0d7ea4bbeb8b55f503360813f136b7842f) (WD 78 (jI 2696209 0x87f988eea92ef8d4977ca6d6f34dade757b5c2f1e8f1f5a3cb78af9b4fb5c2e34dadf835f48b9fab7b87d433605a45cfdd36b7042f) (WD 79 (WD 75 (nB7 0xd4342817212dc7c3a07fe0e052f) (WD 44 (nNt 0x100879461234739a12ef53345dea668b9cd0028c246c51848e5da4e7897075f592c17ed9fc65cec8bd98e351848e2e734019fa14b1d9ba105a852c75fa427042f) (WD 58 (WD 50 (nH9 0x2299402418da7824043cb809482025f) (jI 2966799 0x1216c9ae73f719f0bf719f8db26b82ed273c37075e2c960bf6cff6f70f047b31c0dfe134440ed16f92e909e6ed16f8e7484e085f)) (jI 2954513 0x12051848c9ce6825dea6685dea66879cd08bb49cf097075f2c960bf6cff1973b21f6638bce68021f9461238a14b1d48e909f6a14b1d387484f085f)))) (jI 2962449 0x10f7988ee2a4bbe254977c936b79936b79caf6b8deb478db4bbfa927abf6c7fe3d1cb36b7c0d7e45cf96fb347a833605c8b9f3936b7042f))))))))) (WD 28 (WD 49 (WD 80 (WD 42 (nNn 0x684760f11b4bbe09c047d96afd0b9525df12a4bbfa136b7cd3808f9c2364f924f57ee2fc54977821f86ea9e047c136b7842f) (WD 43 (nKL 0x304760f00da5df2ce023f09525df01525df304dadf4127abf361f38dc5fe9c047e541453a0631c1e804dadeb659a1f5) (nKH 0x688ec1e09b4bbe021095e559f1be1aa4bbe0aa4bbe689b5be1a1095e6a4f57ed87f2fa5ffdb3e37cb019b05309b5bd704fbfea))) (nDU 0x68307be455027b00cd82ea92ef8aa4bbfa26d6f995409e6252afbb8c19e376dc7b61f2a4bbc2ef84dadf3b4bbf838f)) (nCr 0x43cc471833601d525df0aa4bbed9b5bc3f311c3f5a3c78fd0bc3b3777b8bf9e3d1f3245cfee48b9f9d36b7276977f071f)) (WD 45 (WD 66 JO (WD 82 (nB8 0x347aa6363fedf9a56138) (WD 43 (nNw 0x22785fe4d497787525de0d4977876add602d5baf15ab758bb88b639eb4786da5dfc70f775c359625daefed5baf84dff759707525de789b5b92f27d6071f) (WD 49 (nHs 0x1ef1e8f00f311e554977c3a92ef83525df349b5be39eb47c993d5f834d59f6f7f978afe1a92ef96066c14c4dade49e623f8) (jI 2696719 0x87988e3aa4bbe0d4977cd9b5bc2bc7a3c1f5a3c4b5c2e06db8737bfef15f429173f2c3360169173f1d36b713e623b8))))) (WD 66 (nGG 0x34c1ef08aa04f3066c03aa4bbe154977c536b78d36b79729578f09dd7873b66f6fbfda5dfda54977ec9b5bfba6d6e4dc56e071f) (WD 49 (nRy 0x79e3d1e07988e18336006a92ef86a92ef82a92ef8536b7869b5bc5fad1e1d9b07f06c2b3f6fbfde2be85525df1c9b5bf5d36b712af6bb8) (nRo 0x81e623c6033608f525df06a4bbe1136b7c626d6f92f1e8f04f5a3e3aa47bc16f70fb7dfcbc57f0a45cfc74dadf9e9173f1c4dade48af6bf8)))))) (WD 49 (jI 2811150 0x6fd8e09b4bbe0224ebcd9b006a92efcc4dadf191275e31ac7fce9ed3f866553f73ff54977eaa92efa426d6f085f) (nJ8 0x103cc47980cd83726d6f8cf311e178f4784f5a3e52f15f84b6e1e14899fb9ffa45cfeb525df0a45cfce26d6f085f))) (jI 2696209 0x10fd961484d11267e33233f199126889736b78f65850be15447d68f2f7dc619d3143f7be1d7fac6425d6321224d111536b7042f)))) (WD 21 (nG 0x82ac10) (WD 21 (WD 45 (WD 83 (WD 41 (WD 38 (WD 46 (WD 39 (WD 68 (nDX 0x8c0381a05008e4e27f5ac0c466a) (WD 84 (WD 40 (nCV 0x48195c2ff69282e12a2a) (WD 43 (jI 2966416 0x1fb6977859393b549778549778d93938d939396ca4ba52077f727abe359e7011f826eb2727cbb66fd566d27c71b8ba89b5b810f) (WD 64 (nBZ 0x104ee2bfd9d63e14c768dea) (WD 50 (nNv 0x1db4bbc164e4e6a92ef05497786c9c9c364e4e2d9497252077f393d5f1acf9c047e04fecda4febb66fd459393ebc6e2e5136b7021f) (nNV 0x1a3d68f27a2d7f54977c6a4bbfa4dadf56d2efd93537dacfb7c07c21f819b05d510bfaa0affb136b7817f7a2d782af))))) (WD 43 (nGN 0x959024a283601adf007f4057c0c888137) (nJ8 0x81e623dd525df0d4977da4dadf2c7e85cf150df182029dacfd22e7e13d68f84ff819b04e2db87589b5bee7988f055f)))) (WD 24 (WD 49 (nKG 0xd0f5a3c47a2d798066c119be03e354977c2a92efb44dadf7a186be18cf87dcffcdf01f98735beb09b5be3b4bbf94f45af055f) (nCr 0x21e6238c19b00a48b9f85525df0aa4bbed9b5bcf8fd0bc3b3777b5bffad1e087f245cfe678f47ad36b7476977f2f988e055f)) (nG 0x8a6830))) (WD 84 (nJ8 0x681f63c2da5df0224ebcc066c13d4977c3525df6936b7e327abf6b3fa92ef84d63fe127f3da7fc89b5bee893af055f) (jI 2696462 0x21e6238c19b00f525df0d4977db36b78af1e8f3de2be1b5c2e6b3f48b9f87d68f049fdb70eca6d6ebf988e055f))) (nNW 0x1a07d8f08c4bbc0893af3019b06e4dadf2aa4bbd29478f0c4bd7dadfcd63fe167f525df489b5bee893af055f)) (nB5 0x207988f3019b04a9173f0d4977c3525df6936b7caf1e8f3978afc25b70f0a44cfdadfcf5a3e14fe9173f789b5bee7988f055f)) (WD 37 (WD 38 (WD 57 (WD 41 (nKH 0x688ec1e09b4bbe021095e300cd823aa4bbe0aa4bbe689b5be8a4f57ed6ff04fbff32fa5fdfb3e37c7b3e37c709b5bd74212bea) (nHs 0x207988f180cd822a45cfc1a92ef83525df349b5be2c7e85c13d68f8b150df0c1014ee3ff16dc3be9173f3c4dadeb9e623ea)) (WD 44 (jI 2962702 0x1a307bc2aa04e3033601ca92ef84a92efb6be9979d295786da5dfca49eafdc7fea4bbb34be13ea4dadd7aa04e055f) (WD 39 (WD 81 (nB7 0x583a140b936ff414fc1c3806fc82af) (WD 41 (WD 46 (nN5 0x45c67f32609a0d03a7caa) (nB5 0x3db4bbe03cc47980cd827a92ef86a4bbf53d68fa64f57ee3fe178afaeca4bc64dadf2c8d1fcf2347f389b5bee7988f055f)) (WD 43 (jI 393869 0x2a007c90526ef405f002f61032409b) (nB5 0x40f311ec48b9f86a4bbe1a92efcdb4bbe13d68f9db069e192c17b8ff85e2bf24dadf0819b0469173f789b5bee7988f055f)))) (WD 66 (WD 41 (WD 59 (WD 67 (nDX 0x8c0740a011c9c5fe8f11c1e3e6a) (WD 49 (jI 3028495 0x1068d949782887abe02e26978c0403923b4deaf82d37abefae32dfb5bfc3fc2fef4a201f4ff7f67c918465f37f7f67c70c232f5d7134bea) (WD 43 (nH6 0x129c48124e4f4047c6c101808137) (nFB 0x68307be115409e72a4bbe0aa4bbe689b5be3894abe4a4f57e0b8c19edeffda5dfed019b0472a4bbcb09b5bd72a813ea)))) (nFB 0x68307be115409e300cd823aa4bbe0aa4bbe689b5be3894abe3b8c19e0ddb71edf7fda5dfcd2a4bbf309b5bd72a813ea)) (nCT 0x21e623860cd802922e7e0aa4bbe0aa4bbe6cdade1fd68f0f1fa1783b3777b7dff6977fc49173f0cf1e8f2d36b72fe623aa)) (WD 41 (WD 68 (jI 2889233 0x825d5af187c2a88f0a063c185031e02d5baf3026d6f82b56ebc50f5a3e1b6977f1493d5f836a2ebdbbfeb56ebf585031e3c2818f1c136b7ae9756bea) (WD 49 (nHs 0x1ef1e8f00f311e3019b047a92ef83525df349b5be39eb47c993d5f834d59f6f7f978afe1a92efaf525df1c4dadeb9e623ea) (WD 43 (nGN 0x4a69204946a37fd1c043a6c888137) (WD 69 (WD 70 (nB8 0xb2a637bfec79a543ab2a) (WD 50 (jI 534027 0x127005851c6ff7054b8b82e1f3e2a) (WD 71 (WD 52 (jI 398858 0x480aa18dd7f5275b15071f2a) (nRs 0xf9173c07988e3aa4bbe0d4977cd9b5bc2bed11c1f5a3c4ac6766effd2156174d03ed866c09536b72fe623aa)) (nNv 0x78c5ff049a0b9aa4bbc1525de1934170c9a0b8ae861c67ad1e493d5f1b9f9c047e3c6e2e27cc3f00ffd33c0224d05fb136b7021f)))) (nKN 0x41e6238c9173e04a92ef8254977cd4dade1deb47836d2efe2927abf06d45d7b75ffc7a3a79173e2c19b01326d6e5de623aa))))) (jI 2696719 0x87988e1833600a9173f06a4bbe0d4977cd9b5bc2bc7a3c1f5a3c4b5c2e06db8737bfef15f629173f3d36b72fe623aa)))))) (nNW 0x340fb1e118977811275e603360dc9b5be55497784d63fe74a3c78625ebeed7f525df489b5bee893af055f)) (WD 41 (WD 38 (WD 77 (WD 42 (jI 2888975 0x3490df78a982d79a768a08ca92ef8ca92ef84a92efb426d6f9ec8a7f8db4bbf9493d5fbadff59fbf09525df7826d6fbd305af055f) (WD 43 (nSD 0x3090df7ebb313f22a4bbe054977f026d6fd36977f424f57e6b7cffe07d5305af043d5ce87441b8a78bb313f00fc09b5bc10f) (nJ8 0x6860f7c4aa04f754977c3525df6936b7cb27abf092957c6894af0efa0bdb5fcfcf9e10fe066c1989b5beeaa04f055f))) (WD 44 (WD 78 (jI 2962702 0xd183de1550271819b00e54977c254977dba937bce94abc36d2efedafe49eafc3525dc107f95cc3ea4dadd7aa04e055f) (WD 79 (WD 60 (jI 3098128 0x348ec1c0b69778027011f18b57e847a92ef03525de150dd53c726d6f2327abe6b7f84fbf8b54977430dd53eea1baa7ae26d6e5c9c047ea) (WD 76 (jI 132743 0x2082801b6ffb15) (WD 43 (nH5 0x1a0f5a38e3ad6f4976627e65497784a92ef1c75ade040f86bca3ad6f2cc35beb6d2efca49eaf9b1fd305ae5ea57dc07fe07c35f043e566d2e9976627e03fc136b7042f) (WD 49 (nKH 0x688ec1e09b4bbe021095e559f1be1aa4bbe0aa4bbe689b5be8a4f57ed6ff04fbfc72fa5ffbb3e37cb019b05309b5bd74212bea) (nHs 0x207988f3aa4bbe0d4977cd26d6f8b1fa1704f5a3e2c5437c304053b63fc5b70fda45cfcb03360969173f1c4dadeb9e623ea))))) (jI 2962446 0x68c1ef15502730336039525df12a4bbfa9b5bce94abc6da5dfd72b987b63fa92ee1a5f09e167c9b5b80bfd502702af))) (WD 39 (WD 68 (nDX 0x8c0381a05008e4e27f5ac0c466a) (WD 46 (WD 49 (nN5 0x4455703fcc3a160d48caa) (WD 43 (nH7 0x4ac812686c037bd012f120c10221012f) (WD 75 (nB7 0x6a1a140b937bf40ffc1c3008fc82af) (WD 50 (nH7 0x4ac812686c036dd018e0448306a1012f) (nB5 0x40f311eea92ef86a4bbf378f4784f5a3e52f15f85523de16f70fb9df819b0429173f4936b7da9173f389b5bee7988f055f))))) (WD 49 (nKN 0x34f5a382f45ae1819b003df01e0ca92ef8254977d96d2efe2927abf6cff9cd6f6fbe03c2cc35bf0d36b79526d6e5fd16baa) (nKN 0x41e62386066c01ca92ef8254977d57ad1e0db4bbf8a49eafdb3ffe3d1dbc8b9f0b7d9a3c34dade3645cf8726d6e5de623aa)))) (WD 66 (WD 49 (nKH 0x68a145e12359de300cd821aa4bbe1aa4bbe0aa4bbe689b5be795827e0ba77fed6ff099cfe1da5dfe154977df09b5bd746b3bea) (nCT 0x21e623860cd803aa4bbe0aa4bbe6cdade1fd68f0f1fa1783b3777b7dff6977f849173f4cf1e8f0c9173f1d36b72fe623aa)) (WD 82 (nB8 0x347aa6363fedf9a56f2a) (WD 43 (nNw 0x89e17f93525de1d497783525de1dab7580b56ebc56add62ee22d8e7ad1e1b6977f2c9eaf830f775dadfed5baf84dff759707525de789b5baef27d6055f) (WD 49 (nHs 0x1ef1e8f00f311e554977c3a92ef83525df349b5be39eb47c993d5f834d59f6f7f978afe1a92ef96066c14c4dadeb9e623ea) (jI 2696719 0x87988e3aa4bbe0d4977cd9b5bc2bc7a3c1f5a3c4b5c2e06db8737bfef15f429173f2c3360169173f1d36b72fe623aa)))))))) (nNW 0x340fb1e118977811275e603360dc9b5be55497784d63fe74a3c78625ebeed7f525df489b5bee893af055f)) (nB5 0x40f311e6033609ea4bbe1a92efb49b5be578f4784f5a3e52f15f84b6e1e14899fbaffa45cfce9173f389b5bee7988f055f)))) (WD 41 (WD 84 (WD 38 (WD 39 (WD 40 (WD 46 (nA3 0xf0b8c143854242c805510cdc271c36) (jI 2626832 0x681f63c2da5df0224ebcc066c13d4977c3525df1136b7cc4dadf59ac7fd327abf6b3fa92ef84bfe2d57c29b5bfb89b5bee3b8cf055f)) (WD 24 (WD 65 (jI 3372560 0x246a8cf0f05da6028769bd5f03a6f57c176980a0dda60286ae3f2e0f7196fcd67f64b3f4e5bca3549dda602b2418157015faa882c6119791887abff0) (WD 43 (jI 3159437 0x41836525e0221eaf9cd37abe034deafae49b09e32e32df9acfeda5ffe418465faada6254514e78f0299b53ca0c232f043f) (WD 64 (jI 3028494 0x41a36525e0a21eaf814cda9e734deaf82d37abeae737cf92b8cb7ed67f69bd5f9461197c1de605fa659082530c232f5e99b53ea) (WD 50 (jI 3159181 0x10c1b292f0221eafb9a6f57c0d37abf724d84f32e32df9acfdb4bff812f0c232f84539e3f56d312b4a66d4f5061197821f) (jI 3028494 0x41a36525e0a21eaf80b89a5e734deaf82d37abeb87f85f8eb8cb7ed67ffdfd9f9461197dd0201c95528807cb0c232f5d7134bea))))) (WD 46 (nID 0x14e2bfdcb91aa760b2a) (jI 3097616 0x2b4515382a3c67e062e8abcfdc67e2fdc67e5d213e6e909f592ae58cb7703fb59f7ee33f097f2c841227484ff239cd0d7484f017fa298a02af)))) (WD 66 (WD 49 (jI 2831889 0x1a7ad1c17a2d70c0cd801ef80f06a92ef82a92ef849b5bc326d6f2a93d5f82acf1fb7bff6977f877c07879b5be2ce6b78b26d6e5e9ab3aa) (nRy 0x43cc470c19b005245cfc154977c154977c29b5bc34dade2fd68f1293d5f8346787b7bff6977f849173f1c9b5bf2cf1e8f2d36b72eaf6baa)) (WD 68 (nNp 0x104bab5e30f85511e140c7830a063c05ab75e084dadf1826d6f8ab56ebc50f5a3e1b6977f1493d5f837d9a3dabff0a063df5ab75f689b5bf5c136b7ae83eb3ea) (WD 29 JK (WD 49 (nRo 0x7bc7a3c03cc478c066c10ea4bbe1d4977c1a92ef844dadf189b5be59eb47c993d5f839b07f6f7f978afe1a92ef8e9b5bf5c4dadeb8af6bea) (WD 43 (nCt 0x10a1a125837ff41904504483d) (WD 72 (nNp 0x104bab5e1ad5baf2a140c78254977c05ab75e084dadf1826d6f961eb47c36d2efe2927abf06fb347b57fe140c7aeb56ebf5136b7e1bce1014c136b7ae83eb3ea) (WD 50 (nCu 0x10a1a0a0258377f458f604a483d) (nHw 0x3e45cf01e6238ea92ef83525df0a6d6f0d36b7895497783eb478778ec7837055f6fbfde2be7c3360129b5bf5d36b72eaf6baa))))))))) (jI 2696207 0x1a1f638589770224ebd8336064dade69b5bd2a92ef1d63fd3f9f385c44dee97d36b7fb525df94dadc05fddc6702af)) (WD 83 (jI 2626832 0x81e623cc066c13d4977c3525df1136b7cc4dadf4bc7a3ce5e2bf0aa47bc2dee1f6b3f48b9f84f5a3e12fe9b5bfb89b5bee2bdaf055f) (WD 39 (WD 68 (nDX 0x8c0381a05008e4e27f5ac0c466a) (WD 65 (WD 40 (jI 2757648 0x686a27e21897782d6c3ec8ae70baa4bbe2a92ef92d6c3ecb5b0fc9525de2d3de7c8fcf9edffd1db3f04ff6b61fcb2e25fa136b7842f) (WD 43 (jI 3027854 0x4608a86fcea2b7e5a6f57c34deafe18465f4887abf460a17cd6f90d24f04fdb25654ba8adf8a5e30f093d31f4308cbc10f) (jI 2627088 0x681f63c2449d79d525df06a4bbe1224ebc6449d792da5df04d63fe493537c1587bfb57fcc4bbf28ee33e7893af86066c14c4dade10bf))) (WD 43 (jI 2893199 0x2291174390ea18b80ea18b8111743a1da4e780b83af8a4b05f801ecc79adfd43df77a22e8710e909fa8a30911828947287484f043f) (jI 2893326 0x1102d935e73f719f05fb8cfa6ed273c12e0ebe2c960bf041ecc7b5bfcda2dfca3a427eb02688a38dee1f2c3a427ae5b26bea)))) (WD 66 (jI 2827792 0x43cc470c19b00754977c154977c29b5bc34dade2fd68f1293d5f8346787b57fc9173f8f6977fa49b5bf2cf1e8f2d36b72eaf6baa) (nHw 0x43cc470c19b007a92ef83525df0a6d6f0d36b78978f4783eb47896b85c0aa47bdabfe9173f8ef15f529b5bf5d36b72eaf6baa))))) (jI 2626833 0x40f311e6033609522e7e1a92ef86a4bbe226d6f989b5be978f4784f5a3e52f15f85523de16f70fba7fa6d6fce9173f789b5bee2bdaf055f))) (WD 21 (jI 3158926 0x8c0785ff8d61d09269bd5f269bd5f069bd5fc18465f617559f310f57f39f1c6f1fb822f3bbcd37abe418465e02fa7c51bc0af) (WD 21 (WD 38 (WD 59 (WD 40 (WD 83 (jI 2888974 0x1e8fd0bc071b8bcca84804e54977c254977da136b7c671b8bd364e4fc649eafdadfe316ff855fbe80df6826d6fb9525df055f) (WD 42 (jI 2757902 0x1a23b0784da5df038dc5e660e704ea92ef85525df689b5be371b8bc713ebfa527abf75bf8ef1fe2136b7dd525df055f) (WD 60 (WD 58 (WD 62 (jI 3102225 0x79b4bbc00c3fbc3678f803aa4bbc0aa4bbc1765a7c13b2d3f87d969f2a93d5f35bfd5fb8fe9d949783ecb4ff0f50d5e7d7e6d7d1765a79754977aa) (WD 28 (WD 39 (WD 43 (jI 263559 0xe2fec0e41088b5) (jI 525064 0x9011746cd0a3afeb60287)) (WD 49 (jI 3634706 0x3b1a3fca90a130fbf769523cbfbe1a7a703f829e9c0fe12a876105543b0c1aa87610eb94e0526a2a627fb5bfc8c0562e9ce3dba0c550ec3c1214bfaf4e4797f7df2a87602732e07ff8) (jI 2888974 0x1409d29eb0d8b5d85525df85525dfc49d29e8cbeddca527abf86b3c7fb83f89b5bfc9b16bb88881790a2b13daed2eff071f))) (nG 0x838874))) (WD 46 (nCV 0x48194fb397fe85d05c50) (jI 3098129 0x51a28a9c05478cfc031745539fb8cfc17ee33f0ba427c11d213f87d213e55bb81fdadff4e5ccb5d213fc3a298a2f2c841239eefa8a2e909e5dfb8cfea))) (WD 57 (WD 43 (jI 398860 0x9802840602170338dfec51babaa) (nDU 0x688ec1e26d2ef838dc5fca92ef8aa4bbfa26d6f9b8dc5e713ebfca4f57eeafd839c158ef1ff426d6f02fea92ef82af)) (nN1 0xad1160f84f70053bf719f0fee33e47cf4ea59f3d3a913a427c6f70050e0ce49b351e33fd77703f389ff9e9d4d5fb8cf021f7c0db5f47484f042f))))) (WD 43 (nHz 0x304760f00da5df39525df01525df304dadf232cd0f1927abf38bf38dc5ef41453a2631c1e604dadeb9c047f5) (WD 39 (WD 64 (jI 2889230 0xf47e85e01c6e2f38a92ef8254977cd09b5be19c6e2f0e316ff8b64e4fc324f57ee07f7d01bf4aa12014c136b7ae54977ea) (WD 50 (jI 2888845 0x1823b0780da5df72a4bbe054977d826d6fa32cd0f324f57e703d8c707ea0a29da38dc5ea09b5bee7011f815f) (WD 86 (nAD 0x47204872025b1ff51d9508e2a) (WD 46 (WD 52 (jI 3232655 0x535acb0c1077daea0b0bbf60b0bbe20b0bbf75679e4930e31196ab9ae391dcd5782c2ef821f584829019e0d4660e729f46acf3810f) (WD 87 (WD 83 (jI 2889230 0xf47e85e01c6e2f38a92ef8254977cd09b5be19c6e2f26c9c9f8649eafda9fefa037c78c5bffeaa120194136b7ae54977ea) (WD 53 (nFB 0x688ec1e09b4bbe038dc5e72a4bbe0aa4bbe689b5be1b8dc5e1c4fafe4a4f57ee5ff8ef1fc160e706509b5bd754977ea) (WD 54 (nHz 0x304760f00da5df39525df01525df304dadf4127abf35bf659a1fc41453a0631c1ed38dc5e504dadeb9c047f5) (nFB 0x344760f04da5df01c6e2f39525df05525df344dadf0dc6e2f0e27d7f2527abf6a7fc778fe107f60e706909b5bd754977ea)))) (WD 83 (nDU 0x807f9160fa07652ef54977e3525dfe936b7e67652e8aa4bbee5153b99f9f3e2a7610b51f04d115ce25f90c7e26d6f842f) (WD 54 (nHz 0x304760f00da5df39525df01525df304dadf4127abf353f631c1e3659a1fc41453ae38dc5e504dadeb9c047f5) (WD 55 (jI 394762 0x4e40a011c812e87f40874472a) (WD 56 (nSD 0x30e0a53b5fa2cfcbf459f4136b7d06d2efd04d4df35bcc1f0bc0d71f7a2d0bf459e023c1df6be32e457094f9df009b5bc10f) (jI 2897422 0x20d1150de1374baf3b4deaf83a6f57cd308cbe1b74baf0621eaf825442fc93050bee47f0403930929ddf2c61197ae19f97ea))))))) (jI 2950416 0x67bce10101d94bb24d11134d8ce43525dfc334445936b7f19d94bb19eb47f29926071c9eaff6abf9a2204ffd2efbdc89b5bfbd36339055f))))) (WD 24 (WD 83 (WD 49 (jI 2810895 0x37ec709b4bbe0449d7d2a4bbe6a92ef8aa4bbfa26d6f991275f69ed3f8ccaa7ed6fc6b1ff087ea92efde6c0027e136b7842f) (nCr 0x21e6239848b9f85525df0aa4bbed9b5bc3f311cb8fd0bc3b3777b5bffad1e087f245cfd619b00e78f47ad36b7476977f061f)) (WD 64 JP (WD 50 (nHz 0x304760f00da5df39525df01525df304dadf4127abf35bf659a1f2631c1e438dc5e841453b004dadeb9c047f5) (WD 49 (jI 3237391 0x106a3f42e0b6f19714aa44df0f4deaf03a6f578d308cbc1ede32e36e32df35bfd0c35f5e810ef910403900aa9137df18465c8c43d5ff0) (nCr 0x43cc47309173f0aa4bbe154977db36b787e62387eb479293d5f863f42f737f0cd801245cfe678f47ad36b7476977f061f))))) (WD 64 JP (WD 50 (nHz 0x304760f00da5df39525df01525df304dadf4127abf381f631c1e438dc5e841453b004dade8659a1e29c047f5) (WD 28 (WD 49 (jI 3237391 0x106a3f42e0b6f19714aa44df0f4deaf03a6f578d308cbc1ede32e36e32df38bfd021df22080720155226fbe308cb89887abf8e861afb0) (nCr 0x43cc47309173f0aa4bbe154977db36b787e62387eb479293d5f863f42f737f0cd801245cfe678f47ad36b7276977f071f)) (WD 45 (WD 66 (nKH 0x687ad1e11e8b5e72a4bbe0aa4bbe5a186be089b5be8a4f57edf7fda5dfdf019b049430d7cb0e6b7cb09b5bc93d16bcd37c07ea) (nAs 0xc0830d102a21da884)) (WD 66 (jI 3237136 0x435467870bbcc773b4deaf074deaf08c232f18c232f56e32df37dfc43d5fdabb517a20807212c232fae308cb937d4a38eacf1f8ac7661f055f) (jI 2958608 0x3d4678783cc4738a92ef84a92ef8a6d6f1a6d6f2fd68f2493d5fb7dfeca4bf699b07f8866c0489b5bfba6d6e4abdae6c886df055f)))))))))) (WD 24 (WD 49 (WD 83 (jI 2827790 0x3e45cf01e623860cd803aa4bbe0aa4bbe6cdade0fcc4716fb447838f1a7b5bffd68f5e54977e69b5b9191a3ff0) (WD 80 (WD 42 JQ (WD 43 (nHy 0x608ec1e036977d67011f89525df02a4bbec136b7e093d5f9adf659a1e471b8bc0f7ce023f541453a0c6383e0136b7821f) (nGC 0xd11d83c4da5df04212beacf8df354977c5525dfd136b7cd084afd49eafdadf827dfea5f4bf83dfb3e37ec066c1027e136b7842f))) (nDU 0x34183df22a813d8066c1754977c5525dfd136b7ccaa04f312957ddc60cf1bb6e3db0f9525de177c26d6f023fb4bbf830f))) (nCT 0x21e623860cd802922e7e0aa4bbe0aa4bbe6cdade0fcc4707eb47878fd0bc1d9bbbdc5fe78f47a648b9fbe9b5b91da5dff0)) (WD 28 (WD 49 (WD 80 (WD 42 JQ (WD 43 (nKL 0x304760f00da5df2ce023f09525df01525df304dadf4127abf361f38dc5fe9c047e541453a0631c1e804dade8659a1f8) (nKH 0x688ec1e09b4bbe021095e559f1be1aa4bbe0aa4bbe689b5be1a1095e6a4f57ed87f2fa5ffdb3e37cb019b05309b5bd104fbff0))) (nDU 0x68307be455027b00cd82ea92ef8aa4bbfa26d6f995409e6252afbb8c19e376dc7b61f2a4bbc2ef84dadf3b4bbf838f)) JG) (WD 45 (WD 66 JO (WD 68 (jI 2888720 0x43d2ead7b0f8551785031e30a063c16add7e04dadf15ab75ea1eb47cdb4bbf9da8baf1da0cdede7d6add7845f04dadf29756bf6140c782af) (WD 49 (nCT 0x3cf1e8f03cc470c19b00354977c354977c154977cd9b5bc3fad1e1d4d59f067505f6fbfde2be85525df7d36b713e623b8) (WD 43 (nGN 0x4a69204946a37fd1c043a6c888137) (WD 69 (WD 70 JJ (WD 50 (jI 534028 0x24e00b0a0b0b8deffb82858feac1baa) (WD 71 (WD 52 (nB8 0x480aa18dd7f5275b2f0d2a) (nRs 0xf9173c07988e3aa4bbe0d4977cd9b5bc2bed11c1f5a3c4ac6766effd2156174d03ed866c09536b713e623b8)) (nNv 0x78c5ff049a0b9aa4bbc1525de1934170c9a0b8ae861c67ad1e493d5f1b9f9c047e3c6e2e27cc3f00ffd33c0224d05fb136b7021f)))) (nKN 0x41e6238c9173e04a92ef8254977cd4dade1deb47836d2efe1da8baf0768337b77ffc7a3a79173e2c19b01326d6e25e623b8)))))) (WD 66 (nGG 0x34c1ef08aa04f3066c03aa4bbe154977c536b78d36b79729578f09dd7873b66f6fbfda5dfda54977ec9b5bfba6d6e4dc56e071f) (WD 68 (nNp 0x104bab5e30f85511e140c7830a063c05ab75e084dadf1826d6f8ab56ebc50f5a3e1b6977f0efb34783c7853dbcfeb56ebed136b7eb826d6f2507d679b0a063ea) (WD 29 JK (WD 49 (nRy 0x79e3d1e07988e18336006a92ef86a92ef82a92ef8536b7869b5bc5fad1e1d9b07f06c2b3f6fbfde2be85525df1c9b5bf5d36b712af6bb8) (WD 43 (nCt 0x10a1a125837ff41904504483d) (WD 72 (nNp 0x104bab5e1ad5baf2a140c78254977c05ab75e084dadf1826d6f961eb47c36d2efe1df668f078f0a7b71fd6add7ea26d6fc379c2029826d6f2507d679b0a063ea) (WD 50 (nCu 0x10a1a0a0258377f458f604a483d) (nHw 0xf9173c07988e3aa4bbe0d4977c29b5bc34dade25525de0fad1e27f3e702f1d8f6f7fde2be7c3360129b5bf5d36b712af6bb8)))))))))))) (WD 83 JR (WD 39 (WD 42 (jI 2757901 0x344760f09b4bbe071b8bccc1ce0dc4dadf1b8dc5e389f5fd293d5fbadfc778fe754977d2136b7dd525df055f) (WD 43 (jI 2889100 0x1823b07806d2efbc26d6fa093d5f9adfb2cd0f04ff41453a0631c1e238dc5e02a4bbe404dadeb9c047f5) (nNU 0x1a183df25502781ef26d6f9aa813c5c60ce24a55f51150f991295dd5f819b05c73aee3525df9136b7842f))) (WD 28 (jI 2757645 0x1a0c1ef915409ec03360817f136b7ccaa04f312957e527abf171833dd8f9525de2a92efc84dadf3b4bbf838f) (nNU 0x1a07d8f1189778224ebd80cd8205fc9b5beaa92ef1358ffc9f9f3c528f1eecfea4bbf226d6f9449d7838f))))) (WD 21 (WD 85 (WD 41 (WD 83 (nNV 0x3fc9173e07988f603360cd4977f49b5be67988f154977b978afc54855e322a7f6aff525df33d68f863f136b7842f) (WD 39 (WD 42 (nKG 0x688ec1e136977c0e371799839c14aa4bbed136b7c6e37178e27d7f4a4f57ed5fea92ef855fc778fe154977de136b7dd525df055f) (WD 43 (nHy 0x608ec1e036977e0a92efb04dadf824f57e6afca92ef8b2cd0f04fe828a7418c70784e023f138dc5ea09b5bee7011f815f) (nNV 0x1a183df255027810fa92efe936b7cd5409e2e30671252afa88a87cc894aed5fea4bbe14fc0cd82e39d77b136b7842f))) (WD 28 (nDU 0x68307be455027b00cd832a92efe89b5be6550279894abeee30678ddb71ed5fd525df0b7e54977d84dadf3b4bbf838f) (nNV 0x340fb1e2312ef0449d7b019b066a4bbfa4dadf55497789ac7fdd28f1e312f5f6aff525df0cfe26d6f9449d7838f)))) (nB5 0x207988f3019b04a9173f1d4977da4dadf19e623c2f1e8f09eb47ca5e2bf096dc3c29133f6affa92ef857fa45cfde26d6f085f)) (WD 38 (WD 39 (WD 88 (nIB 0x10cc3a04872025afff5840786e2a) (WD 41 (WD 40 (WD 83 (jI 2888975 0x1e8fd0bc071b8bcca84804e54977c254977da136b7c671b8bd364e4fc649eafdadfe316ff853f9525df0be80df6826d6fb9525df055f) (WD 42 (nKG 0xd11d83c26d2ef81c6e2f3307382754977c2a92efb44dadf1b8dc5e389f5fd293d5fbadfc778fe154977de136b7dd525df055f) (WD 43 (WD 44 (jI 3159182 0x2180f0bff069bd5f034deafb6dd8b3d621eafe45c65bf35be87becf04df9f1c6f03405ea827c51bc0d37abee0c232fb34deaf815f) (WD 46 (jI 525960 0x1c7fde4408c05024144655) (jI 2758030 0xe6d2ef9d525df02a4bbef49eafcd6fcf1c8f049f6ca4bc226d6f80eca5d02d935e085967c230fef9426d6f5c2cb3f5))) (nGC 0x1a23b0789b4bbe0e3717f2a4bbe2a92efe89b5be6e37179c4faff293d5fbabf60e704d525df18ef1ff426d6f02fea92ef82af)))) (WD 43 (nHy 0xc11d83c06d2efb9525df02a4bbec136b7d1966879927abf3abe828a7467011f8318e0f038dc5ea09b5bee7011f815f) (WD 64 (jI 2889231 0x1e8fd0bc038dc5e71525df04a92ef9a136b7c338dc5e1c62dff16c9c9f8649eafdc0fefa037e954240219525df3c136b7ae54977ea) (WD 50 (nHy 0xc11d83c06d2efb9525df02a4bbec136b7d1966879927abf381ec6383f50514ec4e023f138dc5ea09b5bee7011f815f) (WD 86 (nIB 0x11c8121c8096c7fd476460308e2a) (WD 46 (WD 52 (jI 3232655 0x535acb0c1077daea0b0bbf5d1413e20b0bbf75679e4930e31196ab9ae391dcd5782c2ef87394f8107ac241480cf06a3356acf3810f) (WD 87 (WD 83 (jI 2889231 0x1e8fd0bc038dc5e71525df04a92ef9a136b7c338dc5e4d9393f0c93d5fb53fdf406f8f18b7ffd542402a9525df3c136b7ae54977ea) (WD 53 (nKG 0xd11d83c26d2ef81c6e2f72a4bbe154977da26d6f8dc6e2f1c4fafe949eafdcbfe3bc7f0b07383554977de136b7dd525df055f) (WD 54 (nKL 0x304760f00da5df39525df01525df304dadf4127abf35bf659a1fc41453a0631c1eb9c047e138dc5e504dadeb9c047f5) (nKG 0x688ec1e136977c0e3717b9525df0aa4bbed136b7c6e37178e27d7f4a4f57ed4ff1de3f841fb07383954977de136b7dd525df055f)))) (WD 83 (nDU 0x807f9160fa07652ef54977e3525dfe936b7e67652e8aa4bbee5153b99f9f3e2a7610b51f04d115ce25f90c7e26d6f842f) (WD 54 (nKL 0x304760f00da5df39525df01525df304dadf4127abf353f631c1e3659a1fc41453ac9c047e138dc5e504dadeb9c047f5) (WD 55 (nDX 0x9c8140239025d0fe810cc0c472a) (WD 56 (nSD 0x30e0a53b5fa2cfcbf459f4136b7d06d2efd04d4df35bcc1f0bc0d71f7a2d0bf459e023c1df6be32e457094f9df009b5bc10f) (nNV 0x34307be4aa04fea92ef8d4977f49b5be6aa04f16d2ef892957e49a9be21150f71fe066c1043e312efb136b7842f))))))) (jI 2950417 0x67bce10101d94bb24d11134d8ce43525dfc334445936b7f19d94bb19eb47f29926071c9eaff6abf9a2204ffd2efbd4d36339789b5bfbd36339055f))))))) (WD 76 (WD 78 (jI 2950418 0x681d94bb24d110e997b2434d8ce43525dfc334444a318b90936b7f19d94bb0bce10109eb47f29926076abf9a224c684fe8d18c5c845fa65ec9789b5bf085f) (WD 43 (jI 533392 0x8c69502292412444d578a607020f8a414f) (nB5 0x207988f6245cfc3525df0d4977da4dadf19e623c2f1e8f09eb47ca5e2bf1a44cfdb2fcb6e1e117e066c11a45cfde26d6f085f))) (WD 46 (WD 43 (jI 2626704 0xa5b26b9f0529c13820e1525df05b26ba936b7ca5d5ae07ad1f2a89ef801c05cd4fad935c14f89465c9d94ba3c14a77136b7821f) (WD 47 (nB7 0xf2140b909763e9c387806fe02af) (WD 58 (WD 50 (nH9 0x451c2500d8038fe5c1204909026f) (nJ7 0x10f3cc47e245cfc6a4bbe3525dfd26d6f99e623c64f57e27ad1f59a9bfba1f03360b84053e522e7e635c2fb136b7842f)) (nKF 0x436585109a221d6321219f8cc867e332126888b9b5bc593d5f87d68f166a6fee47fb2c2aa4d1102405392b19091af56c5a6d6e085f)))) (jI 2950419 0x681d94bb24d110e997b2434d8ce43525dfc334440136b7f3136b7f38a293b0bce10109eb47f299260718d09fd6a3f9a225d36b7f83bfa97a3b4a65ec9789b5bf085f))))) (WD 24 (WD 41 (WD 59 (WD 40 (WD 60 (WD 49 (jI 3102226 0x8697075c0a06d5f81bc3670ca4fe20ffb8cf03fb8cf047484f04e909f067484f0f47b1712bf48fe1eee07ce27fe909f81b151793981a5f7c7484e5e60697ea) (WD 61 (WD 62 (nGM 0x10acf1fc677e2e0954db03e12a4bbc12a4bbc2acf1fc25678ff8eb3c7f2f815bf2493d5f385fd19e1e1d678ffeaa6d81f8e87e5e0ddfefe5ab3c7e8b6977e061f) (jI 2888979 0x1149d29ea89d29eb21309b85525df85525df889d29e893a53d8c9d29eacbeddca527abf86b3c7fb83f89b5bf093a53d0ce94f7ac2613788881790b6567beed2eff061f)) (jI 3101968 0x439d213c881fdb8ca4fe21518ffe0fee33c1fdc67a303fb70d7075e4eee07c17a6d2f70bf3a427ae8c7ff4e880ce58e909d1a3c67f061f))) (nN1 0xad1160f84f70053bf719f0fee33e47cf4ea59f3d3a913a427c6f70050e0ce49b351e33fd77703f389ff9e9d4c13fbe06dae2fdc67ac7484f042f)) (WD 43 (nKL 0x304760f00da5df39525df01525df304dadf232cd0f1927abf38bf38dc5ef41453a19c047e0631c1e604dadeb9c047f5) (WD 83 (WD 49 (nKG 0xd1428bc48d677b9525df0aa4bbed136b7c68d677942673f3a4f57e12b04fdcefd525df580cd83309b5be3b4bbf95525df055f) (nCr 0x21e6239848b9f85525df0aa4bbed9b5bc3f311cd49eafc31fa17b59ffad1e087f245cfd619b00e78f47ad36b7476977f061f)) (WD 64 (nNn 0xd08ec1e236977c13808ff1525df12a4bbfa136b7cd3808f9c2364f924f57ee07e1baa7829f5abf42e2a4bbec136b7842f) (WD 50 (nKL 0x304760f00da5df39525df01525df304dadf4127abf35bf659a1f2631c1e438dc5e841453a89c047e704dadeb9c047f5) (WD 49 (jI 3098129 0x41b1736e0510f57c048e1af39a6f57c169bd5f0b08cbc36119781308cbf14c26d3c31bd5f12b8cb7ee2ff2cfedf44403900e1dd8fbec232e5f0eec7ea) (nHx 0x21e6239848b9f85525df0aa4bbe29b5bc69b5bc126d6fcaaf6b87eb478ef8ca7871940f73bf0cd801245cfe678f47ad36b7476977f061f))))))) (WD 49 (jI 2811407 0x1bf638136977c0224ebc6cd803aa4bbe0aa4bbe689b5be191275e18d63fe3a7b4fe0ccaa7ee7ff54977df09b5bd754977ea) (nCT 0x21e623860cd802922e7e0aa4bbe0aa4bbe6cdade0fcc4707eb47878fd0bc1d9bbbdc5fe78f47a648b9fbe9b5b91da5dff0))) (nCr 0x43cc47183360149173f0aa4bbe154977db36b787e62387eb478f1fa178766eef75ff245cfc678f47ad36b7476977f061f)) (WD 28 (WD 41 (WD 59 (WD 60 (WD 49 (jI 3102226 0x8697075c0a06d5f81bc3670ca4fe20ffb8cf03fb8cf047484f04e909f067484f0f47b1712bf48fe1eee07ce27fe909f81b151793981a5f7c7484e5e60697ea) (WD 61 (WD 62 (jI 3024146 0x4819371f99716c14aa51dbe13f719f09fb8cf88c9b8fc4c9b8fe3326e3f58b83afa4ddc0fc2d0fcbee0fe47bb3e3c9b8ffaa9476fcd2400fd6326e3e9a3c67f071f) (WD 43 (nNx 0x85c9b8f2b26e3cc528edf09fb8cf84fdc67c59371e119371f8f26e3cbb83af1e06d5fc3724b7ee17ee909e0e4dc782c9b8ff5528edf5a205e0e92007f5a3c67f071f) (nDW 0x2168f62e397075c2de1b399dc3bf07f719e0fee33c2de1b384de1b3e3de1b3a681b57e1784aff70ffa3d8b83bc367f5ee1df96a4fe21fd7c8e58e909c9a3c67f071f))) (jI 3101968 0x10e7484f2207f6e3293f885463ff83fb8cf07f719e8c0fedc35c1d78ef4da5e1b1dd6f70ff3a427ae8c7ff4e880ce58e909c9a3c67f071f))) (WD 44 JA (WD 63 (WD 43 (jI 534027 0x127005981c8ff05b829d80e0f4faa) (WD 64 JB (WD 50 (nHy 0xc11d83c06d2efb9525df02a4bbec136b7e093d5f9c0f631c1e871b8be10514ec4e023f704dadf0cb343ca7011f815f) (WD 49 (nGC 0x1a1eb4791e8b5fca92ef8aa4bbfa26d6f99e8b5f6861af8c67c3ee77c066c1137c07c09f8735bf6136b7ced2effa6f80f82af) (nCr 0x43cc47309173f0aa4bbe154977db36b787e62387eb478f1fa178766eef73bf0cd801245cfe678f47ad36b7276977f071f))))) (WD 58 (WD 65 JC (WD 43 (jI 534027 0x12700585090e37f84dc14fe0f4faa) (WD 64 JD (WD 50 (nCq 0x763f1000750c2135) JE)))) (WD 43 (jI 534027 0x127005851d0ff705021b80e0f4faa) JF))))) (WD 49 (nGC 0x1a2851792359dec03360baa4bbe2a92efe89b5be68d677ea4f57e25609fb9df54977c0ff84dadf3b4bbfb84ce7eaa92ef82af) (nCT 0x21e623860cd802922e7e0aa4bbe0aa4bbe6cdade0fcc4707eb47878fd0bc1d9bbbdc5fe78f47a648b9fbe9b5b89da5dff8))) (nRv 0x10ff311cc19b0149173f154977c5525dfd9b5bc7e6238fd68f3c7e85e3b3777baff245cfccf1e8fb4dadd3b4bbf838f)) (WD 45 (WD 66 (WD 41 (WD 44 JH (WD 59 (WD 67 (nDX 0x8c0740a011c9c5fe8f11c649b2a) (WD 49 (jI 3028495 0x1068d949782887abe02e26978c0403923b4deaf82d37abefae32dfb8bfd28807d3fdfd9f2461197d50c232f257134bc70ff0bf17f7f67ea) (WD 43 (nH6 0x129c48124e4f4047c6c101808137) (nFB 0x68307be115409e72a4bbe0aa4bbea894abe3c2775e0e76cdedf7fda5dfeb136b7c1019b0472a4bbcb09b5bc92a813f8)))) JI)) (nCT 0x21e623860cd802922e7e0aa4bbe0aa4bbe6cdade1fd68f0f1fa1783b3777b7dff6977fc49173f0cf1e8f2d36b713e623b8)) (WD 41 (WD 68 (jI 2889233 0x825d5af187c2a88f0a063c185031e02d5baf3026d6f82b56ebc50f5a3e1b6977f0ed45d783b419bdbcfeb56ebf585031e7826d6f252ead79b0a063ea) (WD 49 (nCT 0x3cf1e8f03cc470c19b00754977c154977cd9b5bc3fad1e1d4d59f067505f6fbfde2be85525df7d36b713e6238d54977ea) (WD 43 (nGN 0x4a69204946a37fd1c043a6c888137) (WD 69 (WD 70 (nB8 0xb2a637bfec79a5439d38) (WD 50 (jI 534029 0x49c0161416171bdff7050b1fc8e641baa) (WD 71 (WD 52 (jI 398858 0x480aa18dd7f5275b15190d2a) (nRs 0xf9173c07988e3aa4bbe0d4977cd9b5bc2bed11c1f5a3c4ac6766effd2156174d03ed866c09536b713e623b8)) (nNv 0x78c5ff049a0b9aa4bbc1525de1934170c9a0b8ae861c67ad1e493d5f1b9f9c047e3c6e2e27cc3f00ffd33c0224d05fb136b7021f)))) (nKN 0x41e6238c9173e04a92ef8254977cd4dade1deb47836d2efe1da8baf0768337b77ffc7a3a79173e2c19b01326d6e25e623b8))))) (nHs 0x207988f180cd822a45cfc1a92ef83525df349b5be2bc7a3c13d68f8e5b70f052267edf7f2f15fe29173f3c4dade49e623f8))) (WD 41 (WD 66 (WD 49 (jI 2831377 0x34f5a38bd16b9819b01d525df154977c936b79936b780afa4f57e2acf1fb7bfda5dfc10fef80f3cdadf59cd6f5936b74d35676ef80f02af) (nGF 0x10ff311cc19b0149173f154977c5525df29b5bcd36b7afd68f4a4f57e346787b7bfda5dfc10f922e7ee4dadfd9e3d1f69b5ba55ed7038f)) (WD 68 (jI 2889235 0x209756bc61f0aa23c2818f06140c780b56ebc109b5be304dadf156add78a1eb47c36d2efe2927abf06fb347b77fd6add7da26d6fc785031e7826d6f2507d679b0a063ea) (WD 29 JK (WD 49 (nRo 0x7bc7a3c03cc478c066c11ea4bbe0d4977c226d6f8c4dadf2cf5a3e4c9eafc1cd83fb7bfcbc57f0d4977c74dadfae26d6f2457b5e6d4977ea) (WD 43 (nCt 0x10a1a125837ff41904504483d) (WD 72 (jI 2889235 0x209756bc35ab75e542818f04a92ef80b56ebc109b5be304dadf2c3d68f86da5dfc524f57e0df668f6dffad5bafd44dadf86f38404385031e7826d6f2507d679b0a063ea) (WD 50 (nCu 0x10a1a0a0258377f458f604a483d) (nHw 0x3e45cf01e6238ea92ef83525df0a6d6f0d36b7895497783eb478778ec7837055f6fbfde2be7c3360129b5bf5d36b712af6bb8)))))))) (nRn 0x43cf311ec066c1548b9f8d4977c6a4bbe44dadf626d6fcb6977c4f5a3eed834f192c17ba7f4dadfba45cfcc2f15f626d6f915ed7838f)))))) (WD 41 (WD 83 JR (WD 39 (WD 42 (jI 2757902 0x1a23b0784da5df038dc5e660e706e26d6f8dc6e2f1c4fafe949eafdd6fe3bc7f0aa4bbe554977d2136b7dd525df055f) (WD 43 (nHz 0x1823b07806d2efbc26d6fa093d5f9adfb2cd0f04ff41453a0631c1e09c047e138dc5e02a4bbe404dadeb9c047f5) JL)) (WD 28 (jI 2757645 0x1a0c1ef915409ec03360817f136b7ccaa04f312957ddc60cf1bb6e3dd9f9525de2a92efc84dadf3b4bbf838f) (nNU 0x1a07d8f1189778224ebd80cd8205fc9b5beaa92ef1358ffba51e3c625ebeed7ea4bbf226d6f9449d7838f)))) JM))) (WD 41 (WD 38 (WD 39 (WD 73 (jI 393995 0xe0e3450403ba25bef40ffc60277) (WD 57 (WD 84 (jI 2958862 0xf519e1e07988e1833600e54977c12a4bbe8f988e0fd68f0bb292fc324f57ed67f910dbfa99b07fbd36b72f36b7aa) (WD 46 (nAs 0xc04901985c21c8c0e) (nJ8 0x81e623cc066c13d4977c3525df89e623c2f1e8f09eb47ca5e2bf18d70bdacfd22e7e12fea91efc89b5bee4dadf055f))) (WD 84 (WD 40 (WD 83 (jI 3159566 0x83436525e0910f57c06da5ff8cffff691cd37abe09a6f57d16da5ff9a5c65bf6b7fdb42ebf31a6f57c37cfc6f3418465eb861197ea) (WD 42 (jI 3159310 0x10d0d949784887abe06da5ff99fffed2734deaf84d37abf16da5ff8eda175e92e32dfb8ff8d37abfb7cfc6f88308cbee18465f055f) (WD 43 (jI 3159437 0x41836525e0221eaf9cd37abe034deafbcb8cb7e6b3fb697ff0493613c13fd6d312a08a73c7894cda9e5061197ac308cbf5) (jI 3159310 0x10d0d949784887abe06da5ffb8d37abe134deafc5b697fe3b685d7a4b8cb7ee3fe34deafdbfffda4b7cfc6f68308cbee18465f055f)))) (WD 43 (jI 3159181 0x10c1b292f0221eafb9a6f57c0d37abf724d84f32e32df9acfdb4bff828f5b4c4a94539e3c14cda9ea0c232fb0c232f815f) (WD 64 (jI 3159310 0x10d0d949784887abe06da5ffb8d37abe134deafc5b697fe3b685d7a4b8cb7ee07f7cfc6f68d37abf6ffff6998308cbee18465f055f) (WD 50 (jI 3028365 0x8306c1a7a1a6f57c0d37abe9443d5f0dbd4a78c60a17cd67e9689fe786089ed80011553117f794308cbd6308cbf5) (WD 83 (nJ9 0x3c9173e01e623cea92ef83525df44f311e0a468fcb4b03f8320eef6b3f9eb47f30bc579a066c1844dadeb936b7ea) (WD 51 (jI 3159566 0x83436525e0910f57c06da5ff9c69bd5f04d37abe8b6d2ffc3b685d7925c65bf71ff8d37abcbbe7e3782ffff698418465eb861197ea) (WD 52 (jI 3028365 0x8306c1a7a1a6f57c0d37abe9443d5f28c142f9acfd2d13f82dea53fd00022a0c3044f5b117f794308cbd6308cbf5) (jI 2897166 0x21a360d3c50405bdda6f57c3a6f57e30405bc310f57c22d6bfd260a17dacfd1cfcf83ff8201c9ca12e7f58c232fb98465f055f)))))))) (WD 58 (WD 43 (jI 394377 0x4532377f297101a11026f) (WD 83 (nJ9 0x40f311e754977c1a92efa27988f05b4bbe593537c16c1a7b57fd22e7e09eb47f30bc57b6066c14c4dadeb936b7ea) (WD 64 (WS 13 7 0x42a3818872c4030420acc33) (WD 50 (nT 0x22703f928507484127) (nJ9 0x40f311e754977c1a92efa27988f05b4bbe09eb47c926a6f82d834f6affa45cff50bc579a066c1844dadeb936b7ea))))) (WD 89 (WD 68 (jI 393995 0x7071a28201dd389e809f2087c60277) (WD 43 (nCt 0x10a320109367f648f4a0d045035) (nJ9 0x40f311e754977c1a92efa6da5df04f5a3e493537c16c1a7b57fd22e7f99e623c10bc57b6066c14c4dadeb936b7ea))) (nHw 0x21e623860cd803d4977c1a92ef8536b7869b5bc4b6977c1f5a3c4cd4de05b069ed37f4dadf929173fcd5ed7025e2baf4dadc10bf)))))) (WD 24 (WD 83 (nRx 0x7c8b9e07988e3066c03aa4bbe154977e3e6239a93d5f864436f6b3ff5a3c15fe54977ad36b746468ff2cdade055f) (WD 84 (WD 59 (WD 62 (jI 3294605 0x143008befe0258827c6bacf8a8ce8a09f01d1413ea12ec57c865a31f9acfb3631bf58a73c7c42c9e0fe52f9b5f5cbe6d7f5) (WD 49 (jI 3024399 0xc69071a684c11f3a55014a786a92efe0aa4bbfa2c11f3a6a4f57fb5bfc8c486e902688b1497239d3a0294f7c2205e51da5dff14440bcea) (WD 43 (jI 3101966 0x120c9b8f320209e0fee33c1fdc67a2c9b8f0d7075e4eee07c181b57f707f3a427b30104f2c881783df923dda3c67f061f) (nCr 0x43cc47309173f0aa4bbe154977e3e62387eb479293d5f868cf0f73bf245cfd619b00e78f47ad36b7476977f2cdade055f)))) (nFB 0x68307be115409e300cd823aa4bbe0aa4bbe895409e1894abe4a4f57e0c2775ee27f2a4bbf309b5bd1da5dfc5136b7ea)) (nRx 0x43cc471833601d525df0aa4bbf1f311c3f5a3c949eafc346787b57f922e7e167e78f47ad36b7476977f2cdade055f))) (WD 28 (WD 84 (WD 59 (WD 62 (jI 3294605 0x143008befe0258827c6bacf8a8ce8a09f01d1413ea12ec57c865a31f9acfb3631bf58a73c7c42c9e0fe52f9b5f5cbe6d7f5) (WD 49 (jI 3024399 0xc69071a684c11f3a55014a786a92efe0aa4bbfa2c11f3a6a4f57fb85fc09a22c525c8e74e80a53df088179276977fc723121b14440bcea) (WD 43 (jI 3101966 0x120c9b8f320209e0fee33c1fdc67a2c9b8f0d7075e4eee07c181b57f707f3a427b30104f2c881783df923d5a3c67f071f) (nCr 0x43cc47309173f0aa4bbe154977e3e62387eb479293d5f868cf0f73bf245cfd619b00e78f47ad36b7276977f6cdade055f)))) (nFB 0x68307be115409e300cd823aa4bbe0aa4bbe895409e1894abe4a4f57e0c2775ee27f2a4bbf309b5bc9da5dfcd136b7ea)) (nRx 0x43cc471833601d525df0aa4bbf1f311c3f5a3c949eafc346787b57f922e7e167e78f47ad36b7276977f6cdade055f)) (WD 66 (nFB 0x68307be115409e300cd823aa4bbe0aa4bbea894abe4a4f57e0c2775edeffda5dff52a4bbcb09b5bc92a813cd136b7ea) (WD 84 (WD 89 (WD 68 (jI 2889232 0x209756bc61f0aa23c2818f06140c780b56ebce5ab75e287ad1f0db4bbf877d9a3c1e3c29ed67f85031efad5baf08bf826d6f252ead79a136b7ea) (WD 49 (nRy 0xf3e15440d9614213444153f1990d3f199053f199049a2227eb47876526f41af11f5bcfe4d1103efb8d0a7e332fa6d6e2765851b36b7aa) (WD 43 (jI 394639 0x10a1a12010940355f74419045045035) (nJ9 0x3c9173e01e623cea92ef83525df4d525de09eb47c778ec7837055f6fbf978afed03360a626d6f24f311e6936b7ea)))) (nHw 0x1f22e780f311c3066c01ea4bbe0d4977c29b5bc34dade25525de0fad1e1de3b1e0dc157da7fe9b5bfb6f15f041fd36b712af6bb8)) (nJ9 0x207988f180cd823d4977c1a92efa6f1e8f04f5a3e48d70bc1548f7b57fd22e7f1978afc20fe26d6f24f311e6936b7ea)))))) (nNW 0x340fb1e118977811275e603360ed1275e15497784d63fe93f3e785c44deecff525df489b5bee4dadf055f)) (nB5 0x40f311e6033609522e7e1a92ef86a4bbf13cc4785e3d1e13d68f94bc57e1548f785bdc3eebfe9173f789b5bee4dadf055f)))))))))) (jI 2695951 0x43f988ec19b02a45cfcd4977cd4977c06f9b5bcfcc47178f479f5a3d6f15f36b85c6db873b9e9173f69b5b8217)) (jI 3032077 0x21a211a7e23754de113c23ec417c22f7ca9be37ca9be047d78bcfc57ca9bc53eb5fdd617bbc67e14fddff95d8ef842f)))))
  ⟨⟨⟨⟨⟨⟨q0,q1⟩,⟨q2,⟨q3,q4⟩⟩⟩,⟨⟨q5,⟨q6,q9⟩⟩,⟨q10,⟨q11,q12⟩⟩⟩⟩,⟨⟨⟨q13,q15⟩,⟨q16,⟨q17,q18⟩⟩⟩,⟨⟨q19,⟨q20,q22⟩⟩,⟨q25,⟨q26,q27⟩⟩⟩⟩⟩,⟨⟨⟨⟨q28,q29⟩,⟨q30,⟨q31,q32⟩⟩⟩,⟨⟨q33,⟨q34,q35⟩⟩,⟨q36,⟨q37,q38⟩⟩⟩⟩,⟨⟨⟨q39,⟨q40,extra41⟩⟩,⟨extra42,⟨extra43,extra44⟩⟩⟩,⟨⟨extra45,⟨extra46,extra47⟩⟩,⟨extra48,⟨extra49,extra50⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨uiW,ukR⟩,⟨uey,⟨extra54,extra55⟩⟩⟩,⟨⟨extra56,⟨extra57,extra58⟩⟩,⟨extra59,⟨uig,extra61⟩⟩⟩⟩,⟨⟨⟨extra62,extra63⟩,⟨extra64,⟨extra65,extra66⟩⟩⟩,⟨⟨extra67,⟨extra68,extra69⟩⟩,⟨uj4,⟨uju,extra72⟩⟩⟩⟩⟩,⟨⟨⟨⟨extra73,extra74⟩,⟨extra75,⟨extra76,extra77⟩⟩⟩,⟨⟨extra78,⟨extra79,extra80⟩⟩,⟨extra81,⟨extra82,extra83⟩⟩⟩⟩,⟨⟨⟨extra84,⟨extra85,extra86⟩⟩,⟨extra87,⟨extra88,extra89⟩⟩⟩,⟨⟨extra90,⟨extra91,extra93⟩⟩,⟨extra94,⟨extra95,extra96⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
theorem uBRr {j:ℕ} {i b v k r e w g a z u n D m t xx0 yn H:ℤ}
 (ft:Frame j 0 i b v k r e w g a z u n D)
 (hj:4<=j) (mid:Middle69 i v k r e w g a)
 (ml: -i<=m) (tl: -i<=t) (rt:t+2*xx0=r) (xx:0<=xx0)
 (yn₀:0<=yn) (yn₁:yn<=1) (factor:a+m=2*t+yn)
 (special:0<g -> e=0 -> a=0 -> r<2*g -> k<r -> (r-k)%2=1 -> 2<=m)
 (floor:m-(m-w)%2<=H)
 (fee:0<u -> r+i<2*g -> min (min (m+u-1) (m+g-(r+i)/2-1)) (2*r-e-a)<=H) :
 0<=2022304*i-605536*b-1788864*v+692976*k+626336*r-251536*e-246528*w-643743*g+692976*D+159088*H:=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have gd:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have zd:8∣z:=dvd_trans (show (2:ℤ)^3∣2^j from pow_dvd_pow _ (by omega)) zd
 obtain ⟨ms,mt,mz,ma⟩:=mid
 norm_num at ord cs
 by_contra! bd73
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·refine uDx7 (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) (H:=H) (oddM:=((m-w)%2)) (remK:=((r-k)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear * - ii; omega
  ·clear * - bi; omega
  ·clear * - bn; omega
  ·clear * - vn; omega
  ·clear * - iv; omega
  ·clear * - en; omega
  ·clear * - eu; omega
  ·clear * - rn; omega
  ·clear * - ki; omega
  ·clear * - so; omega
  ·clear * - an; omega
  ·clear * - ml; omega
  ·clear * - tl; omega
  ·clear * - yn₀; omega
  ·clear * - yn₁; omega
  ·clear * - rt; omega
  ·clear * - factor; omega
  ·clear * - lo; omega
  ·clear * - ; omega
  ·clear * - ms; omega
  ·clear * - mz; by_contra! nope; have :=mz (by omega) (by omega) (by omega); omega
  ·clear * - ; omega
  ·clear * - ; omega
  ·clear * - g0; omega
  ·clear * - wi; omega
  ·clear * - z3 vn iv ii; omega
  ·clear * - z3 vn iv ii; omega
  ·clear * - zl; omega
  ·clear * - ; omega
  ·clear * - ; omega
  ·clear * - floor; omega
  ·clear * - bd73; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
 ·refine uDx8 (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) (H:=H) (oddM:=((m-w)%2)) (remK:=((r-k)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear * - ii; omega
  ·clear * - bi; omega
  ·clear * - bn; omega
  ·clear * - iv; omega
  ·clear * - eu; omega
  ·clear * - ki; omega
  ·clear * - so; omega
  ·clear * - zn; omega
  ·clear * - ml; omega
  ·clear * - yn₀; omega
  ·clear * - yn₁; omega
  ·clear * - rt; omega
  ·clear * - factor; omega
  ·clear * - ord; omega
  ·clear * - lo; omega
  ·clear * - ; omega
  ·clear * - ge gd; omega
  ·clear * - zz; omega
  ·clear * - far; omega
  ·clear * - far; omega
  ·clear * - far; omega
  ·clear * - far; omega
  ·clear * - ; omega
  ·clear * - floor; omega
  ·clear * - fee; by_contra! nope; have lim:=fee (by omega) (by omega); omega
  ·clear * - bd73; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
 ·refine uDx9 (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) (H:=H) (oddM:=((m-w)%2)) (remK:=((r-k)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear * - ii; omega
  ·clear * - bi; omega
  ·clear * - bn; omega
  ·clear * - iv; omega
  ·clear * - eu; omega
  ·clear * - so; omega
  ·clear * - ml; omega
  ·clear * - ord; omega
  ·clear * - lo; omega
  ·clear * - ; omega
  ·clear * - ; omega
  ·clear * - ; omega
  ·clear * - ge gd; omega
  ·clear * - zz; omega
  ·clear * - ve iv ii; omega
  ·clear * - near; omega
  ·clear * - near; omega
  ·clear * - near; omega
  ·clear * - near iv ii; omega
  ·clear * - ; omega
  ·clear * - floor; omega
  ·clear * - bd73; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
 ·refine uDyA (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (m:=m) (t:=t) (xx0:=xx0) (yn:=yn) (remG:=(g%16)) (remU:=(u%2)) (H:=H) (oddM:=((m-w)%2)) (remK:=((r-k)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
  ·clear * - ml; omega
  ·clear * - tl; omega
  ·clear * - yn₀; omega
  ·clear * - yn₁; omega
  ·clear * - rt; omega
  ·clear * - factor; omega
  ·clear * - ord; omega
  ·clear * - lo; omega
  ·clear * - ; omega
  ·clear * - ; omega
  ·clear * - ; omega
  ·clear * - special; by_contra! nope; have lim:=special (by omega) (by omega) (by omega) (by omega) (by omega) (by omega); omega
  ·clear * - ge gd; omega
  ·clear * - zz; omega
  ·clear * - ve iv ii; omega
  ·clear * - high; omega
  ·clear * - high; omega
  ·clear * - high; omega
  ·clear * - high iv ii; omega
  ·clear * - high iv ii; omega
  ·clear * - ; omega
  ·clear * - ; omega
  ·clear * - floor; omega
  ·clear * - fee; by_contra! nope; have lim:=fee (by omega) (by omega); omega
  ·clear * - bd73; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
  ·clear * - er gd zd; omega
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsHPayNon73
section ProofsZhPayLst73
set_option maxHeartbeats 18500000
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
open ProximityPrize.SubmissionBinaryLower.ugQ
set_option maxRecDepth 22000
set_option maxHeartbeats 125000000 in
private theorem uDyO {i b v k r e w g a z u n D remU remA remT height c y stepD remN:ℤ}
 (q0:0 <= i)
 (q1:0 <= i-b)
 (q2:0 <= b)
 (q3:0 <= v)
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
 (q17:0 <= g-1\/0 <= -g-1\/0 <= -r\/0 <= r-2\/0 <= -w\/0 <= w-2)
 (q21:0 <= remT)
 (q22:0 <= 1-remT)
 (q23:g <= 0/\0 <= g)
 (q24:0 <= r+i-w)
 (q26:0 <= -v\/0 <= r-2)
 (q27:0 <= -v\/0 <= -w)
 (q29:0 <= D+k-r+w\/0 <= D-k+r-w)
 (q30:0 <= -v\/0 <= k-1+2*w\/0 <= 2*k-2-r+2*w)
 (q43:0 <= z-e-u-1\/0 <= y+e+u-z)
 (q44:0 <= e+u-z\/0 <= y-e-u+z+2)
 (q47:0 <= -1-(55100*i-54813*v+24900*k+20400*r-9100*e-4400*w-23200*g+11300*D+13600*y))
 (extra48:0 <= (-4)-(e+u-z-remT)\/0 <= (e+u-z-remT)-(0))
 (extra50:0 <= (2)-(r-e)\/0 <= (r-e)-(4))
 (uiW:0 <= (-8)-(e+u-z-remT)\/0 <= (e+u-z-remT)-(-4))
 (uey:0 <= (-6)-(u-z-remU)\/0 <= (u-z-remU)-(-4))
 (extra54:0 <= (0)-(v)\/0 <= (v)-(1))
 (extra55:0 <= (0)-(e+u-z-remT)\/0 <= (e+u-z-remT)-(4))
 (extra56:0 <= (-2)-(r-e)\/0 <= (r-e)-(0)):False:=by
 exact ugQ.sumFalse
  (jYG i b v k r e w g a z u n D remU remA remT height c y stepD remN)
  jNg
  (WD 24 (WD 14 (WD 27 (WD 28 (jI 132362 0x4554418e09e6fe1e5c) (WD 23 (WD 29 (WD 25 (nI 0x83283ac22) (jI 2360591 0x1dc659c88d47f3ac23e15847c13ebf89d01c0b5872117c38ab08f95ac391aac44f17e6a3f9da8ffaba039c)) (WD 25 (nI 0x836c22832) (WD 30 (jI 2229519 0x29a007cb08d70a11ac0a3ab121fbc29fc36a7f0c6a667787f423585003e125b1953ebe301a3450fdfc) (jI 1967374 0x7b6af5ac23008fb111f70ac233d8472ac231d2cf787f584638d6656a3e34b19123efc)))) (WD 23 (WD 31 (WD 25 (nI 0x836c22832) (jI 1971213 0x3fed4fe5611c5611c1a8fd1a7bdd611d5a7bcdc29de0f823ca9a8fab51f9ac7382ef)) (WD 25 JS (jI 1967118 0x1ff6a7c4d47bac231584613ebd1d23bac235748e6a18de0f93027351e6d47cde3182ef))) (WD 25 JS (jI 2368526 0x401fe87efc57da3b908d71211ae10e81d07273bb64bf12e21a63939cde6debc9f5f68e64fafcd2df382ef))))) (nI 0xc20836830)) (WD 27 (WD 25 JS (jI 2368782 0x47a1fbf0afb473908d70908d7043a0720e4e73b64bf09710d18e4e71bcdbd793f5f68e327d7f54b7cfc)) (nI 0xc20836830))) (WD 32 (WD 33 (nN 0x3c9043) (WD 22 (WD 20 (WD 15 (nG 0x81ec24) (WD 15 (jI 2417549 0x4c846bce8aea3583cb456cd158a5caf3bdcd5ab8d15c01f93ebf24235cc334d887efc07f) (WD 15 (jI 2102666 0xce4e702d4fcc6a3f53263cef7d62ae8351f84b08e1d61c9068aef) (WD 15 (nRA 0x47c3f7e17273d4458790e4e769c9ce3972bddefc4a370b939ef4fafc6846b8d710d4c235fe) (WD 15 (jI 2102666 0xcb08f02d4fcc6a3f53f79cef7d62ae8351f84b08e1d61c9068aef) (nRA 0x46c235e187efc2fde7a8bd0f21fbced3f79de0fc18370bf79ef4fafc6846b8d0d0d4cb95fe)))))) (nRA 0x23e1fbf0b939ea22c3c87273944a371ae21a33939c7e6debbffb939ef4fafc6846b8e5be7051f)) (WD 20 (jI 1971339 0x1ed4fd9a8fc4d15c11f7d4d15c7263cef7d8abc351f8ac238ed6c814f) (jI 2237069 0x1003f0fdf804c47df047df13ebf4e4e7a14075710d4e4e77cdbd3cfa7d7e981eecb7ce053)))) (WD 20 (WD 33 (nN 0x3c9043) (jI 2102158 0xce4e70b53f2584745847058470c28788c9f6c98f0c98f3bfcf9fe0b08e01f9a8fdeb0e40a7)) (WD 21 (jI 2102158 0xce4e70b53f2584745847058470c2879099f6c98f0c98f3c1cb08e01f9a8fd6b0e41f3fc0a7) (jI 2286734 0xe5a9f8d8462b08c161180c28744267c5ac391d6ac435ab13c1f6119f51f11c9ce0b0f3814f)))))
  ⟨⟨⟨⟨⟨q0,q1⟩,⟨q2,q3⟩⟩,⟨⟨q4,q5⟩,⟨q6,q7⟩⟩⟩,⟨⟨⟨q8,q9⟩,⟨q10,q12⟩⟩,⟨⟨q13,q15⟩,⟨q16,⟨q17,q21⟩⟩⟩⟩⟩,⟨⟨⟨⟨q22,q23⟩,⟨q24,q26⟩⟩,⟨⟨q27,q29⟩,⟨q30,q43⟩⟩⟩,⟨⟨⟨q44,q47⟩,⟨extra48,extra50⟩⟩,⟨⟨uiW,uey⟩,⟨extra54,⟨extra55,extra56⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 125000000 in
private theorem uDyP {i b v k r e w g a z u n D remU remA remT height c y stepD remN:ℤ}
 (q0:0 <= i)
 (q2:0 <= b)
 (q4:0 <= 1-i-v)
 (q6:0 <= 1-e)
 (q9:0 <= 2*k-w-4*v+3*i-b)
 (q10:0 <= a)
 (q13:0 <= D+remU)
 (q15:0 <= 1-remU)
 (q16:0 <= k-a-2*g+2*w\/0 <= 2*k-r+2*w)
 (q22:0 <= 1-remT)
 (q23:0 <= g-16)
 (q26:0 <= r-g)
 (q27:0 <= w+r-2*g\/0 <= r+i-2*g)
 (q33:0 <= -g\/0 <= g-height)
 (q39:0 <= height-8*stepD)
 (q41:0 <= y+stepD+remT)
 (q45:0 <= -1-(55100*i-54813*v+24900*k+20400*r-9100*e-4400*w-23200*g+11300*D+13600*y)):False:=by
 exact ugQ.sumFalse
  (jYG i b v k r e w g a z u n D remU remA remT height c y stepD remN)
  jNh
  (WD 12 (WD 13 JT (jI 1966735 0x6a3e06a3981e837746a3eac231611ac284471613941850963a8f961a8c3ee2033)) (WD 8 (WD 13 JT (jI 1966992 0x6a3e0351bae861a8f95846161181926152b84716165e054ae1aa01f2e1a8c4faf6324c047)) (WD 13 JT (jI 2282383 0x204fafc4facdf26f09f5f94235c211ae4e4e706aa385c4341c9ce1b0b93e5e7d610e81bfb88047))))
  ⟨⟨⟨⟨q0,q2⟩,⟨q4,q6⟩⟩,⟨⟨q9,q10⟩,⟨q13,q15⟩⟩⟩,⟨⟨⟨q16,q22⟩,⟨q23,q26⟩⟩,⟨⟨q27,q33⟩,⟨q39,⟨q41,q45⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 125000000 in
private theorem uDyQ {i b v k r e w g a z u n D remU remA remT height c y stepD remN:ℤ}
 (q0:0 <= i)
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
 (q13:0 <= D+remU)
 (q15:0 <= 1-remU)
 (q21:0 <= remT)
 (q22:0 <= 1-remT)
 (q23:0 <= g-16)
 (q24:z <= 0/\0 <= z)
 (q25:0 <= -v\/0 <= e-1)
 (q26:k <= r-w/\r-w <= k)
 (q27:0 <= r+i+D-g)
 (q28:0 <= n-1)
 (q29:0 <= n-a-2*g+w+r\/0 <= 2*n-2*g+r+i)
 (q31:0 <= -v\/0 <= r-2)
 (q33:0 <= -g\/0 <= g-height)
 (q37:0 <= 1-remN)
 (q39:0 <= height-8*stepD)
 (q42:0 <= u-1\/0 <= -u-1\/0 <= -n\/0 <= y-n+stepD+remN)
 (q45:0 <= -1-(55100*i-54813*v+24900*k+20400*r-9100*e-4400*w-23200*g+11300*D+13600*y))
 (extra46:0 <= (0)-(r-e)\/0 <= (r-e)-(2))
 (extra47:0 <= (-2)-(e+n-g-remN)\/0 <= (e+n-g-remN)-(0))
 (extra48:0 <= (0)-(e+u-z-remT)\/0 <= (e+u-z-remT)-(4))
 (extra49:0 <= (-2)-(r-e)\/0 <= (r-e)-(0))
 (extra50:0 <= (-1)-(D+u-g)\/0 <= (D+u-g)-(0))
 (uiW:0 <= (0)-(e)\/0 <= (e)-(1))
 (ukR:0 <= (0)-(i)\/0 <= (i)-(1))
 (extra55:0 <= (0)-(k)\/0 <= (k)-(1))
 (extra56:0 <= (2)-(r-e)\/0 <= (r-e)-(4))
 (extra57:0 <= (-4)-(e+n-g-remN)\/0 <= (e+n-g-remN)-(-2)):False:=by
 exact ugQ.sumFalse
  (jYG i b v k r e w g a z u n D remU remA remT height c y stepD remN)
  jNi
  (WD 21 (WD 26 (nBw 0x4a7bffa) (WD 26 (nM 0xc12834c15c25) (WD 26 (nG 0xc28834) (WD 23 JU (jI 1835665 0x23519a8f804cc1b0e739517a0072007b51f37db638b895237db238b3cbea3f0d46ea3e057))))) (WD 26 (nBw 0x4a7bffa) (WD 26 (nM 0xc12834c15c25) (WD 26 (nG 0xc28834) (WD 17 (WD 28 (WD 29 (nLZ 0x198000f27e0195) (WD 30 (WD 31 (nN 0x3cb03f) (WD 32 (WD 33 (WD 23 JU (jI 2257935 0x2184faf72e5783a33e03fd53d7254f5cce4e7b3939ddffc299e2a9ebaa7d7e38c69f5fa84faf6b886822f)) (WD 34 (WD 35 (nBm 0xb04e08eeff8181033e) (WD 23 JU (jI 2155534 0x18d46bb08d28979912f56a3e9ab17bb9f7273ba4b6144bc3a8f9751f28d46bd61c822f))) (WD 23 JU (jI 2106381 0x8627d7b846b81f71c0b7b939cd81eeee4e777bf53d75a9879cfafd67d7ea27d7bb886822f)))) (WD 23 JU (jI 2290575 0x849f5aa3ef0432e381ed703d972735e4e610a679dff81ec2140729f5fa4fafd13eb55c43408f)))) JV)) (WD 23 JU (jI 2098190 0x4627d633ebf308d607dc605bdc9ccc432ddc9cc568ede3faceb9cfafa89f59a7d7bdc43022f))) (WD 30 (WD 28 (WD 22 (WD 29 (nLZ 0x1a003c9f8060d1) (WD 31 (nN 0x3cb03f) (WD 34 (WD 35 (nBm 0xb04e08eeff81851b22) (WD 23 JU (jI 2155534 0x18d46bb08d28979912f56a3e9ab17bb9f7273ba4b6144bc3a8f9751f28d461d61c82cf))) (WD 23 JU (jI 2106381 0x8627d7b846b81f71c0b7b939cd81eeee4e777bf53d75a9879cfafd67d7ea27d71b88682cf))))) (nI 0xc0a82c838)) (WD 29 (WD 34 (WD 36 (nIs 0x4f9fc11270d1) (WD 37 (WD 23 JU (jI 2237710 0x10613eb86a61f4a11ae01f71ec72739d710d19c9ce15c755dafd675faa7d7e509f5c6a9879c9217045f)) (WD 23 JU (nRA 0x20c27d75a11ae01f71ec72738cc0f71ae21a33939c36272bb5fa7d7e154c3e69f5f9427d705df)))) (WD 23 JU (jI 2237454 0x2184fae3530fca11ae03ee3816f3939dd710d33939ddefae3ab2b3afaa7d7ea13eb9aa61ee490b822f))) (WD 23 JU (jI 2237197 0x2309f5c05f4235c0fb8e05b9c9cecc0f76b886b3939cd89caf17a7d7e5530f69f5fd09f5c177)))) JV))))))
  ⟨⟨⟨⟨⟨q0,q2⟩,⟨q3,q4⟩⟩,⟨⟨q5,q6⟩,⟨q7,⟨q9,q10⟩⟩⟩⟩,⟨⟨⟨q11,q12⟩,⟨q13,⟨q15,q21⟩⟩⟩,⟨⟨q22,q23⟩,⟨q24,⟨q25,q26⟩⟩⟩⟩⟩,⟨⟨⟨⟨q27,q28⟩,⟨q29,q31⟩⟩,⟨⟨q33,q37⟩,⟨q39,⟨q42,q45⟩⟩⟩⟩,⟨⟨⟨extra46,extra47⟩,⟨extra48,⟨extra49,extra50⟩⟩⟩,⟨⟨uiW,ukR⟩,⟨extra55,⟨extra56,extra57⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 125000000 in
private theorem uDyR {i b v k r e w g a z u n D remU remA remT height c y stepD remN:ℤ}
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
 (q32:0 <= -g\/0 <= g-height)
 (q33:0 <= height-g\/0 <= g-2*height)
 (q34:0 <= 2*height-g\/0 <= g-3*height)
 (q37:0 <= stepD-1)
 (q38:0 <= height-8*stepD)
 (q39:0 <= 8*stepD-height\/0 <= height-16*stepD)
 (q40:0 <= y+stepD+remT)
 (q42:0 <= g-e-u-y\/0 <= e+u+y-g-2*stepD)
 (q43:0 <= g+2*stepD-e-u-y\/0 <= e+u+y-g-4*stepD)
 (q44:0 <= -1-(55100*i-54813*v+24900*k+20400*r-9100*e-4400*w-23200*g+11300*D+13600*y))
 (extra45:0 <= (6)-(3*(r-e)-2*g)\/0 <= (3*(r-e)-2*g)-(8))
 (extra46:0 <= (-1)-(D)\/0 <= (D)-(0))
 (extra47:0 <= (0)-(remT)\/0 <= (remT)-(1))
 (extra48:0 <= (4)-(3*(r-e)-2*g)\/0 <= (3*(r-e)-2*g)-(6))
 (extra49:0 <= (-1)-(2*k-w)\/0 <= (2*k-w)-(0))
 (extra50:0 <= (2)-(3*(r-e)-2*g)\/0 <= (3*(r-e)-2*g)-(4))
 (uiW:0 <= (0)-(i)\/0 <= (i)-(1))
 (ukR:0 <= (-4)-(3*(e+u-remT)-4*g)\/0 <= (3*(e+u-remT)-4*g)-(0))
 (uey:0 <= (-4)-(3*(r-e)-2*g)\/0 <= (3*(r-e)-2*g)-(-2))
 (extra54:0 <= (0)-(3*(e+u-remT)-4*g)\/0 <= (3*(e+u-remT)-4*g)-(4))
 (extra55:0 <= (-2)-(D+u-g)\/0 <= (D+u-g)-(-1))
 (extra56:0 <= (0)-(e)\/0 <= (e)-(1))
 (extra57:0 <= (-12)-(3*(e+u-remT)-4*g)\/0 <= (3*(e+u-remT)-4*g)-(-8))
 (extra58:0 <= (-4)-(3*u-3*remU-4*g)\/0 <= (3*u-3*remU-4*g)-(-2))
 (extra59:0 <= (0)-(3*u-3*remU-4*g)\/0 <= (3*u-3*remU-4*g)-(2))
 (uig:0 <= (-2)-(3*(r-e)-2*g)\/0 <= (3*(r-e)-2*g)-(0))
 (extra61:0 <= (-1)-(r-k)\/0 <= (r-k)-(0))
 (extra62:0 <= (-2)-(3*u-3*remU-4*g)\/0 <= (3*u-3*remU-4*g)-(0))
 (extra63:0 <= (4)-(3*(e+u-remT)-4*g)\/0 <= (3*(e+u-remT)-4*g)-(8))
 (extra64:0 <= (0)-(a-remA)\/0 <= (a-remA)-(2))
 (extra65:0 <= (0)-(a)\/0 <= (a)-(1))
 (extra66:0 <= (0)-(3*(r-e)-2*g)\/0 <= (3*(r-e)-2*g)-(2))
 (extra67:0 <= (0)-(2*k-w)\/0 <= (2*k-w)-(1))
 (extra68:0 <= (16)-(g)\/0 <= (g)-(32))
 (extra69:0 <= (0)-(r-k)\/0 <= (r-k)-(1))
 (uj4:0 <= (12)-(e+u-z-remT)\/0 <= (e+u-z-remT)-(16))
 (uju:0 <= (0)-(D+u-g)\/0 <= (D+u-g)-(1))
 (extra72:0 <= (-8)-(3*(e+u-remT)-4*g)\/0 <= (3*(e+u-remT)-4*g)-(-4))
 (extra73:0 <= (-1)-(3*k-2*g)\/0 <= (3*k-2*g)-(0))
 (extra74:0 <= (-6)-(3*u-3*remU-4*g)\/0 <= (3*u-3*remU-4*g)-(-4))
 (extra75:0 <= (-16)-(3*(e+u-remT)-4*g)\/0 <= (3*(e+u-remT)-4*g)-(-12))
 (extra76:0 <= (-1)-(D+u-g)\/0 <= (D+u-g)-(0))
 (extra78:0 <= (14)-(u-z-remU)\/0 <= (u-z-remU)-(16))
 (extra79:0 <= (2)-(D+u-g)\/0 <= (D+u-g)-(3))
 (extra80:0 <= (1)-(2*k-w)\/0 <= (2*k-w)-(2))
 (extra81:0 <= (32)-(g)\/0 <= (g)-(48))
 (extra82:0 <= (0)-(v)\/0 <= (v)-(1))
 (extra83:0 <= (1)-(D+u-g)\/0 <= (D+u-g)-(2))
 (extra84:0 <= (-24)-(3*(e+u-remT)-4*g)\/0 <= (3*(e+u-remT)-4*g)-(-20))
 (extra85:0 <= (-1)-(3*w-4*g)\/0 <= (3*w-4*g)-(0))
 (extra86:0 <= (-2)-(y)\/0 <= (y)-(-1))
 (extra87:0 <= (1)-(stepD)\/0 <= (stepD)-(2))
 (extra88:0 <= (0)-(D)\/0 <= (D)-(1))
 (extra89:0 <= (0)-(remU)\/0 <= (remU)-(1))
 (extra90:0 <= (0)-(3*w-4*g)\/0 <= (3*w-4*g)-(1))
 (extra91:0 <= (10)-(3*(r-e)-2*g)\/0 <= (3*(r-e)-2*g)-(12))
 (extra92:0 <= (8)-(3*(r-e)-2*g)\/0 <= (3*(r-e)-2*g)-(10))
 (extra93:0 <= (4)-(D+u-g)\/0 <= (D+u-g)-(5))
 (extra94:0 <= (-36)-(3*(e+u-remT)-4*g)\/0 <= (3*(e+u-remT)-4*g)-(-32))
 (extra95:0 <= (48)-(g)\/0 <= (g)-(64))
 (extra96:0 <= (14)-(3*(r-e)-2*g)\/0 <= (3*(r-e)-2*g)-(16))
 (extra97:0 <= (6)-(D+u-g)\/0 <= (D+u-g)-(7))
 (extra98:0 <= (12)-(3*(r-e)-2*g)\/0 <= (3*(r-e)-2*g)-(14))
 (extra99:0 <= (64)-(g)\/0 <= (g)-(80)):False:=by
 exact ugQ.sumFalse
  (jYG i b v k r e w g a z u n D remU remA remT height c y stepD remN)
  jNj
  (WD 37 (WD 38 (WD 39 (WD 40 (WD 32 (WD 41 (WD 43 JW (WD 34 (WD 27 JX (nAz 0x2b21ae6243404bde31d80e725611cd611c09a5c89a5c5e31c5d23c481fd498145d23dd6fa863bc86bc934be890d036f)) (WD 44 (WD 28 (jI 1967377 0x71e31c16118d611809a5889a585e3185d238481f9498105d23babf98230a8633c86b4b51f18d4738d47071f) (nAz 0x4b3ebe627d720d4716a56673c7908d6708d6073c696a5635dae2617ea721035daeeafc4d2c5e4adf650c0af86a3838f)) (WD 35 (WD 45 (WD 46 (jI 668172 0x8815eaa51514401e8b4a8e9f26005f413b) (WD 28 (jI 2417807 0x4d55d6e491e5c8846b9108d71211ae091e5ce2a4b95b6313a9f611833f30a5caf827d7e33eb8e7d701cf) (nKJ 0x505de1f844faf4258e0e47fa93973de62e7bcc3cf7980ff527379409ca7fb5d3a9f39dd816bab0a1119f04faf9427d701cf))) (WD 46 (WD 28 (jI 2622352 0x4603798d43a5045fac6a1e58d43c2822fa46c7c88d8f874f868af8356af3bc8e0405f9093a0fc7787f23bc3ec7787c0e7) (nDg 0x5c28218f6fce8b98fc)) (WD 28 (nNJ 0x4c44ab1a47972846b142358611ac091e5cc13ac3412b4eaf961181558c3d857627d7c24fae327d701cf) (nKJ 0x1417787e113ebcef0598cff5272e7bcc5cf79879ef301fea4e6113986320c13abf39dd8255bb0e7532304faf9427d701cf)))) (WD 28 (jI 1967377 0x4c6a39de2c8060d91a8fad6118d61185a8f8c60d84b0886c55979c904b08badfd8ab7b51f29a8f38d47071f) (nF0 0x8b3ebe313eb483519cc0f411d270846b1c235963a4c323ca16aa32c31c064795d6fe7f0cf3ebf50d47071f)))))) (WD 47 JY (WD 48 (WD 34 (WD 49 (jI 524809 0x200aeb2b0eb716006e4a2a13b) JZ) (WD 44 (WD 28 (nQ8 0x6073de31e64d2fc58479ac23c09a5e8f18f16b0e4ec2d45b530e87c81fee608f509811c86be5a8fe6351f71a8f838f) (nNR 0x162a7d7f8d3ebc91a8f216a57e0846be34235f073c785cf1e0ad4af85412b5344886151f95743fc2ff1d34bc539080db287ea6a3e071f)) (WD 50 (nK 0x1c1a42c70830c0864) (WD 46 (nBl 0xac74b8cd08137) (WD 51 (nK 0x86642e70830c1c1a) (WD 28 (jI 2237582 0x4c0cfcc1aaf3291e5dd08d7091e5d9a7210972bc25caf39be2c2393583fa9f5f889f5e627d781cf) (jI 2688145 0xa08ef0fe29f5e7b5d502eb2ac9fea4eeeb66707fa93b2e47b421119e1088cf39be4e777221e2fc1de1fc0ef0fe73ebe527d701cf))))))) (WD 42 (WD 34 (WD 27 JX (jI 787469 0x2e61012f8d84e5c9718ce376fe98966bcafa1036f)) (WD 52 (WD 46 (nDd 0x40d62a481c3a3fa2c5243509df) (WD 45 (WD 28 (jI 2417679 0x1bf35cee0537ed351f5d8463b08c3a8f8ca6fd9c52a35a1b4aeafc9ae1bac22dd47c66a39cd47038f) (jI 2823185 0x18b3ebf186a3c047cbc547033788d06a3eb9a7d8e69f611a8f8ccde23387faed635f89757e545cdbce77473ebf48d47d60d47038f)) (WD 53 (WD 54 (jI 262921 0x2021e928ce73fc310347) (WD 24 (WD 55 (nP 0x10dd84e43661330c1c16) (WD 57 (WD 28 (nM9 0xb9575b148f2c8846b2211ac4846b048f2de85b30a16cce3faaeb621611b3b78e491b3d13ebe213eb984fae7412b018f) (jI 2827410 0x282ef0fc227d7a52c70713fd49cb9ef3173de61e7bcc07fa93bc69fae11a7eb9c7f4b1c1c673bb33409de47f7d7d13ebe509f5c719060818f)) (WD 28 (jI 2426384 0x119812304972bc448f2e2c23585846b0708d60523cb8ed619dccfe972bc32c230ac0068e7d7c193eb8727d70f412b70) (nGF 0xa17bc3f189f5e01ffc3fd89088cf43fd49d79ef32f3de63e7bcc27fa93baed5aee67d088cf39ceecb500d811f93ebeb09f5cf19060830f)))) (WD 56 (WD 43 (nEH 0x28f6747fa464b30) (WD 28 (jI 2286736 0xe2327c751f19193e361186c2306a3e56b0e4e5f9193e5611913d2f22935c75ab18d47c26a38cd4701cf) (jI 2691986 0x18a7d7e21a8f009ead6f11a8f9ab5bc669f6334fb01a8faaed654e5f56b79139dde22b13d75acc6ef5bae7d7e8351f506a380e7))) (nBn 0xa3a3f0e06395fc3a0d1f)))) (WD 56 (WD 57 (nED 0x232ac743cec0016f) (WD 54 (nDd 0x44148a252f399fc14469520a5f) (jI 394378 0x228c9a04747c8809609026f))) (jI 263431 0xe1f39bf8542540a5f))))) (WD 24 (WD 46 (WD 28 (jI 2360208 0x4010e5e55d6350cb1a860bcab4abadc55d6cf160e72fa5be6d8d432303de485ce3bc3e4778763bc3b8a6500c7) (nF0 0x8b3ebe313eb48351a17956108d63846b2af2a864795323ca3d00172ff303d3930ac67d7ea1a8e73abe061f)) (WD 56 (WD 28 (nM9 0xb9575b148f2c8846b055d6c4846b1211ac123cb9a16cce3faaeb6691b39bb78e21611d93ebe213eb984fae7412b018f) (jI 2827410 0x282ef0fc227d7a52c70713fd49cb9ef30258e0e3cf79879ef301fea4f31a7eb9c7f4b1c1ccfefaf36813bc673bb593ebe509f5c719060818f)) (WD 58 (WD 54 (jI 525578 0x81aaa02a4547397fa0e063920a5f) (WD 28 (nRS 0x2324091c24b95e224797252e578a4235c148f2e3a4f8f72ff8c0070d2e57861611e727d7e184faf1c27d78f412b70) (nNj 0x1417bc3f0c4faf3f87fb09088cf21fea4e942233ca75b3384ff52739168dee5ff500d86844678e73bb77bc3f07bc3f1c9f5f2c27d71e320c1061f))) (WD 28 (nNE 0x2642351a372f2f86e2211ae24235c11b9790419204190a5caf38bf57bd6a59d64fafc53eb8d3eb8e71ee818f) (nRw 0xa0bbc3f089f5e773de467c12796cb0e2e7bcc3cf7980f824f2072d480e5a85088cf38bf2cc7ae6097593ebe509f5c711d88818f))))) (WD 46 (WD 28 (nF5 0x16073e299431d5f7211af3846bc0757d6a0958417e47a0958e8fca72fe2f8759f753b797eccfafe64fafb93ebef14ca030f) (nNA 0x2cb3ebf8c4faf48351e8b52be108d78e11af01cf1e239e3c7412b04c2ff3d04ac3a3f29d1fc4d2f4872103d943ea1a8f9ed4af061f)) (WD 56 (WD 53 (WD 58 (WD 55 (nBm 0x41c8ce83f05039b9db0) (WD 28 (jI 2491281 0x580dea09582db18323cbd211af0b6c60a11af2846bc48f2f605f92f947838fd6d8c01611e905a4011e9f5fc89f5f627d7c0e7) (jI 2966418 0x14cbbc3fc44fafc023a320c109fed74bfd49f5cf79e09fed74f3de78f3de783fd49f614e84ba87a74e3f4ff6ba273bbcb93bf804793ebfa84faf80e7))) (WD 28 (jI 2426256 0x66eb0e0086440ea3f8686440d84783611e06a3f860fec2d0da538bf7392050c882b08f4b51fc1351f0cd47dc) (nGE 0x6c527d7fc6d47e8976b2a01928549a8fe5934fbe3269f7c3a8fe39be0171afc4b8bf86001294e777f64faffa751fcb351f1c64a15061f))) (nA1 0x4650a4747ca050177)) (WD 58 (WD 54 (jI 525578 0x81aaa02a4547397fa0e063920a5f) (WD 25 (WD 28 (nRS 0x2324091c24b95e224797252e578a4235c148f2e3a4f8f72ff8c0070d2e57861611e727d7e184faf1c27d78b412b72) (nNj 0x1417bc3f0c4faf3f87fb09088cf21fea4e942233ca75b3384ff52739168dee5ff500d86844678e73bb77bc3f07bc3f1c9f5f2c27d716320c1065f)) (nI 0x832c1c870))) (WD 25 (WD 28 (nNE 0x2642351a372f2f86e2211ae24235c11b9790419204190a5caf38bf57bd6a59d64fafc53eb8d3eb8a71ee819f) (nRw 0xa0bbc3f089f5e773de467c12796cb0e2e7bcc3cf7980f824f2072d480e5a85088cf38bf2cc7ae6097593ebe509f5c511d88819f)) (nI 0xc1c832870)))))))) (WD 24 (WD 27 JX (WD 57 (WD 28 (WD 59 (WD 60 (nB9 0x205614e6f8810c4702a21a826f) (WD 34 (jI 787981 0x2e184946aae12e0c61c6e4ff1252c14c15c95cd0b6) (jI 2098319 0xf09a5cf51fd6c23c6c23c351fcb58713587046680e27beea531afabecfbea3f89a8f99a8f81cf))) (WD 34 (jI 2147857 0x29fdfc37f7245ec340b08e19611c0a9f0553e04bd86199e8bd73bb89fcd7c70b9c853fbf9353e35fdc2eb0e70) (nQ0 0x184d28f51f2d8461b08c1a8fa69bf6713d611531ae57d9cfa8f84d4719a8e3d61c818f))) (nF8 0xb167d7f8c4fafa5a8f1fabe01b416c211af8e11af95b416864797857e41e47978f0548babf90c712cfaffaea3e071f)) (WD 34 (nEB 0x32ff7f8c7f7e57b0f0b08f1d84780a9fc454fe3d61c0867b9f58707b530e37f7b0fd1ce7080d50ffbfd254fed1fdf06df) (WD 28 (jI 2020495 0xc4d28da8fd5611c5611c1a8fcac224b0887263ce7fe35cbf673b51f8b51c6d471fdd4818f) (nJ4 0x6153ebf8da8f488c6d9351f2d34fb8d34fb8751f1539dda539dd8e3509b8df918db89511b5939ab2a7d7f4ea3e59a8e39e6a5061f))))) (WD 27 JX (WD 34 (nEB 0x32ff7f8c7f7e57b0f0b08f1d84780a9fc454fe3d61c0867b9f58707b530eafe39ce101aa1ff7fa4a9fda3fbe5bd87061f) (WD 28 (WD 25 (jI 2020495 0xc34501f0c26a3f558471584706a3f2b0892c221c98f3abf9313b51f8b51c6d4713fb8819f) (jI 2290832 0x1b7eea0219105a8ff55847c5611f06a3fcac23803fb0ec2387ac853abfce48ed47f8b51f1b51f14322019f)) (nRX 0xc54fafe6d478097918db4d47d69a7dcd34fb8ea3e54e776a79a94d39dd9e50b973fe5446ec9cd5aa7d7f9d47d66a39c8c6d830f))))))))) (WD 35 (WD 27 JX (nF2 0xd6435e05bde31ec0fae958479ac23c09a5e44d2f178c78ba47c481fea4c0b1748f9a863dd8fc86bdc9a5ea1bc090de0036f)) (WD 52 (WD 44 (nJ1 0x415669728ef0f0e2c1e0c6a18d8d4303400626800c3c5838685b30bfb865a3f28342d9b9bf993e6f2ca0d3bf119c778708df) (WD 61 (WD 46 (nAU 0x2ac283395fd1163609df) (WD 45 (jI 2966288 0xed67d7fc04fbca3c0e45d902f3dbf8b65f7c81a8f9d2c37ad2c379d2c378ad97df6bcf6fdeb0d8f75fdb133c7213f404f93ebf8237) (WD 54 (WD 24 (WD 59 (nNJ 0x427f7f4c0918dc36780153852407942358611ac0e1b3ce67beed863aed917ae063eb48fefaa8256818f) (WD 27 JX (jI 2557073 0x408ef0ff6f2ac013ea16bcf131a87898d4385e559fc88dc3c88dce2f9575ba42359f0d3c04b7cf83bc241de1178704818f))) (jI 2966799 0xec59f5ff4de51e01c8bb202e6acf980d47c9cd5ef0e961bc9e0111ee47eb65f7da1a8fe1a83c9bccfaff8e4fafeadcd59f061f)) (jI 2811024 0x1d893ebff916d8c41917652b65f7c351f35139be16cbef9cd6e3bcf6fc2f3dbf395e6c4cfc069c86a9f5ff827d7fe427d7f823f)))) (WD 45 (WD 46 (jI 668172 0x8815eaa51514401e8b4a8e9f26005f413b) (jI 2966671 0x1d8a7d7fd2f28f00c8bb215cd59f00351f0c3ee9f2a586f0d2c3782e6acf9eb0d8f391ebcf6ffba91bc094aba927d7f023f)) (WD 43 (jI 533643 0x428b0a044ae10e27c61380882bf) (jI 2360208 0x2d3fbfe037b682c00a9f908d79846bc3682ca825600bf23a0958e278a65007f45e540cdb828fca664b431fdfc11f))))) (WD 44 (WD 60 (nKF 0xb2e7d7ff08a6510846bc3846bc01d5f421d5f418a6501a0958105f90751221868fca389f93ebe78be1c79f7524de5fa3cfafe08df) (nNQ 0xb14feffec8a6523eafa6211af8d08d7c1d5f44453290a825684bf20f44886151f95713f153e7df0e3e8d492bcbf67fefe08df)) (WD 50 (WD 20 (WD 57 (nM8 0x221fdfed575b148f2c002a71980cca60331211ac123cb9a16cce37aaeb6891b3893d2ea7a9dc03fbfd412b014f) (jI 2139409 0x857f7fd9883e39ec2a9c9a6c78e11ae09ec69323a64c8e3cc47b8dfb107d25c57185b9eafeff38feffa6b8d051f)) (WD 24 (nM8 0x825f9ff4bcab001fdd18d4316350c0bcab255d6d1575b1e2c1ce5fa5be6e0f81a242e662fcfd453286c6a1814f) (nHo 0x2c57f7ff68a6523eafa10a9f2706ad8e11af83abe8d412b4286714f412b4747e55cbfef870746a557f7fe7fefeac5329061f))) (WD 46 (jI 2286480 0x447f7f80aee276a6aeec054ed408186aeed4dec7a36089bd865caf39bcd5ab7715b4280e1782b4fef811f) (jI 2696080 0xb97f7fe015e29942da0b40153f4fce54508d7e3682d2b6c612db181972bf9cbf1795881fda65ee5b3853667f7f811f))))))) (WD 27 JX (WD 20 (WD 60 (nM3 0x20a9f5f869f5922f2ad04235c34235c52f2ac148f2c398542d879e0b4006e27f1a8d3e07a053ebf5d3eb1bd5f28) (WD 28 (WD 32 (WD 34 Ja (jI 2691983 0x980672191013a9452133fe9b967c9b967c2133fd6e59c3fb8e73320f0fbf3f3b1ef0eaa84cff3099f384cf80e7)) Jb) Jc)) (WD 24 (WD 60 (nM3 0x20a9f5f869f5922f2ad04235c34235c52f2ac148f2c9b0f3c16800dc4fe351a7c0f40a7d7eba7d617abe0f30aa8) (WD 28 (WD 32 (WD 34 Ja (jI 2691983 0x980672191013a9452133fe9b967c9b967c2133fd6e59c3fb8e73320f0fbf3f3b1ef0eaa84cff3099f384cf80e7)) Jb) Jc)) (WD 34 (jI 2016530 0x2bfbf8dfdd25ec382c238d611c153e154f86d7c6133d146a81d6af0b565bb1fb9c82fefe9a9f35fdc55ec3061f) (WD 28 (WD 32 (nJu 0x309a51ea3e5b08c36118351f12c2227dd48fc57438a72763df672ea3e1351c66a39d8d7014f) (nRk 0x6293ebf816f8c6d21a8fac9a7dcc9a7dc4d47ca4e776be6a438c4751650b9763f39aa127d7f9351f186a3a4351cb18da7a88d028f)) (nRk 0x6293ebf98d478097c63690d47d64d3ee64d3ee26a3e5273bb5f3521c623a8b285cbb1f9cd5093ebfc9a8fac351cf18da7a88d028f))))))) (WD 32 (WD 43 (WD 62 (nBI 0x10ce2b8a902430b624e1fd412fc5a04af) (WD 42 (WD 34 (WD 63 (jI 525070 0x230809ead42a53048f5b24e17a827f0502a7) (WD 48 (WD 27 JX (nIR 0x1718528c6b8840aec5c9184b3de12dd1fe34c614debb4206df)) (WD 49 (WD 60 (nP 0x10f1860c26218b84587e) (WD 27 Jd (nFH 0x2e1849461ae22e62e2460960c62de096e2ff1218c14cf5cd0b6))) (WD 27 JX (nKz 0x1785190783fcebcc9b))))) (WD 52 (WD 44 (nBI 0x110b8a4a302430b624e6fd007f88c056f) (WD 45 (nBs 0x30ba856b043c0c616ac2b) (WD 48 (jI 263431 0x342773bf0f240adf) (WD 50 Je (WD 46 Jf (WD 24 (WD 51 Jg (WD 55 (nP 0x10ddc22c3061310cdc16) (WD 28 (nJ6 0x2622558d23cbac2358611ac091e5cc13ac6972bc12e579c9f2c234aab19611ac93ebe127d7193eb8e8256818f) (nRw 0x505de1f844faf3bc16633fd49d79ef30f3de603fd49cc22731a1119e0844679c9f9ceed32add979ef3213ebe509f5c719060818f)))) (nEH 0x28f6747fa464b30))))))) (WD 64 (WD 28 (jI 1967121 0x39ef18e2435bac233584604d2c89a58bc631748e240fd49810ba47350c6dffcc1183bf6a3e6351dc6a3838f) (WD 35 (jI 787472 0x173224688cd745f1748c4b18d6f12dd6fc629eafa3838f) (WD 29 (jI 1967121 0x39ef18e2435bac233584604d2c89a58bc631748e240fd49810ba47350c6dffcc11839f6a3ea6a3d46a383af) (nAz 0x4b3ebe627d7227d716a56673c69b286f08d6708d6073c696a5635dae2617ea721035dae6f256dffc4d2c22f86a383af)))) (WD 35 (WD 65 (nDf 0x910a1dc21c0f802c444e027f) (WD 66 (WD 24 (WD 28 (jI 2286991 0x4835e62c235e14235c0d79844e83909d070e689e6f7f611811f79858abc53ebf0cfae1cfae1d211b8) Jh) (WD 28 (jI 2557456 0x2ce22994a1412b61a11af80eafa09d5f41a825682c2b8a3a825686a3f2adefffba936be1c8d3ebfc39f5f0f3ebe1d14ca70) Jh)) (WD 58 (WD 44 (nB7 0x145b40890a717e0469037e6d04cf) (WD 54 (WD 48 (nK 0x1c1a42c21b309d860) (WD 50 Je (WD 46 Jf (nK 0x1c0c42e706b09c86c)))) (WD 46 (WD 28 (jI 2368655 0x4d55d6e491e5c5a5dfac5497048f2ed6d8c492e579c5f0cfce65c61dc8c9fbb4bbf327d7e213ebcc27d781cf) (nDg 0x5c28218f6fce8b98fc)) (WD 20 (WD 28 (nNJ 0x4c44ab1a47975846b0c2358123cb98275952e579cbf5563296119a11ac93ebe127d7193eb9e8256814f) (nKJ 0x1417787e113ebcef0598cff5275e7bcc3cf7980ff5273089cca844679cbf956ecb39dd9b9ef3213ebe509f5cf19060814f)) (WD 51 Jg (WD 25 (WD 28 (jI 2422157 0x11912ac348f2e7211ae048f2e94b95e72ff558c05846813ebf0a7d70d3eb85412b49fdfd4) (nKJ 0x505de1f844faf3bc16633fd49c7bc3f29d6cce07fa93ca1119e72fe55bb04e776cef0fc64faf9427d714641828738bf814f)) (WD 28 (jI 2508174 0x2cd504ad02db18864797ce846be091e5f4f94789cbfa0b48805847e09f5fe113ebf189f5f896d8c487e72b4) (jI 2966673 0x298bbc3fc227d7e846418209fed745fea4f8f787f95d6ccf83fd49f9d43d3a72ff93bf8139ddecef0ff193ebf9427d7c49fed751cc58c814f)))))))) (WD 20 (WD 54 (WD 28 (jI 2360719 0x2205e5596aeb70b1a8602f2ac4abad846bcf12aeb61e2c1ce2fd2df318c0f737787c23bc38c77873c53294) (nDg 0x5c28218ecfcfcb98fc)) (WD 28 (jI 2422157 0x11912ac348f2e7211ae048f2e4fefe225caf38bfaac61ac234c9f5f853eb869f5c7a095b4) (nDg 0x5c28218ecfcfcb98fc))) (WD 25 (WD 28 (jI 2020751 0x6269436a3f2ac2385611c0d47e2b088961107263ce2ffecebb51f85a8e1b51c2fba92635d4) (jI 2823569 0x7c12cd2fe1778796528b3856697f19e491e156e6dc0528b3892c7072258e0e1c669bcdefe31b63a106af7ef0f8a778709e46252389dbf4)) (WD 28 (jI 2508174 0x2cd504ad02db18864797ce846be091e5f4f94789bdf8b08f9d05a46e9f5fe113ebf189f5f896d8c487e72b4) (nDg 0x5c28218ecfcfcb98fc))))))) (WD 28 (jI 2491792 0x1349099f10432202752814267f2b72cf0b72cf04267f11b96701fdc719b9670fdf9f397f2f0eb084cfe24267e32133fc) (WD 65 (nDf 0x910a1dc21c0f802c444e027f) (WD 20 (WD 58 (WD 44 (WD 66 (WD 29 (jI 2422287 0x496741874235e1908d7019c782671e4685b3b7bfd61181e4e665f3f8f3456449f5f8b3ebc2a7d723412b68) (nRY 0x4149f5f869f5894fac889d071d08d7864235c0ce3c1671e4685b3b7bfec23023939c16bccbfcfeb4d4723412b68)) (nB7 0x145b40890a717e0469037e6d04cf)) (WD 54 (WD 56 (jI 2413714 0x1089f5f8cfac86a322aeb7148f2e6abadc660338908d7048f2f342d9ce3faaeb7127a5e291b3dcffdba4c067a6a39e8256814f) (jI 2147347 0x1167d7e627d796a343a97cfcec93ebf5752f8c9d3ce11ae1e7669983cccc1cee49ee3fdd4be6a263238b82ffd4700ff1c46828f)) (jI 2278544 0x849f5f884fae8d4621067c16697291e5c53ebf591e5c247976256c4a5caf393e61438ed5b53ebf9d4701cf))) (jI 2413457 0x104b34bf3bc18bcab9485ced8d4396350e0bcaba55d6e58d43a55d6e78b079bff70b54b7ce05b8ef0f4ef000bf14ca40a7)) (WD 24 (WD 44 (WD 29 (jI 2426383 0x24ba5de1e11ac1c23580338f04671e4685b3b7dfdc9ccc9f3f8f464f233ebe153ebc293eb89a095a3c235a8) (jI 2413966 0x4113ebf0cfac49f584a4f149f5f8c846b84846baa52239bef8c2876083dfb351c4a095a31bf2f4)) (jI 2417553 0x827787e7bc344fad8bcab9485ced8d4396350e0bcaba55d6f1575b9e2c1e72fa5be700ffee300ff3eb9c53296c6a1c0a7)) (WD 44 (WD 29 (jI 2491921 0x2ee570562381940f08d7c3846be02082809041407412b41299ec3d04ad0e8fcab7dfc2f87529598919f5fe2a7d7f149f5f935c15b0) (jI 2491410 0xbacfaff313ebf227d7e2b82b4703287846be708d7c104141208283a095a2533d9e82569d1f956fbe17c3814f8ad6203be1a8fe6b82b030f)) (WD 56 (WD 50 (nK 0x1c0cc2721610c9c1a) (jI 2491538 0x1649f5fc427d7a01a8f3504ac0b6c60647978a7d7f15b630723cbc24797cf947838feb6c60d05a409850fb4faff20d47de3ba5014f)) (nHm 0x2cb3ebfcc4fafcb51e7eaf80da0b627d7fab682d1846be708d7de47978afc8791e5e782a45c7fb682d7218e20bff51f038f))))))))))) (WD 48 (WD 40 (WD 34 (WD 67 (nBI 0x110b8a4a3024f624df7c412fc4c2a050f) (WD 59 (WD 57 (nOM 0x20561520e0f8b90c7212827f) (WD 27 JX (nIR 0x1718528c6b8840aec5cc59ef096e47f1c634c654d6bb4206df))) (WD 65 (nP 0x2105c2bc3b70430c0850) (WD 49 (nCS 0x8443205019c6ff0f8061ed0) (WD 27 JX (nKz 0x1785190783fcebcc9b)))))) (WD 28 (jI 2561167 0x26c2191013a944a133fd5b967c5b967c2133fcb72ce4dcb387efcfce7fff71cb78753c267f8c267c7099f01cf) (WD 35 (jI 2692114 0x2f2de5fbcfddf8979a9222994f1797ef7846bf9c235fc3abee2eafb862994e3412b79a095b9d1f95dcff97e4d77c3b6f57ddb7127038f) (nBj 0x654faff46a33dc4802e1e5351f1a7d7eeb08f9ac23e3a8f8cb879153fbe54fef39b715cff8fecbf9c9ba8f946a3040f)))) (WD 20 (WD 56 (WD 57 (WD 28 (WD 59 (WD 68 (jI 668943 0x230e1f0285c1442875c28deffcb2dc2944e438095f) (WD 60 (nCU 0x402a4289c703f51c402061040566) (WD 34 (WD 27 Jd (nIR 0x1718528d0bb1712e18c259ef096e2fe25e34c6b4cabb4206df)) (jI 1967503 0x6068a00f861351f2ac230ac230351f137a91c6a6037a938df432f2326256a3e11a8e31a8fc)))) (WD 27 Ji (WD 60 (jI 2426384 0x4167d7c189f5925e55113ebe1e11ac1c235855e550a4c2a1685b38342d9dc4fe0d460647952981e9913eb1b412b68) (WD 34 (jI 787725 0xb8c294685d8b8970c6e5fe204bac754cabb4206df) (jI 2561552 0x6325c61047c370973df1734fb0734fb0373df067c3717052e60c14b9b8bfd34fa95229e2ee7be0cb9ee1cb9ee3eed6568))))) (nHf 0x10a9f5f8d3eb246a320bcab427d7e74235c6846b94bcab0a4796398545b0f3c2d001bb1fe07ab9a8e7f57c051f)) (WD 63 (jI 525326 0x10c32a6a0a4a64f624e17d6e008ff4c5a04af) (WD 28 (WD 59 (WD 60 (jI 525195 0x20ab88b38e2f54209400fe854137) (WD 34 (WD 27 Jd (nIR 0x1718528d0bb1712e32cf784b717f10b1c634c6b4cabb4206df)) (nQQ 0x184d28f51f2d8461b08c1a8f8b7a90b1ae122281bd49c6fc32f27d9cba8f84d4719a8fc))) (WD 27 JX (WD 34 (jI 2147602 0x53fbf8dfdd22f61a0fefe72c238cb08e0a9f0aa7cdd73b875ceee2fe6be3197b0e267a7b9c9753e6bfb9bac39051f) (jI 2155919 0x184d287a8f8b6118361181a8f88c6b854dfb0537ece2fd61149f671751f04d470cd471f58734)))) (nEC 0x58a9f5fe309f5f4b51e3f57c01b416a13ebfce846be34235f3a4797a6a67042c1522e3fe6d05b15f90f10c71bea3e071f)))) (WD 27 JX (WD 34 (jI 2016531 0x57f7f1bfba4bd8687f7f2af6185611c6b08e0a9f0aa7c36be338d503ad5e16acb723f5ec3799e9ee725d4f9afee06df) (WD 28 (nFw 0xc134a6d47d56118ac2306a3e458444c6b97ad90c98e763cfb3ab51f11a8e6351dfeea014f) (jI 2418195 0x60a9f5fc36a3c9118db1351f069f5fc5231b60a69f70d34fb83a8f854e77619511b176ee7831a84dc8fe4636df273565ea3e2cd471e79a968))))) Jj)) (WD 24 (WD 56 (WD 57 (WD 28 (WD 69 (nW 0x31c0fc65a7) (WD 68 (WD 59 (WD 60 (nB9 0x225414e27ac3810c472a1a826f) (jI 525326 0x835c5350548121e5b126f7ea03fc410fc5a04af)) (WD 40 (jI 525067 0x8021d5b854e61f381e25c08f204bd0287) (WD 27 (jI 1797 0x838bfe068b6) (jI 2143762 0x5351f87a8c914b3c3d4610d47e39963c332c781a8c214b3c37ce1f5cee0eb9ddbcffa8c899f9e50a8bb3a8c2eb0e70)))) (WD 60 (WD 27 Ji (nM9 0x889f5f104fae5575b148f2c49f5f648f2de85b30a16ccde7a4796e33f392aeb717fc9aa46ce64fafd027d65412b018f)) (WD 34 (WD 70 (nON 0x44146a0512860241e2d849bbfd662087f0b4095f) (WD 40 (WD 27 Jd (nFH 0x2e18494642e62e12e0c60960c62de096e2ff1218c54cb5cd0b6)) (WD 71 (WD 72 (nB9 0x205614e0f88102e4473a0a826f) (WD 27 (nG 0x836890) (nFH 0x2e1849461ae22e62e2460960c62de096dcff1398cb4c55cd0b6))) (WD 27 Jd (jI 2147345 0x53fbf9bfb809797b0cea7c87f7f72c2399611c2a7c85ec3333d5eb9ddb8f9af8c1efb9caea7dafee5d61c830f))))) (nFw 0xc134a6d47d56118ac2306a3e458453d6c864c73a1e635d4fb3bb51f11a8e6351cfeea018f))))) (nJw 0x8a9f5f9a7d691a8d05e55c27d7ee846b9a11aea5e558a4797361e78b4006e87e6155e07a037e6a39fabe030f)) (WD 40 (WD 67 (jI 525580 0x210ac5128c8305b0937df8ce370540a1f) (WD 27 JX (WD 34 (jI 2413714 0x108bf3f8df9d2abadc523cb9aaeb71211ae24235c123cbcd0b67379e35f1e9575bbbb78f548d9e44235d3fbe6bf38a8256818f) (WD 28 (nM9 0xb9575b148f2cd575b1211ac4846b048f2e685b3379e1611d2aeb6eede3aa46ce44235a13ebe213eb984fae7412b018f) (jI 2827410 0x282ef0fc227d7a52c70713fd49cd2c7071e7bcc3cf7980ff52798d3f5cde7ce776a4b1c1dda04ef53fbebcb9ef3213ebe509f5c719060818f))))) (WD 27 Ji (WD 68 (nQo 0xad47e1ea324a59e4351f8ecb1e1b2c781a8c16a306cfce0be70fbd4e0bb5fb79ff519552cf84545d9d46172630) (WD 28 (WD 60 (jI 2360466 0x2227d7c413eb955d6c523cb127d7c5575b448f2de85b30a16ccde7a4796e33f39aaeb6f7fc9ba46ce24fafd027d65412b018f) (WD 34 (nIR 0x1718528d0bb1712e32c3196f096e2fe2163dc6b4cabb4206df) (jI 2560911 0x26019c864409d4a2a133feb72cf96e59f1099feb72ce1fdc73dcb38fdf9f9d7f7875584cff3099f384cf80e7))) (nE7 0xb0a9f5fe184faf92d4787eaf801b416909f5fe3a11af86846be3a479782bf207a99c10582a45c7fe6d05b088638afa8fb8)))))) (WD 27 JX (WD 34 (jI 2016531 0x57f7f1bfba4bd8687f7f2af6185611c6b08e0a9f0aa7c36be3099e8a3540eb5785ab2dc8fd7b0f6e727d4f9afee06df) (WD 28 (nFw 0xc134a6d47d56118ac2306a3e458453d6c864c73a1e635d4fb3bb51f11a8e6351cfeea018f) (jI 2417939 0x6153ebf8da8f488c6d9351f0d3ebf948c6d8534fb8d34fb8751f1539dda76ee7863509b91f918db79511b5939ab7ea3e59a8e39e6a5061f))))) (WD 56 (WD 40 (WD 67 (jI 525836 0x410a6284a190302d824df7f1be0547e30) (WD 59 (nB9 0x2054e114e378b9143c2a12827f) (WD 34 (WD 49 (nOP 0x101a88a62910e57f24c5147e30) JZ) (WD 28 (jI 2286737 0x7607a1d47c781e86c230d8460d47c4b0888fba915844312da9c7fc0f4e5c61af8b27d47c26a38cd4701cf) (jI 2417680 0x5967d7f989f5f96a3cfd5f01b416c4faff7846be708d7de47978afc8791e5e782a45d5f90c71037fa8f9db416830f))))) (WD 27 JX (WD 65 (WD 73 (WD 68 (nQo 0xad47e1ea324a59e4351f8ecb1e1b2c781a8c16a306cfce0be70fbd4e0bb5fb6fff2609d46dc545d9d46154b3f0) (WD 28 (WD 60 (jI 2360466 0x2227d7c413eb955d6c523cb127d7c5575b448f2de85b30a16ccdbfd04ac891e5b8cfce6abadbdff26e91b3893ebf409f581bf) (WD 34 (nFH 0x2e18494642e62e12e1960c62de096e2ff1218cb4c55cd0858f0) (jI 2410000 0x107338c23bc3f2d8d4386c6a1c17787e2d0b671e8fca8342d9dc0fe9505e16017e7b14472dde1f863bc3c71de1e3e71b0))) (jI 2553360 0xb0a9f5fe1cfaf126a3c41b416909f5fe3a11af86846be3a825693448860a8fcab7ffd394a1bb303c56b1576a3e1cda0b70))) (jI 665097 0x2390181a21c6e3fd27adc3330)) (WD 73 (WD 34 (jI 2413843 0x214bf3f8efce9cebc72fcfe39d7864235c64235c1fdf0bfbe6d0b670d0b676dffa095af1af8f19d79e4c0dde25cfd7fdf36fce06df) (WD 28 (jI 2426001 0x13b4bbc33ebe3d2ef0c2358611ac13ebe7a16ce142d9cdbfd04ad72c23469779d575bbe58f967d7c24fae327d701cf) (jI 2827411 0x282ef0fc227d7a6084f093ebe1ef0fc30427879ef30f3de6027d7cf1a7eb8469fae6dfe320c179ceed104279cb4e877c417ca4faf9427d701cf))) (WD 63 (nK0 0x88c44d074050541a02e868868dc7fa53ace19470) (WD 28 (WD 49 (WD 34 (WD 60 (nP 0x10f187ec2661810c5c22) (jI 656909 0x2e1892b91732e15c5bb89fce492d78b73442df0)) (jI 2557072 0x13b4bbc33ebe3d2ef0c2358611ac13ebe5504ad3a101537de58468d2ef39575bbe58f967d7c24fae327d701cf)) (WD 34 (jI 2561170 0x425f9f842fce9abad8647963abad8508d6142358247965504ad3a101538ff575b31af8c1dbc73c8d9c0846b207f7cc17e701bf) (jI 2561169 0x13aaeb6191e58eaeb6142358508d6091e595412b4e84054e3fd5d6cc2c23076f1cf23670211ac89f5f089f5c627d701cf))) (jI 2417680 0x5967d7f989f5f96a3cfd5f01b416c4faff7846be708d7de47978afc8791e5e782a45d7f90c7102ffa8f9db416830f))))))) (WD 27 JX (WD 34 (jI 2016531 0x57f7f1bfba4bd8687f7f2af6185611c6b08e0a9f0aa7c36be3099e8a3540eb5785ab2dc8fd7b0f6e727d4f9afee06df) (WD 28 (WD 25 (nFw 0xc0d1403e189a8faac23158460d47c8b08a7ad90c98e75bcc98bb51f11a8e6351c9fdc019f) (nJ6 0xdafba8043220ea3f96c23c3611e0d47f12c23801fd87174541d6429d6f73923ea3f84d47c66a3e24322019f)) (jI 2557203 0xc293ebf8c6a3d28c6d10d47c327d7f2c636824d3ee3269f709a8f8a4e7765f3520e311d42ca172e47f18da7d4469739aa79a8f961a8e071f))))))))) (WD 42 (WD 47 (nKy 0x458a68e828a85114174d11a451d2fd4c054f) (WD 48 (WD 74 (nKy 0x22c534741454288a2a2348a36ffa067eedc054f) (WD 34 (WD 49 (WD 60 (nP 0x10f1894431702b84584c) (WD 27 Jd (jI 939280 0xb862491c7712e65c4470ac5470d3856717f22e8eb99f734406df))) (WD 27 JX (nKz 0x1785190783fcebcc9b))) (WD 28 (jI 1967376 0x6de2c8060d91a8fad6118d61185a8f8c60d84b089f9c904b08ba3fd8ab4d8ab8b51f18d4738d47071f) (WD 35 (nAz 0x2b21ae6378121f5d0f18e64d2e921aeeb08e6b08e04d2e8f18e2e91ee4c0a2e91ee8fc81fe5431c07f934be8adb838f) (nAQ 0x2cfafa0d43b64a1355a1a8e73ebbd846761189a8e73558d3faff390d3fae8ff0d39f86c07f9a8ea0d4040f))))) (WD 58 (WD 34 (WD 63 (nKy 0x458a68e828a85114174d11a451c2fd4c074f) (WD 49 (WD 60 (nP 0x10f187ec30218b84584c) (WD 27 Jd (nIW 0x17062248e1dc25c65c22382b028e1a3834e0ace2ff2039afb8d136))) (WD 27 JX (nKz 0x1785190783fcebcc9b)))) (WD 44 (WD 28 (jI 1967377 0x71e318c9a5924359d6118d611809a591e3185d238481f9498105d23babf98230a8638b51f18d4738d47071f) (WD 35 (nAz 0x2b21ae6378121f5d0f18f121aeeb08e6b08e04d2e44d2e2f18e2e91e240fea4c0a2e91eeb7d431c07f934be8adb838f) (WD 29 (jI 1966865 0xe778c6c9a5c90d601fac236b08c134b8f18cba47240fe93022e91dd5f3046543180fed47e9a8fa351c1d7) (nAz 0x4b3ebe627d7227d716a571b286f08d6708d6073c6473c636a5635dae2617ea721035daeeafc4d2c5e4ac0df86a383af)))) (WD 50 (nK 0x1c1a42c703309c864) (WD 46 (nP 0x30c086442e705b84584c) (WD 28 (jI 2229135 0x2019c33f21aaf2a4797508d6508d624796eb4f69a7207538b08d4b95da11ae27d7c89f5d89f5c0e7) (jI 2687888 0x2847787f29f5e00fed7541759569fea4f4e7bce4e7bce1fea4ee5e58e9723da753939ddd42233d9cf79e4fafa93eb80e7)))))) (WD 57 (WD 28 (WD 60 (WD 27 Ji (nGB 0x1093ebe109f5a6aeb6191e5853ebe691e595412b4e3f99f9c32367055d6d0bfe4e123cb1d080aa27d7d413eb01bf)) (WD 34 (WD 27 Jd (nIW 0x17062248e45c65c15c0a382b028e1a3834e0ace2ff22398fb8d136)) (jI 2290832 0x1b7eea0219105a8ff55847c5611f06a3fcac23803fb0ec238e3ff392043226f590b0d47f8b51f1b51f01cf))) (nF8 0xb167d7f8c4fafa5a8f1fabe01b416a27d7f9e11af8e11af95b416864797857e41e4797b8ff90c71ee0a91eea3e071f)) (WD 27 JX (WD 34 (nD0 0xbfdf8c7f795ec28fefcf6118ec230153e22a7c7af88433d283541d7c5c7fc7390dec3bd596254fb47f706df) (WD 28 (nJu 0xc26947a8f96c230d8460d47c4b0889f7522b088e3fbece9635c9c5398d47c26a38cd4701cf) (nJ4 0x6153ebf8da8f488c6d9351f0d3ebf9d34fb8d34fb8751f1539dd94f3528d39ddb8ff939ab0918db89511b4e50b98ea3e59a8e071f)))))))) (WD 27 JX (WD 68 (nQo 0xad47e1ea324a59e4351f8ecb1e1b2c781a8c16a302a59e0b3f382f9c1e4c06cfcedeffd46c60d64115177751b6) (WD 60 (jI 2561425 0x405de1f0477865af2ac1ef0f86d09705a12e02f2ac2abad82927be0453290d5d6c6f7ebcab1ca59e85b49c825be670ef0db) (WD 28 (WD 40 (WD 70 (nGX 0x22043d3a14a8a250bad134946efe809f204fe0287) (WD 34 (WD 48 (jI 939280 0xb862491d1732e15c1470ac5470d3856717f22e8ef997734406df) (WD 57 (WD 72 (nGB 0x1093ebe109f5a6aeb6191e5853ebe691e595412b4ddf99f9c323cb655d6d0bfe4e94202a123671a7d7d413eb01bf) (jI 939024 0x2e310097a3c5d9715c28e2b0a39a38d38acdcfc807ff35dda2036f)) (jI 2557457 0x405a16cf0e85b0938b079142d9e61a003846800e1a85b382e0fe1547e54150b676eff98d43a6222c15c583e1c9f316cb51e6d0b636))) (jI 2561167 0x26c2191013a944a133fd5b967c5b967c2133fcb72ce0fee38f72ce3adff7e7e178753c267f8c267c7099f01cf))) (WD 48 (WD 75 (nAq 0x118aca2a14451511a451b6f9035f440afc04af) (WD 34 (jI 2560913 0x2091edfc91edc02faf2ac642e678d431c6a182f2acaaeb638d430453293575b1b6e5ec301ff6d272a5be6a5f9f623db80df) (jI 2155407 0x19c9a53d47d6c231b08c351f2584458d707dd49584475bf14e53eceba8f89a8e66a380e7))) (WD 72 (nM3 0x20a9f5f869f5922f2ac84fafc74235c34235c52f2ac148f2c5eaf81a4796dcff1a8d7cc2a2615811703d329f5b6) (WD 34 (jI 939024 0x2e310097a3c5d9715c28e2b0a39a38d38acdcfc808bf32dda2036f) (jI 2560911 0x26019c864409d4a2a133feb72cf96e59f1099feb72ce1fdc73dcb38eb7fbf3f57875584cff3099f384cf80e7))))) (nRY 0x16167d7f8627d7d1eaf803682d227d7f8f08d7c3846be2b682d06479782bf20791e5ee2ff351d0e0a91048638b73ebb8))))))) (WD 40 (WD 41 (WD 43 JW (WD 34 (WD 27 JX (nHe 0x6590d7d9e31e60caa06435e758478d611e02697889a5e178c785d23e1207f9498161748fbadfa863e24d2f1848692121a06df)) (WD 52 (WD 35 (WD 64 (nAq 0x23159454288a0a2688d228e0fc80bfc068f) (WD 27 JX (nOh 0x5f730e8ffdcbe28121b))) (WD 44 (WD 45 (nAq 0x462b28a85114144d11a451d4fc09058f) (WD 66 (WD 64 (jI 2360081 0x1156697a3bc3810fc583b6800e6fc4601fb1a86d8d430d001ce2c1cd0b665fdc3b47e51a16cdc1f2ca0c0bf327cc10f1de1c237) (WD 48 (nK 0x1860c277069100884) (nGB 0x8159a5c4778752f2ac321731e350c38d4302f2ac5575b1229948d5d6c707c2e1601ff8d4314b7cc36d272e7787023f))) (nCp 0x857787149f5cfd001012e57a2e94fae49ef952e578647947c1522191e537ffe1a7b73f867e84b96e2c1ca4fae08df))) (WD 50 (nK 0x864c2770310b1c1a) (jI 2290575 0x117f7f009e67e41aaf3523cb8054e1fdfd607d7123cbbad1e4d3909d0f5a8da5caf9fdfc8fef811f)))) (WD 64 (WD 76 (WD 48 (WD 27 (jI 2561553 0x80b3ebf2cdb23e227d7c1cfafc3e350c1e350c0a7d7c1b6c8f8366010beefc07660136bfe2b12dfbe9626a709514faf8d06a3b6) (jI 2418194 0x3054fafeb4c5df1351f069f5fc74d3ee1a69f70751f073177c14e77629e6a50d39ddb6bfc9cd5ee96f9c9ca1728ea3e0cd47126a3b6)) (WD 27 (jI 2561297 0x2059f5fac2bf1113ebe1cfafc7c6a1878d43053ebe18afc41b3008beefc0ecc02737f8ac48f615126a709629f5f341a8e06df) (nJ4 0x6153ebfd88c6d9351f0d3ebf9d34fb8d34fb8751f0c8c6d8539dd94f3528d39ddb9bf939ab39511b4e50b98ea3e19a8e49a8e06df))) (WD 27 (jI 2561552 0x202cfafcfcab4f8f8d43078d4300b34be12cd2f86c71261e350c0f0f040eade482c7126daffe276979217bb4faf8d06a3b6) (jI 2680337 0x5029de1fdfae50f8e73de70ce7bce0344b7c26896f86e84030ce7bce0a0f0cc1f95c082e84036d7fa106ad7262eff613ebf0e7d7133ebb6))) (WD 27 JX (jI 2561169 0x40bbc3ed5e558013ea090b98f1a861c6a18179562abad871a860453291abad8e0f8fb8d72df345b49cd0778481de101bf)))))) (WD 47 JY (WD 48 (WD 34 (WD 67 (nDc 0x110b8a4a30e27c412fc690a050f) (WD 27 JX (WS 17 6 0x306d8044404306100d8498442))) (WD 42 (WD 35 (WD 77 (WD 64 (WD 60 (nAh 0x43c489a3088d1084404c22) (WD 27 Jd (jI 918797 0x17da38d7917b17923b97f86bc75a70975af28848806df))) (WD 27 JX (nOh 0x5f730e8ffdcbe28121b))) (WD 27 JX (jI 2156049 0x4e3c63c39a5c121c825611e1ac23c09a5c23c63c1748f8f30281c55782a18f6cffc86bf981fcccd2e144d21226936))) (WD 58 (WD 44 (nDd 0x42158a250c39bfa4e0e2520a5f) (nNE 0x42fefea55d6e491e5c015390846b8908d7048f2ed6d8c412e57825caf38decfcd31525ceb5190846b99fdf023f)) (WD 20 (WD 44 (WD 61 (jI 2155792 0x167d714d4765193e7b08c3b08c044bc244bc79e97975cee1d73bb87fb939cbd7db6513a26a3bbac39051f) (WD 60 (nNJ 0x19751ffd6a3f96c23c3611e0d47f16b0e11b0b586d4c0e1fb03df0351f09837a7457cc86445d47f023f) (WD 78 (nNQ 0x58a9f5ff64532942f2fd9d08d7c6846be0eafa1757d0514ca42a095a9a24430a8fcab65fa7d7f823fb51f0ef87265f9074e520b1f) (WD 72 (nNJ 0xc043f51fcb611e1b08f06a3f8b58708d85ac36a606cbf51ffa9a8fa981ef91837a7457cc86445d47f023f) (nNQ 0xb14feffec4d25a4fefe19fdff9d08d7c6846be1fefe19349685412b5344886151f956e3f153ea8f4fd94585c665f919fefe08df))))) (nGB 0x40acd2e23bc3a97956190b98f1a861c6a18179562abad871a8629c4c707160f38df2df3685c2d07787722994814f)) Jj))) (WD 20 (WD 60 (nRP 0x102a7d7eb057e2213ebe1a7d7e3b1a861b1a86093ebe1857e20acc021ac2a22acc021ebe2ae1ff0351e345624f27d7db7bbf28) (WD 27 Jd (jI 2098704 0x10b3ebeb2f2a913ebe3c2358708d62af2a8323ca1930a8b23ca1e800b87fc0d463303d4c27d4909f534eafa8))) Jj))) (WD 42 (WD 34 (WD 27 JX (jI 918541 0x5e05be3b0c15f8bc978c738eedfd3897d5e60a41036f)) (WD 58 (WD 35 (WD 64 (nDc 0x106a8b8a9070e2fc6d010f9052f) (WD 27 JX (nOh 0x5f730e8ffdcbe28121b))) (WD 52 (WD 44 (nDd 0x42158a250c0e1d1fd1e2520a5f) (WD 45 (jI 3097616 0x7659f5ff013f794780e45d901b0a43d09f5fc206a3e19f5ff3d2c378e961bc24fafe36c290f3a7f8df763e75c416f44e6eb27d7f046f) (WD 24 (WD 50 Je (WD 46 (nP 0x3844864c2661810b9c16) (nNE 0x42fefe98956348f2e00a9c9fdfc24235c123cbba5caf04b95e73bc0d18ea7f82ab197fbf8cfefaa8256818f))) (WD 54 (nOP 0x101a98a2291ce7ff10d1528630) (nSB 0xec59f5ff4de51e01c8bb20179edf916cbef840d47c19f5ff2d44e6f856cbef9e13857b9ffb626787909fadcfaff8a4fafeaaf3dbf061f))))) (WD 24 (WD 44 (WD 65 (WD 64 (nDc 0x110b8a4a3070e2fc6d010f9052f) (nNZ 0xa2391f016543027f)) (WD 57 (nNE 0x85de1c49f5d16d9c29f5c3de1c64235c4846b827d74d0b6737df4fecf6d9c9edbc66fe9f13ebaa8256818f) (nBW 0x1226428b389f8d43640b1f))) (WD 50 Jk (WD 27 JX (jI 2409616 0x844fafe444ab9a47970351013ebf548f2e091e5e52e579cbf1558e230a1c51edfc93ebf59f524fa8a8256818f)))) (WD 44 (nOP 0x104298a128b0e5ff46c4528630) (WD 56 (WD 50 Jk (WD 46 (nP 0x384584cc30217382c864) (jI 2540689 0x1623fbffa504ad05b631191e5f0a9f12db1889f9ca8a11af848f2fcf94789c7f5b63134169117f6195298b1f9ca987f7f823f))) (WD 27 JX (jI 2819089 0xecac737f813f182a44424b750bcf6fd9099c2c737fade7b7e2a586f9a961beeb65f78d671deeb65f7b8ff3385ecef3dbf05ff8e6e9c737036f))))))) (WD 24 (WD 49 (WD 60 (nM8 0x85ef0fe8bcab1485ccd8d4316350c0bcab255d6d1575b1e2c1ce1f8ef0e296f9c0c0f60c6a1ebbc3f314ca018f) (WD 35 (WD 27 Jd (jI 919053 0x5eb470d788bcc5e2470e3b93fc3469c12e5af14412236)) (nHo 0x58afeffed14ca47d5f44bcbf67846be3846be0eafa2453290d04ad097e41e82568e8fcab87f8a9f0ef872346a5bfefe08df))) (WD 60 (jI 2409616 0x8127d7fd2f2ae290b9cd8d438b1a8702f2ae4abadd1575b8f160f387fa8e14b7cf138606350fa4fafe62994818f) (WD 27 Jd (jI 2413969 0x2027787ed2f2ae1485ce36350e16350e02f2ae255d6e455d6e1e2c1e70fe9f5052df3a03ee3818d43bfbc22778428a6538)))) (WD 56 (WD 64 (WD 60 (jI 2692625 0x230a9f5ff599f2fa1d81e4246c7cc76350f86c6a1f02c0f219e1c12091eb83bc382437af60b7ffe93fa1c6a3e0e3a58bc9f5fe9b3e5f70) (WD 27 Jd (nJ5 0xb2cfaff02df14ca4fabe92f2fdbc235f3846be1d5f4d412b44bf21e82569d1f956ffe9ca4e351c77c380cfd3eba53eb962994830f))) (WD 35 (WD 27 JX (nOh 0x5f730e8ffdcbe28121b)) (WD 44 (WD 73 (nM8 0x8259a5c87787a2f2ac5217336350c58d4302f2ac9575b455d6c78b0736df14ca402e16a96f9cb1a8783bc3823f) (nRP 0x102acd2e28ef0e87160e1b400626fc463b1a861b1a86034006350b660bfb863d0b66dc7fa3f2b92ca0c3327ccd1de1d5e2c1f0)) (jI 2491537 0x2c8ef0f909f5f7504ac0b6c60647979adb1814235e2846bc247979817e45f28f0717d05a40adb18b29fde8846bcc4faf823f)))) (WD 27 JX (nHm 0x1659f5fe057fabe03682d6351c33ebfd5b4168c235f3846bef23cbc57e43c8f2f3c1522e2fc86389b682d05ff3eba67d7036f)))))) (WD 24 (WD 27 JX (WD 60 (jI 2426001 0x409de1fede5585de1f9e84b87425c17956255d6e8abadc78b079c3f34ed5c93df0bcab225be791de120ef08a2994818f) (nF0 0x8b3ebf65e5544faf9e11ac708d655e550c8f2a647947a002e1fe06a3726155981ecc27d5213ea53abe061f))) (WD 27 JX (nHf 0x10a9f5fd8bcab306a20a7d7e74235c6846b9d23cb2f57c1a4796385605cffe6152f03d4c9f5249f514bcab061f))))))) (WD 20 (WD 27 JX (nHf 0x10a9f5fd8bcab306a20a7d7e74235c6846b94bcab0a4796398545b0f3c2d001bb1fe07a793ea493ea6f57c051f)) (WD 27 JX (nHf 0x10a9f5fd8bcab306a20a7d7e74235c6846b94bcab0a47965eaf83ce53430ac0bb1fe07a793ea493ea6cc2a051f)))))) (WD 40 (WD 68 (WD 27 JX (nRP 0x102bbc3e18778697160e30ed7e0bbc3e6340061340060f160e0d0b660f3b8e2d1f940d0b66deff6800f7327cc3cb51d50ef0f6)) (WD 42 (WD 49 (WD 32 (WD 43 (WD 74 (jI 525325 0x106a43ca90243cb624dbfd41efc0a3a84cf) (WD 79 (WD 28 (WD 34 (WD 48 (nBI 0x20d517152049ec49d0f88c4c0a054f) (WD 60 (nP 0x10f1c22431618313d894) (WD 27 Jd (nFH 0x2e18494642e62e12e0c60960c62de096e2ff1218c14cf5cd0b6)))) (jI 1967376 0x71e318c9a592435b09a591e3185d238481f9498105d238d431b9df9823aac233b51f18d4738d47071f)) (nHc 0x2167d7e34fac91a8c8b52b8f9e313650ece78c4b52b86bb5e1c2fc5e4201aed78de4aee77e9a5ab08d799a8e071f)) (WD 58 (nBI 0x110b8a4a302430b624e3fd008f8dc056f) (WD 48 (nBI 0x221714946049ec49d0f88c4c0a054f) (WD 27 JX (WD 24 (WD 60 (jI 2098703 0x42cfaf8627d692f2a913ebe8af2a8323ca4c8f287a002d87f846b941a8c3303d4c9856913eb14eafb0) (WD 28 (WD 34 (nFH 0x2e18494642e62e12e0c60960c62de096e2ff1218c14cf5cd0b6) (jI 2360848 0x10e7160e46fc466340061340060f160e0d0b660bfb862d1f940d0b66d97f6350fb4a82cd327ccf7787c31de1c71de1f8)) (jI 2418191 0xb0b3ebfc313ebe8f57c01b416913ebfd16d05a0c8f2f057e40f23cbc3c1522d87f846bf29a8e0c8638f73ebb8))) (nBI 0x110b8a4a6430b624e87c6e05011fc030f))))))) (WD 58 (WD 74 (jI 668429 0x47100ef4a8a250bad134946dfe80ff804fe8267) (WD 27 JX (WD 79 (WD 28 (WD 60 (jI 656654 0x108730a22850111501a044d97e84a362192240c5f) (WD 34 (nIW 0x17062248e45c65c15c0a382b028e1a3834e0ace2ff2039afb8d136) (nJ0 0x8e7160e8df88d8d00189a0030f160e1a16cc2fee1968fca0d0b66e3fe64f9c52a0bab1a8677787c63bc39c7787071f))) (nJ1 0x415de1f187786904fad1c583a37e2363400626800c3c5838685b30bfb865a3f28342d9b8ff993e7122aaeac6a1cc27d7071f)) (WD 34 (jI 2020881 0x2bfbf867f724f18e4486b9934b0534b02f18e0ba478303f0b30202e91ed97f5847ec5c62d431d154f8d3fbb6) (WD 28 (jI 1967632 0x71e319121acc26961134b05e3182e91c1207e2930205d23b65fd611f6608cb50c68b51f0c6a38e351f8) (jI 2229777 0xc2cfafc30d47a5a6bb23f5e6621c4c2438983a6bb072fee09c6fc5428a0397f76cbfcd3efb1f5d971abb446a3e58351f8)))))) (WD 27 JX (WD 34 (nMZ 0x2ff7f1ff74af618ca9f93fbfb0a9f92f61875f1859e8a6a81d7c6e3ffce5dd5969b08e72a7edfee06df) (WD 28 (jI 2561423 0x420bcab0642e632f2ac2abad838d430114ca43575b1c7fcb7cc8303d8b6d2724c6a187de1f04ef0e19de1dc) (nE5 0x6153ebf8da8f488c6d9351f0d3ebfb751f0c8c6d8539dd8ca88d84f3528d39ddb8ff939abee50b94a69f73ea3e59a8e071f)))))) (WD 27 JX (nHc 0x2167d7f6b52b8f9e30835107650ece78c4b52b86bb5e1c2fc5e4201aed78de4aee77e9a5ab08d7593ea493ea06df))) (WD 34 (WD 27 JX (nKz 0x1785190783fcebcc9b)) (WD 58 (WD 32 (WD 52 (WD 44 (WD 28 (nJ0 0x8e7160e8df88d8d00189a0030f160e1a16cc2fee1968fca0d0b66e6fe64f9bd2a0b5b1a8677787c63bc39c7787071f) (WD 35 (nDg 0x5c28218f47cedb98fc) (WD 29 (nJ0 0x8e7160e8df88d8d00189a0030f160e1a16cc2fee1968fca0d0b66e6fe64f9bd2a0b5b1a8657787ca7787947787075f) (nJ1 0x415de1f18778690ef0d1c583a37e2363400626800c3c5838685b30bfb865a3f28342d9b9bf993e6f22aad6c6a1c427d7075f)))) (WD 35 (WD 50 (WD 45 (WD 28 (jI 2286863 0x1b4a82c064c79351f4751f0cc98f0ac220d8abe5eb2142b089d4fcb1576d8463ea3e19a8e39a8e071f) (nDg 0x5c28218f6fce8b98fc)) (WD 61 (WD 46 (WD 39 (nAU 0x2ac283395fd1163609df) (nK 0x1c0cc2770690c8858)) (nK 0x1c0ce1070690c885c)) (WD 28 (jI 2409871 0x1083d60716718af581c542d9c0fee1c547e54142d9ce27f8b07bc64638112c56350e37787e11de1e31de1fc) (nDg 0x5c28218f6fce8b98fc)))) (WD 46 (WD 61 (WD 48 (nCv 0x341c0cb9df8750c1f) (WD 54 (WD 39 (nAU 0x2ac283395fd1163609df) (WD 80 (nK 0x1c0c43661390b18a0) (nK 0x1c22c5021710c9860))) (WD 45 (nAU 0x21c4991272bfba040b5f) (WD 53 (nHt 0x2392c9274bf09605cf) (WD 59 (nIN 0x2123239afc472b1180a0b5f) (jI 533385 0x215c89873bc90442a8177)))))) (WD 28 (jI 1967631 0x36400c018362351f45a8f86306c184ce0d8ab179c903099dc4ff62aed58463b51f0c6a38e351f8) (nDg 0x5c28218f6fce8b98fc))) (WD 51 (WD 45 (WD 28 (jI 2561039 0x201bf50b670972b92479654235ae47963972b8edaa9d7ca3c5d4f8b08c3624b6a11ace9f5f189f5ce27d7038f) (jI 2958352 0xa17bc3f189f5e023e8d3f5c084467a0ff5275e7bcd63fd49cc844679cfea975d43d3aea7e73bb0936027de7bcce4fafac27d7038f)) (WD 48 (jI 262789 0x2a3b39480bb) (WD 24 (WD 56 (WD 53 (WD 28 (jI 2151439 0x5be8c9f48978a25edd73b8eb9ddcbfb939ceede55847a9d7df4b08ee6a3f36a39da8e7d61c830f) (jI 2552849 0x18a4fafe66a3c08fcf617d3c278bc27b6f151c6f151dcbfb212b98a40faa69f79ea3f099ce3e934fbbb51f58d473ddaca830f)) (WD 57 (nED 0x232ac743cec0016f) (WD 43 (nBs 0x61a0c2ea1ca856b0afc0c) (WD 28 (nGB 0x4eabad8647962423582aeb6491e595412b4e5fd5d6cfdbc708b08c123670d080aa211ac69f5f089f5c627d701cf) (jI 2962577 0x2827787e109f5e9258e0e3fea4c4e7bcc04b1c1d3fd4995190609cbf258e0ee6813bc539dd83fbeb863384ca39ef3189f5f2827d701cf))))) (nBn 0xa3a3f0e06395fc3a0d1f)) (WD 56 (WD 43 (nEH 0x28f6747fa464b30) (WD 28 (nGB 0x4eabad8647962423582aeb6491e595412b4e5fd5d6cfdbc708b08c123670d080aa211ac69f5f089f5c627d701cf) (jI 2962577 0x2827787e109f5e9258e0e3fea4c4e7bcc04b1c1d3fd4995190609cbf258e0ee6813bc539dd83fbeb863384ca39ef3189f5f2827d701cf))) (nBn 0xa3a3f0e06395fc3a0d1f))))) (WD 48 (nCv 0x341c0cb9df8750c1f) (WD 45 (WD 28 (jI 2561039 0x201bf50b670972b924796d42358e47963972b8e9873d7ca3c5cff8b08d7624b6a11ace9f5f189f5ce27d7038f) (jI 2958353 0x50bde1f8c4faf011f469fae042233d07fa93ef3de631fea4e642233ce45657aea1e9d73fe9a7da53ebf0936027de7bcce4fafac27d7038f)) (WD 24 (WD 39 (WD 55 (nK 0x86ec30219b83184e) (WD 28 (jI 2421903 0x1322558d23cb9108d7548f2e613ac6972bc12e579c9f58469aac66211ae64fafc53eb8d3eb8e8256818f) (nKJ 0xa0bbc3f089f5e7782cc67fa93973de653fd49cc22731a1119e0844679c9f9ceed32add9b9ef3193ebe509f5c719060818f))) (WD 57 (WD 28 (nM8 0x2e55d6c523cb848f2de85b30a16cce3faaeb70ede3885846091b3a908d604235993ebe213eb984fae7412b018f) (nRw 0x505de1f844faf4a58e0e27fa93c1fea4ef1a7eb8469fae71fd2c70786813bc673bb01fdf5ebcf79839ef3193ebe509f5c719060818f)) (WD 28 (nNL 0x266048c24b95e448f2f148f2e76b0cee67e972bd2c006596119b08d60c2358f3ebe193eb8e4fae3d04ad061f) (nGG 0x505ef0fc313ebcfe1fec242233c87fa93c4ff5273aed5aee67e84467a6a01b2e73bb379ef3079ef31c9f5f2c27d71e320c1061f)))) (WD 56 (WD 43 (nEH 0x28f6747fa464b30) (WD 28 (jI 2560912 0x803bd5d6c647967575b242358c8f2d5412b4e5fabada0b08c93019d48d9c684056211acd3ebe227d7313eb80e7) (jI 2958226 0xa17787e227d7804f258e0e47fa93b258e0eb9ef311fea4f5190609cbe4b1c1e269f64850b5ca7d7e03fbebcc670999cf79993ebea13eb80e7))) (nBn 0xa3a3f0e06395fc3a0d1f)))))))) (WD 28 (nJ0 0xb993ebe51ce482bcbf01787524faff19f5fc6bc3a8508d70e81d274235c7a074bb3fc235e59f5fca9f5f9c9f5f071f) (WD 50 (WD 45 (nRl 0x859f5f0c4fac906a31cdf88c04b95e49f5f467d7c325caf0a11a830a03e5b05910a11a9d4fc8501c26a3e5c235a61a8e071f) (WD 61 (WD 24 (jI 2413841 0x4293ebf1cfac935190846be0ede3c89e33c49e33c2846bdf42d9dc2fe6033d49e97a458ab84351fac846bcda8e3d04ad061f) (nFA 0x48424142ce47f910333b0)) (jI 2622864 0x1d8b1cdfc231cde4084cf1064b40f1cdfd18e6fe2c8bb202fcab8f22ec831bfd270bfd7deaf4696102133f96961bd22133fc))) (WD 46 (WD 45 (nE7 0x10513ebf0d3eb123518750b6700972bc4247973c4235c1247970c972bc3a61cf17ca3c5d0ff611892c4970751f3e6a3b8) (WD 54 (WD 61 (WD 48 (nSJ 0x762e39bf8631cde4842678af28f00e45d900b9ab3f0c737f2573567dcafcb65f7da84cfe1941e4d9e0fd23ce84cfe5d2c37a62133e071f) (WD 24 (nF6 0x4113ebf0cfac435184a4f149f5fc252239c2fa479763272f1146673108d74b51c3a095b8) (nBm 0x4446414e5ff910b2bb0))) (jI 2622864 0x1d8b1cdfc231cde4084cf1064b40f1cdfd18e6fe2c8bb202fcab8f22ec831bfd270bfd7deaf4696102133f96961bd22133fc)) (WD 48 (nRl 0x859f5f0c4fac906a31cdf88c04b95e49f5f467d7c325caf0a11a8f60b221423539bf90a039e1407ce6a3e5c235a61a8e071f) (WD 24 (WD 57 (jI 2417810 0x844fafc53eb20d46455d6e291e5d8846b8a47977a16ce142d9ce3faaeb72b08cb3019c9236786a3e5211af26a38e8256818f) (nNu 0x3b14c737f8cc737922133c560a900925ba0179edfa220ff7a559c77a4b65f7a4b65f7b91faf3dbf2f34270f385e97cd09cf2961bf32133e071f)) (nNu 0x3b14c737f8cc737922133c560a900925ba0179edfa220ff7a559c77a4b65f7a4b65f7b97ff34270f385e97cd09cf2961bf32133e3af3dbf061f))))) (nJ1 0x5967d7f189f5e906a3ca39c905797e02f0ea49f5fe33ebf8d78750a11ae1d03a4e846b8f40e9747f351fdf08d7cc351f071f)))))) (WD 46 (WD 56 (WD 20 (WD 81 (WD 28 (jI 2291086 0x23611a849f5fa13ebf142351211a837cdb9aef9a2b72c559a846b8d3ebf0a7d70d3eb8fc2994) (WD 35 Jl (WD 29 (jI 2291086 0x23611a849f5fa13ebf142351211a837cdb9aef9a2b72c559a846b893ebf14faf093eb91c2994) (jI 2422031 0x162cfaff1cfaf267d78eeaf806d05a89f5ff16d05a191e5e12fc83c8f2f1e0a9172ff218e3b846bf16a3e075f)))) (WD 57 (nK 0x1c0ac39228b854868) (WD 48 (WD 28 (jI 2286863 0x1b4a82c064c79351f4751f156111fac850ac2271ff2c55c264c7c6c55f9d8463ea3e19a8e39a8e071f) (jI 2549009 0x30a4fafe36a3d146a1302c1779351f0c9f5fdba8f8a4e7767fc1a90939ddb8ff998338560bbe37da3f3269f73ea3e59a8e071f)) (nP 0x383d86045170a90d1870)))) (WD 24 (WD 28 (jI 2155664 0x1d81e8751f1e07a4d47c4b08916110ca82ce3fe07a3f165b6118f51f09a8e3351c6fba935c61814f) (WD 35 Jl (jI 2413712 0x10259a5ecef03179571485cec5e55c9575ba2aeb71e2c1e72fd2df395c2d4c6a1c8778793bc0f14ca4d8d43814f))) (WD 54 (WD 80 (WD 28 (jI 2360848 0x16e45328a8eafa10eafa1d04ac0e15c43d04ac1d1f94d7ffbcbf733eea4317c39b846bc79f5fc327d7c727d7c78a6530) (nHo 0xb167d7f8e7d7926a3c88a6528bcbf6ceafa1757d0e825684bf20f412b4747e55cbfef87169ca4f846bf36a3e3c5329061f)) (WD 50 (WD 28 (nJ0 0xbe453290bcbf483abe88757d1d04ac1c2b88f412b0e8fca72ff17c3867dd4de11af3cfafe327d7ce4faf9e2994061f) (nHo 0xb167d7f8e7d7926a3c88a6528bcbf6ceafa1757d0e825684bf20f412b4747e55cbfef87169ca4f846bf36a3e3c5329061f)) (nK 0x1c2242e2193141828))) (WD 73 (WD 28 (jI 2360720 0x4e55d6c291e58d575b1108d6148f2d342d99b6fd04ad055d6c216118523676908d6327d7c213eb8c27d73cc0674) (jI 2827666 0xa05de1f8227d7929638384ff5270f787e0a58e0e23ad99c27fa93a634fd736df8c83060963838673bb04fefaf6f3de6193ebe284fae3d176af4)) (nID 0x1e506375ff2748630))))) (WD 28 (nJ1 0x4738b0746fc465e2c1ccd00189a0031d0b6617f70cb47e50685b371ff327cc7c583cd2a0b7b1a8677787c63bc39c7787071f) (jI 2753810 0x7c559a5f8c1de1f2c669ba30e5f65c669b996c03625b00d8e34fd616f82d963dd1818d3f5b8ff9616ac78cd37991a84deadcdb387787d607787071f))) (WD 20 (WD 28 (jI 2421902 0x2644ab1a47972211aea91e5cc275952e579cbfaac6558467211ae64fafc53eb8d3eb9e8256814f) (jI 2827407 0x282ef0fc227d79de0b319fea4e5cf7994ff5273089cca844679cbf956ecb39dd9f9ef3193ebe509f5cf19060814f)) (WD 24 (WD 28 (jI 2421902 0x2644ab1a47972211aea91e5cc275952e579cbfaac6558467211ae64fafc53eb8d3eb8e8256818f) (jI 2827407 0x282ef0fc227d79de0b319fea4e5cf7994ff5273089cca844679cbf956ecb39dd9f9ef3193ebe509f5c719060818f)) (WD 56 (WD 73 (WD 28 (jI 2360720 0x4e55d6c291e588846b02aeb6448f2d342d99b6fd04ad055d6c691b3942c233908d6327d7c213eb8c27d73bb78f4) (jI 2827665 0x140bbc3f044faf252c70709fea4e2e7bcc04b1c1c87fa93a634fd736df8c83060963838cfefaf2ce7763f3de6193ebe284fae3b409df4)) (nID 0x1e506375ff2748630)) (WD 25 (WD 28 (nCp 0x266048c24b95e448f2e5846b0d2e579d23cb9dac33b97fb00186972be658467c2358f3ebe193eb8e4fae2d04ad065f) (nHx 0x282f787e189f5e7f0ff6121119e43fd49cbcf7986844679cff5273aed5aee5ff500d8684467ce73bb3f9ef31c9f5f2c27d716320c1065f)) (nI 0x832870c1c))))))) (WD 35 (WD 64 (WD 41 (WD 52 (nAq 0x23159454288a0a2688d228e0fc80bfc068f) (WD 27 (jI 2422032 0x102a7d7fb31a8744549764c2b0a61582c6a1c342d9cf47e54342d9dc1fe741af44fd52a7ae56350e727d7ed1a8e06df) (nHx 0x1f0ab34bfd95b9b743ca04ec854cc2854cc156e6dc31a7eb9e3dd190c69faee0fea88daf1c5faa4a573955b9b73bbc3e18ef0e48ef0e06df))) (nDc 0x110b8a4a3070e2fc6d010f9052f)) (WD 27 JX (nOh 0x5f730e8ffdcbe28121b))) (WD 44 (WD 52 (WD 43 (nBI 0x110b8a4a302430b624e6fd007f88c056f) (nMc 0x153eba8d47021ef18e2435e134b226962f18c5d238903f526042e91dd5f8adb150c72b08d46a3846f)) (WD 20 (WD 65 (WD 61 (nE6 0x4287787967d73d42d9c09488e813ebf8a5223a7ca3c5c1fcf38dcfb647f18e2cf351cb108d72cfae08df) (WD 64 (jI 2360336 0x215669751de1c087f160e6d001a6fc478d001a7160e342d98bfb86b47e50d0b66e0fcb283b327cc13fb1a86a3bc3846f) (nF0 0x8aef0e527d780225927d7e33ebe3044b0eb9d9f6a603ae76e07e7146127d72c00fc562af708d6527d708df))) (WD 48 (nBW 0x1226428338df8d671c0b1f) (nE4 0x2147787967d764d2efb338f0b38f4685b3b7df8e4e7cfcfe3908d73bcee5908d72cfaeed04ad051f))) (WD 24 (jI 2360463 0x209669721de1e8bcab1485cd8bcab255d6d1575b1e2c1ce5fa5be640b85d31a8643bc3d453286c6a1814f) (jI 2422032 0x162bbc3f293ebf84532945e5fb6757d0babe87412b425f907a095a3a3f2ae5ff7c38fb8925c235f293ebfac5329061f)))) (WD 52 (WD 46 (WD 50 (WD 61 (WD 24 (nJ0 0x228feff684b6cc0153a6e5cb248cd62919ac3096d8d0a035d0b66e17fb51bd4f7435854feb211aca0fefd68256061f) (nFA 0x48424142ce47f910333b0)) (nHf 0x853fbfeb80581229889f5f842a73d3ebf1c8a60b1cde18501cb5ab8858e6f713f8501c10fea7f2d08d72bfbe08df)) (WD 61 (WD 48 (jI 2557199 0x857f7f5542d9c06cb0e49f5f040a9cf9f5f0cd961d3e51e2e2ff08d6898e6f9edaa9ce54fe5c2358a3fbe08df) (WD 45 (nAU 0x21c4991272bfba040b5f) (WD 24 (WD 54 (WD 80 (jI 2418062 0x410feff4949e2054e8ca44735ff27d7f248f2e6d47c53d0de228cce0a9fc5211ae27f7caa095b8) (nK 0x1c2243261810b98a0)) (WD 59 (jI 2548878 0x1083fbfe44091d02a70123cba8846b9cdfb902714a4474b08cb73a8e3b6180c86de5fdf528256818f) (WD 27 JX (jI 2544784 0x1023bc3fd1795704fa81575bd4c6a1c05e55e7c88dce279575ba0846bab1a87884587812df3e77849de1178704818f)))) (nBm 0x41c2464e6bf910b2bb0)))) (jI 2286736 0x847f7fd12d2a4d5dd8054e6d9f40d5dd92f88a10a03968d820be229c4f972be92292d4fe526f6c9fdf023f))) (WD 27 JX (jI 2684176 0x118aef0ff9905a442f0e0900d390c9b5b1f0a7d70d8d43ebdad8f8c69c863e96adaf213f6e8fe91e5f7b1a87d7de1c9ef0e06df))) (WD 20 (jI 2290831 0x42fefe9274005d2824fafc01539d3ebf2846a4846a1972bce5fcb953aa7f2a11ae47f7dcbf2a814f) (WD 24 (jI 2290831 0x42fefe939e234fafc01539d3ebf2846a4846a1972bce5fde373aa7f2a11ae47f7d5797e9ca87014f) (WD 73 (jI 2291087 0x417f7f24e78869f5f801538e9f5f8a11a8908d41972bcdb7ef2fda5e371d53f8a846b88fef9d2a1d4) (jI 2557200 0x215fdfd537e23012e57927d7c102a73e7d7c54235061407ce846a6e3fb0591e90a03eca9fcb846b147f7d525caf061f)))))))) (WD 20 (WD 28 (WD 66 (WD 60 (jI 2409615 0x1024faffa5e55c52173b17957255d6e2c6a1c9575b8f160f387fa8e14b7cf1386a6350e64faff62994814f) (WD 32 (nM3 0x47158f098418b376dc5c20c1ab1e04f34724f3470e318f6f7fc9e63cb1579d08d71d3ebf0e7d70f3eb8f4de368) (WD 27 Jd (jI 2147855 0x20b3ebf59795644fafd15e558323cb0c98562c8f2c3d001b87fcd441981ee7846b973ea267d469d5f68)))) (WD 32 (jI 2020750 0x3134a1b51fa1a8fc5611071ae158441c98f38bffb3a6b08e36a3f0b51c36a38ff7534) (WD 27 (jI 2413968 0x2024fafed2f2ae14fafe5ea5805e55c4abadc2d547c4abadc3c583cdefd3863a5be79adfef193ebf3351c68a6534) (jI 2823569 0x7c12cd2fed29459c2b34bf9469527014a2ce24b1c1c2e276f892c7070e334de6f7f18db1d0835799e491e3ef0f82778710ef0e33c8c4b4)))) (jI 2417808 0x813bc3f1ef0c89f598bcab8a42e762f2ae4abadc58d4392aeb71e2c1e717d2df3c7dc6a6350f33eb9e2994814f)) (WD 24 (WD 28 (WD 32 (jI 2020750 0x3134a1b51fa1a8fc561112c220e4c79c5ffd9d358471b51f85a8e1b51c3fba91e35d4) (WD 27 (jI 2409615 0x1024faffa5e55c52173b17957255d6e8abadc78b079c5f4b7cf1386a6350e64fafdb51c514ca4d8d43814f) (jI 2823312 0x7c259a5ff4a516713f515d8a516724b1c1d12c7071c669bce2fa106af118db52b736e7de1f09de1c8778713c8c4a6adcdb814f))) (jI 2823312 0x7c259a5fc5de1eb29459c4fd457629459c92c70744b1c1c719a6f38be841abc4636d4adcdb9f787ca77871bc8c4a6adcdb814f)) (WD 32 (WD 28 (jI 2561422 0x133086440275288a133fd1099fe2dcb381fdc70f72ce0fdf9f9c5fde1d536e59f1c267f86133e1c267dc) (jI 2418191 0xb0b3ebfc313ebe4b51e1fabe00da0b489f5fe9c8f2f057e40f23cbc3c1522e2ff218e33c235f4f51f0eda0b70)) (WD 27 JX (jI 2418191 0xb0b3ebfd5eaf803682d18d47033ebfd391e5e0afc81e47978782a45c5fe431c67846be5cfae267d70ada0b70)))))))) (WD 39 (WD 27 JX (WD 34 (nMZ 0x2ff7f1ff74af61d4a9f88a9f86f61875f1859e8a6a81d7c63d596eaffce45fefe1b08e72a7edfee06df) (WD 28 (WD 32 (nQ0 0x60d1403e185a8fa351f12c222fee02b08869202757d9311d8463d47c26a38cd4701cf) (nRl 0xa0aef0ff5a88d0126ebc93ebe8cfaf869375e175b3329be006eb6663c5ca1757f25be72bbc3f85cf79cf3ebe193eb924fae06df)) (nRl 0xa0aef0fe34faf46a234049baf24fafa33ebe1a4dd785d6ccca6f801bad998f17285d5fc96f9caef0fe173de73cfaf964fae071f)))) (WD 32 (WD 48 (WD 43 (WD 67 (nBI 0x110b8a4a3024f624df7c412fc4c2a050f) (WD 20 (WD 57 (WD 27 JX (WD 34 (jI 2413712 0x422fcfe37e74aaeb7148f2f091e5d1dbc7a50b67379e35f1e5575bf246cf2211ae04235cffbe6bf39a8256814f) (WD 28 (jI 2368655 0x4e55d6e291e5e123cba3b78f4a16ce6f3c2c23caaeb7e48d9e44235c0846b993ebf109f5e613ebde8256814f) (nKJ 0x1417787e113ebd29638389fea4f07fa93a3409de91a7eb9bcf9ceed296383f1fdf5e5cf79839ef3193ebe509f5cf19060814f)))) (WD 27 JX (WD 34 (nHo 0x8163dbf8e3dba4c6a1d11525d930ac298561bb78f4bb78f1bfb876f3f0cf69b1a87ed13f1d8d439efcf9b1edcd2fc8051f) (WD 28 (jI 2020494 0xc4d28da8fe1a8fcac221c6b8ac221c98f3abff671ac239b51f8b51c6d473fdd4814f) (nE5 0x6153ebf8da8f488c6d9351f0d3ebfb751f1539dd8ca88d9539dd8e3509b8df918dbe939ab3a69f73ea3e59a8e79e6a5051f))))) Jj)) (WD 27 JX (WD 34 (nQY 0x17fbf9ff7012fbd871fdff0a9f9153f1bd863af8dcd5075f1ba3f67a9d5963ce4f611dca9feff7036f) (WD 28 (nQu 0x3134a3351fc1a8fcac221c6b81f75236111d6fe29c87d9c658473351f8b51c6d4701cf) (nHm 0x18a9f5fcda8f012f231b69a8f8d3ebfeea3e3231b629ceecca88d89e6a534e776eb7f285c8939ab74d3eefa8facd47038f))))) (WD 24 (WD 57 (WD 27 JX (WD 79 (WD 28 (WD 59 (WD 60 (nB9 0x205614dd7ad2b8810c472a02af) (WD 43 (WD 34 (nFH 0x2e18494642e62e12e0c60960c62de096e2ff1218c54cb5cd0b6) (jI 1836174 0xc2694f51f8d47cb7a93222837a938df0cbd31aeafb39d8467a8f89a8e66a381cf)) (WD 34 (nQY 0x17fbf9ff7012fbd871fdff0a9f9153f1bd863af8c59e94d5075f1badfd5963ce4f611dca9feff7036f) (nQu 0x3134a3351fc1a8fcac2227dd48d844747f1ae4e29c87d9c658473351f8b51c6d4701cf)))) (WD 34 (jI 2147856 0x53fbf86fee48bd8641fdfcca9f0553e04bd86199e8bd73bb89fcd7c70b9c872c238f53e35fdc2eb0e70) (nQz 0x309a51ea3e8d47d34dfb389eb08a98d72bece3b08c7a8f84d4719a8e3d61c818f))) (nJ3 0xb167d7f8c4fafa5a8f1fabe01b416a27d7fc5b416864797857e41e47978f0548babf90c713c235f9ea3e071f)) (WD 34 (nMZ 0x17fbf8ffba57b0d1fdfd854fc454fc37b0c3af8c2cf453540ebe31eacb6c3fb08e127fce4f2a7edfee06df) (WD 28 (jI 2020750 0x3134a1b51fa1a8fc561112c220e4c79b0fac23fb1ae2fd9c76a3f0b51c36a387f7538) (jI 2418193 0x182a7d7f0da8f244636c4d47c1a7d7f3751f064636c14e7764a73bb0e3509b61fd34fbfa5446cb273567ea3e2cd470e79a970))))) (WD 27 JX (WD 34 (nMZ 0x2ff7f1ff74af61a3fbfb0a9f88a9f8f5f1859e8a6a81d7c63d596e37f7b0fbce47b08e72a7edfee06df) (WD 28 (jI 2020494 0xc4d28da8fe1a8fcac224b0887263ce7fe35cbf671ac239b51f8b51c6d471fdd4818f) (nE5 0x6153ebf8da8f488c6d9351f0d3ebfb751f1539dda539dd8e3509b8df918db89511b5939ab3a69f73ea3e59a8e39e6a5061f))))) (WD 27 JX (WD 34 (nQY 0x17fbf9ff7012fbd871fdff0a9f9153f3d7c62cf4a6a83af8cf565babfe727b08ee54ff7fb96f61830f) (WD 28 (nQ0 0x60d1403e185a8fa351f12c222fee02b08869202757d9311d8463d47c26a38cd4701cf) (nHm 0x18a9f5fcda8f012f231b69a8f8d3ebfeea3e54e776a79a94d39dd9e50b973fe5446ec9cd5ba69f77d47d66a39c8c6d830f)))))) (WD 27 JX (nJ3 0xb167d7fd7abe01b41698d47067d7fc5b416864797857e41e47978f0548babf90c713c235f5cfae4cfae06df)))))) (WD 27 JX (WD 20 (WD 60 (jI 2287119 0x20a9f5f869f5922f2ac84fafd12f2ac148f2c398542d879e0b4006e27f1a8d3e07a0d08d7553eb1bd5f28) (WD 28 (WD 32 (WD 41 (WD 48 (WD 34 (jI 2491665 0x8977e238c6fc44b8b07a37e23b1a00389a003878b078685b39e8fca8685b3b8bf8857ebbfb879b1a870993e72b400768df8806df) (jI 2753807 0x39e4ae5b4109ebc00d3f4e4c093fc7024fe334fd386e079e9b81e7bb1fb40e9c29c2bd1d0013cf8127f198127ce6049f071f)) (WD 43 Jm (WD 34 Jn (nQu 0x3134a3351fc1a8fcac2227dd48d844747f1ae4e29c97d9c258473351f8b51c6d4701cf)))) (WD 75 Jo (WD 34 (WD 48 (jI 787725 0xb8c294685d8b8970c6e5fe25e369674cabb4206df) (jI 2561423 0x10123dbf848f6e5af2ac190b98cbcab27c88dcda7cbd86d6350c6abad812df3071a86197e7c623db8de1c134)) (jI 2692238 0x4d84322013a9449099ff084cff2dcb383fb8e39990783efcfcec7de1d426e59f34267f8c267c7099f01cf)))) Jp) Jq)) (WD 24 (WD 60 (jI 2287119 0x20a9f5f869f5922f2ac84fafd12f2ac148f2c9b0f3c16800dc4fe351a7c0f41a11aeaa7d617abe0f30aa8) (WD 28 (WD 32 (WD 41 (WD 43 Jm (WD 34 Jn (nQu 0x3134a3351fc1a8fcac2227dd48d84475bf8a725f6709611ccd47e2d471b51cf8d7014f))) (WD 75 Jo (WD 34 (jI 2560912 0x4123dbf923db805f5e558c85cd979565575b49c4c70e2c1e6d797b0c08bcb7cc71a8665f9f623db922994bc6a180a7) (jI 1967246 0x182694da8fc351f22c229eb6432639d8f3ece2b08cda8f88d4731a8e7f750cc6b814f)))) Jp) Jq)) (WD 34 (nQp 0xafefe6fee025ebd870feff953e2a9f1b5f1899e946a83ad5e2d596ec7dce46b08ef53ed7f72af61830f) (WD 28 (WD 32 (nQ0 0x6134a3d47d1a8f8961113eea47e2ba1c5393b1efb386c231ea3e1351c66a39d8d7014f) (nRj 0x6293ebf816f8c6d21a8f8c9f5ff4d47ca4e776be6a438c4751650b9763f39aa3269f77351f186a3a4351cb18da7a88d028f)) (nRj 0x6293ebf98d478097c63690d47c64faffa6a3e5273bb5f3521c623a8b285cbb1f9cd51934fbb9a8fac351cf18da7a88d028f)))))))) (WD 48 (WD 62 (WD 27 JX (jI 1967633 0x2b51f0c351a4f18c62f060c86b1d61186b08c0269623c6305d238e4c081748e1a863707f934b6c81fd21a8f6)) (WD 20 (WD 28 (WD 39 (WD 27 Ji (WD 34 (jI 2016530 0x2bfbf8dfdd25ec382c238d611c153e154f82bd8616be338d503ad5e16acb743f33d45fdfc6e722d4f9afee06df) (WD 32 (nFw 0xc134a6d47d56118ac2306a3e458444c6b97ad90c98e76fcfb39351f11a8e6351dfeea014f) (nRX 0xc54fafe05bc8c6da6a3eb4d3ee69a7dc751f1918db14e77665446d76ee78c6a13767e9f5fcc9cd5aea3e3351d26a3b4f352828f)))) (WD 57 (WD 38 (WD 32 (WD 59 (WD 60 (nOR 0x105289071bf505c02061150525) (WD 63 (WD 27 Jd (jI 2098706 0x10b3ebe189f5a56a5644faf8f7c9e1df278073c611cf1836a560eb9d8fb5300eb9db85fce78c50ca704a18d56aa3a44faf6)) (WD 82 (WD 41 (WD 43 (nDP 0xf01d6f1014f) (WD 27 Jd (WD 34 (nAQ 0x2ff7e63fb812fbd863fbf7b08cec2302a7c8a9f1bd8475f1706a875f1747e19eceacb639ca953fa3fb836f) (jI 2155407 0x19c9a53d47d6c231b08c351f2584458d707dd49584475bf14e6bece5a8f89a8e66a380e7)))) (WD 74 (nDe 0x11051a8144a186d7f47aec6fcd20a5f) (WD 83 (WD 75 (nOT 0x20428c504a061b4ff41e2d606952) (nOR 0x100a90a241b9fc4f2061150525)) (WD 72 (nCU 0x402a4289c6c7f421411308184966) (WD 34 (WD 27 (nG 0x836890) (jI 787981 0x2e18494642e62e12e0c6daff4d312f8cd2cd5cd0b6)) (nQQ 0x184d28f51f2d8461b08c1a8f8b7a90b1ae122281bd49aefbecf7865f1a8f84d4719a8fc)))))) (WD 27 (jI 525706 0x101542938d97d24a320c49543b) (WD 85 (WD 86 (jI 2098706 0x10b3ebe189f5a56a5646ca18f08d61c2358073c611cf1836a560eb9d8fb5300eb9db57fc1a8c1134bcca18d530bfa44faf6) (WD 87 (WD 34 (nNN 0x44bbf11c637e225c583d1bf11cec6a1c6c6a1c0d001c4d001c3c583c342d9cf47e54342d9daafcc9f38442bf04bfbfb87db400768df8806df) (jI 2491920 0x1464130a84d4b1c88b73e3b9ef30dcf798ad4b1c1b46523cfc4606d194b59fcb9ef8a37dbed34bbf8c5b9f0c8b738e45b9f8)) (WD 34 (nQw 0x20b7e7f0efce4a389645f9fc7846b8708d703fbe0bfbe0638960eb9dc7da9883ae776abfd6b5b9ab2d54dc9bfef8dbf3b6) (jI 2098704 0x138bcaa44faf8f08d61c2358abcaa0eb9d864c2a1ed4c03ae76d57f303d0cd47f34555c67d7c327d71c9f5f8)))) (nOR 0x100a90a241affc424588184567)))))) (WD 27 Ji (WD 34 (jI 2147602 0x53fbf8dfdd22f61a0fefe72c238cb08e0a9f0aa7c12f61af5cee1d73bb8bf9af8ea67aab9c8b53e6bfb9bac39051f) (jI 2155919 0x184d287a8f8b6118361181a8f88c6b854dfb0537ece2fd61155f670b51f04d470cd471f58734)))) (WD 27 Ji (jI 2278417 0x656a3fc0b79e3330d12dbac23e6b08f89a88cf1991606f4c6f855ed98c634a570be6a2063e4316cea3a751da54f7828f))) (WD 27 Ji (WD 72 (jI 2286863 0x10a9f5f8d3eb48bcab427d7f12f2ac291e58e61516c3cf0b4006dc7e351821fd08d70e07a9a7d66f57c051f) (WD 34 (jI 2156049 0x42c86bc3486893c63c890d79934b829a5c0bc63c1748f8f30281c55782a18f6e3f8738be07f26b08f1e6971a90d36) (WD 32 (jI 2020494 0xc4d28da8fe1a8fcac221c6b8ac221c98f3b3eb08e1f671351f8b51c6d473fdd4814f) (nHm 0x18a9f5fc0b7918db4d47c69f5ff751f1918db14e77665446d539dd9c6a13767e9a7dc49cd5aea3e3351d26a3b4f352828f)))))) (WD 27 Ji (WD 60 (nM3 0x20a9f5f869f5922f2ac84fafc74235c34235c748f2c398542d879e0b4006e27f1a8c2979573e07a4d3eb1bd5f28) (WD 34 (nEB 0x12c86b8c486a4f18e890d73ac238d611c04d2e226971ba479c981438aae150c7713f039c2bc63c481ff64d2ed121a06df) (WD 32 (jI 2020495 0xc4d28da8fd5611c5611c1a8fcac221c6b8ac221c98f3b5ff671351f8b51c6d473fdd4814f) (nRX 0x62a7d7f02de4636d351f1a7d7f74d3ee69a7dc751f2a73bb32a236a9ceece3509b8df231b609fc9cd5aea3e3351d26a3b4f352828f))))))) (jI 2270737 0x30ad47f861a8fa478cc90d12d8eb08f86b08f83a8833c6641606f431be145ed98c18d295c2ffa8b1218b5106a3cf2a7be8)) Jj)) (WD 27 JX (WD 24 (WD 60 (nF0 0x8b3ebe313eb92f2aa27d7cf08d63846b2af2a864795323ca3d00170ff06a3b930ad4c0f6627d653abe061f) (WD 28 (WD 68 (nD0 0x5d47c6351cbc6346a3e7fdbc7fb78134b126961f18c3d238638b2a6041e91c7431b77fa696f10dc20fc6a306df) (WD 32 (WD 38 (WD 83 (WD 43 (WD 63 (jI 525070 0x10043ab50a94c123d6c935de809fad1043e02b7) (WD 56 (WD 57 (WD 59 (WD 72 (nB9 0x205614e0f8c2990c474a82025f) (WD 34 (nFH 0x2e18494642e62e12e0c60960c62de096d77f4d51398d15cd0b6) (jI 1836175 0x309a53d47d6c231b08c351f2dea4c88a0dea4e37c32f4c6bd3ece5a8f89a8e66a381cf))) (WD 34 (jI 2147346 0xa7f7f37f7012f2f61c1fdfdcb08e658470a9f154f84bd86667a7d73b8eb9ddc5f9af8c15fb9c96a7dafee5d61c830f) (nJu 0x309a51ea3e5b08c36118351f3d37ec29bf6717d611531aea7d9c5a8f84d4719a8e3d61c818f))) (WD 72 (nHf 0x10a9f5f8d3eb48bcab427d7e74235c6846b9d23cb4d879e16800db8fc6a374bcab8cc2aae07a9a7d62f57c061f) (WD 34 (nIR 0x1718528d0bb1712e32c3196f096d77e9d44ec7b8e2bb4206df) (jI 2290577 0x300dff75021910b51fee1910ac23e5611f0d47fab08e01fd8ec238f590a71fc322012fce489a8ff2d47cda8f80e7)))) (WD 34 (jI 2016275 0x57f7f37f7012f5ec387f7f55ec315847358470a9f154f8daf8c4cf4a3541d6af16acb723ebd86097dce4b53ed7f7036f) (nFw 0xc134a6d47d56118ac2306a3e458453d6c864c73a1e635e8fb39351f11a8e6351cfeea018f)))) (WD 34 (nAQ 0x2ff7e63fb812fbd863fbf7b08cec2302a7c8a9f1bd8475f110cf541aa1d7c5d6feacb639ca953fa3fb836f) (jI 2155407 0x19c9a53d47d6c231b08c351f258449f75256111d1ec6ba714e6bece5a8f89a8e66a380e7))) (WD 57 (WD 59 (WD 72 (nB9 0x205614db7a509ac10c474a826f) (WD 70 (nEB 0x1167d7c627d72b52b44faf9ef93c77c9e039e311cf186d4ac3ae7616aa32ed4c075cedb9fc329c673c75286307ff13eb06df) (WD 82 (WD 43 (WD 84 (jI 525070 0x10043ab50a94c123d6c935bead009f1073e02b7) (WD 34 (WD 86 (nCU 0x402a429b3fc415011720608e2566) (nIR 0xb8c294685d8b8970c612c3196f096d5fe21d309bf8e2bb4206df)) (jI 2229648 0x9c90b90a7d7ca846b0a11ac09f5f135cec6da98035cecd77d6a1b74a8285217288a92b53ebe113eb8c4fafc))) (WD 34 (nD0 0x5fefc63fbcaf6147f7e7b08c761180a9f1153e1bd843af88433d283541d7c5aefc73909ffd596254fb47f706df) (nJu 0x6134a3d47cb61186c2306a3e258444fba9158446bbdf67022f635c9c5398d47c26a38cd4701cf))) (WD 86 (nB9 0x205614d9f89a5ad10c474a826f) (WD 87 (WD 41 (WD 43 (nDP 0xf01d6f1014f) (WD 34 (nD0 0x5fefc63fbcaf6147f7e7b08c761180a9f1153e1bd843af88433d283541d7c5affc73909bfd596254fb47f706df) (nJu 0x6134a3d47cb61186c2306a3e258444fba9158446bfdf67021f635c9c5398d47c26a38cd4701cf))) (WD 88 (jI 525067 0x10043ab50a94c3e6b7d4a110b3c8297) (WD 34 (WD 89 (jI 918542 0x3b98e025f1e3be2f25e31daefa718e6002cf9758efdf47036f) (WD 90 (nCU 0x402a429affc404015c20608e2566) (jI 787469 0x17308097c66ba2f8ba4671b57f11530b7e5eafa1036f))) (nQQ 0x184d28f51f2d8461b08c1a8f8b7a9191140dea4d7fdf67b432ea635dba8f84d4719a8fc)))) (WD 34 (nQw 0x20b7e7f0efce4a389645f9fc7846b8708d703fbe0bfbe0638960eb9dc14dc85da9883ae776abfd6b5b9ab2f1fef8dbf3b6) (nQQ 0x184d28f51f2d8461b08c1a8f8b7a9191140dea4d57df67dc32ea635dba8f84d4719a8fc))))))) (WD 34 (jI 2147858 0x14fefe1bfb922f61907f7f1cb08e19611c0a9f0553e04bd86199e87d73b83ae776b7fb9caf35f1e353e35fdc2eb0e70) (jI 2155919 0x184d287a8f8b6118361181a8f8f4dfb0537ecd6fdf675d611298d73751f04d470cd470f58738))) (WD 34 (jI 2016786 0xafefe1bfb925ec321fdfc758470d611c0a9f0553e0daf8c133d0a354075abc16acb6b7fb9cb35ec3b6a7c6bfbb6) (nFw 0x609a536a3eab08c56118351f22c229eb6432639adf3ece08bcc6beb51f11a8e6351cfeea018f)))) (WD 72 (jI 2287119 0x20a9f5f869f5922f2ac84fafd12f2ac148f2c9b0f3c16800db8fe351af98549a11ae0e07a4d3eb0bd5f30) (WD 83 (WD 34 (jI 2491665 0x44bbf11c637e225c583d1bf11d8d001c4d001c3c583c342d9c2fee1cb47e54342d9daefcc9f3d442bf043fb1a873b400768df8806df) (jI 2561166 0x26c2191013a944a133fe2133fcb72ce0fee38f72ce1fbf3f3b3edcb3e1787514267f8c267c7099f01cf)) (WD 34 (nQp 0x57f7f37f7012f5ec387f7fca9f154f857b0c5af8c4cf4a3541d6af16acb6b7ee720b3eb08ef53ed7f7036f) (jI 1967246 0xc134a6d47e1a8f916114f5b21931cd6f9f67045e635e56119b51f11a8e6351cfeea018f))))) (nE7 0x5854faff57abe006d05a427d7f8e846be1a11af8a6d05a0a479782bf207a99c10582a45c4fe6a3ad10c71267d7133ebb6))) (nRY 0x16167d7f8627d7d1eaf803682d227d7f8f08d7c3846be2b682d06479782bf20791e5e1e0a9170ff9a8eb48638a33ebb8))) (WD 60 (nHf 0x10a9f5f8d3eb48bcab427d7e74235c6846b9d23cb2f57c1a4796385605c3fc6a35e6155703d4d3eb14bcab061f) (WD 73 (WD 72 (jI 2098704 0x10b3ebe189f5a4bcaa44faf8f08d61c2358f23ca4c8f287a002db7f3abe041a8ef261554c0f5313eb1579570) (WD 28 (WD 34 (nAz 0x1590d73121a025ef18f121aeeb08e6b08e04d2e44d2e6e91e240fea4c0a2e91e6a18edbfc0e7025f934be890d2bc63830f) (WD 32 (jI 1967503 0x609a51b51f2ac230ac230351f1161127ad9064c736fffba9831aea3ece26a3e11a8e31a8fc) (jI 2418194 0x3054fafeb118db1351f069f5fc74d3ee1a69f70751f0a9ceec9dbb9e0c6a136dff9e6a5c4a88daa4e6ac5d47c19a8e24d470a4636f0))) (nF8 0x58b3ebfc627d7e3d5f00da0b513ebfcf08d7c708d7cf23cbc2bf20f23cbc782a45b7fcd47045f90c718cfae3b682d061f))) (WD 28 (WD 34 (jI 2098706 0x8b21ae1890d24f18e4486b8eb08e1ac23804d2e1134b86e91e0903f8ee91e1a863b6dfc98159039ccc9a5cd121a15e31f0) (WD 32 (nJu 0x309a51ea3e5b08c36118351f12c2227dd48fc57438a72743d8d753ece2d47c26a38cd4701cf) (nNR 0x30a4faff68c6d10d47c327d7f3934fb8c9a7dc26a3e2939dd97cd4838c4750b285cba1fd446ab39aa29a8f861a8e486a38b18da061f))) (nRY 0x16167d7f8627d7d1eaf803682d227d7f8f08d7c3846be3c8f2f057e40f23cbc3c1522e1ff351d690c71467d70eda0b70))))))))
  ⟨⟨⟨⟨⟨⟨q0,q1⟩,⟨q2,⟨q3,q4⟩⟩⟩,⟨⟨q5,⟨q6,q9⟩⟩,⟨q10,⟨q11,q12⟩⟩⟩⟩,⟨⟨⟨q13,q14⟩,⟨q15,⟨q19,q20⟩⟩⟩,⟨⟨q21,⟨q22,q23⟩⟩,⟨q24,⟨q25,q26⟩⟩⟩⟩⟩,⟨⟨⟨⟨q27,q28⟩,⟨q29,⟨q30,q31⟩⟩⟩,⟨⟨q32,⟨q33,q34⟩⟩,⟨q37,⟨q38,q39⟩⟩⟩⟩,⟨⟨⟨q40,⟨q42,q43⟩⟩,⟨q44,⟨extra45,extra46⟩⟩⟩,⟨⟨extra47,⟨extra48,extra49⟩⟩,⟨extra50,⟨uiW,ukR⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨uey,extra54⟩,⟨extra55,⟨extra56,extra57⟩⟩⟩,⟨⟨extra58,⟨extra59,uig⟩⟩,⟨extra61,⟨extra62,extra63⟩⟩⟩⟩,⟨⟨⟨extra64,⟨extra65,extra66⟩⟩,⟨extra67,⟨extra68,extra69⟩⟩⟩,⟨⟨uj4,⟨uju,extra72⟩⟩,⟨extra73,⟨extra74,extra75⟩⟩⟩⟩⟩,⟨⟨⟨⟨extra76,extra78⟩,⟨extra79,⟨extra80,extra81⟩⟩⟩,⟨⟨extra82,⟨extra83,extra84⟩⟩,⟨extra85,⟨extra86,extra87⟩⟩⟩⟩,⟨⟨⟨extra88,⟨extra89,extra90⟩⟩,⟨extra91,⟨extra92,extra93⟩⟩⟩,⟨⟨extra94,⟨extra95,extra96⟩⟩,⟨extra97,⟨extra98,extra99⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
theorem uBSs {j:ℕ} {i b v k r e w g a z u n D:ℤ} {height c y:ℤ} {stepD:ℤ}
 (ft:Frame j 0 i b v k r e w g a z u n D)
 (hj:4<=j) (mid:Middle69 i v k r e w g a)
 (tw:(e+u)%4<=1)
 (hb:16<=height) (hd:16∣height) (lower:g<=0\/height<=g) (upper:g<=height\/2*height<=g)
 (gt3:g<=2*height \/ 3*height<=g) (cd:g<=height \/ 3*height<=g \/ g<=c) (cn:0<=c) (cg:g-height<=c)
 (ep:1<=stepD) (es:8*stepD=height \/ 16*stepD<=height)
 (yl: -stepD-(e+u)%2<=y) (ny0:u=0 -> 0<n -> n-stepD-(n+e)%2<=y)
 (zy0:g=0 -> (0<=e+u-z -> -(e+u-z)<=y) /\ (e+u-z<0 -> e+u-z-2<=y))
 (roundG:e+u+y<=g \/ g+2*stepD<=e+u+y) (round2:e+u+y<=g+2*stepD \/ g+4*stepD<=e+u+y) :
 0<=55100*i-54813*v+24900*k+20400*r-9100*e-4400*w-23200*g+11300*D+13600*y:=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have gd:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have zd:16∣z:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ (by omega)) zd
 obtain ⟨ms,mt,mz,ma⟩:=mid
 norm_num at ord cs
 by_contra! bd73
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·refine uDyO (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (remU:=(u%2)) (remA:=(a%2)) (remT:=((e+u)%4)) (height:=height) (c:=c) (y:=y) (stepD:=stepD) (remN:=((e+n)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear * - ii; omega
  ·clear * - bi; omega
  ·clear * - bn; omega
  ·clear * - vn; omega
  ·clear * - iv; omega
  ·clear * - en; omega
  ·clear * - eu; omega
  ·clear * - rn; omega
  ·clear * - ki; omega
  ·clear * - so; omega
  ·clear * - an; omega
  ·clear * - ord; omega
  ·clear * - lo; omega
  ·clear * - ; omega
  ·clear * - ms; omega
  ·clear * - mz; by_contra! nope; have :=mz (by omega) (by omega) (by omega); omega
  ·clear * - tw; omega
  ·clear * - tw; omega
  ·clear * - g0; omega
  ·clear * - wi; omega
  ·clear * - z3 vn iv ii; omega
  ·clear * - z3 vn iv ii; omega
  ·clear * - zl; omega
  ·clear * - mt g0 iv ii vn; by_contra! nope; have :=mt g0 (by omega); omega
  ·clear * - zy0 g0; have zy:=zy0 g0; omega
  ·clear * - zy0 g0; have zy:=zy0 g0; omega
  ·clear * - bd73; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
 ·refine uDyP (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (remU:=(u%2)) (remA:=(a%2)) (remT:=((e+u)%4)) (height:=height) (c:=c) (y:=y) (stepD:=stepD) (remN:=((e+n)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear * - ii; omega
  ·clear * - bn; omega
  ·clear * - iv; omega
  ·clear * - eu; omega
  ·clear * - so; omega
  ·clear * - an; omega
  ·clear * - lo; omega
  ·clear * - ; omega
  ·clear * - ms; omega
  ·clear * - tw; omega
  ·clear * - ge gd; omega
  ·clear * - far; omega
  ·clear * - far; omega
  ·clear * - lower; omega
  ·clear * - es ep; omega
  ·clear * - yl tw; omega
  ·clear * - bd73; omega
 ·refine uDyQ (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (remU:=(u%2)) (remA:=(a%2)) (remT:=((e+u)%4)) (height:=height) (c:=c) (y:=y) (stepD:=stepD) (remN:=((e+n)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear * - ii; omega
  ·clear * - bn; omega
  ·clear * - vn; omega
  ·clear * - iv; omega
  ·clear * - en; omega
  ·clear * - eu; omega
  ·clear * - rn; omega
  ·clear * - so; omega
  ·clear * - an; omega
  ·clear * - zn; omega
  ·clear * - ord; omega
  ·clear * - lo; omega
  ·clear * - ; omega
  ·clear * - tw; omega
  ·clear * - tw; omega
  ·clear * - ge gd; omega
  ·clear * - zz; omega
  ·clear * - ve iv ii; omega
  ·clear * - near; omega
  ·clear * - near; omega
  ·clear * - near; omega
  ·clear * - near; omega
  ·clear * - near iv ii; omega
  ·clear * - lower; omega
  ·clear * - ; omega
  ·clear * - es ep; omega
  ·clear * - ny0; by_contra! nope; have :=ny0 (by omega) (by omega); omega
  ·clear * - bd73; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
 ·refine uDyR (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (remU:=(u%2)) (remA:=(a%2)) (remT:=((e+u)%4)) (height:=height) (c:=c) (y:=y) (stepD:=stepD) (remN:=((e+n)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
  ·clear * - ord; omega
  ·clear * - lo; omega
  ·clear * - ; omega
  ·clear * - ; omega
  ·clear * - ; omega
  ·clear * - ; omega
  ·clear * - tw; omega
  ·clear * - tw; omega
  ·clear * - ge gd; omega
  ·clear * - zz; omega
  ·clear * - ve iv ii; omega
  ·clear * - high; omega
  ·clear * - high; omega
  ·clear * - high; omega
  ·clear * - high iv ii; omega
  ·clear * - high iv ii; omega
  ·clear * - hb; omega
  ·clear * - lower; omega
  ·clear * - upper; omega
  ·clear * - gt3; omega
  ·clear * - ep; omega
  ·clear * - es ep; omega
  ·clear * - es ep; omega
  ·clear * - yl tw; omega
  ·clear * - roundG; omega
  ·clear * - round2; omega
  ·clear * - bd73; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsZhPayLst73
