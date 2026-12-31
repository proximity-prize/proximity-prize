import ProximityPrize.SubmissionLower.P16WindowCodes
import ProximityPrize.SubmissionLower.P16EarlyStep5

set_option linter.all false
set_option Elab.async false

section UnitEarlyStep7
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 22000
noncomputable section
namespace Pine71.Tests
open Layers Raw Census Finset Biv
def clamp11 : Trial := ⟨1661,19,11,16,[5]⟩
namespace Passclamp11
def home := wideRows 256 107 0xab381c4dfa04ff9b7532d46a52ba0e027fcd9999299d57a366c13fc6bc4c9483493035c09fe355e64a1c36820c604ff1a6d31cfb85e1205827f4d1598e74891cb32813fa67a4c735b01587de09fd334e62989208596b04fe9965314b2820a1d0027f4c9198a504adafaf813f86384c323b2d3d85009fc313e618fa45bd1c804fe185d30c6b9c6acb1827f0c0d9822d1bfd3fa013f85f64c1123d64c97809fc2f2e6086faa728f704fd97552fc26d6f0753027ecb8997e0afd5da00c13f65b44bf015026cd4809fb2d1e5e7e95121aaa04fd964d2f3e4329b8f3027ecb05979e9ef5cdbd413f65724baf0eb3a20c209fb2b0e5d7673a47fac04fd95452eba3af6702f827eca81971c9f1d59c4813f45304b8e10e7a40ce09fa28fe5c6e9642f00504fd143d2db654c2c7c4027e89fd96dab040e35b013f44ee4b6d1b97697e209fa26ee5a66fcaafff404fd13352d28ae8c17ba9202c9799693d863cec0890164ac4b29ad861e4dc480b24de594b7d01ace42405122d2ca4ca02db1d120288f59611ec50539f0901446a4b08ba97152ea400922ce5843fe6fee22200491252ba117359b121002487195d0192ba345c80104284ae7d427bdfd6400820be563ce41d4c162004101d2b1d96a83f64100207ed958e5f36d4ff080103e64aa6fa5830af840081eae55362f06b9c320038f152aa4cb40503d027e4769951746626a15417db8ac0a8b7a080e76c0bedc56054289b47b0d12003a5f8799a0a69287302018706a4c9d49deb610800e9881e865547214ca08061b9693260f2005762003a6487a98a171cfd8820186c4a4c93450ced00800c9601e05da293b1ee08061a8e922398e3b541200325d07916d30a213582014682a4889980eed8c800e9921ea5949485da408051986922138a5749a200325d079155808526702014640a4480432b906c800c94c1dc4eea5a49840805187e911eee75e6501c0325d07913550587960a0145fea447746a0b5bc700c9601e04a13e8307e08051776901cba633dac1c0326487a922f3deedd8a0145bca406ea2a1a438700c9b01f046d7f052042805166e901a9c78cab61c0326c07c110e5f23150a01457aa3c66575506d4700c9b01f041a8a8ca00280515668f1894be6b371c0326c07c0fc95d26e80a014538a3c5e64d27050700c9b01f03cafdeb47e2805145e8e16a337d9961c0326c07c0e91f935850a0144f6a3856cb1f45d4700c9b01f037ed83b962280513568e14c7e3d0dc180326c07c0d682dbd7c0a0144b4a344f8a2ae9ac600c9d81f82e4541a1383805124e8d1669e6eedc200288e5268ab445c33b9001445193051b6c65ffc800a21849826f2aa914c4005103e4c128b71ed08200287dd2588d200f9348e0103cd92c430bfb159470081d64961fd0c16b9238040e2e4a0f141ed7501c0206d5250723176f808e01034992835fa13f3b07008194492197a2763ea38040c1e490c01cba1851c0205cd2485a64daf6e0e0102c59202a75bcd7c4600815249013e861df8c30040a0e480950c79256180204c52384598b8e268c01024191c206c00f3e4600811048e0f10c0124a280407fe4606fb0fadd9140203bd2303397211138a0101bd91817beb766dc50080ce48a0ae270f3a4280405ee4504f74a9304100082b5228240d2b0a38800413991010401250cc400208c48807443c3e90200103de440337a20f0e100201ad2181317050a9020052203a0060fadaaa8500805ad06041af491c408014c40f4015518f8ad140201294180926c4a720801007390805a0f9e8ac100269a15201804e4fec0804014a820117a38c25040088201a00291156b882010031a0801bc9b99c010020dc02c003ffa07ea0804019086
def far := wideRows 128 52 0x11b7c97c5b04020d472908994cce7d0201068294842bd8860c81008330ca4205c4a0e3a08041902510faee45b1104020c3f288798d0edbc820105fe9443ad97c8dfc10082eeca01c7a3b3f0e080416f2500dc5de8a7a04020b372806a851756f0201057a93c3375ae3ec010082acc9e18d8721a0a080414e24f0bfd0bb86b04020a2f2705c7f1d283820104f69382c93027d9c100826ac9c1577445224080412d24d0a548773c0040209272684f7b7ae218201047293426316194801008228c98125681618a080410c24c08cc25fb730402081f26043782ca60820103ee92c204f71631010081e6c960f754d51c808040eb24b076360644c040207172502814090482410080401c0e07030180c050281408040200c0603010080401
theorem valid : Trimmed clamp11 0 0 :=
  highTrim.sound (M:=home) (N:=far) (by decide +kernel)
end Passclamp11
def clamp12 : Trial := ⟨1648,15,12,61,[7]⟩
namespace Passclamp12
def home := wideRows 260 106 0xaaa8f5786e05011b333254202f52eb82804d78992977050027014026abcc946f82eaa620a0034da63a1206a58c005001a2b31cf6487544f027fccf498e71d81726ec13fe669cc5344ea2500e09ff32ca6297dcf215d904ff1923314acb74e5a8027f8c709864d54e596ac13fc627cc3222fc3cd4209fd30ba618edee433ae04fe981b304655208aaf027f4bec98229e7e4da5413fa5e5cc1109c1a479409fd2eaa5f86267d4a4204fe17132fc201a4fba1027f0b6897e0791cd5cf813f85a3cbcff93f2e9fe09fc2c9a5e7db3dc38c004fe160b2f3dd10db3a6827f0ae4975e652da844c13f6561cbaef175ac25c09fb2a8a5d7586fefc6b04fd95032e39c3555025827eca60971c62abd47ec13f651fcb8df2617da7c09fb287a5b6d9fbf235f04fd93fb2db5d863bd06827ec9dc96da7188d28d413f64ddcb4cfbfa17dba09fa266a5a65fdcdd3e704fd12f32d32100c2a6d827e8958965891ab76e8413f449bcb2c0e3179e7809fa245a595ea0af627104fd11eb2c2e6a0ac93a027e88d49616c2eec961413f4459cb0b28f39531809fa224a575787b672a604fd10e32baae6024cd9827e885095d50520beb7413f4417caca4c25a682009f9203a5650b1fea37504fc8fdb2b27837932f2827e47cc95535800d554c13f23d5caa977a580e6a09f91e2a554a1e66cae404fc8ed32a2eb5af176402fbb1581517086e4474817dd8ac0a85257c930b048064240d42df654b4a204030e0d4993eedda43c120190b8358b3cb3da174100c372d264d2a48361c48064330d72bbf6b784404030d894992a910cb061201907c34ca6b643e958100c351d2448296c475e48064290d528b2b0498d04028d0549116e720821920190e03609f82b464d0100a330d2443555b0f50480642e0d626426fa80e04028c8148903f0a494e120150683488d354ef9f4100a30fd223eae362752480542e0d622ac52ce5304028bfd488f1ae161e3120150a4354855f85300c100a2eed203a341a5d36480543d0d920b227fd5004028b79480e01fdd72612015158378809ad95200100a2cdd2035e71ecdb248054510dd1edcb32b5b04028af5478cf464a076100191bc38c799c68299c100a2acd1e31c753c82c400648d0e91de7b9d33404028a71478bf218d82d900192343a47300736c68100a28bd1c2dd4c16e0640064b00f01c4faabd05140289ed470afb1b594a8e0193603e06fb21b5bbc500a26ad1c2a0f65fbba38064d80f81ac639ed2f14028969468a0f6a44f48e0193603e0669ad5f3ac500a249d1a267733a5ac38064d80f8188df61764140288e546892f0069a50e0193603e05defde4158500a228d18230c0decfe38064d80f81670b4eb7b14028861460859d4844b8c0193c43f44d084aa9e8700a207d181fcdc64a6230065001001283d7a2e0200287dd4588ea5f39c2920143cd92c43c1c02f14900a1d649620254cdc7e48050e2e4a0f3b58c22e200206d52507353e674d9001034992836801b4d58800819449219b7d2bbba40040c1e490c1e1519ef200205cd2485b33c4ec88e0102c59202ad400c144700815249014132b1b8238040a0e4807f71c820b0400e8788184aee587318c010262a1c1dbeec23a01002a142041171cd81f6300409068706ed3429870400a8508104100145060c010220a1c19bda819241002a142040f194be8e0300407fe8605f63b5d900400e87881838186a0418a0101dea1819f74b1b4450080dec8c0bf291c8e0280406724504a4cf236304009f40640161f256118a01017ba1410f1d2444410027ee196051192a6042804056a8503d7d2fe610400a0306701278717e20a010139a100ddabd8a3010028341a4043063f46228040462840318c9aad00400a1c06c00f26d3b958a0100f7a100af7724efc10028b61be0365a0ed942804035a8302659d7e870400a4687480c1b7b4448a0100b5a0c083ef0a7c010029921ea02a92d867e280402528301bbe20f720400a8288080922c27e388010073a0805a6c2be7c10025be12601649424900804014a82009c93b9d0040085c81280226b549002010031a0801be55c770100213603e004c124f300804023088
def far := wideRows 130 52 0x11ed2002e704028d472908b2e6cf14820146829484381fe29ec100a330ca420ba6fbd9608051902510fdbf88a7004020c3f2887ae61a981820105fe9443b7e6747e410082eeca01cc8fae434080416f2500deb6f6cc204020b372806ba3863748201057a93c33fe0937d010082acc9e1919492884080414e24f0c1bd7ed7d04020a2f2705d68e3553020104f69382d01c75734100826ac9c15abaf5b10080412d24d0a6d4d200d040209272685036882ff02010472934268987735c1008228c98127ffb8206080410c24c08dfa2678f0402081f260440a68bc0020103ee92c2093ea8b0810081e6c960f954ebd7608040eb24b07724f1c7d040207172502814090482410080401c0e07030180c050281408040200c0603010080401
theorem valid : Trimmed clamp12 0 0 :=
  highTrim.sound (M:=home) (N:=far) (by decide +kernel)
end Passclamp12
end Pine71.Tests
end
end UnitEarlyStep7

section UnitArc053
set_option autoImplicit false

section Arc053
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 18000
noncomputable section
namespace Pine71.Tests
open Layers Raw Census Finset Biv
def nextTry (b u : ℕ) :=
  if u=3 then afterThree else if b≤9 then afterShort else if b≤12 then afterMiddle else afterFour
def lastTry (b u e v : ℕ) :=
  if u+v=6 then late6 else if u+v=7 then late7 else
  if u+v=8 ∧ b+e≤19 then late80 else if u+v=8 ∧ b+e≤24 then late81 else
  if u+v=8 then late82 else if u+v=9 then late9 else if u+v=10 then late10 else late11
def endTry (V : Trial) (g j : ℕ) :=
  if V.t+j=9 then clamp9 else if V.t+j=10 then clamp10 else
  if V.t+j=11 ∧ V.r+g<23 then clamp11 else if V.t+j=11 then clamp110 else
  if V.t+j=12 ∧ V.r+g<23 then clamp12 else if V.t+j=12 then clamp120 else
  if V.t+j=13 then clamp13 else clamp14
def pairDue (V : Trial) : ℕ :=
  (if V.t=6 then 21326 else if V.t=7 then 61830 else
   if V.t=8 then (if V.r=10 then 51169 else if V.r=20 then 68224 else 102334) else
   if V.t=9 then 61592 else if V.t=10 then 63677 else 74102)*1000000000000

def modest (b u : ℕ) : ℕ :=
  if (u=3 ∧ b≤14) ∨ (u=4 ∧ b≤17) then firstDue b u else primary.price u

theorem early {b u : ℕ} (hu : 3≤u) (hv : u≤4) (hb : b≤45 ∧ (u=4 → b≤42)) :
    graphI b u (modest b u) true ∨ Contact.GridCertificate 132102 b u (modest b u) := by
  interval_cases u
  · have hx := hb.1
    by_cases he : b ≤ 14
    · left; interval_cases b <;> decide +kernel
    right
    interval_cases b
    · exact box3_15
    · exact box3_16
    · exact box3_17
    · exact box3_18
    · exact box3_19
    · exact box3_20
    · exact box3_21
    · exact box3_22
    · exact box3_23
    · exact box3_24
    · exact box3_25
    · exact box3_26
    · exact box3_27
    · exact box3_28
    · exact box3_29
    · exact box3_30
    · exact box3_31
    · exact box3_32
    · exact box3_33
    · exact box3_34
    · exact box3_35
    · exact box3_36
    · exact box3_37
    · exact box3_38
    · exact box3_39
    · exact box3_40
    · exact box3_41
    · exact box3_42
    · exact box3_43
    · exact box3_44
    · exact box3_45
  · have hx := hb.2 rfl
    by_cases he : b ≤ 17
    · left; interval_cases b <;> decide +kernel
    right
    interval_cases b
    · exact box4_18
    · exact box4_19
    · exact box4_20
    · exact box4_21
    · exact box4_22
    · exact box4_23
    · exact box4_24
    · exact box4_25
    · exact box4_26
    · exact box4_27
    · exact box4_28
    · exact box4_29
    · exact box4_30
    · exact box4_31
    · exact box4_32
    · exact box4_33
    · exact box4_34
    · exact box4_35
    · exact box4_36
    · exact box4_37
    · exact box4_38
    · exact box4_39
    · exact box4_40
    · exact box4_41
    · exact box4_42
theorem next_checked (b u : ℕ) : Trimmed (nextTry b u) 253 108 := by
  unfold nextTry
  split_ifs
  · exact PassafterThree.valid
  · exact PassafterShort.valid
  · exact PassafterMiddle.valid
  · exact PassafterFour.valid
theorem last_checked (b u e v : ℕ) : (lastTry b u e v).Checked := by
  unfold lastTry
  split_ifs
  · exact Passlate6.valid.checked
  · exact Passlate7.valid.checked
  · exact Passlate80.valid.checked
  · exact Passlate81.valid.checked
  · exact Passlate82.valid.checked
  · exact Passlate9.valid.checked
  · exact Passlate10.valid.checked
  · exact Passlate11.valid.checked
theorem end_checked (V : Trial) (g j : ℕ) : (endTry V g j).Checked := by
  unfold endTry
  split_ifs
  · exact Passclamp9.valid.checked
  · exact Passclamp10.valid.checked
  · exact Passclamp11.valid.checked
  · exact Passclamp110.valid.checked
  · exact Passclamp12.valid.checked
  · exact Passclamp120.valid.checked
  · exact Passclamp13.valid.checked
  · exact Passclamp14.valid.checked
theorem end_stop (V : Trial) (g j : ℕ) {b t : ℕ} (h : possible (endTry V g j) b t) :
    graphI b t ((endTry V g j).price t) true := by
  have hh : limits (endTry V g j) (fun a v => decide (graphI a v ((endTry V g j).price v) true)) = true := by
    unfold endTry
    split_ifs <;> decide +kernel
  exact of_decide_eq_true (limits_sound hh h)

def thirdI (V : Trial) :=
  limits V (fun g j =>
    let U := endTry V g j
    decide (graphI g j (V.price j) true ∨
      (Below g j (275+g) (120+j) (V.price j) ∧ g≤42 ∧ j≤12 ∧ g≤broad.limit j ∧
        (modest g j ≤ V.price j ∨
          (U.r≤V.r+g ∧ U.t≤V.t+j ∧ V.z≤U.z ∧ Ahead g j (V.price j) U.z ∧
            pairDue V + modest g j + 275 + U.price (112-V.t-j) < target)))))

theorem third_ok (b u e v : ℕ) : thirdI (lastTry b u e v) = true := by
  unfold lastTry
  split_ifs <;> decide +kernel

def retryI (b u : ℕ) :=
  let W := nextTry b u
  decide (W.r ≤ b ∧ W.t ≤ u ∧ Ahead b u (openingPrice b u) W.z ∧
    firstDue b u + 275 + W.price 108 < target) &&
  limits W (fun e v =>
    let V := lastTry b u e v
    decide (graphI e v (W.price v) true ∨ modest e v ≤ W.price v ∨
      (V.r≤b+e ∧ V.t≤u+v ∧
       Ahead b u (openingPrice b u) V.z ∧ Ahead e v (W.price v) V.z ∧
       firstDue b u + modest e v + 275 + V.price (108-v) < target ∧
       firstDue b u + modest e v ≤ pairDue V)))

theorem short_safe (b u : ℕ) :
    limits (nextTry b u) (fun e v => decide (Below e v (275+e) (120+v) ((nextTry b u).price v))) = true := by
  unfold nextTry
  split_ifs <;> decide +kernel

theorem short_double {b u : ℕ} (hg : garden b u) (hu : u ≤ 4) :
    Contact.TwinPlan b u (openingPrice b u) 253 108 := by
  unfold garden at hg
  have hl : 3 ≤ u := by omega
  interval_cases u
  · have ha : 9≤b := by omega
    have hb : b≤14 := by omega
    interval_cases b
    · exact reduced_3_9
    · exact reduced_3_10
    · exact reduced_3_11
    · exact reduced_3_12
    · exact reduced_3_13
    · exact reduced_3_14
  · have ha : 5≤b := by omega
    have hb : b≤17 := by omega
    interval_cases b
    · exact reduced_4_5
    · exact reduced_4_6
    · exact reduced_4_7
    · exact reduced_4_8
    · exact reduced_4_9
    · exact reduced_4_10
    · exact reduced_4_11
    · exact reduced_4_12
    · exact reduced_4_13
    · exact reduced_4_14
    · exact reduced_4_15
    · exact reduced_4_16
    · exact reduced_4_17

theorem retry_ok {b u : ℕ} (hg : garden b u) (hu : u ≤ 4) : retryI b u = true := by
  unfold garden at hg
  have hl : 3 ≤ u := by omega
  interval_cases u
  · have ha : 9 ≤ b := by omega
    have hb : b ≤ 14 := by omega
    interval_cases b <;> decide +kernel
  · have ha : 5 ≤ b := by omega
    have hb : b ≤ 17 := by omega
    interval_cases b <;> decide +kernel
end Pine71.Tests
end
end Arc053

section Arc064
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 18000
noncomputable section
namespace Pine71.Tests
open Layers Raw Census Finset Biv
def boostPrice (b u : ℕ) := openingPrice b u

def wideGarden (b u : ℕ) := garden b u ∧ 5 ≤ u

theorem reduce_pairs {b u : ℕ} (hg : garden b u) (hu : 5 ≤ u) :
    wideGarden b u ∨ Contact.GridCertificate 132102 b u (boostPrice b u) :=
  .inl ⟨hg,hu⟩

end Pine71.Tests
end
end Arc064
end UnitArc053

section UnitBevelRetries
-- EarlyRoute
set_option autoImplicit false
set_option linter.unusedSectionVars false
section
/-! After the arithmetic surplus checks a physical ordinary or terminal factor must exist. -/
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open ProximityPrize.Benchmark Koala73.Protocol
variable {fam : Family} {ρ : K →+* k} {z : K}

variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]


namespace Inlet
variable {δ : ℕ}
local notation "jets" => fieldJet E ρ fam
open Tests
theorem grid_cost (h : Rich fam jets R H n) (g : Inlet ρ fam R E)
    (hd : Fits fam d) (hm : Meter H.totalDegree (Raw.index H) a w m e δ)
    (hg : Gain d (altitude d H) H.totalDegree (Raw.index H) a w m e δ) :
    (n:ℚ) < Layers.slice H.totalDegree (Raw.index H)
      (a+H.totalDegree) (w+Raw.index H) := by
  choose μ hμ using fun i => precision_exists h.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨F,hF,hn,he⟩ := hm.pick h.toAtom hμ IRSProfile.card_index hg
  obtain ⟨table⟩ := g.table
  have hf : F ≠ 0 := fun h => hn (h ▸ dvd_zero H)
  obtain ⟨x,hx⟩ := support_nonempty.mpr hf
  have hp := (Nat.zero_le _).trans_lt (phys_mem.mp hF _ hx).2
  obtain ⟨hb,hh⟩ := (physical_iff hp).mp hF
  apply regular_section h table.toSetup hb hn
  intro z hz h₁ h₂
  obtain ⟨s,hc,hs⟩ := chosen ρ fam hz
  exact regular_vanish (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (hd z hz))
    hs hc hμ he h₁ h₂ hh

theorem grid_reject (g : Inlet ρ fam R E) (h : Rich fam jets R H n)
    (hh : GridCertificate d H.totalDegree (Raw.index H) n)
    (hd : d ≤ 132102) (hf : Fits fam d) : False := by
  by_cases he : (H.totalDegree+Raw.index H)*178305 ≤ altitude d H
  · exact hh.tall.sound.not_ge (tall_cost h g he hd hf).le
  have hs := Pine71.Bevel.slope_range H
  rcases hh.supply (altitude d H) (altitude_degree d h.prime.ne_zero) (le_of_not_ge he)
    (Pine71.Bevel.topSlope H) hs.1 hs.2 with ⟨a,w,m,e,δ,hm,hg,hc⟩ | ⟨a,w,y,m,e,δ,hm,hg,hc⟩ | ⟨a,w,m,e,δ,hm,hg,hc⟩
  · exact hc.sound.not_ge (grid_cost h g hf hm hg).le
  · exact hc.sound.not_ge (Pine71.Contact.slope_cost h g.table hf hm hg).le
  exact tight_cost h g.seed g.table hf hm hg hc

theorem modest_fortyfive (src : Inlet ρ fam R E)
    (h : Rich fam jets R H n)
    (hu : Raw.index H ≤ 4) (hb : H.totalDegree≤45 ∧ (Raw.index H=4 → H.totalDegree≤42)) :
    (hits fam jets H).card ≤ modest H.totalDegree (Raw.index H) := by
  obtain ⟨q⟩ := src.table
  rcases early h.full.low hu hb with he|hc
  · exact h.graph q src.seed (graph_sound he) (fun _ => rfl)
  exact le_of_not_gt (fun hm => grid_reject src ⟨h.toAtom,h.full,hm⟩ hc le_rfl src.small)


theorem modest_early (src : Inlet ρ fam R E)
    (h : Rich fam jets R H n)
    (hu : Raw.index H ≤ 4) (hb : H.totalDegree ≤ 42) :
    (hits fam jets H).card ≤ modest H.totalDegree (Raw.index H) :=
  modest_fortyfive src h hu (by omega)

theorem early_bound_wide (src : Inlet ρ fam R E)
    (h : Rich fam jets R H n)
    (hu : Raw.index H ≤ 4) (hb : H.totalDegree ≤ 42) :
    (hits fam jets H).card ≤ due (Raw.index H) := by
  apply (modest_early src h hu hb).trans
  have hh := h.full.low
  generalize Raw.index H = i at hu hh ⊢
  generalize H.totalDegree = b at hb ⊢
  interval_cases i <;> interval_cases b <;> decide +kernel

theorem early_bound (src : Inlet ρ fam R E)
    (h : Rich fam jets R H n)
    (hu : Raw.index H ≤ 4) (hb : H.totalDegree ≤ 30) :
    (hits fam jets H).card ≤ due (Raw.index H) := by
  exact early_bound_wide src h hu (hb.trans (by decide))

theorem initial_bound (src : Inlet ρ fam R E)
    (h : Rich fam jets R H n) (hu : Raw.index H ≤ 4) (hb : H.totalDegree ≤ 30) :
    (hits fam jets H).card ≤ firstDue H.totalDegree (Raw.index H) := by
  apply (modest_early src h hu (hb.trans (by decide))).trans
  have hh := h.full.low
  generalize Raw.index H = i at hu hh ⊢
  generalize H.totalDegree = b at hb ⊢
  interval_cases i <;> interval_cases b <;> decide +kernel

theorem more_ahead {b u n i j : ℕ} (h : Ahead b u n i) (hij : i ≤ j) :
    Ahead b u n j := by
  unfold Ahead at *
  have hl : Tests.fee b u b u ≤ 720*n := by
    by_contra! hlt
    have := Nat.mul_le_mul_left (i+1) hlt.le
    rw [←Nat.mul_assoc] at this
    omega
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [show i+a+1=i+1+a by omega,Nat.add_mul (i+1) a,Nat.add_mul (i+1) a,Nat.add_mul (_*720) (a*720)]
  have := Nat.mul_le_mul_left a hl
  rw [←Nat.mul_assoc] at this
  omega

theorem short_next (b u : ℕ) : limits (nextTry b u) (fun e v => decide ((e≤45 ∧ (v=4 → e≤42)) ∧ v≤12 ∧ e≤broad.limit v)) = true := by
  unfold nextTry
  split_ifs <;> decide +kernel

theorem beyond_four (src : Inlet ρ fam R E) (src₁ : Source ρ fam R E)
    (h : Rich fam jets R H (openingPrice H.totalDegree (Raw.index H))) (pick : ShortPick fam jets R H) (hg : garden H.totalDegree (Raw.index H)) :
    5 ≤ Raw.index H := by
  obtain ⟨q⟩ := src.table
  by_contra! hsmall
  have hu : Raw.index H ≤ 4 := by omega
  have hb : H.totalDegree ≤ 30 := by unfold garden at hg;omega
  have hn := initial_bound src h hu hb
  have htest := retry_ok hg hu
  rw [retryI,Bool.and_eq_true,decide_eq_true_eq] at htest
  obtain ⟨⟨h₁,h₂,h₃,h₄⟩,h₅⟩ := htest
  have hs : Compact H.totalDegree (Raw.index H) (openingPrice H.totalDegree (Raw.index H)) 253 108 :=
    ⟨by decide,by decide,short_double hg hu⟩
  obtain ⟨G,hG,h',hk,R₀,hr,hg',_,hk',hd⟩ := compactSecond src₁ src.small h hn hs (next_checked _ _) h₁ h₂ h₃ h₄
    (fun _ _ hp => of_decide_eq_true (limits_sound (short_safe _ _) hp))
  have ht := of_decide_eq_true (limits_sound h₅ (h'.possible src.seed hk))
  have hw := of_decide_eq_true (limits_sound (short_next _ _) (h'.possible src.seed hk))
  have hm : (hits fam jets G).card ≤ modest G.totalDegree (Raw.index G) := by
    by_cases hq : Raw.index G ≤ 4
    · exact modest_fortyfive src h' hq hw.1
    rw [modest,ite_eq_right (by omega)]
    exact pick.1 G h'.toAtom hw.2 (by unfold priority;split <;> split <;> omega)
  rcases ht with he|he|⟨hd₁,hd₂,hf₁,hf₂,fee,hpair⟩
  · exact h'.reject q src.seed (graph_sound he)
  · exact h'.large.not_ge (hm.trans he)
  let V := lastTry H.totalDegree (Raw.index H) G.totalDegree (Raw.index G)
  have hrH : Rich fam jets R₀ H (openingPrice H.totalDegree (Raw.index H)) :=
    ⟨⟨h.prime,hd,h.positive⟩,h.full,h.large⟩
  have hrG : Rich fam jets R₀ G ((nextTry H.totalDegree (Raw.index H)).price (Raw.index G)) :=
    ⟨hg'.toAtom,h'.full,h'.large⟩
  have hp : Reserve fam jets R₀ (H*G) V :=
    hg'.reserve q.toSetup hrH hrG hd₁ hd₂ hf₁.sound hf₂.sound
  have hu' : Raw.index R₀ ≤ 108-Raw.index G + Raw.index (H*G) := by
    rw [index_mul h.prime.ne_zero h'.prime.ne_zero];omega
  have hc : (hits fam jets (H*G)).card+275+V.price (108-Raw.index G)<target := by
    unfold hits
    rw [locus_mul]
    exact lt_of_le_of_lt (Nat.add_le_add_right
      (Nat.add_le_add_right ((card_union_le ..).trans (Nat.add_le_add hn hm)) _) _) fee
  obtain ⟨Q,hQ⟩ := hr.retry_cap (W:=V) q.toSetup hg'.joint hu' hc
  obtain ⟨hq,hq'⟩ := hQ.focus q hr (last_checked _ _ _ _) hp
  have ht := third_ok H.totalDegree (Raw.index H) G.totalDegree (Raw.index G)
  have he := of_decide_eq_true (limits_sound ht (hq.possible hr hq'))
  rcases he with he | ⟨below,hbq,hjq,hgq,hsq⟩
  · exact hq.reject q hr (graph_sound he)
  have ret := hQ.return_to src.seed hG.joint q.toSetup hq below
  have back : Rich fam jets R Q (V.price (Raw.index Q)) :=
    ⟨ret.toAtom,hq.full,hq.large⟩
  have hqsmall : (hits fam jets Q).card ≤ modest Q.totalDegree (Raw.index Q) := by
    by_cases hj : Raw.index Q ≤ 4
    · exact modest_early src back hj hbq
    rw [modest,ite_eq_right (by omega)]
    exact pick.1 Q back.toAtom ⟨hjq,hgq⟩ (by unfold priority;split <;> split <;> omega)
  rcases hsq with hstop | ⟨hb₃,hu₃,hz,hoff,htot⟩
  · exact hq.large.not_ge (hqsmall.trans hstop)
  let U := endTry V Q.totalDegree (Raw.index Q)
  have ha₁ : Offset H.totalDegree (Raw.index H) (openingPrice H.totalDegree (Raw.index H)) U.z :=
    (more_ahead hf₁ hz).sound
  have ha₂ : Offset G.totalDegree (Raw.index G)
      ((nextTry H.totalDegree (Raw.index H)).price (Raw.index G)) U.z :=
    (more_ahead hf₂ hz).sound
  have hreserve : Reserve fam jets R₀ (H*G*Q) U := by
    refine ⟨hQ.joint,?_⟩
    rw [map_mul]
    have h12 := (h.prior q.toSetup ha₁).two (h'.prior q.toSetup ha₂) hG.coprime
    rw [← map_mul] at h12
    exact (h12.two (hq.prior q.toSetup hoff.sound) hQ.coprime).narrow le_rfl le_rfl
      (hb₃.trans (Nat.add_le_add_right hd₁ _)) (hu₃.trans (Nat.add_le_add_right hd₂ _)) le_rfl
  have hused : (hits fam jets (H*G*Q)).card ≤ pairDue V + modest Q.totalDegree (Raw.index Q) := by
    unfold hits
    rw [locus_mul,locus_mul]
    exact (card_union_le ..).trans (Nat.add_le_add
      ((card_union_le ..).trans ((Nat.add_le_add hn hm).trans hpair)) hqsmall)
  have hleft : Raw.index R₀ ≤ 112 - V.t - Raw.index Q + Raw.index (H*G*Q) := by
    rw [index_mul (mul_ne_zero h.prime.ne_zero h'.prime.ne_zero) hq.prime.ne_zero,
      index_mul h.prime.ne_zero h'.prime.ne_zero]
    change V.t ≤ Raw.index H + Raw.index G at hd₂
    omega
  obtain ⟨P₁,hZ⟩ := hr.retry_cap (W:=U) q.toSetup hQ.joint hleft
    (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hused 275) _) htot)
  obtain ⟨hz',hx⟩ := hZ.focus q hr (end_checked _ _ _) hreserve
  exact hz'.reject q hr (graph_sound (end_stop _ _ _ (hz'.possible hr hx)))

end Inlet
end Pine71.Contact
end
end
end UnitBevelRetries

section UnitTaxWide
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
section
noncomputable section
namespace Pine71.Tests
open Layers Raw Census Finset
instance coreDec (e v : ℕ) : Decidable (core e v) := by unfold core narrow;infer_instance
instance gardenDec (e v : ℕ) : Decidable (garden e v) := by unfold garden;infer_instance

def yield15 (b u : ℕ) :=
  if b=18 ∧ u=5 then 118966000000000000 else income b u

theorem yield15_ge (b u : ℕ) : income b u ≤ yield15 b u := by
  unfold yield15
  split
  · rename_i h;rw [h.1,h.2];decide +kernel
  exact le_rfl

def finalCost (b u n e v p : ℕ) :=
  decide (graphI e v p true ∨ (v≤4 ∧ e≤42 ∧ modest e v ≤ p) ∨
    (rankCost b u n < rankCost e v (p+1) ∧ openingPrice e v ≤ p) ∨
    (e=b ∧ v=u ∧ n≤p) ∨
    (yield15 e v ≤ p ∧ core e v ∧ Below e v (275+e) (120+v) (income e v) ∧
      (v=5 → graphI e v (yield15 e v) false)) ∨
    (e=20 ∧ v=5 ∧ 145000000000000000≤p) ∨
    (¬garden e v ∧ openingPrice e v ≤ p ∧ (special15 e v → 65000000000000000≤p)))

structure Relay where
  plan : Trial
  degree : ℕ
  width : ℕ
  ready : Taxed plan degree width
  direct : Bool
  done : direct = true → limits plan (fun e v => decide (graphI e v (plan.price v) true)) = true
  credit : ℕ
  follow : ℕ → ℕ → Third

def Third.relay (C : Third) : Relay :=
  ⟨C.plan,C.degree,C.width,C.ready,true,fun _ => C.done,0,fun _ _ => C⟩

def Relay.contribution (C : Relay) (burden : ℕ) :=
  if C.direct then target-burden-1 else C.credit

def fourthOK (V : Trial) (M : Third) (A U : ℕ) (b u n m i j : ℕ) :=
  let Z₁ := M.plan
  let burden := n+m+275+Z₁.price (U-j)
  decide (graphI i j (V.price j) true) ||
    (decide (j≤12 ∧ i≤broad.limit j ∧ Below i j (275+i) (120+j) (V.price j)) &&
      (finalCost b u n i j (V.price j) ||
        (decide (Z₁.r≤V.r+i ∧ Z₁.t≤V.t+j ∧ V.z≤Z₁.z ∧ Ahead i j (V.price j) Z₁.z ∧
          0<M.degree ∧ 0<M.width ∧ A≤M.degree+i ∧ U≤M.width+j ∧ burden<target) &&
          finalCost b u n i j (target-burden-1))))

def moreOK (W : Trial) (C : Relay) (A U : ℕ) (b u n floor e v : ℕ) (xs : List (Voucher b u floor)) :=
  let V := C.plan
  let burden := n+275+V.price (U-v)
  let m := C.contribution burden
  (finalCost b u n e v (W.price v) || listed xs e v (W.price v)) ||
    (decide (V.r≤b+e ∧ V.t≤u+v ∧ Ahead b u floor V.z ∧ Ahead e v (W.price v) V.z ∧
     0<C.degree ∧ 0<C.width ∧ A≤C.degree+e ∧ U≤C.width+v ∧ burden+m < target) &&
     (finalCost b u n e v m || listed xs e v m) &&
     (C.direct || limits V (fun i j => fourthOK V (C.follow i j) (A-e) (U-v) b u n m i j)))

def spendOK (W : Trial) (A U : ℕ) (next : ℕ → ℕ → Relay)
    (b u n floor : ℕ) (xs : List (Voucher b u floor)) :=
  decide (W.r ≤ b ∧ W.t ≤ u ∧ Ahead b u floor W.z ∧
      n+275+W.price U < target) &&
    limits W (fun e v =>
      decide (v≤12 ∧ e≤broad.limit v ∧ Below e v (275+e) (120+v) (W.price v)) &&
        moreOK W (next e v) A U b u n floor e v xs)

structure TaxBill (b u n floor : ℕ) : Prop where
  ready : ∃ (W : Trial) (A U : ℕ) (xs : List (Voucher b u floor)) (next : ℕ → ℕ → Relay),
    (0<A ∧ 0<U ∧ (Contact.TwinPlan b u floor A U ∨ Contact.JointSeed b u floor A U)) ∧ Taxed W A U ∧ 
      spendOK W A U next b u n floor xs=true

end Pine71.Tests
end
end

noncomputable section
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open ProximityPrize.Benchmark Koala73.Protocol
variable {fam : Family} {ρ : K →+* k} {z : K}

variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {δ : ℕ}

local notation "jets" => fieldJet E ρ fam

open Tests
variable {p q : ℕ}


variable {W : Trial} {A U floor : ℕ}

theorem recoverTax (src : Source ρ fam R E) (fit : Fits fam 132102)
    (h : Rich fam jets R H floor) (hn : (hits fam jets H).card ≤ n)
    (hs : 0<A ∧ 0<U ∧ ∃ F, Seed fam jets (H*F) ∧ F.totalDegree ≤ A ∧ Raw.index F ≤ U) (hw : Taxed W A U)
    (h₁ : W.r≤H.totalDegree) (h₂ : W.t≤Raw.index H)
    (h₃ : Ahead H.totalDegree (Raw.index H) floor W.z)
    (h₄ : n+275+W.price U<target)
    (hb : ∀ e v, possible W e v → Below e v (275+e) (120+v) (W.price v)) :
    ∃ G, Excess fam jets R H G W ∧ Rich fam jets R G (W.price (Raw.index G)) ∧
      G.totalDegree ≤ W.limit (Raw.index G) ∧
      ∃ S, Seed fam jets S ∧ Excess fam jets S H G W ∧
        S.totalDegree ≤ A+H.totalDegree ∧ Raw.index S ≤ U+Raw.index H ∧ H ∣ S := by
  obtain ⟨q⟩ := src.table
  obtain ⟨hA,hU,plan⟩ := hs
  obtain ⟨F,hF,hbF,huF⟩ := plan
  have hnF := right_ne_zero_of_mul hF.ne
  have hx : (H*F).totalDegree ≤ A+H.totalDegree := by
    rw [totalDegree_mul_of_isDomain h.prime.ne_zero hnF,add_comm]
    exact Nat.add_le_add_right hbF _
  have hy : Raw.index (H*F) ≤ U+Raw.index H := by
    rw [index_mul h.prime.ne_zero hnF,add_comm]
    exact Nat.add_le_add_right huF _
  have h' : Rich fam jets (H*F) H floor :=
    ⟨⟨h.prime,dvd_mul_right ..,h.positive⟩,h.full,h.large⟩
  obtain ⟨G,hG⟩ := hF.retry_cap q.toSetup h'.divides hy
    (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hn 275) _) h₄)
  obtain ⟨hg,hk⟩ := hG.focus_tax q hF hw hA hU
    (by rw [limitA,ite_eq_right (Nat.ne_of_gt hA)];exact hx)
    (by rw [limitU,ite_eq_right (Nat.ne_of_gt hU)];exact hy)
    (h'.reserve q.toSetup h₁ h₂ h₃.sound)
  have hl := (hb _ _ (hg.possible hF hk))
  have ret := hG.return_to src.seed h.divides q.toSetup hg hl
  exact ⟨G,ret,⟨ret.toAtom,hg.full,hg.large⟩,hk,H*F,hF,hG,hx,hy,h'.divides⟩

variable {D : Polynomial k} {S : Banner.Axis k}

theorem finalCost_sound {floor m : ℕ} (src : Source ρ fam R E) (fit : Fits fam 132102)
    (τ : Swell.Trace ρ fam D S)
    (h : Rich fam jets R H floor) (pick : Ranked fam jets R H)
    (halt : ¬∃ G, PrimeCase fam jets R G)
    (hn : (hits fam jets H).card ≤ n) (hg : Rich fam jets R G m)
    (hu : Raw.index G ≤ 12) (hb : G.totalDegree ≤ broad.limit (Raw.index G))
    (ok : finalCost H.totalDegree (Raw.index H) n G.totalDegree (Raw.index G) p=true) :
    (hits fam jets G).card ≤ p := by
  obtain ⟨q⟩ := src.table
  unfold finalCost at ok
  rcases of_decide_eq_true ok with he | ⟨hl,hu',he⟩ | ⟨ha,hb'⟩ | ⟨ha,hb',hc⟩ |
      ⟨hh,hcore,high,hfive⟩ | ⟨he,hv,hp⟩ | ⟨hno,hp,hsp⟩
  · exact hg.graph q src.seed (graph_sound he) (fun _ => rfl)
  · have g : Inlet ρ fam R E := ⟨src.seed,fit,src.table⟩
    exact (g.modest_early hg hl hu').trans he
  · by_contra! hbig
    have hu' := pick.1 G hg.toAtom ⟨hu,hb⟩ (lt_of_le_of_lt hb' hbig)
    exact ha.not_ge ((rankCost_mono hbig).trans (hu'.trans (rankCost_mono hn)))
  · exact (pick.2 G hg.toAtom ha hb').trans (hn.trans hc)
  · refine le_trans (le_of_not_gt fun hbig => ?_) hh
    refine halt ⟨G,⟨hg.toAtom,hg.full,lt_of_le_of_lt (yield15_ge _ _) hbig⟩,hcore,?_,high.sound⟩
    intro hv
    by_contra hbad
    exact hbig.not_ge (hg.graph q src.seed (graph_sound (hfive hv)) (fun he => (hbad he).elim))
  · refine le_trans (le_of_not_gt fun hbig => ?_) hp
    have hc : Solo G.totalDegree (Raw.index G) 145000000000000000 := by
      rw [he,hv]
      exact degreeTwenty
    exact hc.reject src ⟨hg.toAtom,hg.full,hbig⟩ fit τ
  by_contra! hhuge
  have hbig := lt_of_le_of_lt hp hhuge
  have hh : Rich fam jets R G (openingPrice G.totalDegree (Raw.index G)) := ⟨hg.toAtom,hg.full,hbig⟩
  rcases routes (hh.possible src.seed hb) hu with hi|hr|hr|hr
  · exact hno hi
  · exact hh.reject q src.seed (graph_sound hr)
  · exact hr.reject src fit hh
  exact grid_reject src ⟨hg.toAtom,hg.full,lt_of_le_of_lt (hsp hr.1) hhuge⟩ hr.2.grid le_rfl fit

theorem advanceTax {floor : ℕ} (src : Source ρ fam R E) (fit : Fits fam 132102)
    (τ : Swell.Trace ρ fam D S)
    (h : Rich fam jets R H floor) (pick : Ranked fam jets R H)
    (halt : ¬∃ G, PrimeCase fam jets R G)
    (bill : TaxBill H.totalDegree (Raw.index H) n floor) :
    Rich fam jets R H n := by
  obtain ⟨q⟩ := src.table
  obtain ⟨W,A,U,xs,next,hs,hw,ok⟩ := bill.ready
  rw [spendOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨h₁,h₂,h₃,h₄⟩,h₅⟩ := ok
  refine ⟨h.toAtom,h.full,lt_of_not_ge fun hn => ?_⟩
  obtain ⟨G,hG,h',hk,R₀,hr,hg,ha,hk',hd⟩ := recoverTax src fit h hn
    ⟨hs.1,hs.2.1,hs.2.2.elim (fun t => t.seed src h fit) (fun t => t.seed src h fit τ)⟩ hw h₁ h₂ h₃ h₄
    (by
      intro e v ht
      have h₆ := limits_sound h₅ ht
      rw [Bool.and_eq_true,decide_eq_true_eq] at h₆
      exact h₆.1.2.2)
  have ht := limits_sound h₅ (h'.possible src.seed hk)
  rw [Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨hu,hb,_⟩,ht⟩ := ht
  rw [moreOK,Bool.or_eq_true,Bool.or_eq_true] at ht
  rcases ht with (he|hx)|ht
  · exact h'.large.not_ge (finalCost_sound src fit τ h pick halt hn h' hu hb he)
  · exact Swell.voucher_reject τ src h h' hG.coprime hx
  rw [Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨⟨hd₁,hd₂,hf₁,hf₂,pa,pv,ca,cv,fee⟩,choice⟩,last⟩ := ht
  let C := next G.totalDegree (Raw.index G)
  let V := C.plan
  let m := C.contribution (n+275+V.price (U-Raw.index G))
  have hm : (hits fam jets G).card ≤ m := by
    rw [Bool.or_eq_true] at choice
    rcases choice with he|hz
    · exact finalCost_sound src fit τ h pick halt hn h' hu hb he
    exact le_of_not_gt fun hbig =>
      Swell.voucher_reject τ src h ⟨h'.toAtom,h'.full,hbig⟩ hG.coprime hz
  have hrH : Rich fam jets R₀ H floor :=
    ⟨⟨h.prime,hd,h.positive⟩,h.full,h.large⟩
  have hrG : Rich fam jets R₀ G (W.price (Raw.index G)) :=
    ⟨hg.toAtom,h'.full,h'.large⟩
  have hp : Reserve fam jets R₀ (H*G) V :=
    hg.reserve q.toSetup hrH hrG hd₁ hd₂ hf₁.sound hf₂.sound
  have hu' : Raw.index R₀ ≤ U-Raw.index G + Raw.index (H*G) := by
    rw [index_mul h.prime.ne_zero h'.prime.ne_zero];omega
  have hc : (hits fam jets (H*G)).card+275+V.price (U-Raw.index G)<target := by
    rw [hits,locus_mul]
    have hb := (card_union_le (hits fam jets H) (hits fam jets G)).trans (Nat.add_le_add hn hm)
    unfold hits at hb
    change n+275+V.price (U-Raw.index G)+m<target at fee
    omega
  obtain ⟨Q,hQ⟩ := hr.retry_cap (W:=V) q.toSetup hg.joint hu' hc
  change 0<C.degree at pa
  change 0<C.width at pv
  change A ≤ C.degree + G.totalDegree at ca
  change U ≤ C.width + Raw.index G at cv
  obtain ⟨hq,hq'⟩ := hQ.focus_tax q hr C.ready pa pv
    (by rw [limitA,ite_eq_right (Nat.ne_of_gt pa),
         totalDegree_mul_of_isDomain h.prime.ne_zero h'.prime.ne_zero];omega)
    (by rw [limitU,ite_eq_right (Nat.ne_of_gt pv), index_mul h.prime.ne_zero h'.prime.ne_zero];omega) hp
  rw [Bool.or_eq_true] at last
  rcases last with last|last
  · exact hq.reject q hr
      (graph_sound (of_decide_eq_true (limits_sound (C.done last) (hq.possible hr hq'))))
  have ht := limits_sound last (hq.possible hr hq')
  rw [fourthOK,Bool.or_eq_true,decide_eq_true_eq] at ht
  rcases ht with he|ht
  · exact hq.reject q hr (graph_sound he)
  rw [Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at ht
  obtain ⟨⟨hju,hjb,below⟩,ht⟩ := ht
  have ret := hQ.return_to src.seed hG.joint q.toSetup hq below
  have back : Rich fam jets R Q (V.price (Raw.index Q)) := ⟨ret.toAtom,hq.full,hq.large⟩
  rcases ht with he|ht
  · exact hq.large.not_ge (finalCost_sound src fit τ h pick halt hn back hju hjb he)
  rw [Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨hb₃,hu₃,hz,hoff,pa',pv',ca',cv',fee'⟩,stop⟩ := ht
  let M := C.follow Q.totalDegree (Raw.index Q)
  let Z₁ := M.plan
  have ha₁ : Offset H.totalDegree (Raw.index H) floor Z₁.z :=
    (Inlet.more_ahead hf₁ hz).sound
  have ha₂ : Offset G.totalDegree (Raw.index G) (W.price (Raw.index G)) Z₁.z :=
    (Inlet.more_ahead hf₂ hz).sound
  have hreserve : Reserve fam jets R₀ (H*G*Q) Z₁ := by
    refine ⟨hQ.joint,?_⟩
    rw [map_mul]
    have h12 := (h.prior q.toSetup ha₁).two (h'.prior q.toSetup ha₂) hG.coprime
    rw [← map_mul] at h12
    exact (h12.two (hq.prior q.toSetup hoff.sound) hQ.coprime).narrow le_rfl le_rfl
      (hb₃.trans (Nat.add_le_add_right hd₁ _)) (hu₃.trans (Nat.add_le_add_right hd₂ _)) le_rfl
  let w := U - Raw.index G - Raw.index Q
  have hleft : Raw.index R₀ ≤ w + Raw.index (H*G*Q) := by
    rw [index_mul (mul_ne_zero h.prime.ne_zero h'.prime.ne_zero) hq.prime.ne_zero]
    unfold w
    omega
  have htot : (hits fam jets (H*G*Q)).card+275+Z₁.price w < target := by
    have hc := finalCost_sound src fit τ h pick halt hn back hju hjb stop
    change (hits fam jets Q).card ≤ target-(n+m+275+Z₁.price w)-1 at hc
    change n+m+275+Z₁.price w < target at fee'
    rw [hits,locus_mul,locus_mul]
    have ht := (card_union_le ..).trans (Nat.add_le_add
      ((card_union_le (hits fam jets H) (hits fam jets G)).trans (Nat.add_le_add hn hm)) hc)
    unfold hits at ht
    omega
  obtain ⟨P₁,hZ⟩ := hr.retry_cap (W:=Z₁) q.toSetup hQ.joint hleft htot
  change 0<M.degree at pa'
  change 0<M.width at pv'
  change A-G.totalDegree ≤ M.degree + Q.totalDegree at ca'
  change U-Raw.index G ≤ M.width + Raw.index Q at cv'
  obtain ⟨hz',hx⟩ := hZ.focus_tax q hr M.ready pa' pv'
    (by rw [limitA,ite_eq_right (Nat.ne_of_gt pa'),
          totalDegree_mul_of_isDomain (mul_ne_zero h.prime.ne_zero h'.prime.ne_zero) hq.prime.ne_zero,
          totalDegree_mul_of_isDomain h.prime.ne_zero h'.prime.ne_zero];omega)
    (by rw [limitU,ite_eq_right (Nat.ne_of_gt pv'),
          index_mul (mul_ne_zero h.prime.ne_zero h'.prime.ne_zero) hq.prime.ne_zero,
          index_mul h.prime.ne_zero h'.prime.ne_zero];omega) hreserve
  exact hz'.reject q hr (graph_sound (of_decide_eq_true (limits_sound M.done (hz'.possible hr hx))))

end Pine71.Contact
end
end UnitTaxWide

section UnitLarchBill
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
section
noncomputable section
namespace Pine71.Tests
open Layers Raw Census Finset
def simpleMore (W : Trial) (C : Relay) (A U : ℕ) (b u n floor e v : ℕ) (xs : List (Voucher b u floor)) :=
  let V := C.plan
  let burden := n+275+V.price (U-v)
  let m := C.contribution burden
  (decide (graphI e v (W.price v) true) || listed xs e v (W.price v)) ||
    (decide (V.r≤b+e ∧ V.t≤u+v ∧ Ahead b u floor V.z ∧ Ahead e v (W.price v) V.z ∧
     0<C.degree ∧ 0<C.width ∧ A≤C.degree+e ∧ U≤C.width+v ∧ burden+m < target) &&
     listed xs e v m &&
     C.direct)

def simpleSpend (W : Trial) (A U : ℕ) (next : ℕ → ℕ → Relay)
    (b u n floor : ℕ) (xs : List (Voucher b u floor)) :=
  decide (W.r ≤ b ∧ W.t ≤ u ∧ Ahead b u floor W.z ∧
      n+275+W.price U < target) &&
    limits W (fun e v =>
      decide (v≤12 ∧ e≤broad.limit v ∧ Below e v (275+e) (120+v) (W.price v)) &&
        simpleMore W (next e v) A U b u n floor e v xs)

structure OpenBill (b u n floor : ℕ) : Prop where
  ready : ∃ (W : Trial) (A U : ℕ) (xs : List (Voucher b u floor)) (next : ℕ → ℕ → Relay),
    (0<A ∧ 0<U ∧ (Contact.TwinPlan b u floor A U ∨ Contact.JointSeed b u floor A U)) ∧ Taxed W A U ∧ 
      simpleSpend W A U next b u n floor xs=true

end Pine71.Tests
end
end

noncomputable section
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open ProximityPrize.Benchmark Koala73.Protocol
variable {fam : Family} {ρ : K →+* k} {z : K}

variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {δ : ℕ}

local notation "jets" => fieldJet E ρ fam

open Tests
variable {p q : ℕ}


variable {W : Trial} {A U floor : ℕ}

variable {D : Polynomial k} {S : Banner.Axis k}

theorem raiseCount {floor : ℕ} (src : Source ρ fam R E) (fit : Fits fam 132102)
    (τ : Swell.Trace ρ fam D S)
    (h : Rich fam jets R H floor)
    (bill : OpenBill H.totalDegree (Raw.index H) n floor) :
    Rich fam jets R H n := by
  obtain ⟨q⟩ := src.table
  obtain ⟨W,A,U,xs,next,hs,hw,ok⟩ := bill.ready
  rw [simpleSpend,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨h₁,h₂,h₃,h₄⟩,h₅⟩ := ok
  refine ⟨h.toAtom,h.full,lt_of_not_ge fun hn => ?_⟩
  obtain ⟨G,hG,h',hk,R₀,hr,hg,ha,hk',hd⟩ := recoverTax src fit h hn
    ⟨hs.1,hs.2.1,hs.2.2.elim (fun t => t.seed src h fit) (fun t => t.seed src h fit τ)⟩ hw h₁ h₂ h₃ h₄
    (by
      intro e v ht
      have h₆ := limits_sound h₅ ht
      rw [Bool.and_eq_true,decide_eq_true_eq] at h₆
      exact h₆.1.2.2)
  have ht := limits_sound h₅ (h'.possible src.seed hk)
  rw [Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨hu,hb,_⟩,ht⟩ := ht
  rw [simpleMore,Bool.or_eq_true,Bool.or_eq_true] at ht
  rcases ht with (he|hx)|ht
  · exact h'.reject q src.seed (graph_sound (of_decide_eq_true he))
  · exact Swell.voucher_reject τ src h h' hG.coprime hx
  rw [Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨⟨hd₁,hd₂,hf₁,hf₂,pa,pv,ca,cv,fee⟩,choice⟩,last⟩ := ht
  let C := next G.totalDegree (Raw.index G)
  let V := C.plan
  let m := C.contribution (n+275+V.price (U-Raw.index G))
  have hm : (hits fam jets G).card ≤ m := by
    exact le_of_not_gt fun hbig =>
      Swell.voucher_reject τ src h ⟨h'.toAtom,h'.full,hbig⟩ hG.coprime choice
  have hrH : Rich fam jets R₀ H floor :=
    ⟨⟨h.prime,hd,h.positive⟩,h.full,h.large⟩
  have hrG : Rich fam jets R₀ G (W.price (Raw.index G)) :=
    ⟨hg.toAtom,h'.full,h'.large⟩
  have hp : Reserve fam jets R₀ (H*G) V :=
    hg.reserve q.toSetup hrH hrG hd₁ hd₂ hf₁.sound hf₂.sound
  have hu' : Raw.index R₀ ≤ U-Raw.index G + Raw.index (H*G) := by
    rw [index_mul h.prime.ne_zero h'.prime.ne_zero];omega
  have hc : (hits fam jets (H*G)).card+275+V.price (U-Raw.index G)<target := by
    rw [hits,locus_mul]
    have hb := (card_union_le (hits fam jets H) (hits fam jets G)).trans (Nat.add_le_add hn hm)
    unfold hits at hb
    change n+275+V.price (U-Raw.index G)+m<target at fee
    omega
  obtain ⟨Q,hQ⟩ := hr.retry_cap (W:=V) q.toSetup hg.joint hu' hc
  change 0<C.degree at pa
  change 0<C.width at pv
  change A ≤ C.degree + G.totalDegree at ca
  change U ≤ C.width + Raw.index G at cv
  obtain ⟨hq,hq'⟩ := hQ.focus_tax q hr C.ready pa pv
    (by rw [limitA,ite_eq_right (Nat.ne_of_gt pa),
         totalDegree_mul_of_isDomain h.prime.ne_zero h'.prime.ne_zero];omega)
    (by rw [limitU,ite_eq_right (Nat.ne_of_gt pv), index_mul h.prime.ne_zero h'.prime.ne_zero];omega) hp
  exact hq.reject q hr
      (graph_sound (of_decide_eq_true (limits_sound (C.done last) (hq.possible hr hq'))))
end Pine71.Contact
end
end UnitLarchBill

section UnitRoseBills0
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Tests
open Layers Raw Census Finset Biv Tests
def roseEnd17 : Trial := ⟨218,33,11,92,[2, 0, 0]⟩
namespace PassroseEnd17
def home := wideRows 101 40 0x2350217f88801038c89c10e6283cc840071bac4e098661c2bc200509ab27048c74c94f8e0244b493422b792b85c7012249c9a108ab03228380811ca4d07df48b3dc1c0408a32603bddd9c258e01c4309301c6ad0da44700e207c980d787022b838070fba4b06604af9481c03079b2583037873bf8e0183ac92c16c0b65d4c700c1c5c940a20a6452240060daa4a04c28351a82003069325023b9c77be9201832892410b9da5830900a183c9207d07cf10048050b9a4903a49252db2402858b2401b1b9ab25120142a49200c938845cc900a141c9005d1bca7ea4805098a4702af670c142402048323813c3d0ec09201022091c091050bfc890080ffc8c042460e8464804077a4601997ba37720020b68248071b569ec120101bda1805cd67eb0070082da092019a47710c480406728501396d08f520044fa032009b9e241f0e01879418404c2986b4870082d0090016c85ce62400405ef0501191800f11c030f28308088ba2cb48c0105a0120028b057c7070080ad58a01f54f554830051ea06200f5b5dbf618008b1823804788a74a0c010139b1003782de8d8500a3de0c601b672df763001163047007e27c285180202316200619792ce8a0045a01200179ca6f5060080ac9080153f42d78280116d049005283716414008256418049276de0880045dc12c011f0f82f8500207e90600f8153800080118604e003dd7cc611400819e4180338249358200466814800f75e32b05002039d0400a61aec8c08011c205a002c251bf3140080e64100151f5e848a01003190800652bc35810021f4064002360777e080400a083
def far := wideRows 50 19 0x9c3b2a0c8201026291c048e2553dc1008120c8e021e9ad29e0804088247030180c050281408040200c0603010080401
theorem valid : Taxed roseEnd17 101 42 :=
  speedTax.sound (M:=home) (N:=far) (by decide +kernel)
end PassroseEnd17
def pickroseEnd17 : Third :=
  ⟨roseEnd17,101,42,PassroseEnd17.valid,by decide +kernel⟩
def roseEnd11 : Trial := ⟨212,26,13,101,[2, 0, 0]⟩
namespace PassroseEnd11
def home := wideRows 108 38 0x44ddeb60e8e0206bd13820df03a1e4701034789a0fac155cbc380719844d07769eec7f1c038c6626838cc0daed0e01c6051301afadbfe0c700c2eb8980ccc853bfe380616a44c061028422a1c030af62582de35bac00e01854d12c15ac3e56e8700c28f8960a382f9f1a380513c44a048ca28c8d1c030986250222ed2a07900144951281005953e04800a233892077e8b863c400510e449037f7da019200288162481a1073b68100143dd1200c1be59850800a1d7890069da1eadc40050a0e48030eb58e0e200284c5238168afe7ba9001424191c0a5b372ea4800a11048e04bdf8aefe400407fe460229e6cbc8200203bd2300d589de8b0e01065414403d56237e8b00a0ded0c03053d2296380419005000da9d70ff240203394280a30372541001c8341a404fe12b59870083200a0014c086faa48040844c50123d05e451c03106834808f14b98d8e01062c13c02b2ab9a4880080ad58a02075a7da0300621206a01006ee4ea18020c5827804c68dd5c0e010139b10039631ba90500a4240d401c58ee350300418604e0085259b5118020231620064ac5ec00c00461813801d0776254600807bd08015df06e12280118b04f00651c497a140201ad41804b25b8ca88004654144015e73150c500805ad0600fe59bfca08011a4054004b3270ac14008129418034b81565020046f416400fface87c5002039d0400a9c300c208011e006000352f8ec0140080a5410015946ff90a01003190800b93f79f810022580780026492426080400a083
def far := wideRows 54 18 0x4c4e352e81008120c8e0237378b5008040882470106c5ee3a040203ff230180c050281408040200c0603010080401
theorem valid : Taxed roseEnd11 108 40 :=
  speedTax.sound (M:=home) (N:=far) (by decide +kernel)
end PassroseEnd11
def pickroseEnd11 : Third :=
  ⟨roseEnd11,108,40,PassroseEnd11.valid,by decide +kernel⟩
def roseEnd21 : Trial := ⟨225,21,14,125,[2, 0, 0]⟩
namespace PassroseEnd21
def home := wideRows 113 37 0x8a191f33e20048d1e26841d681f22100206611341f59efbc50801031989a0ee931f70a380718144c07152b3af81c038bae26035c1b31c40e01c5a91301976f81abc700c2bd8960c0b8b1a98380615344b05b05032ee1c030a3e2582aeb0801b8e0184f1128131aa977b8800c26189408f8b2e016400612544a04347bf74e200288ce2481f78a06ae100144391240eb08dd244800a20589206d75712b840050f7448032dad30802002875e2401791460c3100143811200ae477b2a8900a1a988e050517364e48040c944702b820ca752402844123813eca5efb120141ff91809179c78f890080ef48c03817a4bf4400419f05300d6fdfc30280204da4300cb26b5ec8e01067c14c0390b9f1a4a00a0ce50a02ad4f05d04008a3007001547b9b60200391083680a6fa59670e010668148032a0f5d6c80080bde0a026587bbe8380622106d012b3566961c020cd029005a3614519001015ab1404443164e4600c4420da02151264de300419a05200877eafbb1c02036a620078b75b8f0a0148981b803b50d32b4600832a0a20116982e7630040462c400d3d473111402d18038006953f7a58a00465414401e6270368600807bd8801704422be280119a0520069d9c784140201ad41804f1b3503880046a4154013962a260500207e906010bd3ef0220011b8058004331b4671400819e41803787170882004744174010d0cc7a45002039d0400b2d98f2808011f9065002fa8d333140080e6410016bcc50e0a010031908006ccc5678100221206a002505a8ee080400a083
def far := wideRows 56 17 0x250ed363c08040882470112bbe1a9040203ff230180c050281408040200c0603010080401
theorem valid : Taxed roseEnd21 113 39 :=
  speedTax.sound (M:=home) (N:=far) (by decide +kernel)
end PassroseEnd21
def pickroseEnd21 : Third :=
  ⟨roseEnd21,113,39,PassroseEnd21.valid,by decide +kernel⟩
def roseEnd14 : Trial := ⟨213,29,13,135,[2, 0, 0]⟩
namespace PassroseEnd14
def home := wideRows 105 38 0x86058b68e1c040d7a2703ffb6b4518e01c68f1341e82cbdc74700e33089a0e885b3370380718cc4d06e9e16b9b1c038c0a260348e9348e0e0185d713018f011b448700c2d48980bd0f65b64380615ec4b05973a38d11c030a9a2582a42277bb0e01851f12c13ee7a0230700a27889408df5de5e04005130c4a042af6b7ea2002892a2501f43eb408900144671240ea11516d4800a21c89206d4a07de04005102c49032e9fdfe1200287ba2401be6050f7100142a49200ceef5ccf0800a141c9005fad18e8c4005098a4702c1c1b0e320028483238144631d229001022091c0949ccc84880080ffc8c0398b79bfe400418604e0107712b842c0283bd4300d15e908390010618138032891e62cb00813690c02f69de33c380418104d00d479b3e32402033942809ffaf73b1001c7f819804e5b70894700830209a014300c85048040844c5011e95c9a41c030ff033008c744f660e0105f013002a0596bb480080ad58a01fe6b7be030061fe06600fa50d80f18020be026003f27c1090e0101b5310038713f02c500a4060ce01bdf73e76300417704b0081db53c8180202316200631760578c0045f01300183f9c2b860080ac9080158b3694c280117c04c0062dd5886140201ad41804a13a45708004618138015739eec4500205ad0600fae629f008011950510049c7398014008129418034091fe1820046b815800fb5cd70c5002039d0400a7a5ae0c08011d605e002cb35113140080e6410015504d270a01003190800b70dc618100223a072002562cf3e080400a083
def far := wideRows 52 18 0x4a62c0dd41008120c8e02294d03d00804088247030180c050281408040200c0603010080401
theorem valid : Taxed roseEnd14 105 40 :=
  speedTax.sound (M:=home) (N:=far) (by decide +kernel)
end PassroseEnd14
def pickroseEnd14 : Third :=
  ⟨roseEnd14,105,40,PassroseEnd14.valid,by decide +kernel⟩
def roseEnd18 : Trial := ⟨220,25,13,93,[2, 0, 0]⟩
namespace PassroseEnd18
def home := wideRows 109 38 0x22d97dc27c701035e89c10a2a5201c38071a3c4d07ee92c8ce1c038cc22683c7121ef30e01c6331341cc02bd7e4700e3028980da895b1d23806175c4c067ae7ad161c030b52260311f28a0c8c01857b12c173d1a1b90600c2a68960afa1ea24e3006147c4b052d428bd6180289e225024deba2108e0144c312811514396d4700a24a894081e47431e3805119c4903cc51a20a1c0288722481c5ee5dae8e01440b1240d37197550700a1ee89006241f042638050ebc48035b2a8be21c02850724018d2e47ed8e01426291c0b7167e30c700a120c8e054241249438050882470268ace2091c0203ff2301197cf3e68e0101de91806c9116770700833e0a601f86eda2c580506f686018950c60318020cd02900706a51f21201019ca14052f00f93c700f4380d80293273ad8380419a05200aac44160240204226280948cbdab0c01a8701b0049cd7b18c700832a0a201635fe1f84004056ac501088852d81402d0e036008373ca098c01065414402752ed1dc700809cd8801d3f664b8300119005000891c96e218020231420066ae357e8a004654144019915d1b860080ac90801652314ae200119a052005905bb001800825641804cbd578e8800467c14c0168f467c4500805ad060103e3c32e08011b305700421e6a661400819e418035e539f68200471c16c010729fc245002039d0400ada0ab9a08011ef0630037031a55140080a541001612fd8a8801003190800bd93d14c100224e0760026aa7a94080400a083
def far := wideRows 54 18 0x4d2d446dc1008120c8e023df39daa0804088247010a0450f4040203ff230180c050281408040200c0603010080401
theorem valid : Taxed roseEnd18 109 40 :=
  speedTax.sound (M:=home) (N:=far) (by decide +kernel)
end PassroseEnd18
def pickroseEnd18 : Third :=
  ⟨roseEnd18,109,40,PassroseEnd18.valid,by decide +kernel⟩
def roseEnd25 : Trial := ⟨267,21,13,123,[2, 0, 0]⟩
namespace PassroseEnd25
def home := wideRows 113 38 0x24b32a89e4901235e89c1186d1f45040081a3c4d085c6ee67a20040cc22683fbf025849001c6331341e5703a948800e3028980e6c28c5664007175c4c06d8de2adc1c030b5226033f10c6d38e01857b12c18978694e8700c2a68960ba042aa8e3806147c4b057ce344451c0289e225027122e7e4920184c3128125ead72d8800a24a894089effb5b24005119c490409c4dd01200288722481e33dc6ec1001440b1240e16927cb4800a1ee890068e806bfc40050ebc48030b4dd2b020028702240168e61a519001035311c0c48486a30800a120c8e05a7fb505840050882470298be5825200203ff23013026a0d68e0101de9180759b0a838700833e0a601bf8a80ba500409b48601ab367f8a18020cd02900760775009001419ca1405a3453afc600c4560de02c8c28bba380419a05200d42b74c4200202f76280a20f3f3a8c0188ac1bc0500ffe8d460083340a4017b5fa4ba3804056ac501218366881402d18038008feb8c410c010654144029cb29b94600809cd880201d84564280119a052007e3775f91802030e420071205cae0a0046681480209503974500807bd08018ac920e020011a40540072c022a7140201ad4180551af1e2880046cc15c0154a3c1cc500207e90601211a854608011c705b0049b46df81400819e41803c1e89028200479418400fc35052c500205090400c221e754080121206a0034f99b84140080e6410014f2b23208010045108007671b12410020be0260017c669b0080400a083
def far := wideRows 56 18 0x542fbceec1008120c8e07030180c050281408040200c0603010080401
theorem valid : Taxed roseEnd25 113 40 :=
  speedTax.sound (M:=home) (N:=far) (by decide +kernel)
end PassroseEnd25
def pickroseEnd25 : Third :=
  ⟨roseEnd25,113,40,PassroseEnd25.valid,by decide +kernel⟩
def roseEnd15 : Trial := ⟨217,23,14,128,[2, 0, 0]⟩
namespace PassroseEnd15
def home := wideRows 111 37 0x21d3e3e0e8701034789a10207e95a6380819844d07ade52cc61c038c662683a6f7514f8e01c6051301bc17e4c30700e2eb8980d2a77885c380616a44c063c86d8661c030af62582f32225438e01854d12c1649dda544700c28f8960a8246a422380613c44a04ad972157200309862502325a5887900184951281078e4693c800a23389207b44d2126400510e44903987ef2f0200288162481aca1defb100143dd1200c71d7e9f4800a1d789005c42c51a240050e044802aa242753200206a623817292f51b9001424191c0aa398fc94800a11048e04defa5e8c400507fe460238e5d639200203bd2300db4b77a00e01067c14c03edd43534b00a0ded0c0319fd831a380419a05200e018496a240283394280a760da7e1001c8701b00520fffbc870083340a401913f25aa480405eec5012b9757801c0310e0360092f882460e01065414402c405365880080ad58a0215214b8e300621c06c0105b2e5df18020ca828804e526f230e010139b1003ae6fe6b0500a4420da01d1aeeb0a300419005000887f175e1802023162006751baef0c00465414401971e862c60080ac908016718a978280119505100679d99ad140201ad41804d1b18a10800467c14c0166fa2880500805ad060104f4a63420011ae056004cfc3f4f140081294180361581820200471c16c01058fe3605002039d0400ae25aa9008011ef0630036a99b04140080a5410016232ac78a01003190800be06c468100224e0760026670b88080400a083
def far := wideRows 55 17 0x242cff0f20804088247010c258e34040203ff230180c050281408040200c0603010080401
theorem valid : Taxed roseEnd15 111 39 :=
  speedTax.sound (M:=home) (N:=far) (by decide +kernel)
end PassroseEnd15
def pickroseEnd15 : Third :=
  ⟨roseEnd15,111,39,PassroseEnd15.valid,by decide +kernel⟩
def roseEnd3 : Trial := ⟨367,31,11,118,[2, 0, 0]⟩
namespace PassroseEnd3
def home := wideRows 103 40 0xb2b3c199714038a2f27055aaf7b250a01c4f69382907d24e20500e26ac9c13a202fab0280612d24d09628a10481403092726847b493ad28a01847293422347a7c6c500c228c98104c64837a280610c24c07c1d0d0431402881f2603affeba3c8a0143ee92c1c02ec1ebc500a1e6c960d4818140c28050eb24b0649f2987e140287172502cbbe236c8a01436a928151a90cc54500a1a4c9409f09a3aa628050ca24904ac7781901402860f248231919e5d8a0102e692410713ddd485008162c9007aff519b428040a9248039621efb6140205072401ab6104750a01026291c0c67584dc44008120c8e05beafe552200408824702a740038a100203ff230138c27435080101de918079bc40e2c100237a0b2025c0c3166400406f68601bd41a32b04008de82c8088ed50e50e01019ca1405e5332204100237a0b201a35119d23804084485015577de6604008dc02c006e271c5d8c01015aa1404cd5cfd8410023700b001898bbc0a300404e6840112d6c8d204008de82c8057ed8d220a010118a1003cf7d0e30100238e0b6010a320714280105648400d656235904008e882e803ac24b4e8a00412b20c02e8752b0c10023c00c000f3015f30280102d683009f12d07404008fc832802ced07978a0040cf20c01633ffd104002039c84008f035f9c2004014a42002ea3b3570402008a21001db7b5e402004780180007fbee9e0100803c00c000ee0234a080100a0c3
def far := wideRows 51 19 0x1c0e07030180c050281408040200c0603010080401
theorem valid : Taxed roseEnd3 103 42 :=
  speedTax.sound (M:=home) (N:=far) (by decide +kernel)
end PassroseEnd3
def pickroseEnd3 : Third :=
  ⟨roseEnd3,103,42,PassroseEnd3.valid,by decide +kernel⟩
def roseEnd2 : Trial := ⟨276,30,12,153,[2, 0, 0]⟩
namespace PassroseEnd2
def home := wideRows 104 39 0x11c3ae032238071bac4e087f7532431c038d7a27040f9b275b8e01c68f1341f0479b118700c33089a0eca62fd34380618cc4d070b7354f81c030c0a260359f3cb8c0c0185d7130197a4705cc600c2d48980c16ea41f0300515ec4b05ba94ce0518028a9a2582b5f9d3410c01451f12c147e511c0c600a278894091e0bc0ba3805130c4a044a87bb861c02892a2502041d6ce70e01446712411d5b64530700a183c920858e5449838050b9a4903e61115581c02858b2401d12475be0e0142a49200d84658378700a141c9006450199ea3005098a4702e67c7d171802048323815684444c8c01022091c09d87e760860080ffc8c03d40751c0300418b04f011a05f05c280283bd4300dfd701290c01061813803f6bc2e0c80080ded0c032ed36818280418604e00e5799826200203394280ac390c758c010618138033a65291080080bdd0a026c400d7e300118104d00b761a54d180202b542808ad55caa0a004604134028d4cf62c600809cd0801edfec3d8280118604e007b9564341802030e42006d03cc940800461813801ff6eb890500807bd08017d51e69a20011900500070dbbc95140201ad418052624bf78200467c14c014fed6c04500207e90601186dbf0c08011b30570048e37ac71400819e41803a6b78780200473017001253415005002039d0400bcec75a808011f9065003dd369d7140200a541001464a5258801004510800737306e4100208c01c00149438ce080400a083
def far := wideRows 52 18 0xe07030180c050281408040200c0603010080401
theorem valid : Taxed roseEnd2 104 41 :=
  speedTax.sound (M:=home) (N:=far) (by decide +kernel)
end PassroseEnd2
def pickroseEnd2 : Third :=
  ⟨roseEnd2,104,41,PassroseEnd2.valid,by decide +kernel⟩
def roseEnd6 : Trial := ⟨333,29,10,41,[2, 0, 0]⟩
namespace PassroseEnd6
def home := wideRows 105 41 0x2ee968e978601029c49e167f6831323008145e4e0ac78eabcd180389ed270528f764b38c01c4d5938277b647ab0600e25a49a12dca45b803006124e4d09005e4a31180308e526844a80ca830a01845193020b0ffe098500c2184980f8c3a42222806103e4c07629c7ac4140287dd258380e093528a0143cd92c1a8e37d168500a1d64960c900ab0a828050e2e4a05962b4a1e180286d52502a208527e8a01434992813d22f2414500a194492094f3b47dc28050c1e49045d468e7c140285cd24820ac31bad0a0102c59200f416e2a4c5008152490071b892a1628040a0e48034dbe6386140204c5238188226e4a8a01024191c0b554a536c500811048e0539c13a3e280407fe460266e649a5140203bd230119ac79458a0101bd9180808aeb45440080ce48a03669ff7b6280405ee4501893071d5100202b5228095c7de1b020046a415402e7c56bf8600809cd080216b2b74808011ae056008cd12b441802030e42007661b87a020046cc15c024c03e564500807bd08019f65c05208011bd0590081bee869140201ad41805a044c1b0200473017001c709b1cc500205ad0601334295d408011e00600062a2a84f140081294180402a8eb20200480c19c012026abe450020509040089ef70ea2004014a42002cea54d50402008a21001c96730f820045c8128006aaa3f1c100803200a000cbabf00080100a0c3
def far := wideRows 52 19 0x1c0e07030180c050281408040200c0603010080401
theorem valid : Taxed roseEnd6 105 43 :=
  speedTax.sound (M:=home) (N:=far) (by decide +kernel)
end PassroseEnd6
def pickroseEnd6 : Third :=
  ⟨roseEnd6,105,43,PassroseEnd6.valid,by decide +kernel⟩
def roseEnd0 : Trial := ⟨471,31,10,78,[3, 0, 0]⟩
namespace PassroseEnd0
def home := wideRows 103 41 0xc0393758814030a712785c53ee7ff8a0185179382c4f424094500c27b49c153f1feb8a200513564e0a2dc00aa8100289692684df324f38080144939342546050778100a23949a11ce3282f4080511464c087f2f9f900402886126040ce386aa0201440f9301edb878cc0100a1f74960ead04300808050f364b06f8a9374f0402075925834eac2b038201038b9281782994c2810081b54940b1d57375e08040d264a053f22de4e0402065124827905a88602010307924129d8dcb90100817349208be51ebec08040b1648041958a73a040205492401eaf729a3020102839200e5392a00c100813148e06ac6a264408040906470319d79d360402044123816fe160be020101ff9180a9fad09a810080ef48c04e487f69a080406f64601e77abc9e04008f78318086fa1b8a0e01023f21406772a1a6810023d40c4023c00d4f4300405ee850177f1540704008f50310080c78ce80c01015aa14054eb42f9010023de0c601d04df21a300404e6840130e8efe604008fa0320067e664ab0a010118a10043e367ecc10033fc0cc01732c5d9e280103de8400a31d9347140081ad2180466d77e5080040b590c01df1db4f8400204a48600c77e8038200101ce420050997783040200a521001a5b9b5a020100451080095e5037810080500100013d6bc9c080100f084
def far := wideRows 51 19 0x1c0e07030180c050281408040200c0603010080401
theorem valid : Taxed roseEnd0 103 43 :=
  speedTax.sound (M:=home) (N:=far) (by decide +kernel)
end PassroseEnd0
def pickroseEnd0 : Third :=
  ⟨roseEnd0,103,43,PassroseEnd0.valid,by decide +kernel⟩
def roseEnd10 : Trial := ⟨591,28,10,34,[3, 0, 0]⟩
namespace PassroseEnd10
def home := wideRows 106 41 0x3305469f84100a29c49e1886cc8dac0805145e4e0bc7f5ab78040289ed2705a781beef020144d59382b624c9aa4100a25a49a14c94f942a0805124e4d09f344426f040288e52684c2358cef8201445193024607a0e041008218498115cc0a74a0804103e4c084731f72e040207dd2583f14a34f7820103cd92c1e0220afbc10081d64960e421a6ae808040e2e4a0654c984f6040206d52502ff84d0ab8201034992816af09835810081944920ab5e350f808040c1e49050c949215040205cd24826053ab5a020102c592011dc94dc401008152490086010c34008040a0e4803eb49d65d040204c52381d470a41d0201024191c0da313f168100811048e0655d34e50080407fe4602ef4247b3040083bd23015ae000cb020041bd91809f947d87410020ce48a043cfb07a0080105ee4501ee338f5a040082b52280dfdba9180200413991003acf8be88400208c48801a07f1f1e200103de4400b69d61c7100081ad21804f1e0005880040b590c021befc110100204a48600e17338ea080101ce42005b4cddbc040200a521001de935ae0201004510800aa4d034810020c80280024524908080400f084
def far := wideRows 53 19 0x1c0e07030180c050281408040200c0603010080401
theorem valid : Taxed roseEnd10 106 43 :=
  speedTax.sound (M:=home) (N:=far) (by decide +kernel)
end PassroseEnd10
def pickroseEnd10 : Third :=
  ⟨roseEnd10,106,43,PassroseEnd10.valid,by decide +kernel⟩
def roseEnd9 : Trial := ⟨609,24,11,44,[3, 0, 0]⟩
namespace PassroseEnd9
def home := wideRows 110 40 0x1977f2d3d60805145e4e0c3b643aeb040289ed2705deb7145b020144d59382d0869d830100a25a49a1592d8406e0805124e4d0a5365d94a040288e52684f00500d58201445193025bd6a8378100a2184981202b2baf20804103e4c0896077428040207dd258416b2d6ce820103cd92c1f1dd14da010081d64960ec866470408040e2e4a06906d7d96040206d525031ba7aba30201034992817831b9a6c10081944920b19a3932608040c1e49053b6ccc35040205cd24827649e913820102c5920128106f818100815249008ace0acb608040a0e48040f182820040204c52381e518336b8201024191c0e1ebb2920100811048e068f0ed40a080407fe460309ac9717040203bd230167075a17020041bd9180a527033e810020ce48a0462d03668080105ee4501300735d2100202b52280887897738801013991003cdd46d90400208c48801aefa8d40200103de4400bcf08d69100081ad218051d90a4c880040b590c022e840fe4100204a48600e9307764080101ce42005e6ddbe7040200a521001eef665b0201004510800b02214f410020fa0320029666366080400f084
def far := wideRows 55 19 0x1c0e07030180c050281408040200c0603010080401
theorem valid : Taxed roseEnd9 110 42 :=
  speedTax.sound (M:=home) (N:=far) (by decide +kernel)
end PassroseEnd9
def pickroseEnd9 : Third :=
  ⟨roseEnd9,110,42,PassroseEnd9.valid,by decide +kernel⟩
def roseEnd8 : Trial := ⟨456,38,11,127,[3, 0, 0]⟩
namespace PassroseEnd8
def home := wideRows 96 40 0x158b7e87c62005145e4e0a57fb0e4a100289ed2704f6345ad5080144d5938260c31e3cc100a25a49a1237d4b9720805124e4d08b70626c6040288e526842a31ac87820144519301fd014b03810082184980f2bdd10a80804103e4c073a21ff50040207dd25837050e18f820103cd92c1a25be755c10081d64960c6919c94c08040e2e4a058371b7b8040206d525029b98c3450201034992813b4b7078c1008194492094acbdbfe08040c1e49045fd8e036040205cd24820e425581020102c59200f6d9a1ea410081524900738f57a9408040a0e48035fbc853c040204c523819292f6438201024191c0bb2bec9e8100811048e056ca248b0080407fe460281fff644040083bd2300a9acfa680c0101bd91804d1a1eb1850080ce48a022e1ce1b6280405ee4500fb41c13d140202b52280707b0a510a010139910032071fc44500208c48801614650e6200103de44009a74f416100081ad218042bc9540880040b590c01c64c9f00400204a48600bd44127a080101ce42004c803e26040080a521001d81422f8201003190800ffafd034100232a0a200414daa6e080400f084
def far := wideRows 48 19 0x1c0e07030180c050281408040200c0603010080401
theorem valid : Taxed roseEnd8 96 42 :=
  speedTax.sound (M:=home) (N:=far) (by decide +kernel)
end PassroseEnd8
def pickroseEnd8 : Third :=
  ⟨roseEnd8,96,42,PassroseEnd8.valid,by decide +kernel⟩
end Pine71.Tests
end
end UnitRoseBills0

section UnitRoseBills1
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Tests
open Layers Raw Census Finset Biv Tests
def roseEnd20 : Trial := ⟨225,32,11,86,[2, 0, 0]⟩
namespace PassroseEnd20
def home := wideRows 102 40 0x11e0197f4e40081c644e088dfaa2931c038dd62704d26817cc8e0284d593824d85d61a4701225a49a1193b3d2f23809124e4d08601cd91c1c0408e52683fc727ca98e0204519301e50dbd3a0700e2184980e642e982a3807103e4c06d28a50791c0387dd25833aca10340e0183cd92c186ce28538700c1d64960b86f6f22838060e2e4a05216ee9e3200306d525026960117490018349928121a77769c800c194492087a1531aa40050c1e4903f6086953200285cd2481d8cc74af900142c59200dbef4919c800a1524900660eafd9440050a0e4802f3c198b8200284c523815cd0159f9001024191c0a083b7978800811048e049a142dea400407fe46021a8cbb1f200203bd2300d00a68f00e0105c8128039e5317ac90080ded0c02f2f1be70380417204a00d0f41bfc2402033942809f52ef860e0187bc18c04e03402a070082da09201737a388a380405eec5011de521c618030f7831808c1353940c0105b41240297a8e26470080ad58a01fe17d99a30051f406400fbbd89a318008b6824803e7945080e0101b53100388253b2c500b3f20ca01c13e0f74300116d049006e2e481d1802030e620063644a270a0045b412401c693ac04600807bd08015a617976280117204a00634fac7d140201ad41804a91f71f080045f013001598eb11c500205ad0600fcfddd86080118b04f004a73b837140081294180348c51108200469015000fe4637b85002039d0400a982e98208011cc05c002d550883140080e64100158ecbd90801003190800674936d810021d605e0022d23d84080400a083
def far := wideRows 51 19 0xa0027a470201026291c04aa6bf1381008120c8e022bccf5760804088247030180c050281408040200c0603010080401
theorem valid : Taxed roseEnd20 102 42 :=
  speedTax.sound (M:=home) (N:=far) (by decide +kernel)
end PassroseEnd20
def pickroseEnd20 : Third :=
  ⟨roseEnd20,102,42,PassroseEnd20.valid,by decide +kernel⟩
def roseEnd1 : Trial := ⟨261,21,12,75,[2, 0, 0]⟩
namespace PassroseEnd1
def home := wideRows 113 39 0x993b269ab28048dd6270493fa8152120246bd13822fa6dada8901034789a10af535896480819844d07f323afb124038c662683c8869fd29001c6051301cc5a80b6c800e2eb8980da87af292400616a44c06798af81420030af6258310aad2679001854d12c172e81bf90800c28f8960af0dc1bf0400613c44a04de5dc2e028030986250249e71b5394014495128112eb91770a00a233892080bff2d1c500510e44903c2c368f4240288162481c0fd437e120143dd1200d0e94c264900a1d7890060f86087e48050e044802ce52e2bb240206a623818707f0471201424191c0b404e4c98900a11048e0529dcf090480507fe46025c99e028200203bd230113868dfc900101bd91806a127b484700832a0a2018a6668de400408fc850166477bfb1c0311083680aeb5d8988e01065414402c4dac580800810898a02836503b4300622106d0139f9d36918020c8028005c9069990e01015ab14047ce02e8c500a44c0dc02346cd81e300119005000a48afde81802027362007f6234728a0168c01c003f559f25c60023200a0012284899e30040462c400e03fcc2014008ca82880401e2f9a0c0100f7a10030e36eb94400233e0a600bf86886c280404ac8300a88c7ee410008d482a80310e38668a0100b5a0c023c5277a0100237a0b200a9ee68da28040252830076f8574304008ed82f80245ebe020a010073a0801800c210c10024100d00067c476f4280101cc8200296ff41a1002008a21001a46d0c402004550110005a816d70100803200a000b451768080100a0c3
def far := wideRows 56 18 0x5391383201008120c8e07030180c050281408040200c0603010080401
theorem valid : Taxed roseEnd1 113 41 :=
  speedTax.sound (M:=home) (N:=far) (by decide +kernel)
end PassroseEnd1
def pickroseEnd1 : Third :=
  ⟨roseEnd1,113,41,PassroseEnd1.valid,by decide +kernel⟩
def roseEnd12 : Trial := ⟨212,27,13,112,[2, 0, 0]⟩
namespace PassroseEnd12
def home := wideRows 107 38 0x443d589718e0206bd1382092d2dfb8701034789a0f87fb0dee380719844d076589b1f91c038c66268384aea77d8e01c6051301abdf15764700c2eb8980cafd53b3e380616a44c0602abd9691c030af62582d7e1ca5a8e01854d12c157cd4bbcc700c28f8960a2207ac92380513c44a0482c332d92002898625021e55ca13900144951280fe381c048800a233892076ec81662400510e44903783856d52002881624819daf719f900143dd1200c03633bcc800a1d789006907077ee40050a0e480308b58d33200284c5238165f84c459001424191c0a479dc09c800a11048e04b52dd3b0400407fe460225fa60c7200203bd2300d40fe0a28e01064014003cbb1dd04b00a0ded0c030007afdc380418b04f00d87d1eb6240203394280a1ee03e31001c8201a004f560a8d0700831609e0148e488a848040844c50121eea2091c03104034008e22fd4c0e01061813802ac452e7880080ad58a02041cbaae300620806800fd2e239218020c3027004bb99cdc8e010139b100390a8f618500a41a0d201c2c8105e300418104d0083fc19f218020231620064169cd20c00460413401cc9191e4600807bd08015bfb280a280118604e00644e244e140201ad41804abe168888004640140015bd562a0500205ad0600fd07b270080119f053004aad45b814008129418034745f46020046e016000fe118ff45002039d0400a8ef4e8808011db05f0034e30ee9140080a541001579b77a0a01003190800b860bbd410022580780026492426080400a083
def far := wideRows 53 18 0x4b4acfba81008120c8e022fd8db86080408824701036f5b27040203ff230180c050281408040200c0603010080401
theorem valid : Taxed roseEnd12 107 40 :=
  speedTax.sound (M:=home) (N:=far) (by decide +kernel)
end PassroseEnd12
def pickroseEnd12 : Third :=
  ⟨roseEnd12,107,40,PassroseEnd12.valid,by decide +kernel⟩
def roseEnd13 : Trial := ⟨212,24,14,132,[2, 0, 0]⟩
namespace PassroseEnd13
def home := wideRows 110 37 0x10bbb26fbe38081a3c4d07fa24f5801c040cc22683cc64afd80e01c6331341ce72a0e5c700e3028980dba58a1e03807175c4c0682f2976a1c030b522603159081c68e01857b12c1756ec6c28700c2a68960b058870b23806147c4b05323f85741c0309e2250250308482100184c31281160de29f8800a24a8940824dd60ac4005119c4903cf08be31200288722481c703d2981001440b1240d3db3d85c800a1ee890062673a10040050ebc4802d96ece6c2002870224015105f5ad1001035311c0b70f3ac58800a120c8e054132162640050882470267c595c6200283ff2300ee3a16ee9001062c13c0427b6088c700a0ef50c0361f43202400419a05200f7c453042c02837b4300c3e9260c8e0106541440372f59178900a0ce50a0294b616f64008a2106d0148313a57200390b83580a1ee03e310010654144031655eee890080bde0a024f245c76380621206a01200c549b1c020c802800572205751001015ab14041ba52034600c42e0d602041cbaae3004190050009a2fbc041c0202736200742785d70c01485c1ac0390a8f618600831609e010c9d23ce30040462c400cbadfbb91402d10836806541d3fd8c00464014001908986c460080ac9880161d76ff028011900500065e9df8d140201ad41804bf422038800466814801610ea858500805ad060100faa0e620011a9055004bb7209f140081294180353ec61682004708168010146a0fc5002039d0400ab67da2c08011ea062002d9d4cf3140080e64100127ab8e50a00404510800baf9e870100226207a00269bf936080400a083
def far := wideRows 55 17 0x23e92c14a0804088247010a1aa99b040203ff230180c050281408040200c0603010080401
theorem valid : Taxed roseEnd13 110 39 :=
  speedTax.sound (M:=home) (N:=far) (by decide +kernel)
end PassroseEnd13
def pickroseEnd13 : Third :=
  ⟨roseEnd13,110,39,PassroseEnd13.valid,by decide +kernel⟩
def roseEnd19 : Trial := ⟨220,30,13,146,[2, 0, 0]⟩
namespace PassroseEnd19
def home := wideRows 104 38 0x85205b7f51c038d7a2703f90b938d0e01c68f1341e51481fa8700e33089a0e71751c2a380718cc4d06df54cf9f1c030c0a2603441261408e0185d71301d3d2dc1247010207c980bc0e9c5c8380615ec4b058ffc408418030a9a2582a0e3d39d0c01451f12c13d768dd78600a27889408d4ed212e3805130c4a042662736e1c02892a2501f242e5170e0144671240e938b0534700a21c89206cef65be03805102c4903bdb925ea2002858b2401bd4ddc98100142a49200ce88d9c14800a141c9005f89fe17a4005098a4702c12033ab2002848323814448ff6d1001022091c094a8780e870080ffc8c03999c92e8380418604e01093e78c2280283bd4300d1b89ffc8e010618138032e86002ca00813690c02f87665e8380418104d00d62c645c240203394280a06dbaec8e01c7f819804f1ef576c700830209a0145c8e3e640040844c5011fa1c56118030ff033008de9fd1f8e0105f013002a6a0ce3870080ad58a0200bced4e30051fe06600fd160f2218020be026004b3589bf0e010139b10038c022d48500b4060ce01c3328cb0300117704b00834487f118020231620063b9925e8a0045f013001cebc1898600807bd08015b39dbea280118104d0064e8c001140201ad41804aafc1a88800462c13c0129341024500207e90600fd2dbd02080119a052004b554005140081294180348c647d820046cc15c00d9b20f38500205090400a9687c4408011d605e00358074d6140080a54100158a917188010031908006726fef010022300700025a6da54080400a083
def far := wideRows 52 18 0x4b23f3f1c1008120c8e022f213b180804088247030180c050281408040200c0603010080401
theorem valid : Taxed roseEnd19 104 40 :=
  speedTax.sound (M:=home) (N:=far) (by decide +kernel)
end PassroseEnd19
def pickroseEnd19 : Third :=
  ⟨roseEnd19,104,40,PassroseEnd19.valid,by decide +kernel⟩
def roseEnd22 : Trial := ⟨236,22,13,90,[2, 0, 0]⟩
namespace PassroseEnd22
def home := wideRows 112 38 0x23fe8dd208801035e89c112ee095c838081a3c4d08319eec2a1c038cc22683e719b09c8e01c6331341db4c6556c700e3028980e1d3aa75c3807175c4c06b27a441f1c030b5226032c65f3eb0e01857b12c18065653f8700c2a68960b59b4e38e3806147c4b055a9d6e751c0309e225026209cf6f100184c312811e981d5b0800a24a894086631c5e84005119c4903ee3eddee200288722481d5ea00609001440b1240daf65ea30800a1ee890065c9ff99c40050ebc4802f337a5462002870224015d47f1a11001035311c0bdeba2e14800a120c8e05753aa6cc400508824702806408f81c0283ff2301247e7d290e0101de918070e30c54070083480a801b6c6d59c500409b486019942669018020cf82980736d01c21201419ca140565476180700f4560de02ae44a61a400419f05300cef336b6240202f762809ac0b3700c0188981b804c6cf04e4600833e0a60138fba2724004078cc50113d14f721402d15837808916c5f80c01066814802886f154c700809cd8801e85deaf8300119a052008eb1f7f21802023142006b41c6a50a00466814801f26ef1b8600807bd08017566f3c2200119f053006c9ad57f140201ad4180504ed43f880046b81580141b58c18500207e906011035e2be08011bd05900515fcc57140081294180387ec0138200475817801147a84b85002039d0400b62057c0080120306700313ed510140080e641001728d57288010031908006ee7621810021e006000240b7712080400a083
def far := wideRows 56 18 0x50efad00c1008120c8e025a15eb760804088247030180c050281408040200c0603010080401
theorem valid : Taxed roseEnd22 112 40 :=
  speedTax.sound (M:=home) (N:=far) (by decide +kernel)
end PassroseEnd22
def pickroseEnd22 : Third :=
  ⟨roseEnd22,112,40,PassroseEnd22.valid,by decide +kernel⟩
def roseEnd16 : Trial := ⟨217,25,14,136,[2, 0, 0]⟩
namespace PassroseEnd16
def home := wideRows 109 37 0x427708d608e02068f1341fb0952ee0700e33089a0f1775b3ba380718cc4d072da5cf5d1c038c0a260368f50c070e0185d713019e22dfad8600c2d48980c431b53ba300615ec4b05ccf417f218030a9a2582bd610d678c01851f12c14abeb4938600a2788940933afe6fe3806130c4a045256af661c02892a250206976a6f0e0144671240f298a5f6c700a21c8920713e7aed83805102c49034be40fa41c0287ba2401881a24428e0143af1200b5b940528700a1c089006307dfedc3805098a4702da46f6921c02848323814f8c85d78e01422091c099ac7864870080ffc8c03b7bba18a380419f0530116322806280283bd4300d857544f8e01067c14c03edd43534b00a0ded0c030f9211e6300419a05200e018496a240283394280a535e1960e01e8701b00520fffbc880083340a40154538ca448040844c50127d3aecb180350e0360092f882460e01065414402c405365880080ad58a020ea574063006a1c06c0105b2e5df18020ca828804e526f230e010139b1003a35dd614500b4380d801cee89f66300419005000887f175e180202316200662629408a00464014001dc1b8bf0600807bd0801632df146280119505100679d99ad140201ad41804c4bcb830800467c14c0166fa2880500805ad06010250715e08011ae056004cfc3f4f140081294180358e10788200471c16c01058fe3605002039d0400ac7e38b008011ef063002e5cfd92140080e6410015edb8608801003190800bc493ef0100227607e0027b4df5e080400a083
def far := wideRows 54 17 0x23b6f785c08040882470108ce1d15040203ff230180c050281408040200c0603010080401
theorem valid : Taxed roseEnd16 109 39 :=
  speedTax.sound (M:=home) (N:=far) (by decide +kernel)
end PassroseEnd16
def pickroseEnd16 : Third :=
  ⟨roseEnd16,109,39,PassroseEnd16.valid,by decide +kernel⟩
def roseEnd26 : Trial := ⟨305,30,11,103,[2, 0, 0]⟩
namespace PassroseEnd26
def home := wideRows 104 40 0xb0b0fb9a918048a2f27054a3000410c0204f69382880bb0bb0601026ac9c135d01a87c300812d24d093f5adf8a1803892726846960b2410c01c47293421a2e2cf78600e228c98100289d664300610c24c079c69f0171803081f26039d15b5460c0183ee92c1b6a32f9b8600c1e6c960cfb2207c830050eb24b06233afe8c140287172502badcee428c01436a9281492ccf934600a1a4c9409ac7cbf5630050ca249048a5c94091802860f2482208751ea8c0142e69240fe952e0c4600a162c90076c5c867230050a9248037499e4361802050724019acaa39b0a01026291c0be473fd285008120c8e057e58b58828040882470287bd30bd140203ff23012963d39c0a0101de91807367f44d450023340a4021cc0a53e400406f68601a4ccb41714008cd029007a613cb91001019ca140590309bb050023340a401b9150af2380405ee85014127a11414008ca8288062040e400c01015aa1404804fdb70400232a0a2015d81df80300404e6840100bdb6cc10008cd029004dfd54d50c010118a10038c37f894100233e0a601141a76bc280403de8400c6ea1d5604008d482a8033aaa5a80a00412b20c02b0cd033410023700b000b539260a280103f4830092c61ecf04008e602e00274b12f08a0040cf20c01e9ea850810023d40c40086b47f1428010284820041d2e112100200a521001568e3ad820100451080079541ce0100208c01c0015a1e2d0080400a083
def far := wideRows 52 19 0x1c0e07030180c050281408040200c0603010080401
theorem valid : Taxed roseEnd26 104 42 :=
  speedTax.sound (M:=home) (N:=far) (by decide +kernel)
end PassroseEnd26
def pickroseEnd26 : Third :=
  ⟨roseEnd26,104,42,PassroseEnd26.valid,by decide +kernel⟩
def roseEnd23 : Trial := ⟨236,20,14,117,[2, 0, 0]⟩
namespace PassroseEnd23
def home := wideRows 114 37 0x117b0dd7d238081a3c4d0855b8401d1c040cc22683f82eca5c8e01c6331341e35eb4000700e3028980e5a2770fc3807175c4c06cf2bf20a1c030b52260339e37d1a0e01857b12c186ba09038700c2a68960b8925265e3806147c4b0570c935c51c0309e225026bead6dc900184c3128123306f9ac700c24a89408884daafc3805119c4903fe06e9451c0288722481dd31ca380e01440b1240de4f81b10700a1ee89006752de54e38050ebc4802fe6e76d51c0287022401626201b58e01035311c0a3658e568700819288e0588e535743805088247028937dded1c0283ff2301286f97218e0101de9180725f1a714700835c0ac01bf056c1c500409b486019e80609818020d482a80758f76fb1201419ca140576bce748700f46a0e202b7019e2638041a905500d2ab7f18240202f762809ca65bd08c01a8d41c404dd9d620070083520aa013e6fa1364004078cc50117170a8c1402d1a838808aba3c5f0c0106901500293766520700809cd8801edf6b44030041a4054009108d0451802023142006c71434e0a00469015001fa49e4dc600807bd08017960fffa28011a9055006e3aee1d140201ad41805121ccf9880046cc15c017df02a7c500805ad060112e7c9f608011c705b00526cd90b140081294180390947d2020047801800117bbf70c5002039d0400b7d271e6080120d0690031c1bf60140080e64100175fa99708010031908006fe78d44100221206a0025e9bb84080400a083
def far := wideRows 57 17 0x2618302560804088247030180c050281408040200c0603010080401
theorem valid : Taxed roseEnd23 114 39 :=
  speedTax.sound (M:=home) (N:=far) (by decide +kernel)
end PassroseEnd23
def pickroseEnd23 : Third :=
  ⟨roseEnd23,114,39,PassroseEnd23.valid,by decide +kernel⟩
def roseEnd24 : Trial := ⟨250,20,13,79,[2, 0, 0]⟩
namespace PassroseEnd24
def home := wideRows 114 38 0x24cc87f408701035e89c1191a2ce5e38081a3c4d0860f03b4e1c038cc22683fdc136bc0e01c6331341e622f4bc4700e3028980e70203ece3806175c4c06da12e1ab1c030b5226033f4bbff20e01857b12c189684cc00700c2a68960b9e6602cc3806147c4b057b4fb89d180289e2250270873e248e0184c31281257898d58700a24a894089a5ba4c23805119c490406f292c11c0288722481e199063a8e01440b1240e07b4d8ac700a1ee890068649040c38050ebc480306d7c6851c0287022401668311630e01035311c0c307e59b4700a120c8e059b8d4a2638050882470292509cb41c0283ff23012cdb9a7e8e0101de918088fc8b05060080dec8c034b05eec830041ae05600f0a22a39240283394280b1e32a300e0106b815802dc1e6668900810890a027e3de7ec30041a905500bed8dfdd1c0202b542808e4ec3038c0106a415402a4e7e56c700809cd0801f85d3f7028011a9055007e6679601802030e42006edd4f8c8a0046a41540208cb8dc8600807bd0801824a1dc620011b30570060f647ae140202564180532604c4080046f4164018c49d42c500805ad06011a0f452a08011d105d00488cf0601400819e41803a94ab8e020047a8188012255da045008039d0400bcf6d3ca080121706b0033a148e2140080e6410014626aee88010045108007326b09c10021b805800237bbfe8080400a083
def far := wideRows 57 18 0x5372705581008120c8e026d0709040804088247030180c050281408040200c0603010080401
theorem valid : Taxed roseEnd24 114 40 :=
  speedTax.sound (M:=home) (N:=far) (by decide +kernel)
end PassroseEnd24
def pickroseEnd24 : Third :=
  ⟨roseEnd24,114,40,PassroseEnd24.valid,by decide +kernel⟩
def roseEnd5 : Trial := ⟨418,27,12,100,[2, 0, 0]⟩
namespace PassroseEnd5
def home := wideRows 107 39 0x5a3d831b18a0184f69382b3be08560500c26ac9c14b1abc424280612d24d09e54dad9c140309272684ba31a9e5080184729342418699d24400a228c981134ec6fe8200510c24c083179cc651002881f2603e593ed4e080143ee92c1d9e0afe64400a1e6c960e0d18eb9220050eb24b06a8468a14100287172502f57a82768801436a92816597f352c400a1a4c940a88c827fc20050ca24904f501a2fe1002060f2482541bcaf4080102e69241178110d9c4008162c90082cca46f820040a924803d156b247100205072401c76a27738801026291c0d3b6058d44008120c8e0622b571f4200408824702d6534d7c040203ff23014edb8e22020101de91808281cf8ac10024060ce02b92562c4400406f68601ddfb761404009018338085f6f1f91001023f21406552a8b9410023fc0cc023614d9f6380405ee85016f55543104008ff033007f0e296a0c01015aa14052c6a094810023fc0cc01c5af9890300404e684012884c3860400901833806536e7fd0c010118a10041dee9bdc10024100d00166561148280403de84009ecdb9f7140081ad2180445a774a880040b590c01cfa9d594400204a48600c0903d32200101ce42004da1b49c040080a521001de1f92082010031908008ffd58541002154044002830af98080400a083
def far := wideRows 53 18 0xe07030180c050281408040200c0603010080401
theorem valid : Taxed roseEnd5 107 41 :=
  speedTax.sound (M:=home) (N:=far) (by decide +kernel)
end PassroseEnd5
def pickroseEnd5 : Third :=
  ⟨roseEnd5,107,41,PassroseEnd5.valid,by decide +kernel⟩
def roseEnd7 : Trial := ⟨372,19,12,48,[2, 0, 0]⟩
namespace PassroseEnd7
def home := wideRows 115 39 0x50b354baa0c0186eb138269fe89118600c35e89c1277ed7c9428061a3c4d08d263efc514030cc2268435a28cdd8a018633134201a75bfe8500a3028980f48dfe9622805175c4c0744bf736114028b52260373c73d800a01457b12c1a337d5ce0500a2a68960c6968113c2805147c4b05df0e3bb3140289e225029c53cdf38a0144c312813af7cfbe8500a24a89409430df24e2805119c4904599f14ce14020872248267880bc60a0142e692412001f0918500a162c900867b8c36428050a924803ea8b21f7140205072401d2080a6b8a01026291c0d81981f245008120c8e063f0ca7f4200408824702e168a7ac100203ff23015301643a880101de91809b521386440080dec8c046e54ac1c200406724501e03a9f3e100202f72280b7ff6d57820047bc18c03bf1d2e7c60080ad50a029549a5d208011ef06300d5ad81df18020273420093963da5020047d019002f9912e50600808c508020af73f5408011f906500a83f4822140201ef420072ba0b99020048201a001f95880985002095906018de6eacc080121706b00821e4f381402016b418054e95fd1020048c01c001c3b75ce4500804a50600bdbd876c200401ce42004c435823100200a5210018d7695a02010045108008ceb818c10020aa022001a783ffc080400a083
def far := wideRows 57 18 0xe07030180c050281408040200c0603010080401
theorem valid : Taxed roseEnd7 115 41 :=
  speedTax.sound (M:=home) (N:=far) (by decide +kernel)
end PassroseEnd7
def pickroseEnd7 : Third :=
  ⟨roseEnd7,115,41,PassroseEnd7.valid,by decide +kernel⟩
def roseEnd4 : Trial := ⟨525,26,11,68,[3, 0, 0]⟩
namespace PassroseEnd4
def home := wideRows 108 40 0x187b7370f80806145e4e0bc05718ce040309ed2705a2c41332820144d59382b35424cbc100a25a49a14af67a5a20805124e4d09e4b51568040288e52684ba2ba0d682014451930241a73b948100a218498113710b52a0805103e4c08331b65d3040287dd2583e6abc30c820143cd92c1da8f6f61010081d64960e139d1c9a08040e2e4a0640b9080d040206d52502f5148f6c820103499281658ac761c10081944920a897b137808040c1e4904f5de247b040205cd248254c4e9c0820102c5920117ef2200c10081524900830e2453008040a0e4803d3a15434040204c52381c8a2be028201024191c0d455208f8100811048e0627875fae080407fe4602d8868373040203bd23014fc741e8820101bd9180576fbccac60080ce48a027913594a300405ee45011d157ee6140202b522807fa9ed2f8a010139910038ccd2fc4500808c48801913e3c10200103de4400af7ef953100081ad21804bdb4485880040b590c02049492e0400204a48600d74af2dc080101ce4200570d10c9040200a521001c7c3d6d0201004510800a2102ab010020e602e0024d0da10080400f084
def far := wideRows 54 19 0x1c0e07030180c050281408040200c0603010080401
theorem valid : Taxed roseEnd4 108 42 :=
  speedTax.sound (M:=home) (N:=far) (by decide +kernel)
end PassroseEnd4
def pickroseEnd4 : Third :=
  ⟨roseEnd4,108,42,PassroseEnd4.valid,by decide +kernel⟩
end Pine71.Tests
end
end UnitRoseBills1

section UnitRoseStart
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Tests
open Layers Raw Census Finset Biv Tests
def start6_17_214000 : Trial := ⟨624,17,6,2,[27, 24, 22, 18, 13, 8]⟩
namespace Passstart6_17_214000
def home := wideRows 117 45 0x27c20b944209f523f0730da694e8bf44048ffe4806af03bbfaa60247d1140337fa4091cf0103d189e18c851120468081dd44f0beac970dc30038e8e2785b9e779639601c7191382bfcf062bca00e37589c151a27739848061af44e0a1d58768a24030d1e2684d80659f8900186611342514ca59f8800c31989a11b997f8bc400518144c0876da76fc1c028bae260409afa1e28e0145a91301ec96d1044700a2bd8960ea79de83c380515344b06f7ba60f518028a3e25834f0e8e920c0144f11281782811774700a2618940b2066d81e380512544a054224ed9a1c0288ce24827b3940b08e01043912412b4648f38600820589208cc2a049c30040f744804dea84b1a180285492402482e1e790c0142839201112eff448600813148e07f77c262c280409064703b557719c140204412381b8bda7058a0101ff9180cc06bd84c50080ef48c05e24b46e0280406f64602b4884e821402033922812632f1760a01017b914085ebb93e050080ad48a03ca008534200404e64401b43d5936100202312200a5160c8508010159110048efba18840020aa022008110d55a080404108300fe996855100083c00c0025182039020100b5a24036a5f5ff010020dc02c0067c746da080404108e00b79316120400861813801d3f94630201416824c02557fa58c1002280080007aba809e080506e0970073cce5e2040084880e800fe2495a020101e0264014a6b7d64100218604e0034aabfe4080508709c
def far := wideRows 58 21 0x80401c0e07030180c050281408040200c0603010080401
theorem valid : Taxed start6_17_214000 117 47 :=
  speedTax.sound (M:=home) (N:=far) (by decide +kernel)
end Passstart6_17_214000
theorem launchstart6_17_214000 : Contact.JointSeed 17 6 214000000000000000 117 47 :=
  Contact.bridged (j:=4101453) (Contact.bandOf [
  ⟨2709893,69000,30567,213900,59291,554,126,3,1000000,22345480864504436,896345184142984052959824,213947068839,⟨7123456,9638208,12523307,15933479,19432256,22933048,26433321,29933889,33435672⟩⟩,
  ⟨2941820,69000,30567,213900,59510,524,133,3,1000000,21703622231371076,944117509641090239417984,213947068839,⟨7123456,9638208,12547417,16043754,19542415,23043135,26543358,30043891,33545647⟩⟩,
  ⟨3173746,69000,30567,213900,59976,512,137,3,1000000,21420419333881060,980196464406953547087200,213947068839,⟨7123456,9638208,12595231,16091480,19590092,23090780,26590983,30091500,33593246⟩⟩,
  ⟨3405673,69000,30567,213900,60411,500,141,3,1000000,21170443067986528,1016521475356182971123296,213947068839,⟨7123456,9638208,12645338,16141496,19640056,23140713,26640893,30141395,33643128⟩⟩,
  ⟨3637599,69000,30567,213900,60753,485,145,3,1000000,21083457960777728,1054106234135747799220928,213947068839,⟨7123456,9638208,12711454,16207494,19705988,23206602,26706754,30207235,33708952⟩⟩,
  ⟨3695581,69000,30567,213900,70567,945,120,3,1000000,0,903912177392122472000000,213947068839,⟨7123456,9638208,12523307,15620636,18844026,22146128,25638028,29138868,32640854⟩⟩,
  ⟨3753563,69000,30567,213900,70278,917,120,3,1000000,0,913269508343597035000000,213947068839,⟨7123456,9638208,12523307,15620636,18844026,22171801,25672437,29173265,32675242⟩⟩,
  ⟨3811545,69000,30567,213900,70619,919,120,3,1000000,0,922659754248084101000000,213947068839,⟨7123456,9638208,12523307,15620636,18844026,22169273,25669910,29170738,32672716⟩⟩,
  ⟨3869526,69000,30567,213900,70984,922,120,3,1000000,0,932193157074561139000000,213947068839,⟨7123456,9638208,12523307,15620636,18844026,22165500,25666140,29166969,32668948⟩⟩,
  ⟨3985489,69000,30567,213900,71042,898,120,3,1000000,0,950999109673764098000000,213947068839,⟨7123456,9638208,12523307,15620636,18844026,22196385,25697009,29197827,32699797⟩⟩,
  ⟨4101452,69000,30567,213900,71766,904,120,3,1000000,0,970144904153850787000000,213947068839,⟨7123456,9638208,12523307,15620636,18844026,22188510,25689138,29189959,32691931⟩⟩] (by decide +kernel)) (by decide +kernel)
end Pine71.Tests
end
end UnitRoseStart
