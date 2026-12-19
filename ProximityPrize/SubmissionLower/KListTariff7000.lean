import ProximityPrize.SubmissionLower.KListCompanion7000

set_option linter.constructorNameAsVariable false
set_option maxRecDepth 24000
set_option Elab.async false

section Z7000KListTariff
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 24000

namespace Koala7000.ProfileList

open i4 Finset
open P5_8 (Jn Gq donorCaps tariffShape tW)
open P5_8_6 (dNb cofactor_zero cofactor_index emptySum extendSum capRow)
open scoped BigOperators

private theorem excluded {b j n v : ℕ}
    (h : Gq ⟨b, j, 0⟩ = ∑ i ∈ range n, capRow b j i)
    (hs : (∑ i ∈ range n, capRow b j i) = v)
    (hv : 48088 * v < donorMargin) : (gap A + 2) * Gq ⟨b, j, 0⟩ < donorMargin := by
  rw [h, hs]
  exact hv

private theorem cutoff_0 : (gap A + 2) * Gq ⟨53, 0, 0⟩ < donorMargin := by
  refine excluded (n := 117) (v := 251051796111) (cofactor_zero 53) ?_ (by decide)
  decide +kernel
private theorem cutoff_1 : (gap A + 2) * Gq ⟨51, 1, 0⟩ < donorMargin := by
  refine excluded (n := 122) (v := 254038866648) (cofactor_index 51 1 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_2 : (gap A + 2) * Gq ⟨50, 2, 0⟩ < donorMargin := by
  refine excluded (n := 125) (v := 251764328820) (cofactor_index 50 2 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_3 : (gap A + 2) * Gq ⟨48, 3, 0⟩ < donorMargin := by
  refine excluded (n := 130) (v := 253825802472) (cofactor_index 48 3 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_4 : (gap A + 2) * Gq ⟨47, 4, 0⟩ < donorMargin := by
  refine excluded (n := 133) (v := 250511546575) (cofactor_index 47 4 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_5 : (gap A + 2) * Gq ⟨45, 5, 0⟩ < donorMargin := by
  refine excluded (n := 138) (v := 251227335519) (cofactor_index 45 5 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_6 : (gap A + 2) * Gq ⟨43, 6, 0⟩ < donorMargin := by
  refine excluded (n := 145) (v := 251022781590) (cofactor_index 43 6 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_7 : (gap A + 2) * Gq ⟨40, 7, 0⟩ < donorMargin := by
  refine excluded (n := 156) (v := 254065470705) (cofactor_index 40 7 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_8 : (gap A + 2) * Gq ⟨38, 8, 0⟩ < donorMargin := by
  refine excluded (n := 164) (v := 250994498884) (cofactor_index 38 8 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_9 : (gap A + 2) * Gq ⟨34, 9, 0⟩ < donorMargin := by
  refine excluded (n := 183) (v := 253538856628) (cofactor_index 34 9 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_10 : (gap A + 2) * Gq ⟨29, 10, 0⟩ < donorMargin := by
  refine excluded (n := 195) (v := 254867107950) (cofactor_index 29 10 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_11 : (gap A + 2) * Gq ⟨23, 11, 0⟩ < donorMargin := by
  refine excluded (n := 178) (v := 254128213910) (cofactor_index 23 11 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_12 : (gap A + 2) * Gq ⟨15, 12, 0⟩ < donorMargin := by
  refine excluded (n := 163) (v := 254329031052) (cofactor_index 15 12 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_13 : (gap A + 2) * Gq ⟨7, 13, 0⟩ < donorMargin := by
  refine excluded (n := 150) (v := 251433167675) (cofactor_index 7 13 (by decide)) ?_ (by decide)
  decide +kernel

private def cutoff : ℕ → ℕ
  | 0 => 53
  | 1 => 51
  | 2 => 50
  | 3 => 48
  | 4 => 47
  | 5 => 45
  | 6 => 43
  | 7 => 40
  | 8 => 38
  | 9 => 34
  | 10 => 29
  | 11 => 23
  | _ => 15

private theorem reject {a : Jn}
    (capacity : 0 < a.B → donorMargin ≤ (gap A + 2) * Gq a) {b j : ℕ}
    (hp : 0 < b) (hB : b ≤ a.B) (hJ : j ≤ a.J)
    (hr : (gap A + 2) * Gq ⟨b, j, 0⟩ < donorMargin) : False :=
  (not_le_of_gt hr) ((capacity (hp.trans_le hB)).trans
    (Nat.mul_le_mul_left _ (dNb hp hB hJ (Nat.zero_le a.C))))

private theorem limits {b j c : ℕ}
    (capacity : 0 < b → donorMargin ≤ (gap A + 2) * Gq ⟨b, j, c⟩)
    (top : c ≤ b) (index : j ≤ b + c) : j ≤ 12 ∧ b < cutoff j := by
  have hj : j ≤ 12 := by
    by_contra! h
    exact reject (a := ⟨b, j, c⟩) capacity (by decide : 0 < 7)
      (show 7 ≤ b by omega) (show 13 ≤ j by omega) cutoff_13
  have hc : (gap A + 2) * Gq ⟨cutoff j, j, 0⟩ < donorMargin := by
    interval_cases j
    all_goals simp only [cutoff]
    · exact cutoff_0
    · exact cutoff_1
    · exact cutoff_2
    · exact cutoff_3
    · exact cutoff_4
    · exact cutoff_5
    · exact cutoff_6
    · exact cutoff_7
    · exact cutoff_8
    · exact cutoff_9
    · exact cutoff_10
    · exact cutoff_11
    · exact cutoff_12
  have hp : 0 < cutoff j := by interval_cases j <;> decide
  exact ⟨hj, Nat.lt_of_not_ge fun hb => reject (a := ⟨b, j, c⟩) capacity hp hb le_rfl hc⟩

def lowFee (s : Source) : ℕ := errors A * R₁ s + gap A * H s ^ 2
def regularFee (s : Source) : ℕ := errors A * (2 * R₂ s) + gap A * s.B
def commonFee (a : Jn) : ℕ :=
  lowFee (tariffShape a) + if a.C = 0 then 0 else regularFee (tariffShape a)

def offCommonFee (a : Jn) : ℕ :=
  errors A * properDegree a + gap A * componentCap a

private theorem exact_chart :
    chartCaps = ⟨57932278, 17956387, 8257317⟩ := by
  have ha : a₀ small = 57932278 := rfl
  have hd : D small = 17956387 := rfl
  have he : e small = 8257317 := by
    have hx : t * (small.C - 1) + k - 2 = 8257317 := rfl
    have hy : D small / 2 = 8978193 := by rw [hd]
    rw [e, hx, hy]
    exact min_eq_left (by decide)
  unfold chartCaps
  rw [ha, hd, he]

private theorem low_eq : lowFee small = 1210533611283490704 := by decide +kernel

private def fee (r n : ℕ) := 82987 * r + 48086 * n

private def total (a : Jn) : ℕ :=
  let s := tariffShape a
  fee (R₁ s) (H s ^ 2) + (if a.C = 0 then 0 else fee (2 * R₂ s) s.B) +
    fee (tW (smallCaps.wD a).repair (donorCaps.wD a).repair
      ⟨57932278, 17956387, 8257317⟩) (componentCap a) + 1210533611283490704

private theorem total_eq (a : Jn) :
    commonFee a + offCommonFee a + lowFee small = total a := by
  have herr : errors A = 82987 := rfl
  have hgap : gap A = 48086 := rfl
  rw [low_eq]
  simp only [total, commonFee, offCommonFee, properDegree, exact_chart, lowFee, regularFee,
    herr, hgap, fee]

private def Band (b stop j c : ℕ) : Prop :=
  ∀ i, b ≤ i → i < stop → total ⟨i, j, c⟩ ≤ 33450002246275437779

private theorem done {b j c : ℕ} : Band b b j c := by
  intro i hl hu
  omega

private theorem bandCons {b stop j c v : ℕ}
    (he : total ⟨b, j, c⟩ = v) (hv : v ≤ 33450002246275437779)
    (ht : Band (b + 1) stop j c) : Band b stop j c := by
  intro i hl hu
  by_cases h : i = b
  · rwa [h, he]
  · exact ht i (by omega) hu

local notation:65 val:66 " |+| " tail:65 => bandCons (v := val) rfl (by decide) tail

private theorem cost_0_0 : Band 0 53 0 0 :=
  0x1c3df13e1700c450 |+| 0x1c3892b0e795860c |+| 0x1c333423b82bbf74 |+| 0x1c2dd5a8430cd906 |+| 0x1c28772ccdf0e1f0 |+| 0x1c2318b158d7da32 |+| 0x1c1dba35e3c1c1cc |+| 0x1c185bba6eae98be |+| 0x1c12fd3ef99e5f08 |+| 0x1c0d9ec3849114aa |+| 0x1c0840480f86b9a4 |+| 0x1c02e1cc9a7f4df6 |+| 0x1bfd8351257ad1a0 |+| 0x1bf824d5b07944a2 |+| 0x1bf2c65a3b7aa6fc |+| 0x1bed67dec67ef8ae |+| 0x1be80963518639b8 |+| 0x1be2aae7dc906a1a |+| 0x1bdd4c6c679d89d4 |+| 0x1bd7edf0f2ad98e6 |+| 0x1bd28f757dc09750 |+| 0x1bcd30fa08d68512 |+| 0x1bc7d27e93ef622c |+| 0x1bc274031f0b2e9e |+| 0x1bbd1587aa29ea68 |+| 0x1bb7b70c354b958a |+| 0x1bb25890c0703004 |+| 0x1bacfa154b97b9d6 |+| 0x1ba79b99d6c23300 |+| 0x1ba23d1e61ef9b82 |+| 0x1b9cdea2ed1ff35c |+| 0x1b97802778533a8e |+| 0x1b9221ac03897118 |+| 0x1b8cc3308ec296fa |+| 0x1b8764b519feac34 |+| 0x1b820639a53db0c6 |+| 0x1b7ca7be307fa4b0 |+| 0x1b774942bbc487f2 |+| 0x1b71eac7470c5a8c |+| 0x1b6c8c4bd2571c7e |+| 0x1b672dd05da4cdc8 |+| 0x1b61cf54e8f56e6a |+| 0x1b5c70d97448fe64 |+| 0x1b57125dff9f7db6 |+| 0x1b51b3e28af8ec60 |+| 0x1b4c556716554a62 |+| 0x1b46f6eba1b497bc |+| 0x1b4198702d16d46e |+| 0x1b3c39f4b87c0078 |+| 0x1b36db7943e41bda |+| 0x1b317cfdcf4f2694 |+| 0x1b2c1e825abd20a6 |+| 0x1b26c006e62e0a10 |+| done
private theorem cost_1_0 : Band 1 51 1 0 :=
  0x1c1f612b2cc75a07 |+| 0x1c1a03dd1586f1dd |+| 0x1c14a6a0b89169dd |+| 0x1c0f49645b9ed135 |+| 0x1c09ec27feaf27e5 |+| 0x1c048eeba1c26ded |+| 0x1bff31af44d8a34d |+| 0x1bf9d472e7f1c805 |+| 0x1bf477368b0ddc15 |+| 0x1bef19fa2e2cdf7d |+| 0x1be9bcbdd14ed23d |+| 0x1be45f817473b455 |+| 0x1bdf0245179b85c5 |+| 0x1bd9a508bac6468d |+| 0x1bd447cc5df3f6ad |+| 0x1bceea9001249625 |+| 0x1bc98d53a45824f5 |+| 0x1bc43017478ea31d |+| 0x1bbed2daeac8109d |+| 0x1bb9759e8e046d75 |+| 0x1bb418623143b9a5 |+| 0x1baebb25d485f52d |+| 0x1ba95de977cb200d |+| 0x1ba400ad1b133a45 |+| 0x1b9ea370be5e43d5 |+| 0x1b99463461ac3cbd |+| 0x1b93e8f804fd24fd |+| 0x1b8e8bbba850fc95 |+| 0x1b892e7f4ba7c385 |+| 0x1b83d142ef0179cd |+| 0x1b7e7406925e1f6d |+| 0x1b7916ca35bdb465 |+| 0x1b73b98dd92038b5 |+| 0x1b6e5c517c85ac5d |+| 0x1b68ff151fee0f5d |+| 0x1b63a1d8c35961b5 |+| 0x1b5e449c66c7a365 |+| 0x1b58e7600a38d46d |+| 0x1b538a23adacf4cd |+| 0x1b4e2ce751240485 |+| 0x1b48cfaaf49e0395 |+| 0x1b43726e981af1fd |+| 0x1b3e15323b9acfbd |+| 0x1b38b7f5df1d9cd5 |+| 0x1b335ab982a35945 |+| 0x1b2dfd7d262c050d |+| 0x1b28a040c9b7a02d |+| 0x1b2343046d462aa5 |+| 0x1b1de5c810d7a475 |+| 0x1b18888bb46c0d9d |+| done
private theorem cost_2_0 : Band 2 50 2 0 :=
  0x1c00af52534106c4 |+| 0x1bfb5370e9f57aa5 |+| 0x1bf5f78f80acddde |+| 0x1bf09bae1767306f |+| 0x1beb3fccae247258 |+| 0x1be5e3eb44e4a399 |+| 0x1be08809dba7c432 |+| 0x1bdb2c28726dd423 |+| 0x1bd5d0470936d36c |+| 0x1bd07465a002c20d |+| 0x1bcb188436d1a006 |+| 0x1bc5bca2cda36d57 |+| 0x1bc060c164782a00 |+| 0x1bbb04dffb4fd601 |+| 0x1bb5a8fe922a715a |+| 0x1bb04d1d2907fc0b |+| 0x1baaf13bbfe87614 |+| 0x1ba5955a56cbdf75 |+| 0x1ba03978edb2382e |+| 0x1b9add97849b803f |+| 0x1b9581b61b87b7a8 |+| 0x1b9025d4b276de69 |+| 0x1b8ac9f34968f482 |+| 0x1b856e11e05df9f3 |+| 0x1b8012307755eebc |+| 0x1b7ab64f0e50d2dd |+| 0x1b755a6da54ea656 |+| 0x1b6ffe8c3c4f6927 |+| 0x1b6aa2aad3531b50 |+| 0x1b6546c96a59bcd1 |+| 0x1b5feae801634daa |+| 0x1b5a8f06986fcddb |+| 0x1b5533252f7f3d64 |+| 0x1b4fd743c6919c45 |+| 0x1b4a7b625da6ea7e |+| 0x1b451f80f4bf280f |+| 0x1b3fc39f8bda54f8 |+| 0x1b3a67be22f87139 |+| 0x1b350bdcba197cd2 |+| 0x1b2faffb513d77c3 |+| 0x1b2a5419e864620c |+| 0x1b24f8387f8e3bad |+| 0x1b1f9c5716bb04a6 |+| 0x1b1a4075adeabcf7 |+| 0x1b14e494451d64a0 |+| 0x1b0f88b2dc52fba1 |+| 0x1b0a2cd1738b81fa |+| 0x1b04d0f00ac6f7ab |+| done
private theorem cost_2_1 : Band 1 50 2 1 :=
  0x1c273e5926f5467b |+| 0x1c21e281dedf77a5 |+| 0x1c4a1c681474b983 |+| 0x1c72564e4a0ceab9 |+| 0x1c9a90347fa80b47 |+| 0x1cc2ca1ab5461b2d |+| 0x1ceb0400eae71a6b |+| 0x1d133de7208b0901 |+| 0x1d3b77cd5631e6ef |+| 0x1d63b1b38bdbb435 |+| 0x1d8beb99c18870d3 |+| 0x1db4257ff7381cc9 |+| 0x1ddc5f662ceab817 |+| 0x1e04994c62a042bd |+| 0x1e2cd3329858bcbb |+| 0x1e550d18ce142611 |+| 0x1e7d46ff03d27ebf |+| 0x1ea580e53993c6c5 |+| 0x1ecdbacb6f57fe23 |+| 0x1ef5f4b1a51f24d9 |+| 0x1f1e2e97dae93ae7 |+| 0x1f46687e10b6404d |+| 0x1f6ea2644686350b |+| 0x1f96dc4a7c591921 |+| 0x1fbf1630b22eec8f |+| 0x1fe75016e807af55 |+| 0x200f89fd1de36173 |+| 0x2037c3e353c202e9 |+| 0x205ffdc989a393b7 |+| 0x208837afbf8813dd |+| 0x20b07195f56f835b |+| 0x20d8ab7c2b59e231 |+| 0x2100e5626147305f |+| 0x21291f4897376de5 |+| 0x2151592ecd2a9ac3 |+| 0x217993150320b6f9 |+| 0x21a1ccfb3919c287 |+| 0x21ca06e16f15bd6d |+| 0x21f240c7a514a7ab |+| 0x221a7aaddb168141 |+| 0x2242b494111b4a2f |+| 0x226aee7a47230275 |+| 0x229328607d2daa13 |+| 0x22bb6246b33b4109 |+| 0x22e39c2ce94bc757 |+| 0x230bd6131f5f3cfd |+| 0x23340ff95575a1fb |+| 0x235c49df8b8ef651 |+| 0x238483c5c1ab39ff |+| done
private theorem cost_3_0 : Band 3 48 3 0 :=
  0x1be22591acba89c7 |+| 0x1bdccaf97ce6a1c0 |+| 0x1bd770614d15a911 |+| 0x1bd215c91d479fba |+| 0x1bccbb30ed7c85bb |+| 0x1bc76098bdb45b14 |+| 0x1bc206008def1fc5 |+| 0x1bbcab685e2cd3ce |+| 0x1bb750d02e6d772f |+| 0x1bb1f637feb109e8 |+| 0x1bac9b9fcef78bf9 |+| 0x1ba741079f40fd62 |+| 0x1ba1e66f6f8d5e23 |+| 0x1b9c8bd73fdcae3c |+| 0x1b97313f102eedad |+| 0x1b91d6a6e0841c76 |+| 0x1b8c7c0eb0dc3a97 |+| 0x1b87217681374810 |+| 0x1b81c6de519544e1 |+| 0x1b7c6c4621f6310a |+| 0x1b7711adf25a0c8b |+| 0x1b71b715c2c0d764 |+| 0x1b6c5c7d932a9195 |+| 0x1b6701e563973b1e |+| 0x1b61a74d3406d3ff |+| 0x1b5c4cb504795c38 |+| 0x1b56f21cd4eed3c9 |+| 0x1b519784a5673ab2 |+| 0x1b4c3cec75e290f3 |+| 0x1b46e2544660d68c |+| 0x1b4187bc16e20b7d |+| 0x1b3c2d23e7662fc6 |+| 0x1b36d28bb7ed4367 |+| 0x1b3177f388774660 |+| 0x1b2c1d5b590438b1 |+| 0x1b26c2c329941a5a |+| 0x1b21682afa26eb5b |+| 0x1b1c0d92cabcabb4 |+| 0x1b16b2fa9b555b65 |+| 0x1b1158626bf0fa6e |+| 0x1b0bfdca3c8f88cf |+| 0x1b06a3320d310688 |+| 0x1b014899ddd57399 |+| 0x1afbee01ae7cd002 |+| 0x1af693697f271bc3 |+| done
private theorem cost_3_1 : Band 2 48 3 1 :=
  0x1ceca29f4f018133 |+| 0x1ce748071f168877 |+| 0x1dac861f3e7350d1 |+| 0x1e71c4375dd30883 |+| 0x1f37024f7d35af8d |+| 0x1ffc40679c9b45ef |+| 0x20c17e7fbc03cba9 |+| 0x2186bc97db6f40bb |+| 0x224bfaaffadda525 |+| 0x231138c81a4ef8e7 |+| 0x23d676e039c33c01 |+| 0x249bb4f8593a6e73 |+| 0x2560f31078b4903d |+| 0x262631289831a15f |+| 0x26eb6f40b7b1a1d9 |+| 0x27b0ad58d73491ab |+| 0x2875eb70f6ba70d5 |+| 0x293b298916433f57 |+| 0x2a0067a135cefd31 |+| 0x2ac5a5b9555daa63 |+| 0x2b8ae3d174ef46ed |+| 0x2c5021e99483d2cf |+| 0x2d156001b41b4e09 |+| 0x2dda9e19d3b5b89b |+| 0x2e9fdc31f3531285 |+| 0x2f651a4a12f35bc7 |+| 0x302a586232969461 |+| 0x30ef967a523cbc53 |+| 0x31b4d49271e5d39d |+| 0x327a12aa9191da3f |+| 0x333f50c2b140d039 |+| 0x34048edad0f2b58b |+| 0x34c9ccf2f0a78a35 |+| 0x358f0b0b105f4e37 |+| 0x36544923301a0191 |+| 0x3719873b4fd7a443 |+| 0x37dec5536f98364d |+| 0x38a4036b8f5bb7af |+| 0x39694183af222869 |+| 0x3a2e7f9bceeb887b |+| 0x3af3bdb3eeb7d7e5 |+| 0x3bb8fbcc0e8716a7 |+| 0x3c7e39e42e5944c1 |+| 0x3d4377fc4e2e6233 |+| 0x3e08b6146e066efd |+| 0x3ecdf42c8de16b1f |+| done
private theorem cost_4_0 : Band 4 47 4 0 :=
  0x1bc38194d9b73c04 |+| 0x1bbe2861bedb9588 |+| 0x1bb8cf2ea402de64 |+| 0x1bb375fb892d1698 |+| 0x1bae1cc86e5a3e24 |+| 0x1ba8c395538a5508 |+| 0x1ba36a6238bd5b44 |+| 0x1b9e112f1df350d8 |+| 0x1b98b7fc032c35c4 |+| 0x1b935ec8e8680a08 |+| 0x1b8e0595cda6cda4 |+| 0x1b88ac62b2e88098 |+| 0x1b83532f982d22e4 |+| 0x1b7df9fc7d74b488 |+| 0x1b78a0c962bf3584 |+| 0x1b734796480ca5d8 |+| 0x1b6dee632d5d0584 |+| 0x1b68953012b05488 |+| 0x1b633bfcf80692e4 |+| 0x1b5de2c9dd5fc098 |+| 0x1b588996c2bbdda4 |+| 0x1b533063a81aea08 |+| 0x1b4dd7308d7ce5c4 |+| 0x1b487dfd72e1d0d8 |+| 0x1b4324ca5849ab44 |+| 0x1b3dcb973db47508 |+| 0x1b38726423222e24 |+| 0x1b3319310892d698 |+| 0x1b2dbffdee066e64 |+| 0x1b2866cad37cf588 |+| 0x1b230d97b8f66c04 |+| 0x1b1db4649e72d1d8 |+| 0x1b185b3183f22704 |+| 0x1b1301fe69746b88 |+| 0x1b0da8cb4ef99f64 |+| 0x1b084f983481c298 |+| 0x1b02f6651a0cd524 |+| 0x1afd9d31ff9ad708 |+| 0x1af843fee52bc844 |+| 0x1af2eacbcabfa8d8 |+| 0x1aed9198b05678c4 |+| 0x1ae8386595f03808 |+| 0x1ae2df327b8ce6a4 |+| done
private theorem cost_4_1 : Band 3 47 4 1 :=
  0x1e59094bf569c603 |+| 0x1e53b00eb92a40d4 |+| 0x1fbb03116bd54e75 |+| 0x212256141e834b6e |+| 0x2289a916d13437bf |+| 0x23f0fc1983e81368 |+| 0x25584f1c369ede69 |+| 0x26bfa21ee95898c2 |+| 0x2826f5219c154273 |+| 0x298e48244ed4db7c |+| 0x2af59b27019763dd |+| 0x2c5cee29b45cdb96 |+| 0x2dc4412c672542a7 |+| 0x2f2b942f19f09910 |+| 0x3092e731ccbeded1 |+| 0x31fa3a347f9013ea |+| 0x33618d373264385b |+| 0x34c8e039e53b4c24 |+| 0x3630333c98154f45 |+| 0x3797863f4af241be |+| 0x38fed941fdd2238f |+| 0x3a662c44b0b4f4b8 |+| 0x3bcd7f47639ab539 |+| 0x3d34d24a16836512 |+| 0x3e9c254cc96f0443 |+| 0x4003784f7c5d92cc |+| 0x416acb522f4f10ad |+| 0x42d21e54e2437de6 |+| 0x44397157953ada77 |+| 0x45a0c45a48352660 |+| 0x4708175cfb3261a1 |+| 0x486f6a5fae328c3a |+| 0x49d6bd626135a62b |+| 0x4b3e1065143baf74 |+| 0x4ca56367c744a815 |+| 0x4e0cb66a7a50900e |+| 0x4f74096d2d5f675f |+| 0x50db5c6fe0712e08 |+| 0x5242af729385e409 |+| 0x53aa0275469d8962 |+| 0x55115577f9b81e13 |+| 0x5678a87aacd5a21c |+| 0x57dffb7d5ff6157d |+| 0x59474e8013197836 |+| done
private theorem cost_4_2 : Band 2 47 4 2 :=
  0x1f8c05cca0c47f90 |+| 0x1f86acab40042028 |+| 0x1f815389df45386c |+| 0x218fcac5a976e76c |+| 0x239e420173b74324 |+| 0x25acb93d3e064b94 |+| 0x27bb3079086400bc |+| 0x29c9a7b4d2d0629c |+| 0x2bd81ef09d4b7134 |+| 0x2de6962c67d52c84 |+| 0x2ff50d68326d948c |+| 0x320384a3fd14a94c |+| 0x3411fbdfc7ca6ac4 |+| 0x3620731b928ed8f4 |+| 0x382eea575d61f3dc |+| 0x3a3d61932843bb7c |+| 0x3c4bd8cef3342fd4 |+| 0x3e5a500abe3350e4 |+| 0x4068c74689411eac |+| 0x42773e82545d992c |+| 0x4485b5be1f88c064 |+| 0x46942cf9eac29454 |+| 0x48a2a435b60b14fc |+| 0x4ab11b718162425c |+| 0x4cbf92ad4cc81c74 |+| 0x4ece09e9183ca344 |+| 0x50dc8124e3bfd6cc |+| 0x52eaf860af51b70c |+| 0x54f96f9c7af24404 |+| 0x5707e6d846a17db4 |+| 0x59165e14125f641c |+| 0x5b24d54fde2bf73c |+| 0x5d334c8baa073714 |+| 0x5f41c3c775f123a4 |+| 0x61503b0341e9bcec |+| 0x635eb23f0df102ec |+| 0x656d297ada06f5a4 |+| 0x677ba0b6a62b9514 |+| 0x698a17f2725ee13c |+| 0x6b988f2e3ea0da1c |+| 0x6da7066a0af17fb4 |+| 0x6fb57da5d750d204 |+| 0x71c3f4e1a3bed10c |+| 0x73d26c1d703b7ccc |+| 0x75e0e3593cc6d544 |+| done
private theorem cost_5_0 : Band 5 45 5 0 :=
  0x1ba4fe2676e1ac52 |+| 0x1b9fa63c957da9ee |+| 0x1b9a4e52b41c96e2 |+| 0x1b94f668d2be732e |+| 0x1b8f9e7ef1633ed2 |+| 0x1b8a4695100af9ce |+| 0x1b84eeab2eb5a422 |+| 0x1b7f96c14d633dce |+| 0x1b7a3ed76c13c6d2 |+| 0x1b74e6ed8ac73f2e |+| 0x1b6f8f03a97da6e2 |+| 0x1b6a3719c836fdee |+| 0x1b64df2fe6f34452 |+| 0x1b5f874605b27a0e |+| 0x1b5a2f5c24749f22 |+| 0x1b54d7724339b38e |+| 0x1b4f7f886201b752 |+| 0x1b4a279e80ccaa6e |+| 0x1b44cfb49f9a8ce2 |+| 0x1b3f77cabe6b5eae |+| 0x1b3a1fe0dd3f1fd2 |+| 0x1b34c7f6fc15d04e |+| 0x1b2f700d1aef7022 |+| 0x1b2a182339cbff4e |+| 0x1b24c03958ab7dd2 |+| 0x1b1f684f778debae |+| 0x1b1a1065967348e2 |+| 0x1b14b87bb55b956e |+| 0x1b0f6091d446d152 |+| 0x1b0a08a7f334fc8e |+| 0x1b04b0be12261722 |+| 0x1aff58d4311a210e |+| 0x1afa00ea50111a52 |+| 0x1af4a9006f0b02ee |+| 0x1aef51168e07dae2 |+| 0x1ae9f92cad07a22e |+| 0x1ae4a142cc0a58d2 |+| 0x1adf4958eb0ffece |+| 0x1ad9f16f0a189422 |+| 0x1ad49985292418ce |+| done
private theorem cost_5_1 : Band 4 45 5 1 :=
  0x2067ab8c2bd916d6 |+| 0x2062538e07c467c1 |+| 0x226bbb5f723d1d36 |+| 0x24752330dcb8c203 |+| 0x267e8b0247375628 |+| 0x2887f2d3b1b8d9a5 |+| 0x2a915aa51c3d4c7a |+| 0x2c9ac27686c4aea7 |+| 0x2ea42a47f14f002c |+| 0x30ad92195bdc4109 |+| 0x32b6f9eac66c713e |+| 0x34c061bc30ff90cb |+| 0x36c9c98d9b959fb0 |+| 0x38d3315f062e9ded |+| 0x3adc993070ca8b82 |+| 0x3ce60101db69686f |+| 0x3eef68d3460b34b4 |+| 0x40f8d0a4b0aff051 |+| 0x430238761b579b46 |+| 0x450ba04786023593 |+| 0x47150818f0afbf38 |+| 0x491e6fea5b603835 |+| 0x4b27d7bbc613a08a |+| 0x4d313f8d30c9f837 |+| 0x4f3aa75e9b833f3c |+| 0x51440f30063f7599 |+| 0x534d770170fe9b4e |+| 0x5556ded2dbc0b05b |+| 0x576046a44685b4c0 |+| 0x5969ae75b14da87d |+| 0x5b7316471c188b92 |+| 0x5d7c7e1886e65dff |+| 0x5f85e5e9f1b71fc4 |+| 0x618f4dbb5c8ad0e1 |+| 0x6398b58cc7617156 |+| 0x65a21d5e323b0123 |+| 0x67ab852f9d178048 |+| 0x69b4ed0107f6eec5 |+| 0x6bbe54d272d94c9a |+| 0x6dc7bca3ddbe99c7 |+| 0x6fd1247548a6d64c |+| done
private theorem cost_5_2 : Band 3 45 5 2 :=
  0x2418d74b89ddda9c |+| 0x24137f694148514e |+| 0x240e2786f8b43fac |+| 0x27acc032c91c77dc |+| 0x2b4b58de99935cc4 |+| 0x2ee9f18a6a18ee64 |+| 0x32888a363aad2cbc |+| 0x362722e20b5017cc |+| 0x39c5bb8ddc01af94 |+| 0x3d645439acc1f414 |+| 0x4102ece57d90e54c |+| 0x44a185914e6e833c |+| 0x48401e3d1f5acde4 |+| 0x4bdeb6e8f055c544 |+| 0x4f7d4f94c15f695c |+| 0x531be8409277ba2c |+| 0x56ba80ec639eb7b4 |+| 0x5a59199834d461f4 |+| 0x5df7b2440618b8ec |+| 0x61964aefd76bbc9c |+| 0x6534e39ba8cd6d04 |+| 0x68d37c477a3dca24 |+| 0x6c7214f34bbcd3fc |+| 0x7010ad9f1d4a8a8c |+| 0x73af464aeee6edd4 |+| 0x774ddef6c091fdd4 |+| 0x7aec77a2924bba8c |+| 0x7e8b104e641423fc |+| 0x8229a8fa35eb3a24 |+| 0x85c841a607d0fd04 |+| 0x8966da51d9c56c9c |+| 0x8d0572fdabc888ec |+| 0x90a40ba97dda51f4 |+| 0x9442a4554ffac7b4 |+| 0x97e13d012229ea2c |+| 0x9b7fd5acf467b95c |+| 0x9f1e6e58c6b43544 |+| 0xa2bd0704990f5de4 |+| 0xa65b9fb06b79333c |+| 0xa9fa385c3df1b54c |+| 0xad98d1081078e414 |+| 0xb13769b3e30ebf94 |+| done
private theorem cost_6_0 : Band 6 43 6 0 :=
  0x1b8667fb89129610 |+| 0x1b811176bca6d537 |+| 0x1b7bbaf1f03e03b6 |+| 0x1b76646d23d8218d |+| 0x1b710de857752ebc |+| 0x1b6bb7638b152b43 |+| 0x1b6660debeb81722 |+| 0x1b610a59f25df259 |+| 0x1b5bb3d52606bce8 |+| 0x1b565d5059b276cf |+| 0x1b5106cb8d61200e |+| 0x1b4bb046c112b8a5 |+| 0x1b4659c1f4c74094 |+| 0x1b41033d287eb7db |+| 0x1b3bacb85c391e7a |+| 0x1b3656338ff67471 |+| 0x1b30ffaec3b6b9c0 |+| 0x1b2ba929f779ee67 |+| 0x1b2652a52b401266 |+| 0x1b20fc205f0925bd |+| 0x1b1ba59b92d5286c |+| 0x1b164f16c6a41a73 |+| 0x1b10f891fa75fbd2 |+| 0x1b0ba20d2e4acc89 |+| 0x1b064b8862228c98 |+| 0x1b00f50395fd3bff |+| 0x1afb9e7ec9dadabe |+| 0x1af647f9fdbb68d5 |+| 0x1af0f175319ee644 |+| 0x1aeb9af06585530b |+| 0x1ae6446b996eaf2a |+| 0x1ae0ede6cd5afaa1 |+| 0x1adb9762014a3570 |+| 0x1ad640dd353c5f97 |+| 0x1ad0ea5869317916 |+| 0x1acb93d39d2981ed |+| 0x1ac63d4ed1247a1c |+| done
private theorem cost_6_1 : Band 5 43 6 1 :=
  0x23184715b4219a9f |+| 0x2312f07283b85f17 |+| 0x25be6d2e817f59d3 |+| 0x2869e9ea7f4943e7 |+| 0x2b1566a67d161d53 |+| 0x2dc0e3627ae5e617 |+| 0x306c601e78b89e33 |+| 0x3317dcda768e45a7 |+| 0x35c359967466dc73 |+| 0x386ed65272426297 |+| 0x3b1a530e7020d813 |+| 0x3dc5cfca6e023ce7 |+| 0x40714c866be69113 |+| 0x431cc94269cdd497 |+| 0x45c845fe67b80773 |+| 0x4873c2ba65a529a7 |+| 0x4b1f3f7663953b33 |+| 0x4dcabc3261883c17 |+| 0x507638ee5f7e2c53 |+| 0x5321b5aa5d770be7 |+| 0x55cd32665b72dad3 |+| 0x5878af2259719917 |+| 0x5b242bde577346b3 |+| 0x5dcfa89a5577e3a7 |+| 0x607b2556537f6ff3 |+| 0x6326a2125189eb97 |+| 0x65d21ece4f975693 |+| 0x687d9b8a4da7b0e7 |+| 0x6b2918464bbafa93 |+| 0x6dd4950249d13397 |+| 0x708011be47ea5bf3 |+| 0x732b8e7a460673a7 |+| 0x75d70b3644257ab3 |+| 0x788287f242477117 |+| 0x7b2e04ae406c56d3 |+| 0x7dd9816a3e942be7 |+| 0x8084fe263cbef053 |+| 0x83307ae23aeca417 |+| done
private theorem cost_6_2 : Band 4 43 6 2 :=
  0x2a44d90bdbc863cc |+| 0x2a3f828486de4e0b |+| 0x2a3a2bfd31f5aff6 |+| 0x2f6df6d1b21b3021 |+| 0x34a1c1a6324f5d04 |+| 0x39d58c7ab292369f |+| 0x3f09574f32e3bcf2 |+| 0x443d2223b343effd |+| 0x4970ecf833b2cfc0 |+| 0x4ea4b7ccb4305c3b |+| 0x53d882a134bc956e |+| 0x590c4d75b5577b59 |+| 0x5e40184a36010dfc |+| 0x6373e31eb6b94d57 |+| 0x68a7adf33780396a |+| 0x6ddb78c7b855d235 |+| 0x730f439c393a17b8 |+| 0x78430e70ba2d09f3 |+| 0x7d76d9453b2ea8e6 |+| 0x82aaa419bc3ef491 |+| 0x87de6eee3d5decf4 |+| 0x8d1239c2be8b920f |+| 0x924604973fc7e3e2 |+| 0x9779cf6bc112e26d |+| 0x9cad9a40426c8db0 |+| 0xa1e16514c3d4e5ab |+| 0xa7152fe9454bea5e |+| 0xac48fabdc6d19bc9 |+| 0xb17cc5924865f9ec |+| 0xb6b09066ca0904c7 |+| 0xbbe45b3b4bbabc5a |+| 0xc118260fcd7b20a5 |+| 0xc64bf0e44f4a31a8 |+| 0xcb7fbbb8d127ef63 |+| 0xd0b3868d531459d6 |+| 0xd5e75161d50f7101 |+| 0xdb1b1c36571934e4 |+| 0xe04ee70ad931a57f |+| 0xe582b1df5b58c2d2 |+| done
private theorem cost_6_3 : Band 3 43 6 3 :=
  0x2c1ef988d8b567e1 |+| 0x2c19a31d5f4a77e7 |+| 0x2c144cb1e5e0ff99 |+| 0x2c0ef6466c78fef7 |+| 0x31e9e632e0e38421 |+| 0x37c4d61f557430c3 |+| 0x3d9fc60bca2b04dd |+| 0x437ab5f83f08006f |+| 0x4955a5e4b40b2379 |+| 0x4f3095d129346dfb |+| 0x550b85bd9e83dff5 |+| 0x5ae675aa13f97967 |+| 0x60c1659689953a51 |+| 0x669c5582ff5722b3 |+| 0x6c77456f753f328d |+| 0x7252355beb4d69df |+| 0x782d25486181c8a9 |+| 0x7e081534d7dc4eeb |+| 0x83e305214e5cfca5 |+| 0x89bdf50dc503d1d7 |+| 0x8f98e4fa3bd0ce81 |+| 0x9573d4e6b2c3f2a3 |+| 0x9b4ec4d329dd3e3d |+| 0xa129b4bfa11cb14f |+| 0xa704a4ac18824bd9 |+| 0xacdf9498900e0ddb |+| 0xb2ba848507bff755 |+| 0xb89574717f980847 |+| 0xbe70645df79640b1 |+| 0xc44b544a6fbaa093 |+| 0xca264436e80527ed |+| 0xd00134236075d6bf |+| 0xd5dc240fd90cad09 |+| 0xdbb713fc51c9aacb |+| 0xe19203e8caacd005 |+| 0xe76cf3d543b61cb7 |+| 0xed47e3c1bce590e1 |+| 0xf322d3ae363b2c83 |+| 0xf8fdc39aafb6ef9d |+| 0xfed8b3872958da2f |+| done
private theorem cost_7_0 : Band 7 40 7 0 :=
  0x1b65ad9e7745f12d |+| 0x1b60587ebfd271df |+| 0x1b5b035f0861e1e9 |+| 0x1b55ae3f50f4414b |+| 0x1b50591f99899005 |+| 0x1b4b03ffe221ce17 |+| 0x1b45aee02abcfb81 |+| 0x1b4059c0735b1843 |+| 0x1b3b04a0bbfc245d |+| 0x1b35af8104a01fcf |+| 0x1b305a614d470a99 |+| 0x1b2b054195f0e4bb |+| 0x1b25b021de9dae35 |+| 0x1b205b02274d6707 |+| 0x1b1b05e270000f31 |+| 0x1b15b0c2b8b5a6b3 |+| 0x1b105ba3016e2d8d |+| 0x1b0b06834a29a3bf |+| 0x1b05b16392e80949 |+| 0x1b005c43dba95e2b |+| 0x1afb0724246da265 |+| 0x1af5b2046d34d5f7 |+| 0x1af05ce4b5fef8e1 |+| 0x1aeb07c4fecc0b23 |+| 0x1ae5b2a5479c0cbd |+| 0x1ae05d85906efdaf |+| 0x1adb0865d944ddf9 |+| 0x1ad5b346221dad9b |+| 0x1ad05e266af96c95 |+| 0x1acb0906b3d81ae7 |+| 0x1ac5b3e6fcb9b891 |+| 0x1ac05ec7459e4593 |+| 0x1abb09a78e85c1ed |+| done
private theorem cost_7_1 : Band 6 40 7 1 :=
  0x266b16b32aede035 |+| 0x2665c14f12af7ac7 |+| 0x29b352d9c8441d57 |+| 0x2d00e4647ddbaf3f |+| 0x304e75ef3376307f |+| 0x339c0779e913a117 |+| 0x36e999049eb40107 |+| 0x3a372a8f5457504f |+| 0x3d84bc1a09fd8eef |+| 0x40d24da4bfa6bce7 |+| 0x441fdf2f7552da37 |+| 0x476d70ba2b01e6df |+| 0x4abb0244e0b3e2df |+| 0x4e0893cf9668ce37 |+| 0x5156255a4c20a8e7 |+| 0x54a3b6e501db72ef |+| 0x57f1486fb7992c4f |+| 0x5b3ed9fa6d59d507 |+| 0x5e8c6b85231d6d17 |+| 0x61d9fd0fd8e3f47f |+| 0x65278e9a8ead6b3f |+| 0x687520254479d157 |+| 0x6bc2b1affa4926c7 |+| 0x6f10433ab01b6b8f |+| 0x725dd4c565f09faf |+| 0x75ab66501bc8c327 |+| 0x78f8f7dad1a3d5f7 |+| 0x7c4689658781d81f |+| 0x7f941af03d62c99f |+| 0x82e1ac7af346aa77 |+| 0x862f3e05a92d7aa7 |+| 0x897ccf905f173a2f |+| 0x8cca611b1503e90f |+| 0x9017f2a5caf38747 |+| done
private theorem cost_7_2 : Band 5 40 7 2 :=
  0x3206339dda28fbb3 |+| 0x3200de559d69bc0c |+| 0x31fb890d60abf411 |+| 0x38c485eeb50e1ec4 |+| 0x3f8d82d0097ef62f |+| 0x46567fb15dfe7a52 |+| 0x4d1f7c92b28cab2d |+| 0x53e87974072988c0 |+| 0x5ab176555bd5130b |+| 0x617a7336b08f4a0e |+| 0x6843701805582dc9 |+| 0x6f0c6cf95a2fbe3c |+| 0x75d569daaf15fb67 |+| 0x7c9e66bc040ae54a |+| 0x8367639d590e7be5 |+| 0x8a30607eae20bf38 |+| 0x90f95d600341af43 |+| 0x97c25a4158714c06 |+| 0x9e8b5722adaf9581 |+| 0xa554540402fc8bb4 |+| 0xac1d50e558582e9f |+| 0xb2e64dc6adc27e42 |+| 0xb9af4aa8033b7a9d |+| 0xc078478958c323b0 |+| 0xc741446aae59797b |+| 0xce0a414c03fe7bfe |+| 0xd4d33e2d59b22b39 |+| 0xdb9c3b0eaf74872c |+| 0xe26537f005458fd7 |+| 0xe92e34d15b25453a |+| 0xeff731b2b113a755 |+| 0xf6c02e940710b628 |+| 0xfd892b755d1c71b3 |+| 0x104522856b336d9f6 |+| 0x10b1b2538095feef1 |+| done
private theorem cost_7_3 : Band 4 40 7 3 :=
  0x374c9185eadc4d0f |+| 0x37473c59899c332f |+| 0x3741e72d285d90fb |+| 0x373c9200c7206673 |+| 0x3f9ac0ec6896e771 |+| 0x47f8efd80a338fe7 |+| 0x50571ec3abf65fd5 |+| 0x58b54daf4ddf573b |+| 0x61137c9aefee7619 |+| 0x6971ab869223bc6f |+| 0x71cfda72347f2a3d |+| 0x7a2e095dd700bf83 |+| 0x828c384979a87c41 |+| 0x8aea67351c766077 |+| 0x93489620bf6a6c25 |+| 0x9ba6c50c62849f4b |+| 0xa404f3f805c4f9e9 |+| 0xac6322e3a92b7bff |+| 0xb4c151cf4cb8258d |+| 0xbd1f80baf06af693 |+| 0xc57dafa69443ef11 |+| 0xcddbde9238430f07 |+| 0xd63a0d7ddc685675 |+| 0xde983c6980b3c55b |+| 0xe6f66b5525255bb9 |+| 0xef549a40c9bd198f |+| 0xf7b2c92c6e7afedd |+| 0x10010f818135f0ba3 |+| 0x1086f2703b8693fe1 |+| 0x110cd55ef5d999b97 |+| 0x1192b84db02f01ec5 |+| 0x12189b3c6a86cc96b |+| 0x129e7e2b24e0f9b89 |+| 0x13246119df3d8951f |+| 0x13aa4408999c7b62d |+| 0x143026f753fdcfeb3 |+| done
private theorem cost_8_0 : Band 8 38 8 0 :=
  0x1b4721a1796a0ac4 |+| 0x1b41cde6d6eecd01 |+| 0x1b3c7a2c34767e96 |+| 0x1b37267192011f83 |+| 0x1b31d2b6ef8eafc8 |+| 0x1b2c7efc4d1f2f65 |+| 0x1b272b41aab29e5a |+| 0x1b21d7870848fca7 |+| 0x1b1c83cc65e24a4c |+| 0x1b173011c37e8749 |+| 0x1b11dc57211db39e |+| 0x1b0c889c7ebfcf4b |+| 0x1b0734e1dc64da50 |+| 0x1b01e1273a0cd4ad |+| 0x1afc8d6c97b7be62 |+| 0x1af739b1f565976f |+| 0x1af1e5f753165fd4 |+| 0x1aec923cb0ca1791 |+| 0x1ae73e820e80bea6 |+| 0x1ae1eac76c3a5513 |+| 0x1adc970cc9f6dad8 |+| 0x1ad7435227b64ff5 |+| 0x1ad1ef978578b46a |+| 0x1acc9bdce33e0837 |+| 0x1ac7482241064b5c |+| 0x1ac1f4679ed17dd9 |+| 0x1abca0acfc9f9fae |+| 0x1ab74cf25a70b0db |+| 0x1ab1f937b844b160 |+| 0x1aaca57d161ba13d |+| done
private theorem cost_8_1 : Band 7 38 8 1 :=
  0x2a5fe7199516a2f7 |+| 0x2a5a93107083b116 |+| 0x2e4a3985b96698ed |+| 0x3239dffb024c701c |+| 0x362986704b3536a3 |+| 0x3a192ce59420ec82 |+| 0x3e08d35add0f91b9 |+| 0x41f879d026012648 |+| 0x45e820456ef5aa2f |+| 0x49d7c6bab7ed1d6e |+| 0x4dc76d3000e78005 |+| 0x51b713a549e4d1f4 |+| 0x55a6ba1a92e5133b |+| 0x5996608fdbe843da |+| 0x5d86070524ee63d1 |+| 0x6175ad7a6df77320 |+| 0x656553efb70371c7 |+| 0x6954fa6500125fc6 |+| 0x6d44a0da49243d1d |+| 0x7134474f923909cc |+| 0x7523edc4db50c5d3 |+| 0x7913943a246b7132 |+| 0x7d033aaf6d890be9 |+| 0x80f2e124b6a995f8 |+| 0x84e28799ffcd0f5f |+| 0x88d22e0f48f3781e |+| 0x8cc1d484921cd035 |+| 0x90b17af9db4917a4 |+| 0x94a1216f24784e6b |+| 0x9890c7e46daa748a |+| 0x9c806e59b6df8a01 |+| done
private theorem cost_8_2 : Band 6 38 8 2 :=
  0x3b5ca4b746d1c944 |+| 0x3b5750c9fdbdfd2a |+| 0x3b51fcdcb4aba8bc |+| 0x43b02be6b8cb1b6a |+| 0x4c0e5af0bcf93ad0 |+| 0x546c89fac13606ee |+| 0x5ccab904c5817fc4 |+| 0x6528e80ec9dba552 |+| 0x6d871718ce447798 |+| 0x75e54622d2bbf696 |+| 0x7e43752cd742224c |+| 0x86a1a436dbd6faba |+| 0x8effd340e07a7fe0 |+| 0x975e024ae52cb1be |+| 0x9fbc3154e9ed9054 |+| 0xa81a605eeebd1ba2 |+| 0xb0788f68f39b53a8 |+| 0xb8d6be72f8883866 |+| 0xc134ed7cfd83c9dc |+| 0xc9931c87028e080a |+| 0xd1f14b9107a6f2f0 |+| 0xda4f7a9b0cce8a8e |+| 0xe2ada9a51204cee4 |+| 0xeb0bd8af1749bff2 |+| 0xf36a07b91c9d5db8 |+| 0xfbc836c321ffa836 |+| 0x1042665cd27709f6c |+| 0x10c8494d72cf0435a |+| 0x114e2c3e1327e9400 |+| 0x11d40f2eb381b915e |+| 0x1259f21f53dc73b74 |+| 0x12dfd50ff43819242 |+| done
private theorem cost_8_3 : Band 5 38 8 3 :=
  0x451187f05aaff45d |+| 0x450c341eed1b4e0a |+| 0x4506e04d7f881f63 |+| 0x45018c7c11f66868 |+| 0x4fe80b1f89ffa405 |+| 0x5ace89c3022f071a |+| 0x65b508667a8491a7 |+| 0x709b8709f30043ac |+| 0x7b8205ad6ba21d29 |+| 0x86688450e46a1e1e |+| 0x914f02f45d58468b |+| 0x9c358197d66c9670 |+| 0xa71c003b4fa70dcd |+| 0xb2027edec907aca2 |+| 0xbce8fd82428e72ef |+| 0xc7cf7c25bc3b60b4 |+| 0xd2b5fac9360e75f1 |+| 0xdd9c796cb007b2a6 |+| 0xe882f8102a2716d3 |+| 0xf36976b3a46ca278 |+| 0xfe4ff5571ed85595 |+| 0x1093673fa996a302a |+| 0x1141cf29e14223237 |+| 0x11f0371418f005bbc |+| 0x129e9efe50a04acb9 |+| 0x134d06e88852f252e |+| 0x13fb6ed2c007fc51b |+| 0x14a9d6bcf7bf68c80 |+| 0x15583ea72f7937b5d |+| 0x1606a6916735691b2 |+| 0x16b50e7b9ef3fcf7f |+| 0x17637665d6b4f34c4 |+| 0x1811de500e784c181 |+| done
private theorem cost_8_4 : Band 4 38 8 4 :=
  0x4792cf221aba9b18 |+| 0x478d7b6c88a51a8c |+| 0x478827b6f69111ac |+| 0x4782d401647e8078 |+| 0x477d804bd26d66f0 |+| 0x530b2522e359f2dc |+| 0x5e98c9f9f48fde60 |+| 0x6a266ed1060f297c |+| 0x75b413a817d7d430 |+| 0x8141b87f29e9de7c |+| 0x8ccf5d563c454860 |+| 0x985d022d4eea11dc |+| 0xa3eaa70461d83af0 |+| 0xaf784bdb750fc39c |+| 0xbb05f0b28890abe0 |+| 0xc69395899c5af3bc |+| 0xd2213a60b06e9b30 |+| 0xddaedf37c4cba23c |+| 0xe93c840ed97208e0 |+| 0xf4ca28e5ee61cf1c |+| 0x10057cdbd039af4f0 |+| 0x10be57294191d7a5c |+| 0x11773176b2ee95f60 |+| 0x12300bc4244fea3fc |+| 0x12e8e61195b5d4830 |+| 0x13a1c05f072054bfc |+| 0x145a9aac788f6af60 |+| 0x151374f9ea031725c |+| 0x15cc4f475b7b594f0 |+| 0x16852994ccf83171c |+| 0x173e03e23e799f8e0 |+| 0x17f6de2fafffa3a3c |+| 0x18afb87d218a3db30 |+| 0x196892ca93196dbbc |+| done
private theorem cost_9_0 : Band 9 34 9 0 :=
  0x1b267172579095ba |+| 0x1b211f1cca0d9982 |+| 0x1b1bccc73c8d8ca2 |+| 0x1b167a71af106f1a |+| 0x1b11281c219640ea |+| 0x1b0bd5c6941f0212 |+| 0x1b06837106aab292 |+| 0x1b01311b7939526a |+| 0x1afbdec5ebcae19a |+| 0x1af68c705e5f6022 |+| 0x1af13a1ad0f6ce02 |+| 0x1aebe7c543912b3a |+| 0x1ae6956fb62e77ca |+| 0x1ae1431a28ceb3b2 |+| 0x1adbf0c49b71def2 |+| 0x1ad69e6f0e17f98a |+| 0x1ad14c1980c1037a |+| 0x1acbf9c3f36cfcc2 |+| 0x1ac6a76e661be562 |+| 0x1ac15518d8cdbd5a |+| 0x1abc02c34b8284aa |+| 0x1ab6b06dbe3a3b52 |+| 0x1ab15e1830f4e152 |+| 0x1aac0bc2a3b276aa |+| 0x1aa6b96d1672fb5a |+| done
private theorem cost_9_1 : Band 8 34 9 1 :=
  0x2ef4a6d35997dad4 |+| 0x2eef542528b05c80 |+| 0x33810f8504e1899e |+| 0x3812cae4e115a614 |+| 0x3ca48644bd4cb1e2 |+| 0x413641a49986ad08 |+| 0x45c7fd0475c39786 |+| 0x4a59b8645203715c |+| 0x4eeb73c42e463a8a |+| 0x537d2f240a8bf310 |+| 0x580eea83e6d49aee |+| 0x5ca0a5e3c3203224 |+| 0x613261439f6eb8b2 |+| 0x65c41ca37bc02e98 |+| 0x6a55d803581493d6 |+| 0x6ee79363346be86c |+| 0x73794ec310c62c5a |+| 0x780b0a22ed235fa0 |+| 0x7c9cc582c983823e |+| 0x812e80e2a5e69434 |+| 0x85c03c42824c9582 |+| 0x8a51f7a25eb58628 |+| 0x8ee3b3023b216626 |+| 0x93756e621790357c |+| 0x980729c1f401f42a |+| 0x9c98e521d076a230 |+| done
private theorem cost_9_2 : Band 7 34 9 2 :=
  0x46486722be6d5b56 |+| 0x464314748d846556 |+| 0x463dc1c65c9ce702 |+| 0x503122dd34f90438 |+| 0x5a2483f40d63ce26 |+| 0x6417e50ae5dd44cc |+| 0x6e0b4621be65682a |+| 0x77fea73896fc3840 |+| 0x81f2084f6fa1b50e |+| 0x8be569664855de94 |+| 0x95d8ca7d2118b4d2 |+| 0x9fcc2b93f9ea37c8 |+| 0xa9bf8caad2ca6776 |+| 0xb3b2edc1abb943dc |+| 0xbda64ed884b6ccfa |+| 0xc799afef5dc302d0 |+| 0xd18d110636dde55e |+| 0xdb80721d100774a4 |+| 0xe573d333e93fb0a2 |+| 0xef67344ac2869958 |+| 0xf95a95619bdc2ec6 |+| 0x1034df678754070ec |+| 0x10d41578f4eb35fca |+| 0x11734b8a62834fb60 |+| 0x1212819bd01c543ae |+| 0x12b1b7ad3db6438b4 |+| 0x1350edbeab511da72 |+| done
private theorem cost_9_3 : Band 6 34 9 3 :=
  0x555ef4bb9dcf1d06 |+| 0x5559a22948654ccd |+| 0x55544f96f2fcf440 |+| 0x554efd049d96135f |+| 0x62bdcb4410b16c28 |+| 0x702c998383f2ec69 |+| 0x7d9b67c2f75a9422 |+| 0x8b0a36026ae86353 |+| 0x98790441de9c59fc |+| 0xa5e7d2815276781d |+| 0xb356a0c0c676bdb6 |+| 0xc0c56f003a9d2ac7 |+| 0xce343d3faee9bf50 |+| 0xdba30b7f235c7b51 |+| 0xe911d9be97f55eca |+| 0xf680a7fe0cb469bb |+| 0x103ef763d81999c24 |+| 0x1115e447cf6a4f605 |+| 0x11ecd12bc6bd6775e |+| 0x12c3be0fbe12e202f |+| 0x139aaaf3b56abf078 |+| 0x147197d7acc4fe839 |+| 0x154884bba421a0772 |+| 0x161f719f9b80a4e23 |+| 0x16f65e8392e20bc4c |+| 0x17cd4b678a45d51ed |+| 0x18a4384b81ac00f06 |+| 0x197b252f79148f397 |+| done
private theorem cost_9_4 : Band 5 34 9 4 :=
  0x5c3a88454b6f9df0 |+| 0x5c3535ced184f37e |+| 0x5c2fe358579bc0b8 |+| 0x5c2a90e1ddb4059e |+| 0x5c253e6b63cdc230 |+| 0x6b294021d3022c84 |+| 0x7a2d41d8427ff670 |+| 0x8931438eb2471ff4 |+| 0x983545452257a910 |+| 0xa73946fb92b191c4 |+| 0xb63d48b20354da10 |+| 0xc5414a68744181f4 |+| 0xd4454c1ee5778970 |+| 0xe3494dd556f6f084 |+| 0xf24d4f8bc8bfb730 |+| 0x1015151423ad1dd74 |+| 0x1105552f8ad2d6350 |+| 0x11f5954af1fd248c4 |+| 0x12e5d566592c08dd0 |+| 0x13d61581c05f83274 |+| 0x14c6559d2797936b0 |+| 0x15b695b88ed439a84 |+| 0x16a6d5d3f61575df0 |+| 0x179715ef5d5b480f4 |+| 0x1887560ac4a5b0390 |+| 0x197796262bf4ae5c4 |+| 0x1a67d641934842790 |+| 0x1b58165cfaa06c8f4 |+| 0x1c48567861fd2c9f0 |+| done
private theorem cost_10_0 : Band 10 29 10 0 :=
  0x1b07efa349a7df2a |+| 0x1b029eb2d11d247d |+| 0x1afd4dc258955928 |+| 0x1af7fcd1e0107d2b |+| 0x1af2abe1678e9086 |+| 0x1aed5af0ef0f9339 |+| 0x1ae80a0076938544 |+| 0x1ae2b90ffe1a66a7 |+| 0x1add681f85a43762 |+| 0x1ad8172f0d30f775 |+| 0x1ad2c63e94c0a6e0 |+| 0x1acd754e1c5345a3 |+| 0x1ac8245da3e8d3be |+| 0x1ac2d36d2b815131 |+| 0x1abd827cb31cbdfc |+| 0x1ab8318c3abb1a1f |+| 0x1ab2e09bc25c659a |+| 0x1aad8fab4a00a06d |+| 0x1aa83ebad1a7ca98 |+| done
private theorem cost_10_1 : Band 9 29 10 1 :=
  0x342da872b05fd4e7 |+| 0x3428571f7323ca20 |+| 0x395c2769e2a33c85 |+| 0x3e8ff7b452259e42 |+| 0x43c3c7fec1aaef57 |+| 0x48f7984931332fc4 |+| 0x4e2b6893a0be5f89 |+| 0x535f38de104c7ea6 |+| 0x589309287fdd8d1b |+| 0x5dc6d972ef718ae8 |+| 0x62faa9bd5f08780d |+| 0x682e7a07cea2548a |+| 0x6d624a523e3f205f |+| 0x72961a9caddedb8c |+| 0x77c9eae71d818611 |+| 0x7cfdbb318d271fee |+| 0x82318b7bfccfa923 |+| 0x87655bc66c7b21b0 |+| 0x8c992c10dc298995 |+| 0x91ccfc5b4bdae0d2 |+| done
private theorem cost_10_2 : Band 8 29 10 2 :=
  0x52c9479545d46d48 |+| 0x52c3f6420896ead5 |+| 0x52bea4eecb5ae00e |+| 0x5e47382e5374453f |+| 0x69cfcb6ddb9c5728 |+| 0x75585ead63d315c9 |+| 0x80e0f1ecec188122 |+| 0x8c69852c746c9933 |+| 0x97f2186bfccf5dfc |+| 0xa37aabab8540cf7d |+| 0xaf033eeb0dc0edb6 |+| 0xba8bd22a964fb8a7 |+| 0xc614656a1eed3050 |+| 0xd19cf8a9a79954b1 |+| 0xdd258be9305425ca |+| 0xe8ae1f28b91da39b |+| 0xf436b26841f5ce24 |+| 0xffbf45a7cadca565 |+| 0x10b47d8e753d2295e |+| 0x116d06c26dcd65a0f |+| 0x12258ff6665e93778 |+| done
private theorem cost_10_3 : Band 7 29 10 3 :=
  0x6834959d760bedfd |+| 0x682f4466144d9151 |+| 0x6829f32eb290ac51 |+| 0x6824a1f750d53efd |+| 0x781bbfee9a835265 |+| 0x8812dde5e4578d45 |+| 0x9809fbdd2e51ef9d |+| 0xa80119d47872796d |+| 0xb7f837cbc2b92ab5 |+| 0xc7ef55c30d260375 |+| 0xd7e673ba57b903ad |+| 0xe7dd91b1a2722b5d |+| 0xf7d4afa8ed517a85 |+| 0x107cbcda03856f125 |+| 0x117c2eb9783828f3d |+| 0x127ba098eced454cd |+| 0x137b127861a4c41d5 |+| 0x147a8457d65ea5655 |+| 0x1579f6374b1ae924d |+| 0x16796816bfd98f5bd |+| 0x1778d9f6349a980a5 |+| 0x18784bd5a95e03305 |+| done
private theorem cost_10_4 : Band 6 29 10 4 :=
  0x7471ce52d91366d4 |+| 0x746c7d3752d42fef |+| 0x74672c1bcc9670b6 |+| 0x7461db00465a2929 |+| 0x745c89e4c01f5948 |+| 0x86dbf933372260cf |+| 0x995b6881ae6ec7ee |+| 0xabdad7d026048ea5 |+| 0xbe5a471e9de3b4f4 |+| 0xd0d9b66d160c3adb |+| 0xe35925bb8e7e205a |+| 0xf5d8950a07396571 |+| 0x108580458803e0a20 |+| 0x11ad773a6f98c0e67 |+| 0x12d56e2f573237246 |+| 0x13fd65243ed0435bd |+| 0x15255c192672e58cc |+| 0x164d530e0e1a1db73 |+| 0x17754a02f5c5ebdb2 |+| 0x189d40f7dd764ff89 |+| 0x19c537ecc52b4a0f8 |+| 0x1aed2ee1ace4da1ff |+| 0x1c1525d694a30029e |+| done
private theorem cost_10_5 : Band 5 29 10 5 :=
  0x779a4005d94691ad |+| 0x7794ef062e86808f |+| 0x778f9e0683c7e71d |+| 0x778a4d06d90ac557 |+| 0x7784fc072e4f1b3d |+| 0x777fab078394e8cf |+| 0x8aa641f6429197f5 |+| 0x9dccd8e502069c33 |+| 0xb0f36fd3c1f3f589 |+| 0xc41a06c28259a3f7 |+| 0xd7409db14337a77d |+| 0xea6734a0048e001b |+| 0xfd8dcb8ec65cadd1 |+| 0x110b4627d88a3b09f |+| 0x123daf96c4b630885 |+| 0x13701905b0e9ab583 |+| 0x14a282749d24ab799 |+| 0x15d4ebe3896730ec7 |+| 0x1707555275b13bb0d |+| 0x1839bec16202cbc6b |+| 0x196c28304e5be12e1 |+| 0x1a9e919f3abc7be6f |+| 0x1bd0fb0e27249bf15 |+| 0x1d03647d1394414d3 |+| done
private theorem cost_11_0 : Band 11 23 11 0 :=
  0x1ae749a217c199f9 |+| 0x1ae1fa16b42f20d7 |+| 0x1adcaa8b509f970d |+| 0x1ad75affed12fc9b |+| 0x1ad20b7489895181 |+| 0x1accbbe9260295bf |+| 0x1ac76c5dc27ec955 |+| 0x1ac21cd25efdec43 |+| 0x1abccd46fb7ffe89 |+| 0x1ab77dbb98050027 |+| 0x1ab22e30348cf11d |+| 0x1aacdea4d117d16b |+| done
private theorem cost_11_1 : Band 10 23 11 1 :=
  0x3a06996561804415 |+| 0x3a01496d17efacdb |+| 0x3fd72ea21abd6487 |+| 0x45ad13d71d8e0b8b |+| 0x4b82f90c2061a1e7 |+| 0x5158de412338279b |+| 0x572ec37626119ca7 |+| 0x5d04a8ab28ee010b |+| 0x62da8de02bcd54c7 |+| 0x68b073152eaf97db |+| 0x6e86584a3194ca47 |+| 0x745c3d7f347cec0b |+| 0x7a3222b43767fd27 |+| done
private theorem cost_11_2 : Band 9 23 11 2 :=
  0x60dd34994402f709 |+| 0x60d7e4a0fa70e823 |+| 0x60d294a8b0e050e9 |+| 0x6df05a10e8b6fe15 |+| 0x7b0e1f79209c57f9 |+| 0x882be4e158905e95 |+| 0x9549aa49909311e9 |+| 0xa2676fb1c8a471f5 |+| 0xaf85351a00c47eb9 |+| 0xbca2fa8238f33835 |+| 0xc9c0bfea71309e69 |+| 0xd6de8552a97cb155 |+| 0xe3fc4abae1d770f9 |+| 0xf11a10231a40dd55 |+| done
private theorem cost_11_3 : Band 8 23 11 3 :=
  0x7d92a5608010f619 |+| 0x7d8d5568367d6f87 |+| 0x7d88056feceb60a1 |+| 0x7d82b577a35ac967 |+| 0x9002230ae81af9fb |+| 0xa281909e2d015207 |+| 0xb500fe31720dd18b |+| 0xc7806bc4b7407887 |+| 0xd9ffd957fc9946fb |+| 0xec7f46eb42183ce7 |+| 0xfefeb47e87bd5a4b |+| 0x1117e2211cd889f27 |+| 0x123fd8fa5137a0b7b |+| 0x1367cfd3859919f47 |+| 0x148fc6acb9fcf5a8b |+| done
private theorem cost_11_4 : Band 7 23 11 4 :=
  0x9024a8a16b3e93a7 |+| 0x901f58c4fd2a32dc |+| 0x901a08e88f1749bd |+| 0x9014b90c2105d84a |+| 0x900f692fb2f5de83 |+| 0xa60a45fa5646e5ca |+| 0xbc0522c4f9e14ca9 |+| 0xd1ffff8f9dc51320 |+| 0xe7fadc5a41f2392f |+| 0xfdf5b924e668bed6 |+| 0x113f095ef8b28a415 |+| 0x129eb72ba3031e8ec |+| 0x13fe64f84d5848d5b |+| 0x155e12c4f7b209162 |+| 0x16bdc091a2105f501 |+| 0x181d6e5e4c734b838 |+| done
private theorem cost_11_5 : Band 6 23 11 5 :=
  0x98957663ccd73d6f |+| 0x989026a33a42026b |+| 0x988ad6e2a7ae3f13 |+| 0x98858722151bf367 |+| 0x98803761828b1f67 |+| 0x987ae7a0effbc313 |+| 0xb00af9a048e2a325 |+| 0xc79b0b9fa241d84f |+| 0xdf2b1d9efc196291 |+| 0xf6bb2f9e566941eb |+| 0x10e4b419db131765d |+| 0x125db539d0c71ffe7 |+| 0x13d6b659c682ade89 |+| 0x154fb779bc45c1243 |+| 0x16c8b899b21059b15 |+| 0x1841b9b9a7e2778ff |+| 0x19babad99dbc1ac01 |+| done
private theorem cost_12_0 : Band 12 15 12 0 :=
  0x1ac8d200f9cc1342 |+| 0x1ac383daab31dbab |+| 0x1abe35b45c9a936c |+| done
private theorem cost_12_1 : Band 11 15 12 1 :=
  0x4083cc3da4e77579 |+| 0x407e7da04f0251cc |+| 0x46f677bfe51e4ebf |+| 0x4d6e71df7b3d3b0a |+| done
private theorem cost_12_2 : Band 10 15 12 2 :=
  0x708880c0f0e745b4 |+| 0x708332239b00aa5b |+| 0x707de386451b86ae |+| 0x7f30db172caf7bd5 |+| 0x8de3d2a814521db4 |+| done
private theorem cost_12_3 : Band 9 15 12 3 :=
  0x9578f0b9c0b6f0b9 |+| 0x9573a21c6aceddb4 |+| 0x956e537f14e8425b |+| 0x956904e1bf031eae |+| 0xaa70c22cda5609e1 |+| 0xbf787f77f5cf1c8c |+| done
private theorem cost_12_4 : Band 8 15 12 4 :=
  0xaf52d4e6c3c34b5c |+| 0xaf4d8665495a5e1e |+| 0xaf4837e3cef2e88c |+| 0xaf42e962548ceaa6 |+| 0xaf3d9ae0da28646c |+| 0xc8b3e543854808e6 |+| 0xe22a2fa630b10cf8 |+| done
private theorem cost_12_5 : Band 7 15 12 5 :=
  0xbe18687a26ff2319 |+| 0xbe131a1488155ba2 |+| 0xbe0dcbaee92d0bd7 |+| 0xbe087d494a4633b8 |+| 0xbe032ee3ab60d345 |+| 0xbdfde07e0c7cea7e |+| 0xd9fc7e46a8d4ba47 |+| 0xf5fb1c0f45a4df28 |+| done
private theorem cost_12_6 : Band 6 15 12 6 :=
  0xc1e8096e03aa9f68 |+| 0xc1e2bb24403ffdb8 |+| 0xc1dd6cda7cd6d3b4 |+| 0xc1d81e90b96f215c |+| 0xc1d2d046f608e6b0 |+| 0xc1cd81fd32a423b0 |+| 0xc1c833b36f40d85c |+| 0xde6dfada0d20b314 |+| 0xfb13c200abb395c4 |+| done

private theorem total_le {b j c : ℕ} (hj : j ≤ 12) (hb : b < cutoff j)
    (hc : 2 * c ≤ j) (ht : c ≤ b) (hi : j ≤ b + c) :
    total ⟨b, j, c⟩ ≤ 33450002246275437779 := by
  have hc' : c ≤ j / 2 := by omega
  interval_cases j
  all_goals interval_cases c
  · exact cost_0_0 b (by omega) hb
  · exact cost_1_0 b (by omega) hb
  · exact cost_2_0 b (by omega) hb
  · exact cost_2_1 b (by omega) hb
  · exact cost_3_0 b (by omega) hb
  · exact cost_3_1 b (by omega) hb
  · exact cost_4_0 b (by omega) hb
  · exact cost_4_1 b (by omega) hb
  · exact cost_4_2 b (by omega) hb
  · exact cost_5_0 b (by omega) hb
  · exact cost_5_1 b (by omega) hb
  · exact cost_5_2 b (by omega) hb
  · exact cost_6_0 b (by omega) hb
  · exact cost_6_1 b (by omega) hb
  · exact cost_6_2 b (by omega) hb
  · exact cost_6_3 b (by omega) hb
  · exact cost_7_0 b (by omega) hb
  · exact cost_7_1 b (by omega) hb
  · exact cost_7_2 b (by omega) hb
  · exact cost_7_3 b (by omega) hb
  · exact cost_8_0 b (by omega) hb
  · exact cost_8_1 b (by omega) hb
  · exact cost_8_2 b (by omega) hb
  · exact cost_8_3 b (by omega) hb
  · exact cost_8_4 b (by omega) hb
  · exact cost_9_0 b (by omega) hb
  · exact cost_9_1 b (by omega) hb
  · exact cost_9_2 b (by omega) hb
  · exact cost_9_3 b (by omega) hb
  · exact cost_9_4 b (by omega) hb
  · exact cost_10_0 b (by omega) hb
  · exact cost_10_1 b (by omega) hb
  · exact cost_10_2 b (by omega) hb
  · exact cost_10_3 b (by omega) hb
  · exact cost_10_4 b (by omega) hb
  · exact cost_10_5 b (by omega) hb
  · exact cost_11_0 b (by omega) hb
  · exact cost_11_1 b (by omega) hb
  · exact cost_11_2 b (by omega) hb
  · exact cost_11_3 b (by omega) hb
  · exact cost_11_4 b (by omega) hb
  · exact cost_11_5 b (by omega) hb
  · exact cost_12_0 b (by omega) hb
  · exact cost_12_1 b (by omega) hb
  · exact cost_12_2 b (by omega) hb
  · exact cost_12_3 b (by omega) hb
  · exact cost_12_4 b (by omega) hb
  · exact cost_12_5 b (by omega) hb
  · exact cost_12_6 b (by omega) hb

theorem list_tariff (a : Jn)
    (capacity : 0 < a.B → donorMargin ≤ (gap A + 2) * Gq a)
    (hc : 2 * a.C ≤ a.J) (ht : a.C ≤ a.B) (hi : a.J ≤ a.B + a.C) :
    commonFee a + offCommonFee a + lowFee small < gap A * (Profile.listCap + 1) := by
  rcases a with ⟨b, j, c⟩
  obtain ⟨hj, hb⟩ := limits capacity ht hi
  rw [total_eq]
  exact (total_le hj hb hc ht hi).trans_lt (by decide)

end Koala7000.ProfileList
end Z7000KListTariff
