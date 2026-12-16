import ProximityPrize.SubmissionLower.ScalarPay
import ProximityPrize.SubmissionLower.KListCompanion6978
set_option linter.constructorNameAsVariable false
set_option maxRecDepth 24000
set_option Elab.async false

section Z6978KListTariff
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 24000

namespace Koala6978.ProfileList

open i4 Finset
open P5_8 (Jn Gq donorCaps tariffShape tW)
open P5_8_6 (dNb cofactor_zero cofactor_index emptySum extendSum capRow)
open scoped BigOperators

private theorem excluded {b j n v : ℕ}
    (h : Gq ⟨b, j, 0⟩ = ∑ i ∈ range n, capRow b j i)
    (hs : (∑ i ∈ range n, capRow b j i) = v)
    (hv : 48447 * v < donorMargin) : (gap A + 2) * Gq ⟨b, j, 0⟩ < donorMargin := by
  rw [h, hs]
  exact hv

local notation:65 s:65 " +[" len "," val "]" => extendSum (n := len) (y := val) s rfl

private theorem cutoff_0 : (gap A + 2) * Gq ⟨32, 0, 0⟩ < donorMargin := by
  refine excluded (n := 195) (v := 417463292064) (cofactor_zero 32) ?_ (by decide)
  decide +kernel
private theorem cutoff_1 : (gap A + 2) * Gq ⟨30, 1, 0⟩ < donorMargin := by
  refine excluded (n := 208) (v := 425331198838) (cofactor_index 30 1 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_2 : (gap A + 2) * Gq ⟨29, 2, 0⟩ < donorMargin := by
  refine excluded (n := 215) (v := 417717084564) (cofactor_index 29 2 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_3 : (gap A + 2) * Gq ⟨27, 3, 0⟩ < donorMargin := by
  refine excluded (n := 231) (v := 420395921856) (cofactor_index 27 3 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_4 : (gap A + 2) * Gq ⟨25, 4, 0⟩ < donorMargin := by
  refine excluded (n := 250) (v := 418791251214) (cofactor_index 25 4 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_5 : (gap A + 2) * Gq ⟨22, 5, 0⟩ < donorMargin := by
  refine excluded (n := 284) (v := 422108640355) (cofactor_index 22 5 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_6 : (gap A + 2) * Gq ⟨18, 6, 0⟩ < donorMargin := by
  refine excluded (n := 326) (v := 421326815670) (cofactor_index 18 6 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_7 : (gap A + 2) * Gq ⟨11, 7, 0⟩ < donorMargin := by
  refine excluded (n := 279) (v := 423649912350) (cofactor_index 11 7 (by decide)) ?_ (by decide)
  decide +kernel
private theorem cutoff_8 : (gap A + 2) * Gq ⟨4, 8, 0⟩ < donorMargin := by
  refine excluded (n := 244) (v := 411638205300) (cofactor_index 4 8 (by decide)) ?_ (by decide)
  decide +kernel
private def cutoff : ℕ → ℕ
  | 0 => 32
  | 1 => 30
  | 2 => 29
  | 3 => 27
  | 4 => 25
  | 5 => 22
  | 6 => 18
  | _ => 11

private theorem reject {a : Jn}
    (capacity : 0 < a.B → donorMargin ≤ (gap A + 2) * Gq a) {b j : ℕ}
    (hp : 0 < b) (hB : b ≤ a.B) (hJ : j ≤ a.J)
    (hr : (gap A + 2) * Gq ⟨b, j, 0⟩ < donorMargin) : False :=
  (not_le_of_gt hr) ((capacity (hp.trans_le hB)).trans
    (Nat.mul_le_mul_left _ (dNb hp hB hJ (Nat.zero_le a.C))))

private theorem limits {b j c : ℕ}
    (capacity : 0 < b → donorMargin ≤ (gap A + 2) * Gq ⟨b, j, c⟩)
    (top : c ≤ b) (index : j ≤ b + c) : j ≤ 7 ∧ b < cutoff j := by
  have hj : j ≤ 7 := by
    by_contra! h
    exact reject (a := ⟨b, j, c⟩) capacity (by decide : 0 < 4)
      (show 4 ≤ b by omega) (show 8 ≤ j by omega) cutoff_8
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
  have hp : 0 < cutoff j := by interval_cases j <;> decide
  exact ⟨hj, Nat.lt_of_not_ge fun hb => reject (a := ⟨b, j, c⟩) capacity hp hb le_rfl hc⟩

def lowFee (s : Source) : ℕ := errors A * R₁ s + gap A * H s ^ 2
def regularFee (s : Source) : ℕ :=
  if 16 ≤ s.B ∧ s.B ≤ 17 ∧ s.J = 6 ∧ 2 ≤ s.C ∧ s.C ≤ 3 then gap A * ScalarRecover.price
  else errors A * (2 * R₂ s) + gap A * s.B
def commonFee (a : Jn) : ℕ :=
  lowFee (tariffShape a) + if a.C = 0 then 0 else regularFee (tariffShape a)

def offCommonFee (a : Jn) : ℕ :=
  errors A * properDegree a + gap A * componentCap a

private def total (a : Jn) : ℕ :=
  commonFee a + offCommonFee a + lowFee (residual a)

private def Band (b stop j c : ℕ) : Prop :=
  ∀ i, b ≤ i → i < stop → total ⟨i, j, c⟩ ≤ 5303135080633989506

private theorem done {b j c : ℕ} : Band b b j c := by
  intro i hl hu
  omega

private theorem bandCons {b stop j c v : ℕ}
    (he : total ⟨b, j, c⟩ = v) (hv : v ≤ 5303135080633989506)
    (ht : Band (b + 1) stop j c) : Band b stop j c := by
  intro i hl hu
  by_cases h : i = b
  · rwa [h, he]
  · exact ht i (by omega) hu

local notation:65 val:66 " |+| " tail:65 => bandCons (v := val) rfl (by decide) tail


private theorem cost_0_0 : Band 0 32 0 0 :=
  0x3d5b948491ec424 |+| 0x3d3276d171756c2 |+| 0x3d09591e51163da |+| 0x3ce03c859b4715d |+| 0x3cb71fece5a73d4 |+| 0x3c8e03543036b3f |+| 0x3c64e6bb7af579e |+| 0x3c3bca22c5e38f1 |+| 0x3c12ad8a1100f38 |+| 0x3be990f15c4da73 |+| 0x3bc07458a7c9aa2 |+| 0x3b9757bff374fc5 |+| 0x3b6e3b273f4f9dc |+| 0x3b451e8e8b598e7 |+| 0x3b1c01f5d792ce6 |+| 0x3af2e55d23fb5d9 |+| 0x3ac9c8c470933c0 |+| 0x3aa0ac2bbd5a69b |+| 0x3a778f930a50e6a |+| 0x3a4e72fa5776b2d |+| 0x3a255661a4cbce4 |+| 0x39fc39c8f25038f |+| 0x39d31d304003f2e |+| 0x39aa00978de6fc1 |+| 0x3980e3fedbf9548 |+| 0x3957c7662a3afc3 |+| 0x392eaacd78abf32 |+| 0x39058e34c74c395 |+| 0x38dc719c161bcec |+| 0x38b35503651ab37 |+| 0x388a386ab448e76 |+| 0x38611bd203a66a9 |+| done
private theorem cost_1_0 : Band 1 30 1 0 :=
  0x3c6d2cb27237d46 |+| 0x3c4418c4affba86 |+| 0x3c1b05f1584f831 |+| 0x3bf1f31e00d2ad0 |+| 0x3bc8e04aa985263 |+| 0x3b9fcd775266eea |+| 0x3b76baa3fb78065 |+| 0x3b4da7d0a4b86d4 |+| 0x3b2494fd4e28237 |+| 0x3afb8229f7c728e |+| 0x3ad26f56a1957d9 |+| 0x3aa95c834b93218 |+| 0x3a8049aff5c014b |+| 0x3a5736dca01c572 |+| 0x3a2e24094aa7e8d |+| 0x3a051135f562c9c |+| 0x39dbfe62a04cf9f |+| 0x39b2eb8f4b66796 |+| 0x3989d8bbf6af481 |+| 0x3960c5e8a227660 |+| 0x3937b3154dced33 |+| 0x390ea041f9a58fa |+| 0x38e58d6ea5ab9b5 |+| 0x38bc7a9b51e0f64 |+| 0x389367c7fe45a07 |+| 0x386a54f4aad999e |+| 0x38414221579ce29 |+| 0x38182f4e048f7a8 |+| 0x37ef1c7ab1b161b |+| done
private theorem cost_2_0 : Band 2 29 2 0 :=
  0x3b7e6743a15f0e6 |+| 0x3b555eff60eacf1 |+| 0x3b2c56bb20a5df0 |+| 0x3b034e76e0903e3 |+| 0x3ada4632a0a9eca |+| 0x3ab13dee60f2ea5 |+| 0x3a8835aa216b374 |+| 0x3a5f2d65e212d37 |+| 0x3a362521a2e9bee |+| 0x3a0d1cdd63eff99 |+| 0x39e414992525838 |+| 0x39bb0c54e68a5cb |+| 0x39920410a81e852 |+| 0x3968fbcc69e1fcd |+| 0x393ff3882bd4c3c |+| 0x3916eb43edf6d9f |+| 0x38ede2ffb0483f6 |+| 0x38c4dabb72c8f41 |+| 0x389bd2773578f80 |+| 0x3872ca32f8584b3 |+| 0x3849c1eebb66eda |+| 0x3820b9aa7ea4df5 |+| 0x37f7b1664212204 |+| 0x37cea92205aeb07 |+| 0x37a5a0ddc97a8fe |+| 0x377c98998d75be9 |+| 0x3753905551a03c8 |+| done
private theorem cost_2_1 : Band 1 29 2 1 :=
  0x3dcbeb5c4f563c4 |+| 0x3da2e2c75d66d9c |+| 0x40500e4fb54828c |+| 0x42fd39d80d58c70 |+| 0x45aa65606598b48 |+| 0x485790e8be07f14 |+| 0x4b04bc7116a67d4 |+| 0x4db1e7f96f74588 |+| 0x505f1381c871830 |+| 0x530c3f0a219dfcc |+| 0x55b96a927af9c5c |+| 0x5866961ad484de0 |+| 0x5b13c1a32e3f458 |+| 0x5dc0ed2b8828fc4 |+| 0x606e18b3e242024 |+| 0x631b443c3c8a578 |+| 0x65c86fc49701fc0 |+| 0x68759b4cf1a8efc |+| 0x6b22c6d54c7f32c |+| 0x6dcff25da784c50 |+| 0x707d1de602b9a68 |+| 0x732a496e5e1dd74 |+| 0x75d774f6b9b1574 |+| 0x7884a07f1574268 |+| 0x7b31cc077166450 |+| 0x7ddef78fcd87b2c |+| 0x808c231829d86fc |+| 0x83394ea086587c0 |+| done
private theorem cost_3_0 : Band 3 27 3 0 :=
  0x3a903258d3a42bd |+| 0x3a67347b52b883c |+| 0x3a3e369dd1fc2af |+| 0x3a1538c0516f216 |+| 0x39ec3ae2d111671 |+| 0x39c33d0550e2fc0 |+| 0x399a3f27d0e3e03 |+| 0x3971414a511413a |+| 0x3948436cd173965 |+| 0x391f458f5202684 |+| 0x38f647b1d2c0897 |+| 0x38cd49d453adf9e |+| 0x38a44bf6d4cab99 |+| 0x387b4e195616c88 |+| 0x3852503bd79226b |+| 0x3829525e593cd42 |+| 0x38005480db16d0d |+| 0x37d756a35d201cc |+| 0x37ae58c5df58b7f |+| 0x37855ae861c0a26 |+| 0x375c5d0ae457dc1 |+| 0x37335f2d671e650 |+| 0x370a614fea143d3 |+| 0x36e163726d3964a |+| done
private theorem cost_3_1 : Band 2 27 3 1 :=
  0x4b0cbc975d83bea |+| 0x4ae3bdc7c9cf064 |+| 0x57564423e7dcc78 |+| 0x63c8ca800619d80 |+| 0x703b50dc248637c |+| 0x7cadd7384321e6c |+| 0x89205d9461ece50 |+| 0x9592e3f080e7328 |+| 0xa2056a4ca010cf4 |+| 0xae77f0a8bf69bb4 |+| 0xbaea7704def1f68 |+| 0xc75cfd60fea9810 |+| 0xd3cf83bd1e905ac |+| 0xe0420a193ea683c |+| 0xecb490755eebfc0 |+| 0xf92716d17f60c38 |+| 0x105999d2da004da4 |+| 0x1120c2389c0d8404 |+| 0x11e7ea9e5e1daf58 |+| 0x12af13042030cfa0 |+| 0x13763b69e246e4dc |+| 0x143d63cfa45fef0c |+| 0x15048c35667bee30 |+| 0x15cbb49b289ae248 |+| 0x1692dd00eabccb54 |+| done
private theorem cost_4_0 : Band 4 25 4 0 :=
  0x399186ae2decd18 |+| 0x396894cadeb387b |+| 0x393fa2e78fa98d2 |+| 0x3916b10440cee1d |+| 0x38edbf20f22385c |+| 0x38c4cd3da3a778f |+| 0x389bdb5a555abb6 |+| 0x3872e977073d4d1 |+| 0x3849f793b94f2e0 |+| 0x382105b06b905e3 |+| 0x37f813cd1e00dda |+| 0x37cf21e9d0a0ac5 |+| 0x37a63006836fca4 |+| 0x377d3e23366e377 |+| 0x37544c3fe99bf3e |+| 0x372b5a5c9cf8ff9 |+| 0x3702687950855a8 |+| 0x36d97696044104b |+| 0x36b084b2b82bfe2 |+| 0x368792cf6c4646d |+| 0x365ea0ec208fdec |+| done
private theorem cost_4_1 : Band 3 25 4 1 :=
  0x62b3e15ffdc1750 |+| 0x628aed1f815c4a4 |+| 0x79137f270c4cc34 |+| 0x8f9c112e976c8b8 |+| 0xa624a33622bba30 |+| 0xbcad353dae3a09c |+| 0xd335c74539e7bfc |+| 0xe9be594cc5c4c50 |+| 0x10046eb5451d1198 |+| 0x116cf7d5bde0cbd4 |+| 0x12d580f636a77b04 |+| 0x143e0a16af711f28 |+| 0x15a69337283db840 |+| 0x170f1c57a10d464c |+| 0x1877a57819dfc94c |+| 0x19e02e9892b54140 |+| 0x1b48b7b90b8dae28 |+| 0x1cb140d984691004 |+| 0x1e19c9f9fd4766d4 |+| 0x1f82531a7628b298 |+| 0x20eadc3aef0cf350 |+| 0x2253655b67f428fc |+| done
private theorem cost_4_2 : Band 2 25 4 2 :=
  0x75b5bed3137d1aa |+| 0x758ccb5c50152bc |+| 0x7563d7e58cc4e48 |+| 0x96531aef070f810 |+| 0xb7425df88246a9c |+| 0xd831a101fe6a5ec |+| 0xf920e40b7b7aa00 |+| 0x11a102714f9776d8 |+| 0x13aff6a1e7860c74 |+| 0x15beead27f836ad4 |+| 0x17cddf03178f91f8 |+| 0x19dcd333afaa81e0 |+| 0x1bebc76447d43a8c |+| 0x1dfabb94e00cbbfc |+| 0x2009afc578540630 |+| 0x2218a3f610aa1928 |+| 0x24279826a90ef4e4 |+| 0x26368c5741829964 |+| 0x28458087da0506a8 |+| 0x2a5474b872963cb0 |+| 0x2c6368e90b363b7c |+| 0x2e725d19a3e5030c |+| 0x3081514a3ca29360 |+| done
private theorem cost_5_0 : Band 5 22 5 0 :=
  0x38a3a2c484d3d6f |+| 0x387abb47f523246 |+| 0x3851d3cb65a1c11 |+| 0x3828ec4ed64fad0 |+| 0x380004d2472ce83 |+| 0x37d71d55b83972a |+| 0x37ae35d929754c5 |+| 0x37854e5c9ae0754 |+| 0x375c66e00c7aed7 |+| 0x37337f637e44b4e |+| 0x370a97e6f03dcb9 |+| 0x36e1b06a6266318 |+| 0x36b8c8edd4bde6b |+| 0x368fe1714744eb2 |+| 0x3666f9f4b9fb3ed |+| 0x363e12782ce0e1c |+| 0x36152afb9ff5d3f |+| done
private theorem cost_5_1 : Band 4 22 5 1 :=
  0x8471968633f45ea |+| 0x8448ac0b15c9de0 |+| 0xa4e748f454882b4 |+| 0xc585e5dd9375c7c |+| 0xe62482c6d292b38 |+| 0x106c31fb011deee8 |+| 0x12761bc99515a78c |+| 0x1480059829105524 |+| 0x1689ef66bd0df7b0 |+| 0x1893d935510e8f30 |+| 0x1a9dc303e5121ba4 |+| 0x1ca7acd279189d0c |+| 0x1eb196a10d221368 |+| 0x20bb806fa12e7eb8 |+| 0x22c56a3e353ddefc |+| 0x24cf540cc9503434 |+| 0x26d93ddb5d657e60 |+| 0x28e327a9f17dbd80 |+| done
private theorem cost_5_2 : Band 3 22 5 2 :=
  0xbf2a28399aff1fe |+| 0xbf013e8835d1db2 |+| 0xbed854d6d0bc3e0 |+| 0xf8adf2cb21f858c |+| 0x1328390bf7420ffc |+| 0x16c592eb3c736330 |+| 0x1a62ecca81b37f28 |+| 0x1e0046a9c70263e4 |+| 0x219da0890c601164 |+| 0x253afa6851cc87a8 |+| 0x28d854479747c6b0 |+| 0x2c75ae26dcd1ce7c |+| 0x30130806226a9f0c |+| 0x33b061e568123860 |+| 0x374dbbc4adc89a78 |+| 0x3aeb15a3f38dc554 |+| 0x3e886f833961b8f4 |+| 0x4225c9627f447558 |+| 0x45c32341c535fa80 |+| done
private theorem cost_6_0 : Band 6 18 6 0 :=
  0x37a549ae75e82ba |+| 0x377c6e2c17e9d75 |+| 0x375392a9ba1ad24 |+| 0x372ab7275c7b1c7 |+| 0x3701dba4ff0ab5e |+| 0x36d90022a1c99e9 |+| 0x36b024a044b7d68 |+| 0x3687491de7d55db |+| 0x365e6d9b8b22342 |+| 0x363592192e9e59d |+| 0x360cb696d249cec |+| 0x35e3db14762492f |+| done
private theorem cost_6_1 : Band 5 18 6 1 :=
  0xb034d56786700d8 |+| 0xb00bf64538a9fe0 |+| 0xdac09fa39d5fe68 |+| 0x10575490202451e4 |+| 0x13029f2606759a54 |+| 0x15ade9bbecc9d7b8 |+| 0x18593451d3210a10 |+| 0x1b047ee7b97b315c |+| 0x1dafc97d9fd84d9c |+| 0x205b141386385ed0 |+| 0x23065ea96c9b64f8 |+| 0x25b1a93f53016014 |+| 0x285cf3d5396a5024 |+| done
private theorem cost_6_2 : Band 4 18 6 2 :=
  0x122769552b2f7c72 |+| 0x1224db630651a100 |+| 0x12224d70e1754008 |+| 0x1753180c4e637df0 |+| 0x1c83e2a7bb60849c |+| 0x21b4ad43286c540c |+| 0x26e577de9586ec40 |+| 0x2c16427a02b04d38 |+| 0x31470d156fe876f4 |+| 0x3677d7b0dd2f6974 |+| 0x3ba8a24c4a8524b8 |+| 0x40d96ce7b7e9a8c0 |+| 0x499885423519f982 |+| 0x49966d8f25690d35 |+| done
private theorem cost_6_3 : Band 3 18 6 3 :=
  0x13fdf3701de72ce3 |+| 0x13fb658a9499252f |+| 0x13f8d7a50b4c97f5 |+| 0x13f649bf82018535 |+| 0x19cd8048f3d5814b |+| 0x1fa4b6d265cfedc5 |+| 0x257bed5bd7f0caa3 |+| 0x2b5323e54a3817e5 |+| 0x312a5a6ebca5d58b |+| 0x370190f82f3a0395 |+| 0x3cd8c781a1f4a203 |+| 0x42affe0b14d5b0d5 |+| 0x4887349487dd300b |+| 0x49985ef1893e6ffb |+| 0x4996486a8ba5d524 |+| done
private theorem cost_7_0 : Band 7 11 7 0 :=
  0x36b7b6c5f171191 |+| 0x368ee5aa52fb5c0 |+| 0x3666148eb4b4ee3 |+| 0x363d4373169dcfa |+| done
private theorem cost_7_1 : Band 6 11 7 1 :=
  0xe61edc84c9cf592 |+| 0xe5f60727da43f3c |+| 0x11ac0bb67f2c7b08 |+| 0x14f8b6fa80b7abc8 |+| 0x1845623e8245d17c |+| done
private theorem cost_7_2 : Band 5 11 7 2 :=
  0x19efa92e071aaada |+| 0x19ed1bd838207a0a |+| 0x19ea8e826927c3b4 |+| 0x20aec9cd625f2fa0 |+| 0x277305185ba56450 |+| 0x2e37406354fa61c4 |+| done
private theorem cost_7_3 : Band 4 11 7 3 :=
  0x1f2ea516ee4779a3 |+| 0x1f2c17cdbadd1c91 |+| 0x1f298a84877439f9 |+| 0x1f26fd3b540cd1db |+| 0x277ea9c595032d25 |+| 0x2fd6564fd61ff8d3 |+| 0x382e02da176334e5 |+| done

private theorem total_le {b j c : ℕ} (hj : j ≤ 7) (hb : b < cutoff j)
    (hc : 2 * c ≤ j) (ht : c ≤ b) (hi : j ≤ b + c) :
    total ⟨b, j, c⟩ ≤ 5303135080633989506 := by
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

theorem list_tariff (a : Jn)
    (capacity : 0 < a.B → donorMargin ≤ (gap A + 2) * Gq a)
    (hc : 2 * a.C ≤ a.J) (ht : a.C ≤ a.B) (hi : a.J ≤ a.B + a.C) :
    commonFee a + offCommonFee a + lowFee (residual a) < gap A * (Profile.listCap + 1) := by
  rcases a with ⟨b, j, c⟩
  obtain ⟨hj, hb⟩ := limits capacity ht hi
  exact (total_le hj hb hc ht hi).trans_lt (by decide)

end Koala6978.ProfileList
end Z6978KListTariff
