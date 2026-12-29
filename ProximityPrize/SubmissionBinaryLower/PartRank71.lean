import ProximityPrize.SubmissionBinaryLower.LevelFlat71
import ProximityPrize.SubmissionBinaryLower.MassSeedG69
set_option Elab.async false
set_option linter.all false
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 7200
namespace ProximityPrize.SubmissionBinaryLower.ucG.u57
open Polynomial ucw
open scoped Classical BigOperators
noncomputable section
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {η:BF64 →+* F} {p:F[X]}
local notation "Split" => Frame S 256 8192 (linear η high6) (linear η low6) p
private def uAWA:uk4.Certificate 6 2 high6:=
 ⟨[elt 0xe043707db814929a,elt 0x230439627b5dc3b8],
  [elt 0x272c0cdcae7ce354,elt 0xd4b41ea3869d7438],by decide,by decide,by decide +kernel,by decide +kernel⟩
section
local notation "Ix" => Fin 7 ⊕ Fin 1
private def u1u : Ix -> List BF64
 | .inl i => ![[elt 0x185b1d9873d4d966,elt 0xd4e8b4f4b5c02ae3,elt 0x2b9f7dd4041f9fd4,elt 0xf0b520d9887a641d,elt 0xcb47e8d0add346a8,elt 0xa0a79d6a244bcd59,elt 0x40784cb6fba267d8,elt 0xea3cb035d7f01d85],[elt 0x351ebd71642e6f27,elt 0x5743662ee0d6a0fe,elt 0x948b7943bae9645a,elt 0x4b2add59825e25e0,elt 0xf7ace8c2a99aa984,elt 0x64de46b96c75f003,elt 0xd55badbcddaf84b1,elt 0x484fad997344ccad],[elt 0x4f823455a5e20ca5,elt 0x73f9cb870ac5362e,elt 0x986fdfa90e610e77,elt 0x233bb0323b2a1386,elt 0x6ab57ed7f2f9370f,elt 0xfe538ee5da36f84f,elt 0xd81176e995eda475,elt 0x48590cdbbdd92c04],[elt 0x4ed68c28b0c43920,elt 0x9f8eb6181ef64e9b,elt 0x917c863a460c8f99,elt 0x3bec44d474ce29fb,elt 0xfd39d5268fc8d399,elt 0x8d4efc3dd9389549,elt 0x5dcc5d246b98fcd5,elt 0xff5a960207698e02],[elt 0x424a3cbaf19875f1,elt 0xf4d4115ffd275d35,elt 0x5a89d51ebe36a42f,elt 0xf0c9745c75fe9625,elt 0xf7bae70127f64db4,elt 0x9d10895f783316d,elt 0xd0ad6bfe82035d4d,elt 0x659d983444142319],[elt 0x6d3c3e4a45bb1360,elt 0xd2965373db486c95,elt 0x7a09a4c8fc4b29e7,elt 0x534df6c6e72c7678,elt 0xf5df5c018badcd0a,elt 0xb52f6143ba069b31,elt 0xaec4d617eafed547,elt 0x1d08d24c616bede0],[elt 0x3e695a8b38310417,elt 0xb206bdce583d90cf,elt 0xa79d679a5e9ca532,elt 0x2929a8e588eede80,elt 0x3c3fc4c8fd0191b0,elt 0xc1e25096f227ab0b,elt 0xe310ba2c749af530,elt 0xbf0c091c07fd09d4]] i
 | .inr _ => [elt 0x93ba783d565fd8a,elt 0x3be25506ad4f2a27,elt 0x99611aee95def43a,elt 0x2931dba06f4fcdf5,elt 0xd175a88c2a02d6c5,elt 0x49b8d7c6b6af21a7,elt 0xd019d280d33dbf2a,elt 0x9f65bb503b8b47f6]
private theorem col0_0: labels 6 0 low6 high6 (Sum.inl 0)=[elt 0xd1a5130963a5418d,elt 0xe4eb500ca8e7e954,elt 0x60b3545d0fa0453e,elt 0x5b97c47763182a81,elt 0x57ae11b595aedc48,elt 0x89ac285eb45d26d2,elt 0xabe6d8e0784ce5e9,elt 0x2475e42db56f0e73]:=by decide +kernel
private theorem col0_1: labels 6 0 low6 high6 (Sum.inl 1)=[elt 0,elt 0x7f18e9ba0b7646cb,elt 0x59f74ea3ff411621,elt 0xdc53f376baa0a924,elt 0xb9b4db8075f586dd,elt 0xebd0ef484a4da6f0,elt 0x83cdba216ed5fd42,elt 0xbff00d8b39d6481b,elt 0x28a0d2f91de47e6e]:=by decide +kernel
private theorem col0_2: labels 6 0 low6 high6 (Sum.inl 2)=[elt 0,elt 0,elt 0xc04208d30ac9e1f2,elt 0xf88916c7b60ea86d,elt 0x2935ef704337c28d,elt 0xa4cce3a62da5910b,elt 0xaf47b565f12e381,elt 0xd424267ce4fd7c45,elt 0xb5415614172dc7a8,elt 0x6b97f8177e3f158f]:=by decide +kernel
private theorem col0_3: labels 6 0 low6 high6 (Sum.inl 3)=[elt 0,elt 0,elt 0,elt 0x7045e02d52c63e32,elt 0x44d2c68f5e9b65d7,elt 0x7ade73b94b028751,elt 0xa9e633665d70adc3,elt 0x17fe07b595b3eadd,elt 0x3ea038e1788dd020,elt 0xb7bfb44bfac95eaa,elt 0xcfe5df9500d15a89]:=by decide +kernel
private theorem col0_4: labels 6 0 low6 high6 (Sum.inl 4)=[elt 0,elt 0,elt 0,elt 0,elt 0xd605e1b819546e74,elt 0xa0e32a2e65cb9609,elt 0xd1ee6c198764a0c1,elt 0xbb8d08dc33278d83,elt 0x5bd145195585e7fa,elt 0x655aec5120c7181b,elt 0xe385e040a7e5f2a9,elt 0x77004cad7d459aab]:=by decide +kernel
private theorem col0_5: labels 6 0 low6 high6 (Sum.inl 5)=[elt 0,elt 0,elt 0,elt 0,elt 0,elt 0x6b9d10bc0849a491,elt 0xb8164c322bb86b07,elt 0x2b090f0d9f704d9b,elt 0xb4b4c37e46962c2f,elt 0xbca12b0be5be4884,elt 0xd9aafdbe1a31aa45,elt 0x586495bd4905f400,elt 0xd3961010f632ef35]:=by decide +kernel
private theorem col0_6: labels 6 0 low6 high6 (Sum.inl 6)=[elt 0,elt 0,elt 0,elt 0,elt 0,elt 0,elt 0xdaf1cc2a5f16f16a,elt 0xb5855f9da3357723,elt 0x2be213db1756462e,elt 0xa6a2f7a37426c413,elt 0xe467e94f7af746fd,elt 0x6c99afaa4429a04c,elt 0xbd80dda78fbdb070,elt 0x3e65dfd84f551e50]:=by decide +kernel
private theorem col0_7: labels 6 0 low6 high6 (Sum.inr 0)=[elt 90132330843689587,elt 0x8fa597a3dc8b4b43,elt 0x58f0a3a702d50ccd,elt 0x1359beb49b70c253,elt 0x2b240e1b9c128cca,elt 0x388789c4198c7add,elt 0x5bbcc9bdb68444c8,elt 0x67547a6d39570ecb,elt 0x63245d7bd1e71cf2,elt 0x45429eed535102ec,elt 0x997df94ea5cdf4fa,elt 0x1b1165c97b8257ff,elt 0xba9010faa2cdd07,elt 1]:=by decide +kernel
private theorem row0_0:∀ t:Ix,dot 0 (u1u (Sum.inl 0)) (labels 6 0 low6 high6 t)=
  if (Sum.inl 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[col0_0];decide +kernel
 ·erw[col0_1];decide +kernel
 ·erw[col0_2];decide +kernel
 ·erw[col0_3];decide +kernel
 ·erw[col0_4];decide +kernel
 ·erw[col0_5];decide +kernel
 ·erw[col0_6];decide +kernel
 ·erw[col0_7];decide +kernel
private theorem row0_1:∀ t:Ix,dot 0 (u1u (Sum.inl 1)) (labels 6 0 low6 high6 t)=
  if (Sum.inl 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[col0_0];decide +kernel
 ·erw[col0_1];decide +kernel
 ·erw[col0_2];decide +kernel
 ·erw[col0_3];decide +kernel
 ·erw[col0_4];decide +kernel
 ·erw[col0_5];decide +kernel
 ·erw[col0_6];decide +kernel
 ·erw[col0_7];decide +kernel
private theorem row0_2:∀ t:Ix,dot 0 (u1u (Sum.inl 2)) (labels 6 0 low6 high6 t)=
  if (Sum.inl 2)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[col0_0];decide +kernel
 ·erw[col0_1];decide +kernel
 ·erw[col0_2];decide +kernel
 ·erw[col0_3];decide +kernel
 ·erw[col0_4];decide +kernel
 ·erw[col0_5];decide +kernel
 ·erw[col0_6];decide +kernel
 ·erw[col0_7];decide +kernel
private theorem row0_3:∀ t:Ix,dot 0 (u1u (Sum.inl 3)) (labels 6 0 low6 high6 t)=
  if (Sum.inl 3)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[col0_0];decide +kernel
 ·erw[col0_1];decide +kernel
 ·erw[col0_2];decide +kernel
 ·erw[col0_3];decide +kernel
 ·erw[col0_4];decide +kernel
 ·erw[col0_5];decide +kernel
 ·erw[col0_6];decide +kernel
 ·erw[col0_7];decide +kernel
private theorem row0_4:∀ t:Ix,dot 0 (u1u (Sum.inl 4)) (labels 6 0 low6 high6 t)=
  if (Sum.inl 4)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[col0_0];decide +kernel
 ·erw[col0_1];decide +kernel
 ·erw[col0_2];decide +kernel
 ·erw[col0_3];decide +kernel
 ·erw[col0_4];decide +kernel
 ·erw[col0_5];decide +kernel
 ·erw[col0_6];decide +kernel
 ·erw[col0_7];decide +kernel
private theorem row0_5:∀ t:Ix,dot 0 (u1u (Sum.inl 5)) (labels 6 0 low6 high6 t)=
  if (Sum.inl 5)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[col0_0];decide +kernel
 ·erw[col0_1];decide +kernel
 ·erw[col0_2];decide +kernel
 ·erw[col0_3];decide +kernel
 ·erw[col0_4];decide +kernel
 ·erw[col0_5];decide +kernel
 ·erw[col0_6];decide +kernel
 ·erw[col0_7];decide +kernel
private theorem row0_6:∀ t:Ix,dot 0 (u1u (Sum.inl 6)) (labels 6 0 low6 high6 t)=
  if (Sum.inl 6)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[col0_0];decide +kernel
 ·erw[col0_1];decide +kernel
 ·erw[col0_2];decide +kernel
 ·erw[col0_3];decide +kernel
 ·erw[col0_4];decide +kernel
 ·erw[col0_5];decide +kernel
 ·erw[col0_6];decide +kernel
 ·erw[col0_7];decide +kernel
private theorem row0_7:∀ t:Ix,dot 0 (u1u (Sum.inr 0)) (labels 6 0 low6 high6 t)=
  if (Sum.inr 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[col0_0];decide +kernel
 ·erw[col0_1];decide +kernel
 ·erw[col0_2];decide +kernel
 ·erw[col0_3];decide +kernel
 ·erw[col0_4];decide +kernel
 ·erw[col0_5];decide +kernel
 ·erw[col0_6];decide +kernel
 ·erw[col0_7];decide +kernel
theorem uDCP (f:Split) (ed:S.e.natDegree=0)
 (dy:S.U.natDegree=128):Cut S 64:=by
 have d:=f.jd
 have t:=f.top
 apply u1d η low6 high6 6 0 6 7 0 8 f ed (by omega)
  (by omega) (by omega) (by omega) (by decide) u1u
 ·rintro (i|i)<;>fin_cases i<;>decide
 rintro (i|i)<;>fin_cases i
 ·exact row0_0
 ·exact row0_1
 ·exact row0_2
 ·exact row0_3
 ·exact row0_4
 ·exact row0_5
 ·exact row0_6
 ·exact row0_7
end
section
local notation "Ix" => Fin 6 ⊕ Fin 1
private def u4B : Ix -> List BF64
 | .inl i => ![[elt 0x5d7c7a7abc3c4de6,elt 0x7357a96b05597421,elt 0x8b3d78671ccb0681,elt 0xca437c9aa86313f8,elt 0xeea82ce4a6d7b4c9,elt 0x854d715bf95d2070,elt 0x511db29ced98b766],[elt 0x7b0f4709c7206d0a,elt 0xbd1d373e053984cf,elt 0x7772f337d5503569,elt 0x9267a64b08d7fdee,elt 0xa050af3151261eac,elt 0x17792279303d4fe3,elt 0x8318f4c87fec9c40],[elt 0x16216e5711ab0139,elt 0x861bfdc4c0afa226,elt 0x4d0075250c3f073f,elt 0xe140105b0c4099f8,elt 0x6cf3fcd6b815e19,elt 0xbb25d80652d55730,elt 0xefdc8c34cd8d19b9],[elt 0xbd72a499655f8aab,elt 0xd143dd86d93efc30,elt 0x8c0c54b91b50f139,elt 0x648dd907d903280,elt 0x70f4c836558ffdde,elt 0xed49fd46370ea943,elt 0x5b11c5fe59127653],[elt 0xa5ac1624891a9185,elt 0xf81599d8fd273862,elt 0xb4ff0a2e0ae7495b,elt 0xc414bca8b55e5d47,elt 0x1fb0ba5b98e2e63,elt 0x55187312e230ed5b,elt 0x782a6ea3f80676ce],[elt 0xf49492c61fb6998b,elt 0x3a415d47a0693788,elt 0x43c87108a3b58f71,elt 0x1bac67482c1fc67f,elt 0x395a965fcd0553bc,elt 0xb85c986022eb98cb,elt 0xb3108f14b25124d3]] i
 | .inr _ => [elt 0xe583015451f69500,elt 0xe9574afd4f726d62,elt 0xb28ad420c0e64d5a,elt 0xa1ab65a1007a80d8,elt 0x386f0b5b0bb2128f,elt 0xe82d6cf646d9da47,elt 0x1572008f25278899]
private theorem col1_0: labels 5 0 low6 high6 (Sum.inl 0)=[elt 0xd1a5130963a5418d,elt 0xe4eb500ca8e7e954,elt 0x60b3545d0fa0453e,elt 0x5b97c47763182a81,elt 0x57ae11b595aedc48,elt 0x89ac285eb45d26d2,elt 0xabe6d8e0784ce5e9,elt 0x2475e42db56f0e73]:=by decide +kernel
private theorem col1_1: labels 5 0 low6 high6 (Sum.inl 1)=[elt 0,elt 0x7f18e9ba0b7646cb,elt 0x59f74ea3ff411621,elt 0xdc53f376baa0a924,elt 0xb9b4db8075f586dd,elt 0xebd0ef484a4da6f0,elt 0x83cdba216ed5fd42,elt 0xbff00d8b39d6481b,elt 0x28a0d2f91de47e6e]:=by decide +kernel
private theorem col1_2: labels 5 0 low6 high6 (Sum.inl 2)=[elt 0,elt 0,elt 0xc04208d30ac9e1f2,elt 0xf88916c7b60ea86d,elt 0x2935ef704337c28d,elt 0xa4cce3a62da5910b,elt 0xaf47b565f12e381,elt 0xd424267ce4fd7c45,elt 0xb5415614172dc7a8,elt 0x6b97f8177e3f158f]:=by decide +kernel
private theorem col1_3: labels 5 0 low6 high6 (Sum.inl 3)=[elt 0,elt 0,elt 0,elt 0x7045e02d52c63e32,elt 0x44d2c68f5e9b65d7,elt 0x7ade73b94b028751,elt 0xa9e633665d70adc3,elt 0x17fe07b595b3eadd,elt 0x3ea038e1788dd020,elt 0xb7bfb44bfac95eaa,elt 0xcfe5df9500d15a89]:=by decide +kernel
private theorem col1_4: labels 5 0 low6 high6 (Sum.inl 4)=[elt 0,elt 0,elt 0,elt 0,elt 0xd605e1b819546e74,elt 0xa0e32a2e65cb9609,elt 0xd1ee6c198764a0c1,elt 0xbb8d08dc33278d83,elt 0x5bd145195585e7fa,elt 0x655aec5120c7181b,elt 0xe385e040a7e5f2a9,elt 0x77004cad7d459aab]:=by decide +kernel
private theorem col1_5: labels 5 0 low6 high6 (Sum.inl 5)=[elt 0,elt 0,elt 0,elt 0,elt 0,elt 0x6b9d10bc0849a491,elt 0xb8164c322bb86b07,elt 0x2b090f0d9f704d9b,elt 0xb4b4c37e46962c2f,elt 0xbca12b0be5be4884,elt 0xd9aafdbe1a31aa45,elt 0x586495bd4905f400,elt 0xd3961010f632ef35]:=by decide +kernel
private theorem col1_6: labels 5 0 low6 high6 (Sum.inr 0)=[elt 90132330843689587,elt 0x8fa597a3dc8b4b43,elt 0x58f0a3a702d50ccd,elt 0x1359beb49b70c253,elt 0x2b240e1b9c128cca,elt 0x388789c4198c7add,elt 0x5bbcc9bdb68444c8,elt 0x67547a6d39570ecb,elt 0x63245d7bd1e71cf2,elt 0x45429eed535102ec,elt 0x997df94ea5cdf4fa,elt 0x1b1165c97b8257ff,elt 0xba9010faa2cdd07,elt 1]:=by decide +kernel
private theorem row1_0:∀ t:Ix,dot 1 (u4B (Sum.inl 0)) (labels 5 0 low6 high6 t)=
  if (Sum.inl 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[col1_0];decide +kernel
 ·erw[col1_1];decide +kernel
 ·erw[col1_2];decide +kernel
 ·erw[col1_3];decide +kernel
 ·erw[col1_4];decide +kernel
 ·erw[col1_5];decide +kernel
 ·erw[col1_6];decide +kernel
private theorem row1_1:∀ t:Ix,dot 1 (u4B (Sum.inl 1)) (labels 5 0 low6 high6 t)=
  if (Sum.inl 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[col1_0];decide +kernel
 ·erw[col1_1];decide +kernel
 ·erw[col1_2];decide +kernel
 ·erw[col1_3];decide +kernel
 ·erw[col1_4];decide +kernel
 ·erw[col1_5];decide +kernel
 ·erw[col1_6];decide +kernel
private theorem row1_2:∀ t:Ix,dot 1 (u4B (Sum.inl 2)) (labels 5 0 low6 high6 t)=
  if (Sum.inl 2)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[col1_0];decide +kernel
 ·erw[col1_1];decide +kernel
 ·erw[col1_2];decide +kernel
 ·erw[col1_3];decide +kernel
 ·erw[col1_4];decide +kernel
 ·erw[col1_5];decide +kernel
 ·erw[col1_6];decide +kernel
private theorem row1_3:∀ t:Ix,dot 1 (u4B (Sum.inl 3)) (labels 5 0 low6 high6 t)=
  if (Sum.inl 3)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[col1_0];decide +kernel
 ·erw[col1_1];decide +kernel
 ·erw[col1_2];decide +kernel
 ·erw[col1_3];decide +kernel
 ·erw[col1_4];decide +kernel
 ·erw[col1_5];decide +kernel
 ·erw[col1_6];decide +kernel
private theorem row1_4:∀ t:Ix,dot 1 (u4B (Sum.inl 4)) (labels 5 0 low6 high6 t)=
  if (Sum.inl 4)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[col1_0];decide +kernel
 ·erw[col1_1];decide +kernel
 ·erw[col1_2];decide +kernel
 ·erw[col1_3];decide +kernel
 ·erw[col1_4];decide +kernel
 ·erw[col1_5];decide +kernel
 ·erw[col1_6];decide +kernel
private theorem row1_5:∀ t:Ix,dot 1 (u4B (Sum.inl 5)) (labels 5 0 low6 high6 t)=
  if (Sum.inl 5)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[col1_0];decide +kernel
 ·erw[col1_1];decide +kernel
 ·erw[col1_2];decide +kernel
 ·erw[col1_3];decide +kernel
 ·erw[col1_4];decide +kernel
 ·erw[col1_5];decide +kernel
 ·erw[col1_6];decide +kernel
private theorem row1_6:∀ t:Ix,dot 1 (u4B (Sum.inr 0)) (labels 5 0 low6 high6 t)=
  if (Sum.inr 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[col1_0];decide +kernel
 ·erw[col1_1];decide +kernel
 ·erw[col1_2];decide +kernel
 ·erw[col1_3];decide +kernel
 ·erw[col1_4];decide +kernel
 ·erw[col1_5];decide +kernel
 ·erw[col1_6];decide +kernel
theorem uDCQ (f:Split) (ed:S.e.natDegree=0)
 (dy:S.U.natDegree=256):Cut S 128:=by
 have d:=f.jd
 have t:=f.top
 apply u1d η low6 high6 5 0 7 6 1 8 f ed (by omega)
  (by omega) (by omega) (by omega) (by decide) u4B
 ·rintro (i|i)<;>fin_cases i<;>decide
 rintro (i|i)<;>fin_cases i
 ·exact row1_0
 ·exact row1_1
 ·exact row1_2
 ·exact row1_3
 ·exact row1_4
 ·exact row1_5
 ·exact row1_6
end
section
local notation "Ix" => Fin 5 ⊕ Fin 1
private def u6k : Ix -> List BF64
 | .inl i => ![[elt 0x68bfedc89e13f942,elt 0x2babbe592c8497f0,elt 0x3727d25cb16438cd,elt 0x1d6b30c9910c75d9,elt 0x27fd669e818e3c59,elt 0x42b06a5fd8de4d65],[elt 0x9df35a215cd1fda0,elt 0x8c1cdec4d642e2f6,elt 0xe22e8b8bd9577c0c,elt 0x8ff8ab3037abaa03,elt 0x8eeead6d0bb0a834,elt 0xb3bd6536c32da513],[elt 0xb9a21cb51557aece,elt 0x228f43326162d9db,elt 0x21a1dfeda0e9e9ba,elt 0x390f92b7312f64a0,elt 0xc925cb5d41d2ed08,elt 0xcf34160ba0642532],[elt 0xdca02c3047642ae8,elt 0x36cb1d163eca56d9,elt 0xe869a32d4c1abf93,elt 0x7dde29fe9e29e6,elt 0x6b5af800fb8ece69,elt 0x509813234e649232],[elt 0x5ecdfaa0358ef00e,elt 0x87283c132321ba75,elt 0x69d809f680b9098a,elt 0x761f9f392c3170ab,elt 0x73034071f049635,elt 0xfa453da0601d2801]] i
 | .inr _ => [elt 0x3a0fb67c935ee9cb,elt 0xad93929002299094,elt 0xe2bd0ff30b731a0c,elt 0x65521e64a13d40f1,elt 0xfbcc95ce81a4c67,elt 0xdf82dae6d797fa86]
private theorem col2_0: labels 4 0 low6 high6 (Sum.inl 0)=[elt 0xd1a5130963a5418d,elt 0xe4eb500ca8e7e954,elt 0x60b3545d0fa0453e,elt 0x5b97c47763182a81,elt 0x57ae11b595aedc48,elt 0x89ac285eb45d26d2,elt 0xabe6d8e0784ce5e9,elt 0x2475e42db56f0e73]:=by decide +kernel
private theorem col2_1: labels 4 0 low6 high6 (Sum.inl 1)=[elt 0,elt 0x7f18e9ba0b7646cb,elt 0x59f74ea3ff411621,elt 0xdc53f376baa0a924,elt 0xb9b4db8075f586dd,elt 0xebd0ef484a4da6f0,elt 0x83cdba216ed5fd42,elt 0xbff00d8b39d6481b,elt 0x28a0d2f91de47e6e]:=by decide +kernel
private theorem col2_2: labels 4 0 low6 high6 (Sum.inl 2)=[elt 0,elt 0,elt 0xc04208d30ac9e1f2,elt 0xf88916c7b60ea86d,elt 0x2935ef704337c28d,elt 0xa4cce3a62da5910b,elt 0xaf47b565f12e381,elt 0xd424267ce4fd7c45,elt 0xb5415614172dc7a8,elt 0x6b97f8177e3f158f]:=by decide +kernel
private theorem col2_3: labels 4 0 low6 high6 (Sum.inl 3)=[elt 0,elt 0,elt 0,elt 0x7045e02d52c63e32,elt 0x44d2c68f5e9b65d7,elt 0x7ade73b94b028751,elt 0xa9e633665d70adc3,elt 0x17fe07b595b3eadd,elt 0x3ea038e1788dd020,elt 0xb7bfb44bfac95eaa,elt 0xcfe5df9500d15a89]:=by decide +kernel
private theorem col2_4: labels 4 0 low6 high6 (Sum.inl 4)=[elt 0,elt 0,elt 0,elt 0,elt 0xd605e1b819546e74,elt 0xa0e32a2e65cb9609,elt 0xd1ee6c198764a0c1,elt 0xbb8d08dc33278d83,elt 0x5bd145195585e7fa,elt 0x655aec5120c7181b,elt 0xe385e040a7e5f2a9,elt 0x77004cad7d459aab]:=by decide +kernel
private theorem col2_5: labels 4 0 low6 high6 (Sum.inr 0)=[elt 90132330843689587,elt 0x8fa597a3dc8b4b43,elt 0x58f0a3a702d50ccd,elt 0x1359beb49b70c253,elt 0x2b240e1b9c128cca,elt 0x388789c4198c7add,elt 0x5bbcc9bdb68444c8,elt 0x67547a6d39570ecb,elt 0x63245d7bd1e71cf2,elt 0x45429eed535102ec,elt 0x997df94ea5cdf4fa,elt 0x1b1165c97b8257ff,elt 0xba9010faa2cdd07,elt 1]:=by decide +kernel
private theorem row2_0:∀ t:Ix,dot 2 (u6k (Sum.inl 0)) (labels 4 0 low6 high6 t)=
  if (Sum.inl 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[col2_0];decide +kernel
 ·erw[col2_1];decide +kernel
 ·erw[col2_2];decide +kernel
 ·erw[col2_3];decide +kernel
 ·erw[col2_4];decide +kernel
 ·erw[col2_5];decide +kernel
private theorem row2_1:∀ t:Ix,dot 2 (u6k (Sum.inl 1)) (labels 4 0 low6 high6 t)=
  if (Sum.inl 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[col2_0];decide +kernel
 ·erw[col2_1];decide +kernel
 ·erw[col2_2];decide +kernel
 ·erw[col2_3];decide +kernel
 ·erw[col2_4];decide +kernel
 ·erw[col2_5];decide +kernel
private theorem row2_2:∀ t:Ix,dot 2 (u6k (Sum.inl 2)) (labels 4 0 low6 high6 t)=
  if (Sum.inl 2)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[col2_0];decide +kernel
 ·erw[col2_1];decide +kernel
 ·erw[col2_2];decide +kernel
 ·erw[col2_3];decide +kernel
 ·erw[col2_4];decide +kernel
 ·erw[col2_5];decide +kernel
private theorem row2_3:∀ t:Ix,dot 2 (u6k (Sum.inl 3)) (labels 4 0 low6 high6 t)=
  if (Sum.inl 3)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[col2_0];decide +kernel
 ·erw[col2_1];decide +kernel
 ·erw[col2_2];decide +kernel
 ·erw[col2_3];decide +kernel
 ·erw[col2_4];decide +kernel
 ·erw[col2_5];decide +kernel
private theorem row2_4:∀ t:Ix,dot 2 (u6k (Sum.inl 4)) (labels 4 0 low6 high6 t)=
  if (Sum.inl 4)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[col2_0];decide +kernel
 ·erw[col2_1];decide +kernel
 ·erw[col2_2];decide +kernel
 ·erw[col2_3];decide +kernel
 ·erw[col2_4];decide +kernel
 ·erw[col2_5];decide +kernel
private theorem row2_5:∀ t:Ix,dot 2 (u6k (Sum.inr 0)) (labels 4 0 low6 high6 t)=
  if (Sum.inr 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[col2_0];decide +kernel
 ·erw[col2_1];decide +kernel
 ·erw[col2_2];decide +kernel
 ·erw[col2_3];decide +kernel
 ·erw[col2_4];decide +kernel
 ·erw[col2_5];decide +kernel
theorem uDCT (f:Split) (ed:S.e.natDegree=0)
 (dy:S.U.natDegree=512):Cut S 256:=by
 have d:=f.jd
 have t:=f.top
 apply u1d η low6 high6 4 0 8 5 2 8 f ed (by omega)
  (by omega) (by omega) (by omega) (by decide) u6k
 ·rintro (i|i)<;>fin_cases i<;>decide
 rintro (i|i)<;>fin_cases i
 ·exact row2_0
 ·exact row2_1
 ·exact row2_2
 ·exact row2_3
 ·exact row2_4
 ·exact row2_5
end
end
end ProximityPrize.SubmissionBinaryLower.ucG.u57
