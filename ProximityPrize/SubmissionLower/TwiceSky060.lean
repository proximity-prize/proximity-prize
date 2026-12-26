-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.TwiceSky058
import ProximityPrize.SubmissionLower.TwiceJointSources
set_option linter.all false

namespace Twice
set_option autoImplicit false
set_option Elab.async true
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisAxis1080 -/
section
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
namespace Iris71.Dual.Data
open Certificate
def a1080c : ℕ → ℕ := entry 3 0x112491249249240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def a1080G : ℕ → ℕ := entry 34 0xb104ceaf2c4133abcb104ceaf2c4133abcb104ceaf2c4133abcce4bda723392f69c8ce4bda723392f69c8ce4bda723392f69c8ce4bda723392f69c8ce4bda723392f69c8ce4bda728b6819e46171e04718570df1461468f430851a3d0c1f87c708e7e1f1c239f721e86e7dc87a1b9f721e86e7d1b360b1f46cd82c76cd59331db3564cc7676b72add880548a75c9731a9bdee59096f7b96425bc93d0e86ece52321b9dec0a767d3314999df23d0560816e58d80ab3143602acc50d7f50a9225fd42a4897f50a922592fab6856364258058d9096016364258058826757d62099d5f58826757d461d19be5187466f944c2919d5130a467544c2919d4a35837ed28d60dfb4a35837ed277b85da49dee1769277b85da49dee1769277b85da49dee17692620fdba49883f6e90b8f023842e3c08e10b8f023842e3c08e10b8f023842e3c08e10a347a18428d1e8610a347a18428d1e8610a347a18428d1e8610a347a18428d1e8610a347a18428d1e86108d9f1f742367c7dd08d9f1f742367c7dd08d9f1f73b3b5b954eced6e553b3b5b954eced6e553b3b5b954eced6e553b3b5b954eced6e553b3b5b954eced6e553b3b5b954eced6e553b3b5b954eced6e553b3b5b954eced6e553b3b5b954eced6e553b3b5b954eced6e553b3b5b954eb92e6353ae4b98d4eb92e6353ae4b98d4eb92e6353ae4b98d4eb92e6353ae4b98d4eb92e6353ae4b98d4eb92e6353ae4b98d4eb92e6353ae4b98d4eb92e6353ae4b98d4eb92e6353ae4b98d4eb92e6353ae4b98d4eb92e6353ae4b98d4eb92e635
def a1080H : ℕ → ℕ := entry 34 0x5c6687aaafd3969ed1b10b78646c42de18aa390e231bf6ca526cdf1e05c9f0ece6423630f3bd7dfbbba3dc1752a0764b0e98956bda62e852354fff929b43d68439dd6c906b0a0d8c46ad1506d0f73228b4e64d0829503ebfeb521d9fd1559a1400b537d37c4d68847d46563cfefed4d479b0258d17534d15734e5a52bf6e8a933a4f8395a5c5e2c568c434a0523d7b7e54beab59449405c9616e42946e613b849398c090ee4648d2cb05b0a8714866ba7bb45c50a0e50310e6e3d0cb54b58931dc254d8c38c74e45e3471d49dd4fcbac2e5e94d98b97a536682d502df92d88d90b2e3343d5614b68b9e567c1f056b77695252a8a625d0aa298974a19ecc1add76181da4eef1d3a123b66ee748ed9bb9ca34e443826e180e4c9b86039326e180e4cae4d612125bd27cbe9ec0edc68b7a5118ddc329d9761a5f59e11d886dbb226ae85be9a2f89638578cf98a15e33e626273acaed66c98fd14544ba415019e476735b438f60d6d0e3d82b00e01223072dc958c1cb72559c9610496725841253386a78ca2e300e0a073fb88174317cfe5a21470165609827c139050759477209454f2fac1863cbeb0618e36a403a320b577d8c82d5df62f203f3f89d5ffa672757fe99c9597b9c1246ce65b889eb58c91f8fbdf407a5ad77d1e96b5df6dc95663da2b7afdc60692747074062bfa1a1672c065e9f7a3255778c5e04e15f0d251d1ae105417087c50f24d7d7538af3f0a8d32c7adf31e006798a47af6fc272cad95c98ce9604224f852e08559f465205d7504c7d91b3c01e6b64db479ad936d
def a1080J : ℕ → ℕ := entry 33 0x1636b1ca0b1b58e507478b8632c6d63941636b1ca0b1b58e50677e4d0a418e1f2299df9342906387c8a677e4d0a418e1f2299df9342906387c8a677e4d0a418e1f2299df9342a2e5127330be76209936c079a42a3367a64c559648fc9698188c1a44a9befa5501e05a1a0ad178745428b165e913ea3b2f9de9b51d0b0991037176a2e713420d9ed460f126e80faed7d907d76bec837a892115c9b90106dd47c02467ff6131b3d45f94d82b67904c0adf8726056fc3936e7a9675800168c4db9ea59d595bdb50ac829ca4571e3ddbeb20a729158ae97402c574ba0162ba5d00a366ecaf51b37657a8ae6a27d534249dca2b9a89f4a61b3672530d9b392986cd9cafb413f94a0b115f250588af95f6827f29afd9f0c4a0b115f24da37ab526d1bd5a861fe0ed430ff076a187f83b50c3fc1da861fe0ed430ff076a316864ad42211c2e85729cdc462d0c95a15ca737118b4325685729cdc462d0c95a15ca73710ae539b8a0634a074262ac662818d281d098ab19884c558cc4936841b1f6da4d28ed9e2df6926d08363edb49a51db3c5bed24da106c7db6934a3b678b7da49b420d8fb6d269476cf16fb4936841b1f6da4d28ed9e2df6926d08363b678b7d9f6da4d28ed9e2df6926d08363b678b7d9d8874bacec43a5d691bfc4263b10e975a46ff1098ec43a5d691bfc4263b10e975a46ff1098ec43a5d691bfc4263b10e975a46ff1098ec43a5d67621d2eb48dfe2131d8874bacec43a5d691bfc4263b10e975a46ff1099237f884c7621d2eb
def a1080g : ℕ → ℕ := entry 30 0x2597b3d3022b85f0620c56218a0ce84643c61b2597b90c0a1d9c01622093462e865c1b649fbc7a5325521b31b1c94f1192287147c8b0a22712e534ef4c29966f06d5f3e81a3d4131628e1b84eaca1a141600a818bcbef11f4307c18abc0f12aa8bd44a1d05c10a142745f54de113a90da8531b9e005cf0f2c4218dff1351f2684741e0915478afc15ccb86056eee9815aabc705174d04144c3620796968412dcb1d17d35a1c60e10041907ead862d8cc708215dd8116d2d81844ff88641bfed04570be047e77d51906f3980ffda930c7dfd840fecab418e3080864173da05e5f48821b0ac40d0e40743e46f300f9576f4604b7811902dc00640b701190470c863b15361913f864161ee0f0700fa34238c6f10b01c5083aa5d8c1903a350300dc680f27a4583d5afa4156fe1a85ec8c40203c1a2888fbe7c28779f88a2d91322d2bb7e041acd2b109c8ebc5cbf2ec177e93307e902130c705fa0400e3d411b17220506afaa191466706ecfabf1d2d20b486c5c2e22f0d878920b64b2827fff4a190ed8295a9ac8aff77422c025394c396dd4310b16a0c865fa732314248cf39b323577d1400b8d20616717fd86b551e21e051ab4891543925d032fca4c4c542ce7aad0bb5dae133f36ab8deb27983b322578f08e6be3d47a61cfddbdc93edfc9dd169aa77474a7019229e373494d7a3131c26664c7ad6993be1a50
def a1080h : ℕ → ℕ := entry 29 0x4e7d92fc44f90349cc92db4ec3a561818d074be08f1c233443c8884daac3dd4bc217518610a824be839666641ac749a03b7b56fee5d947978762193e162c1bb98020d4f78d1a096788c6bf81463224ac10f2a5317c51cf046b61cc6661c8e3117e8f179cd048d36b1a06d8ce1835cd95408dc9300c9de0706bea8843509da51bf6c76047d674026245ee136b60f09dc6af854dc638409ecc01636f0e184ebf80cd8f20c683070e326d462112cfa105d9e848655464c343f30d0cd4a280f4f6cc0688279c1a1f1341a80d128886839468517ac3471a1819b114b0d6008306f1876c3d7b8af1ec52188d4e0fac695083a34a841d1a55cb00ec5045066f755837748081d3567c8fd13624808bf863e9675e19bde509e106328f3268ee7b0d24f3f6cdfb1fefed810c683788490c13414f8a720da5298e98105c8af9687464d91d241eccad24cc2d292f4a884469f542318928d15aa2fa8de793c48dbe1fa499932d198a1288a3712247aaa9e230b94b10f6b9a688815be41cdcbb1d387ecce9dbadc7b7e0a93c51d2a1d29edb4d5f575c6b0419137396a088fb0179f0128b4ec45c7876485ad3cb90e99e607e2cf03c7b97713c52b8b0b4d5cdcd5eee50ee8471f3872b5e8f8c59f2b302b13f44253a511e2d2e03294c43e6aa482a2050913e3a8bec0d53c0684ea32887b
def a1080j : ℕ → ℕ := entry 29 0x4b7a79a808b6c2640830ee18b965b0c940edc96f508405132361c220700c67a46c8b46a263d5df992ad5ce712ae16a0cd9fb38589cbe43ae237f986804201b607a60d22f5e187b40089d8d7fc58c87960c62b4d13f1b2203168d744cd100c292cf58127d0620beed138510a75a2e71b4c05d139d893d731856741622818cc517f2b8902baac601671bb00ad9b39051977b028a9c181e683fe0972ae417de4ca8de06c34644dd6438a25730825650822ebb046509e143226e44045936889016c60644dc8a080329e0c84c2c01feaabc67fddd03226db705e97798438977434581a425083110f9ec950c10a23876fac5e347a13c191367b0c7da778648c2920b16bef07059aa04747d582c2429a1d664b6191429886557964495ab581ec1db8169ac7a8be0f65487f637a44ab6da2aabdca9468a65cb526d6c27c574e10a7a4b0e0a94985e390403f724bb0f60035087f37a046fa94631b32a01a9d4cc8de44ac890408fa47828ec230ae95169089f8aa745c25104ba7331d77597578504b08ca1078e0cb5312facc1a952dc8c95acf68011c62359fb460172b9605a095a842680aa1e1ba0b953408c497b247c65f12a02d095be1cfb11b8d06994889c84643b5e8f725353b78f5d68187f4d2a24dccde622ed76011dffb4cb3ce099498479baf4b0e697a8b2029e6752c
def a1080Z : ℕ → ℕ := entry 27 0x1f9a04f40e97ef949b0dd29681465443028fcd04a82203a925362245325350b8387219b526838a87da7d34a590ffa9fa51efd04de2b1ea3963e00000000583b082541a4c4222ea487145f0532e1a1e2f6ee14bd3dc7d88190f935881bf599e502394c8437ad917741909c425c379046c81ede18ef9b0723c6c9c1253590248a20848db1e088f33211101d833080e03f6cac280ea7a5170958a855bf14c60600dab5680ea6388a336e61509f24074bf7e3c71fa0a84f40835c5181500af00d62fd4a75daf9508f2709eaa441c5233057cce78d168ca1a335d850f2e20a833bb95067772a0f97453ce1d4a8a6cd84a61a70bc67a61de22404a05b88c534a62a0e3de28654cc65eae58ce4f53240a9ba4fadce4d8c8091cc9d35440951c88e54992fc6ea0dcd5c61bedb204df75889e007d1a992b414e9ca635d8ee476fce110e68862a2a6c85d26da0c436781c52d873abeb287ac524d0e0dce21f45be4586efc93ec75127f6ee291ad3f52747d2a8763a9518c46ab8cdb259e4e9609b5dcc96eeef168e8e33278bb8733c9e4fe4c1922a0a7f4b7f50e9d819ed5d5f9f2ecd3f6638634cca3853d9c1cabb559c3c69b55c4ea344e5df6fa0bd136ec7b3dd3d01082fa025539c2629e8
def a1080R : ℕ → ℕ := entry 36 0xb88844a43175e4169c4d3cfd9894d6aa3d484e130c2b65f1aff2131936711b3497b59e2d4d91659ca518a18ffb5607b79ee5a307d5555eaa7cf7e6288f01cb66d198bc3693a86dec6bbf54fe6000000000286b3aec24986740c4455c4f9c34613a8a0127424b4c94254dbc3d2734f63a2439b7e021435ccb50e3fe353ca64c2fa7d924558adf26473ee7646260ff9db33fb05272944c1a998c4214177354815412f924e1924b524d358d4224c519ac323a8cd0be239a125b42b6e8042d2255422ec4c2cbeaa14cc98d6fb4e08221ab4d8b6d28c2cef78fa721038fa8f4cdd44c8a4e06bc88220f39c4cb425f23a0a4e06aa1931fa359c3c378475db41f92af1124dcff26404e04eda342659d595f2db98223f38bbfaa8d3ddb423fa3de28540c4c8f9cc3e4e00706844e00706844e02d81e04dde210964e1a74b99252609b2a29bf4efa62ef37a2f2342ac088c3c0f8f5494e019f93f367612c3e3d0b0f4b53d67da33c4857ecb7c4bf8e9ab658431cd8f5ae5998d662906c7d762da3b23967f3c86333f7d330513fda784a64b2ba49eb4ba7efef25777ab2943766af3ea3eb77248841dba027b461bbff344e1b1c07451fcc730b54154cf6c5a2e52efc5bc9b7a325dc4969306232454156279879da639abb64666a17a30566a683b656c03044766c2ad9b796d49316676d6233eae6f111e3af70c55320f1aedac6bd49fbca75750b909e27554214b625aedc59e95f6032146636a5f99f67a7edeec69cb27a786f375884f72fd60e37766f8bc527756fc583786c4f2e77a77c161b79eb3f465800f10a14817ec51b982ad187cf833bb305585e46f19b85ed034bc87fe81b0b
def catalog1080 : Catalog :=
  ⟨135,fun i =>
    let f := match a1080c i with
      | 0 => Family.full
      | 1 => Family.weak
      | 2 => Family.front
      | 3 => Family.back
      | _ => Family.base
    ⟨f,a1080G i,a1080H i,a1080J i,a1080g i,a1080h i,a1080j i,a1080Z i,a1080R i,false⟩⟩
theorem catalog1080_valid : catalog1080.valid = true := by decide +kernel
end Iris71.Dual.Data
end

/- IrisDualPlan1080_0 -/
section
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
namespace Iris71.Dual.Data.Plan1080_0
open Certificate Certificate.Data
def atRow : ℕ → ℕ := entry 2 0xfffffeaaaaaaa555555555550000000000000000
def wl : ℕ → ℕ := entry 23 0x925bf4e687790db4f83d090
def wt : ℕ → ℕ := entry 23 0xaa0b4124b7e9cd0ef21b69f
def wG : ℕ → ℕ := entry 34 0x9305fc4edbc7c883d53dd6ec44f77dd501
def wH : ℕ → ℕ := entry 33 0xf8fe97f6598a1781209042586b61300ac
def wg : ℕ → ℕ := entry 34 0xa470b9639dc4a1e315723f39a8f77dd501
def wh : ℕ → ℕ := entry 34 0x8746f728978cac5a2430c4cca0b85390e1
def wC : ℕ → ℕ := entry 35 0xd4fb286d920892022d83961fee1e3cc0e87
def wo : ℕ → ℕ := entry 5 0xde1e0
def wm : ℕ → ℕ := entry 4 0x139f
def ag : ℕ → ℕ := entry 36 0xd4fb286d890449011629f91e191166961d5660e587fb8150e4081d14ef7c4a014c1d01d2147c1df6f140d20676134feb7b311e583c800e7e1df513c7981d0e0f7bea5850f2aecbf30ed9c1db20e83382470e20b89350da8018780d06254420c115eae80a54fd8f70616511730356a1b13019aaca0c00a4ba22d0035aa1de
def av : ℕ → ℕ := entry 32 0x9c0a207c80782c6e4579f0c032ee3b0669575077316338b8313f9d4f310a91e430b9308730367bec2f546b382d973222291bd96c534cf75c2a76866a2a091c00299a53b42922ee6228995d6727ee3ed42704335f259774e322db42191b06ab5014694c7a0ec975960a707ec507b5f9b0
def ay : ℕ → ℕ := entry 49 0xdfc1164488e283ec6ded77f240f2f7bad5d7e04b718b7642509facce923a60064130acf6380322ddeb0f7a019325c0252700caeae797f38066938dec0d40345036843dc01b49aa6f1f000f71ab555d20182b7271ec2c016eb246a5ba00b74c1330b7005b9f1215ad002dcb91cec78016e35f0836600b700e1a389005b6cb923da802da46a035c8016893e5ca32005b6aa701eb0013cb54febd0003688e64de800070756120c0000a8249ee1
def plan : Plan :=
  ⟨⟨4, fun i => ⟨wl i,wt i,wG i,wH i,wg i,wh i,wC i⟩⟩, atRow,
    fun i => ⟨wm i, fun j =>
      let k := wo i + j
      ⟨ag k,av k,ay k⟩⟩,
    ⟨435593850, ⟨0,0⟩, ⟨608085222,2289460537⟩, ⟨761439868,0⟩, ⟨129693505,0⟩⟩⟩
theorem checked : plan.check (bin1080 2).upper second params1080 catalog1080 = true := by decide +kernel
theorem bound0 : Bound second params1080 catalog1080 (bin1080 0) 21000000000 :=
  Plan.sound catalog1080_valid checked (by decide +kernel) (by decide)
theorem bound1 : Bound second params1080 catalog1080 (bin1080 1) 21000000000 :=
  Plan.sound catalog1080_valid checked (by decide +kernel) (by decide)
theorem bound2 : Bound second params1080 catalog1080 (bin1080 2) 21000000000 :=
  Plan.sound catalog1080_valid checked (by decide +kernel) (by decide)
end Iris71.Dual.Data.Plan1080_0
end

/- AtlasTotal71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open _root_.Twice.Atlas71 Atlas71.Multi _root_.Atlas71.Physical _root_.Twice.Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data Iris71.Dual.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
def Accounted (N : Net Ω (Fin 5)) (C : ℕ) (E : ℚ) (p : Parameters) (tab : Layers (val p.mass))
    (c : Phase) (D₁ : Catalog) (Γ : Finset K) (loss : ℚ) : Prop :=
  ∃ (κ : Type) (U : Finset κ) (M : κ → Ideal R) (ax : κ → Bool) (u : κ → Entry) (x : ℚ),
    Board N C E (val p.gap) U M ax u ∧
    Lens.Invoices p.G U M (fun i => (u i).N) ∧
    (∀ i ∈ U, Dual.Local c D₁ (u i)) ∧ (∑ i ∈ U, (u i).Q) ≤ x ∧
    firstPane.FixedPressure N C tab (val 250000) (val p.gap) (val 205000) x ∧
    (Γ.card:ℚ) ≤ (∑ i ∈ U, (u i).N)*Census.scale + loss
def FirstRange : Prop :=
  ∀ {g w Γ h U₁}, Packet g w Γ h → ∀ (d : Supply g w Γ h U₁)
    (lo : 964 ≤ h) (hi : h ≤ 5411), h ≤ 1467 →
    Accounted ((scale_first lo hi).net g w Γ) (3*(h-19)*1000) Dual.E₁ params880 d.first
      Dual.first catalog880 Γ (917239287/100000000*Census.scale)
def SecondRange : Prop :=
  ∀ {g w Γ h U₁}, Packet g w Γ h → ∀ (d : Supply g w Γ h U₁)
    (lo : 1468 ≤ h) (hi : h ≤ 5411),
    Accounted ((scale_second lo hi).net g w Γ) (3*(h-19)*27) Dual.E₂ params1080 (d.second lo)
      Dual.second catalog1080 Γ (3500/100*Census.scale)
end Iris71.Geo
end
end

set_option autoImplicit false
set_option Elab.async true
/- AtlasFifthTotal71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset Koala73.Geometry
open scoped Classical
variable {σ K τ F ι : Type} [Field K] [Field F] [Algebra K F] [Fintype σ] [Fintype τ]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
variable {J P : Ideal (MvPolynomial τ F)}
variable {D E : Submodule F (MvPolynomial τ F)}
variable {n m r j t : ℕ}
variable {U : Finset ι} {T : ι → JetTest τ F}
variable {v : ℕ → ι → ℚ} {c b : ℕ → ℚ} {d : ℕ → ℕ}
variable {Λ W : ℚ} {N : Net K σ} {π : MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable {z : ι → ℚ} {low : ι → ℕ → ℚ}
variable {q : ι → ℚ} {k : ι → ℕ} {a x : ℚ} {y : ℕ → ℚ} {l : ℕ}
variable {L : ι → Ideal (MvPolynomial τ F)}
variable {u S s «Z» B₀ R : ℚ} {κ : Type} [Fintype κ] {e : (Fin 3 ⊕ κ) ≃ τ}
variable {lim : κ → ℕ} {ℓ : ι → ℚ}
variable [Infinite F]
variable {μ : ℚ} {rows : Iris71.Layers μ}
variable {v₀ b₀ x₀ : ℚ}
variable {y₀ : ι → ℚ → ℕ → ℚ}

/-- Use the common ratio b / a.  The local ceiling z may be different
    at each prime, provided that its height is nonnegative. -/
theorem Balance.commonDrop (ha : b₀ < a) (hb : x₀ ≤ b₀) (hz : 0 ≤ x₀)
    (hq : ∀ j < 5, l ≤ j → j < 4 → y (j+1) ≤ b₀) :
    Balance 5 a x₀ y l (dropScale (b₀/a)) (dropScale (b₀/a)) := by
  have h₀ := hz.trans hb
  have hp := h₀.trans_lt ha
  refine ⟨hb.trans_lt ha,?_,fun _ _ _ _ => le_rfl⟩
  intro j hj hl
  rcases (show j ≤ 4 by omega).eq_or_lt with hh|hh
  · subst j
    simp [dropScale]
  rw [dropScale,dropScale,show 4-j=4-(j+1)+1 by omega,pow_succ,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (div_nonneg h₀ hp.le) _)
  have h₁ := (min_le_right a _).trans (hq j hj hl hh)
  have h₂ := mul_le_mul_of_nonneg_right ((div_le_one hp).mpr ha.le) hz
  rw [mul_sub,div_mul_cancel₀ _ hp.ne']
  linarith only [h₁,h₂]

theorem Focus.sharedFifth (h : Focus N π e lim Λ 5 rows)
    (hn : ∀ i ∈ U, ∀ j ∈ U, L i ≤ L j → i = j)
    (hh : ∀ a > b₀, ∀ i ∈ U, Site N π (paddedBox e F lim) Λ (spaceMass 5 lim) 5
      (L i) (z i) (q i) (k i) (y₀ i a))
    (hd : ∀ a > b₀, ∀ i ∈ U, ∀ j < 5, k i ≤ j → z i ≤ y₀ i a (j+1))
    (hy : ∀ a > b₀, ∀ i ∈ U, y₀ i a 5 ≤ a)
    (hq : ∀ a > b₀, ∀ i ∈ U, ∀ j < 5, k i ≤ j → j < 4 → y₀ i a (j+1) ≤ b₀)
    (ha : ∀ i ∈ U, 0 ≤ z i ∧ z i ≤ b₀) (hb : 0 ≤ b₀)
    (ho : ∀ i ∈ U, 0 ≤ ℓ i)
    (hg : ∀ a > b₀, ∀ i ∈ U, a*ℓ i ≤ rise a (z i) (y₀ i a) (q i) (k i) 5) :
    (μ-b₀) * ∑ i ∈ U, ℓ i ≤ 1673/10000 * max 0 (1-b₀*∑ i ∈ U, ℓ i) := by
  apply fifth_integral (rows:=rows) hb (sum_nonneg ho) (le_max_left _ _)
  intro i hi h₀ v hv hw hr
  obtain ⟨t,d,ht,he,hs⟩ := h.layer _ hi ((pow_nonneg hv 5).trans_lt hr)
  have hp := hb.trans_lt h₀
  have hu := div_nonneg hb hp.le
  have hl := (div_le_one hp).mpr h₀.le
  have hx := h.clock.sum (z:=z) (q:=q) (k:=k) (low:=fun j => y₀ j (rows.level i))
    ht hs.stage he hn (by rw [hs.volume];exact hh _ h₀) (hd _ h₀) (hy _ h₀) (Factors.drop hu)
    (fun j hj => Balance.commonDrop h₀ (ha _ hj).2 (ha _ hj).1 (hq _ h₀ j hj))
  have ht' := sub_nonneg.mpr ((mul_le_of_le_one_right hu hw).trans hl)
  have hc := (mul_le_mul_of_nonneg_left ((sum_le_sum (hg _ h₀)).trans hx) ht').trans
    (hs.leak hu hl hv hw hr.le)
  rw [← mul_sum,← mul_assoc] at hc
  have heq : (1-b₀/rows.level i*v)*rows.level i = rows.level i-b₀*v := by
    rw [sub_mul,one_mul,mul_right_comm,div_mul_cancel₀ _ hp.ne']
  rw [heq] at hc
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right 0 _) (sub_nonneg.mpr hw))
  linarith only [hc]
end Atlas71.Multi
end
end
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open _root_.Twice.Atlas71 Atlas71.Multi _root_.Atlas71.Physical _root_.Twice.Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
variable {b₁ m : ℕ}
local notation "whole" => AlgHom.id Ω R

variable {U : Finset (Ideal R)} {ω : Ideal R → ℚ}

/-- A point pays for the full interval above zero.  The curve starts at
    lastAt; half its available interval suffices to pay its error term. -/
def jointShare (E : ℚ) (P : Ideal R) (d : ℕ) (x : ℚ) :=
  (if d = 0 then 1 else 1/2 : ℚ) * (fiveCost 2 E P d * width5 d x)

theorem joint_nonneg (he : 0 < E) (ht : middle ≤ τ) : 0 ≤ jointShare E P d τ := by
  have hh := mul_nonneg (fiveCost_nn (b₁:=2) (P:=P) (d:=d) he) (width5_pos ht d).le
  unfold jointShare
  split <;> exact mul_nonneg (by norm_num) hh

theorem joint_le (he : 0 < E) (hd : d ≤ 1) (ht : middle ≤ τ) (hu : τ ≤ minCut)
    (ha : minCut < a) : a*jointShare E P d τ ≤
      rise a (markAt d) (stair τ a) (fiveCost 2 E P d) d 5 := by
  rw [← stair_eq (by omega) hu ha, jointShare, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_
    (mul_nonneg (fiveCost_nn he) (width5_pos ht _).le)
  have hx : 2*lastAt ≤ minCut := by
    norm_num [lastAt,minCut,start,Dual.val,Dual.unit,Certificate.rat]
  interval_cases d <;> simp [markAt] <;> linarith

theorem Survey.common (ss : Survey N G C E p tab) (sd : Schedule p c E)
    (hn : ∀ i ∈ U, ∀ j ∈ U, i ≤ j → i = j)
    (hd : ∀ i ∈ U, dim i ≤ 1)
    (hl : ∀ i ∈ U, Late N C i (dim i) (ω i))
    (hp : ∀ i ∈ U, TwoLight i) :
    (∑ i ∈ U, jointShare E i (dim i) (ω i)) ≤ 2241/1000 := by
  have hh (i) (hi : i ∈ U) := joint_nonneg (E:=E) (P:=i) (d:=dim i)
    ss.scale.large (hl i hi).lower
  have hk := ss.five.sharedFifth (L:=id) (U:=U) (b₀:=minCut) (z:=fun i => markAt (dim i))
    (q:=fun i => fiveCost 2 E i (dim i)) (k:=dim) (y₀:=fun i => stair (ω i))
    (ℓ:=fun i => jointShare E i (dim i) (ω i)) hn
    (fun a _ i hi => (hl i hi).site ss.scale (by have := hd i hi; omega)
      ((hl i hi).both ss.weights (by have := hd i hi; omega) (hp i hi)) a)
    (fun _ ha i hi => reach ((hd i hi).trans (by decide)) (hl i hi).lower ha)
    (fun _ _ _ _ => le_rfl)
    (fun _ _ i hi j _ _ => under (hl i hi).upper j)
    (fun i hi => by
      refine ⟨?_,mark_le ((hd i hi).trans (by decide))⟩
      rcases (hd i hi).eq_or_lt with h|h
      · rw [h]; exact lastAt_pos.le
      rw [show dim i = 0 by omega];exact le_rfl)
    minCut_pos.le hh
    (fun _ ha i hi => joint_le ss.scale.large (hd i hi) (hl i hi).lower (hl i hi).upper ha)
  have hu := (mul_le_mul_of_nonneg_right (sub_le_sub sd.minimum (le_refl minCut))
    (sum_nonneg hh)).trans hk
  rcases max_choice (0:ℚ) (1-minCut*∑ i ∈ U, jointShare E i (dim i) (ω i)) with h|h <;>
    rw [h] at hu <;> norm_num [minCut,start,Dual.val,Dual.unit,Certificate.rat] at hu <;>
    linarith only [hu]

def jointPrice : ℚ := 236911165/100000000*Census.scale
theorem joint_point (ss : Survey N G C E p tab) (sd : Schedule p c E) (hP : P.IsPrime) :
    1 ≤ jointPrice * jointShare E P 0 middle := by
  have hh : 1 ≤ area5 P 0 := by simpa [area5] using wide_ge hP
  have hn := house_pos
  have he := ss.scale.large
  have hp : 0 < jointPrice := by norm_num [jointPrice,Census.scale]
  have hd : 0 < width5 0 middle := width5_pos le_rfl 0
  rw [jointShare,ite_eq_left rfl,one_mul,fiveCost,div_mul_eq_mul_div,← mul_div_assoc,
    le_div_iff₀ (by positivity),one_mul]
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.le sd.high _) hn.le) ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh hd.le) hp.le)
  norm_num [width5,house,Dual.A,Dual.B,Dual.E₁,Dual.V,minCut,jointPrice,
    lastAt,middle,start,Dual.val,Dual.unit,Certificate.rat,Census.scale]

theorem joint_line (ss : Survey N G C E p tab) (sd : Schedule p c E)
    (hP : dim P = 1) (ht : middle ≤ τ) :
    curveLoss P τ ≤ jointPrice * jointShare E P 1 τ := by
  apply (curve_debit hP ht).trans
  have hn := house_pos
  have he := ss.scale.large
  rw [jointShare,ite_eq_right (by decide : ¬(1:ℕ)=0),fiveCost,div_mul_eq_mul_div (area5 P 1),
    ← mul_div_assoc,← mul_div_assoc,le_div_iff₀ (by positivity),mul_right_comm,
    ← mul_assoc jointPrice]
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (area5_nn _ _) (width5_pos ht _).le)
  have hh := last_lt.trans (start_lt.trans (middle_lt.trans stop_lt))
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ he.le sd.high _) hn.le) (div_nonneg (by norm_num) (sub_pos.mpr hh).le))
  norm_num [house,Dual.A,Dual.B,Dual.E₁,Dual.V,minCut,jointPrice,
    lastAt,start,Dual.val,Dual.unit,Certificate.rat,Census.scale]
end Iris71.Geo
end
end
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open _root_.Twice.Atlas71 Atlas71.Multi _root_.Atlas71.Physical _root_.Twice.Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable {J₀ I₀ : Finset (Ideal R)} {f : Ideal R → Finset K}
variable {t₀ : Ideal R → ℚ}
variable {O₀ : Finset (Ideal R)} {owner : Ideal R → Ideal R} {bag : Ideal R → Finset K}
variable {Q : Motion} {u₀ : Ideal R → Entry} {cost extra : ℚ}
def curveBill (I : Finset (Ideal R)) (t : Ideal R → ℚ) :=
  ∑ J ∈ curvePart I, curveLoss J (t J)

theorem Terminals.split_loss (q : Terminals N C p g w₀ Γ I₀ f t₀)
    (ss : Survey N G C E p tab) (sd : Schedule p c E) :
    (∑ i ∈ I₀, kidLoss (t₀ i) i) ≤ 2/1000*Census.scale + curveBill I₀ t₀ := by
  have hs := ss.surface_total (U₀:=sheetPart I₀) (M:=id) (t:=t₀) sd Function.injective_id.injOn
    (fun i hi => (q.top hi).1) (fun i hi => (q.top hi).2)
    (fun i hi => (q.low i (mem_filter.mp hi).1).le) (fun i hi => q.high i (mem_filter.mp hi).1)
  rw [show (∑ i ∈ I₀, kidLoss (t₀ i) i) =
    (∑ i ∈ sheetPart I₀, surfaceLoss i) + ∑ i ∈ curvePart I₀, curveLoss i (t₀ i) by
      simp only [sheetPart,curvePart,kidLoss,Finset.sum_filter,←sum_add_distrib]
      exact sum_congr rfl (by intro i _;by_cases hi : rankKid i = 1 <;> simp [hi])]
  exact add_le_add hs le_rfl
end Iris71.Geo
end
end
end Twice
