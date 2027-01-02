import ProximityPrize.SubmissionLower.ShortCost18
import ProximityPrize.SubmissionLower.Paid
import ProximityPrize.SubmissionLower.PeakExtended7114
import ProximityPrize.SubmissionLower.PeakVariableSeven18
import ProximityPrize.SubmissionLower.PeakLimited6x13
import ProximityPrize.SubmissionLower.Cover14N0
import ProximityPrize.SubmissionLower.Cover14N8
import ProximityPrize.SubmissionLower.Cover14N12
import ProximityPrize.SubmissionLower.Cover14N16
import ProximityPrize.SubmissionLower.Cover14N20
import ProximityPrize.SubmissionLower.Cover14N24
import ProximityPrize.SubmissionLower.Cover14N28
import ProximityPrize.SubmissionLower.Cover14N32
import ProximityPrize.SubmissionLower.Cover14N36
import ProximityPrize.SubmissionLower.Cover14N4
import ProximityPrize.SubmissionLower.Cover14N40
import ProximityPrize.SubmissionLower.Cover14N44
import ProximityPrize.SubmissionLower.Cover14N49
import ProximityPrize.SubmissionLower.Scalar7101
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 36000000
set_option maxRecDepth 36000
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
section
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aaq
open aeP Raw
/-- An initial factor may fall short of the uniform price. Either the graph
bound rules it out, or a second interpolation on the remaining labels
produces a factor that exceeds the uniform price. -/
def oaP(b u:ℕ):Prop:=
 aPo b u (a6m b u) true ∨
 ∃(W:aEl) (A U:ℕ),Trimmed W A U ∧
  adI.aVN b u (a6m b u) A U ∧
  (0<A∧0<U∧W.r≤b∧W.t≤u∧aPe b u (a6m b u) W.z ∧
   primary.agx u+251+W.agx U<target∧2360≤W.c∧W.aEO=aSA.aEO)
end aaa.aaq
end
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open ProximityPrize.Benchmark abk.Protocol
variable{fam:Family}{ρ:K →+* k}{z:K}
variable[CharP k 2130706433][CharP E 2130706433][Infinite E]
 {δ:ℕ}
local notation "jets" => ajD E ρ fam
open aaq
variable{p q:ℕ}
variable{D:Polynomial k}{S:aab.ajz k}
theorem m8m(mTK:∀{b u},possible a6i b u→ oaP b u):
  a5Z ρ E:=by
 intro f R H D S _ src fit apE band bound
 obtain⟨q⟩:=src.table
 rcases mTK band with graph | ⟨W,A,U,ready,aXv,ha,hu,hr,ht,forward,small,hc,hl⟩
 · exact False.elim (apE.aPM q src.seed (aPt graph))
 have limit (e v) (ok:possible W e v):possible aSA e v:=by
  refine⟨ok.1,ok.2.1,ok.2.2.1,?_⟩
  have hh:=ok.2.2.2
  unfold aEl.limit at hh ⊢
  rwa[hl] at hh
 have j9U (v:ℕ):primary.agx v≤W.agx v:=
  Nat.mul_le_mul_right 1000000000000 (Nat.mul_le_mul_right v hc)
 have clear (e v) (ok:possible W e v):Below e v (251+e) (109+v) (W.agx v):=by
  have h:=of_decide_eq_true (aP7 a6d (limit _ _ ok))
  exact lt_of_lt_of_le h (Nat.mul_le_mul_left 720 (j9U _))
 obtain⟨G,_,hg,hb,_⟩:=fEY src fit apE bound ha hu
  (aXv.seed src apE fit) ready hr ht forward small clear
 have hpossible:=limit _ _ (hg.possible src.seed hb)
 have hcap:Raw.index G≤12:=by
  by_contra! big
  have hh:aSA.limit (Raw.index G)=0:=by
   unfold aSA aEl.limit
   rw[List.getElem?_eq_none (by simp;omega)]
   rfl
  have hn:=hpossible.2.2.2
  rw[hh] at hn
  exact hg.toAtom.degree_pos.not_ge hn
 refine⟨G,⟨hg.toAtom,by simpa using hg.divides,?_⟩,hcap,hpossible.2.2.2⟩
 rw[aPT]
 exact(j9U _).trans_lt hg.aaS
end aaa.adI
end
end
noncomputable section
section
namespace aaa.aaq
open aeP
def oim:aEl:=⟨2561,5,4,9,[45,42,40,38,36,33,30,35,31,26]⟩
def oio:List (List aj0):=[ihH 1 0x2080e6608f5988e0708dc2e,ihH 1 0x2081423fbde588e0690dc2b,ihH 1 0x20819e6a380988e0640dc29,ihH 1 0x2081fb4f8beb88e05f0dc27,ihH 1 0x2082593d7f6388e05a0dc25,ihH 1 0x2082b875750988e0528dc22,ihH 1 0x208319329eef88e04b0dc1f,ihH 1 0x20837bac325388e0578dc24,ihH 1 0x2083e016493988e04d8dc20,ihH 1 0x808446a2434588e0410dc1b,ihH 2 0x8212bdfbc6262386d6372c02204e14e8cf86cc02b5af05,ihH 2 0x82146b62afca2387da373282285b9cb98907d002f7c905,ihH 1 0x220717982ffe88e0339dc05,ihH 1 0x2207a6b7100188e037bdc06,ihH 1 0x2208395b7aff88e03bddc06,ihH 1 0x2208cfb017a288e03ffdc06,ihH 1 0x220969dcfb3f88e0441dc07,ihH 1 0x220a0807ba6688e0483dc07,ihH 1 0x220aaa537bc088e04c5dc07,ihH 1 0x220b50e10cf188e0507dc08,ihH 1 0x220bfbcef93188e0549dc08,ihH 1 0x220cab39a12688e058bdc08,ihH 1 0x220d5f3b53af88e05cddc09,ihH 1 0x220e17ec673b88e060fdc09,ihH 1 0x220ed563535888e0651dc09,ihH 1 0x220f97b4ca3b88e0693dc0a,ihH 1 0x22105ef3d1f188e06d5dc0a,ihH 1 0x22126730f87788e0717dc0a,ihH 1 0x2213443acdbe88e0759dc0b,ihH 1 0x22142683395088e079bdc0b,ihH 1 0x22150e18e68d88e07dddc0b,ihH 1 0x2215fb093b7688e081fdc0c,ihH 1 0x2296ed606c8688e0861dc0c,ihH 1 0x2297e5298faf88e08a3dc0c,ihH 1 0x2298e26eae6488e08e5dc0d,ihH 1 0x2299e538d6bb88e0927dc0d,ihH 1 0x2096d6ee263788e2238dc0d,ihH 1 0x2097bbdeae3f88e2238dc0e,ihH 1 0x2098a59046db88e2238dc0e,ihH 1 0x20999407cb0f88e2238dc0e,ihH 1 0x209a87497dc388e2238dc0f,ihH 1 0x209b7f5913d288e2238dc0f,ihH 1 0x209c7c39bd7188e2238dc0f,ihH 1 0x209d7dee2ef588e2238dc10,ihH 1 0x209e8478a90588e2238dc10,ihH 1 0x209f8fdb003588e2238dc10,ihH 1 0x20a0a016a42588e2238dc11,ihH 1 0x20a1b52ca61788e2238dc11,ihH 1 0x20a3e464d96c88e2238dc11,ihH 1 0x20a50a3c862088e2238dc12,ihH 1 0x20a63506d8e888e2238dc12,ihH 1 0x20a764c3d5fa88e2238dc12,ihH 1 0x20a899733a0d88e2238dc13,ihH 1 0x20a9d3147ec488e2238dc13,ihH 1 0x20ab11a6dec288e2238dc13,ihH 1 0x20ac5529597b88e2238dc14,ihH 1 0x20ad9d9ab6bc88e2238dc14,ihH 1 0x20aeeaf989f488e2238dc14,ihH 1 0x20b03d44354188e2238dc15,ihH 1 0x20b19478ec4688e2238dc15,ihH 1 0x20b2f095b6d088e2238dc15,ihH 1 0x20b45198734388e2238dc16,ihH 1 0x20b5b77ed8e988e2238dc16,ihH 1 0x20b722467a0688e2238dc16,ihH 1 0x20b891ecc5d888e2238dc17,ihH 1 0x20ba066f0a6288e2238dc17,ihH 1 0x20bb7fca762888e2238dc17,ihH 1 0x20bcfdfc19bd88e2238dc18,ihH 1 0x20be8100e93c88e2238dc18,ihH 1 0x20c008d5bdaa88e2238dc18,ihH 1 0x20c19577563688e2238dc19,ihH 1 0x20c326e2596c88e2238dc19,ihH 1 0x20c4bd13564e88e2238dc19,ihH 1 0x20c65806c55a88e2238dc1a,ihH 1 0x20c7f7b9097f88e2238dc1a,ihH 1 0x20c99c26710188e2238dc1a,ihH 1 0x20cb454b364b88e2238dc1b,ihH 1 0x20ccf32380b888e2238dc1b,ihH 1 0x20cea5ab654888e2238dc1b,ihH 1 0x20d05cdee74e88e2238dc1c,ihH 1 0x20d218b9f90c88e2238dc1c,ihH 1 0x20d3d9387c4e88e2238dc1c,ihH 1 0x20d6658969a288e2238dc1d,ihH 1 0x20d832ea848588e2238dc1d,ihH 1 0x20da04eb24df88e2238dc1d,ihH 1 0x20dbdb86ea7888e2238dc1e,ihH 1 0x20ddb6b966c088e2238dc1e,ihH 1 0x20df967e1d2d88e2238dc1e,ihH 1 0x20e17ad0839c88e2238dc1f,ihH 1 0x20e363ac02a788e2238dc1f,ihH 1 0x20e5510bf5f788e2238dc1f,ihH 1 0x20e742ebac8d88e2238dc20]
def oin:List (List aj0):=[ihH 1 0x7b01,ihH 1 0x7b02,ihH 1 0x7b02,ihH 1 0x7b02,ihH 1 0x7b03,ihH 1 0x7b03,ihH 1 0x7b03,ihH 1 0x7b04,ihH 1 0x7b04,ihH 1 0x7b04,ihH 1 0x7b05,ihH 1 0x7b05,ihH 1 0x7b05,ihH 1 0x7b06,ihH 1 0x7b06,ihH 1 0x7b06,ihH 1 0x7b07,ihH 1 0x7b07,ihH 1 0x7b07,ihH 1 0x7b08,ihH 1 0x7b08,ihH 1 0x7b08,ihH 1 0x7b09,ihH 1 0x7b09,ihH 1 0x7b09,ihH 1 0x7b0a,ihH 1 0x7b0a,ihH 1 0x7b0a,ihH 1 0x7b0b,ihH 1 0x7b0b,ihH 1 0x7b0b,ihH 1 0x7b0c,ihH 1 0x7b0c,ihH 1 0x7b0c,ihH 1 0x7b0d,ihH 1 0x7b0d,ihH 1 0x220bea2b57e64c409697b0d,ihH 1 0x220c55d0d3c14c409ab7b0e,ihH 1 0x220cc33a8d8c4c409ed7b0e,ihH 1 0x220d326a2a2d4c40a2f7b0e,ihH 1 0x220da36101434c40a717b0f,ihH 1 0x220e162020914c40ab37b0f,ihH 1 0x220e8aa84f3e4c40af57b0f,ihH 1 0x220f00fa10f24c40b377b10,ihH 1 0x220f7915a8d24c40b797b10]
theorem oip:Trimmed oim 220 94:=aSS.sound (M:=oio) (N:=oin) Kq
end aaa.aaq
namespace aaa.aaq
open aeP
def oiq:aEl:=⟨2561,8,4,6,[45,42,40,38,36,33,30,35,31,26]⟩
def ois:List (List aj0):=[ihH 1 0x2080e76d3b088a20708de2e,ihH 1 0x208143b82cd88a20690de2b,ihH 1 0x2081a050108e8a20640de29,ihH 1 0x2081fda57eb58a205f0de27,ihH 1 0x20825c071cf18a205a0de25,ihH 1 0x2082bbb71a7e8a20528de22,ihH 1 0x20831cf1692d8a204b0de1f,ihH 1 0x20837fedf2e18a20578de24,ihH 1 0x2083e4e17bab8a204d8de20,ihH 1 0x80844bfe02ae8a20410de1b,ihH 2 0x8212d5cbb79228889837b748285863657be88e02b5dc05,ihH 1 0x82060c896e208a202f7de05,ihH 1 0x220720ca8ab58a20339de05,ihH 1 0x2207b0c7d4ca8a2037bde06,ihH 1 0x220844562b188a203bdde06,ihH 1 0x2208dba0aefe8a203ffde06,ihH 1 0x220976cfe5e18a20441de07,ihH 1 0x220a1609ca378a20483de07,ihH 1 0x220ab971def18a204c5de07,ihH 1 0x220b612944f98a20507de08,ihH 1 0x220c0d4ed25f8a20549de08,ihH 1 0x220cbdff2ad68a2058bde08,ihH 1 0x220d7354d9178a205cdde09,ihH 1 0x220e2d6868d18a2060fde09,ihH 1 0x220eec5080d08a20651de09,ihH 1 0x220fb021fd0b8a20693de0a,ihH 1 0x221078f008638a206d5de0a,ihH 1 0x221284542ed88a20717de0a,ihH 1 0x2213631d16658a20759de0b,ihH 1 0x221447346f818a2079bde0b,ihH 1 0x221530a8ff6b8a207ddde0b,ihH 1 0x22161f8842dc8a2081fde0c,ihH 1 0x221713de823c8a20861de0c,ihH 1 0x22180db6e4ec8a208a3de0c,ihH 1 0x22190d1b83948a208e5de0d,ihH 1 0x221a1215798b8a20927de0d,ihH 1 0x229b1cacf5428a20969de0d,ihH 1 0x229c2ce947c28a209abde0e,ihH 1 0x229d42d0f33b8a209edde0e,ihH 1 0x229e5e69b8b78a20a2fde0e,ihH 1 0x229f7fb8a4e58a20a71de0f,ihH 1 0x209bb1ab18ec8a22288de0f,ihH 1 0x209cb0c831ba8a22288de0f,ihH 1 0x209db4c718728a22288de10,ihH 1 0x209ebdaa10d78a22288de10,ihH 1 0x209fcb72f2398a22288de10,ihH 1 0x20a0de232e9b8a22288de11,ihH 1 0x20a1f5bbd95d8a22288de11,ihH 1 0x20a4291de0ea8a22288de11,ihH 1 0x20a551a264b48a22288de12,ihH 1 0x20a67f27f42d8a22288de12,ihH 1 0x20a7b1ae95428a22288de12,ihH 1 0x20a8e93606498a22288de13,ihH 1 0x20aa25bdc26b8a22288de13,ihH 1 0x20ab674505c68a22288de13,ihH 1 0x20acadcad1418a22288de14,ihH 1 0x20adf94dee178a22288de14,ihH 1 0x20af49ccf1268a22288de14,ihH 1 0x20b09f463e018a22288de15,ihH 1 0x20b1f9b809c98a22288de15,ihH 1 0x20b359205dd28a22288de15,ihH 1 0x20b4bd7d1a178a22288de16,ihH 1 0x20b626cbf7868a22288de16,ihH 1 0x20b7950a8a1e8a22288de16,ihH 1 0x20b9083642e58a22288de17,ihH 1 0x20ba804c71c28a22288de17,ihH 1 0x20bbfd4a472d8a22288de17,ihH 1 0x20bd7f2cd5c78a22288de18,ihH 1 0x20bf05f113d38a22288de18,ihH 1 0x20c09193dc928a22288de18,ihH 1 0x20c22211f18e8a22288de19,ihH 1 0x20c3b767fbc58a22288de19,ihH 1 0x20c551928cc68a22288de19,ihH 1 0x20c6f08e1fb78a22288de1a,ihH 1 0x20c894571a4b8a22288de1a,ihH 1 0x20ca3ce9cda48a22288de1a,ihH 1 0x20cbea4277288a22288de1b,ihH 1 0x20cd9c5d41498a22288de1b,ihH 1 0x20cf533644398a22288de1b,ihH 1 0x20d10ec9869b8a22288de1c,ihH 1 0x20d2cf12fe1c8a22288de1c,ihH 1 0x20d4940e900f8a22288de1c,ihH 1 0x20d72667031d8a22288de1d,ihH 1 0x20d8f86b725b8a22288de1d,ihH 1 0x20dacf1e38b98a22288de1d,ihH 1 0x20dcaa7afa028a22288de1e,ihH 1 0x20de8a7d4bbe8a22288de1e,ihH 1 0x20e06f20b59f8a22288de1e,ihH 1 0x20e25860b1d58a22288de1f,ihH 1 0x20e44638ad6f8a22288de1f,ihH 1 0x20e638a408a38a22288de1f,ihH 1 0x20e82f9e17208a22288de20]
def oir:List (List aj0):=[ihH 1 0x7901,ihH 1 0x7902,ihH 1 0x7902,ihH 1 0x7902,ihH 1 0x7903,ihH 1 0x7903,ihH 1 0x7903,ihH 1 0x7904,ihH 1 0x7904,ihH 1 0x7904,ihH 1 0x7905,ihH 1 0x7905,ihH 1 0x7905,ihH 1 0x7906,ihH 1 0x7906,ihH 1 0x7906,ihH 1 0x7907,ihH 1 0x7907,ihH 1 0x7907,ihH 1 0x7908,ihH 1 0x7908,ihH 1 0x7908,ihH 1 0x7909,ihH 1 0x7909,ihH 1 0x7909,ihH 1 0x790a,ihH 1 0x790a,ihH 1 0x790a,ihH 1 0x790b,ihH 1 0x790b,ihH 1 0x790b,ihH 1 0x790c,ihH 1 0x790c,ihH 1 0x790c,ihH 1 0x790d,ihH 1 0x790d,ihH 1 0x220bc862db924b00969790d,ihH 1 0x220c327e315b4b009ab790e,ihH 1 0x220c9e52ff354b009ed790e,ihH 1 0x220d0be2d7a64b00a2f790e,ihH 1 0x220d7b2f01064b00a71790f,ihH 1 0x220dec3878ca4b00ab3790f,ihH 1 0x220e5efff6b04b00af5790f,ihH 1 0x220ed385efc54b00b377910,ihH 1 0x220f49ca99494b00b797910]
theorem oit:Trimmed oiq 222 94:=aSS.sound (M:=ois) (N:=oir) Kq
end aaa.aaq
namespace aaa.aaq
open aeP
def oiu:aEl:=⟨2509,2,5,19,[45,42,40,38,36,33,30,35,31,26]⟩
def oiw:List (List aj0):=[ihH 1 0x2200e51124188a20708de2e,ihH 1 0x2081406d992c8a20690de2b,ihH 1 0x20819c1977668a20640de29,ihH 1 0x2081f88562db8a205f0de27,ihH 1 0x208256005a028a205a0de25,ihH 1 0x2082b4ccf80d8a20528de22,ihH 1 0x208315279bd48a204b0de1f,ihH 1 0x2083774896368a20578de24,ihH 1 0x2083db6508c98a204d8de20,ihH 1 0x208441af45188a20410de1b,ihH 2 0x8212a95bde7628874e37af022850298962274402b5bb05,ihH 2 0x82145624f3c228880c37b3c2205c032f72580202f7ce05,ihH 1 0x22071066df6b8a20339de05,ihH 1 0x22079f6c34868a2037bde06,ihH 1 0x2208320986a58a203bdde06,ihH 1 0x2208c86a0eb98a203ffde06,ihH 1 0x220962b65e7c8a20441de07,ihH 1 0x220a011472758a20483de07,ihH 1 0x220aa3a7c65f8a204c5de07,ihH 1 0x220b4a916ba68a20507de08,ihH 1 0x220bf5f021988a20549de08,ihH 1 0x220ca5e06edb8a2058bde08,ihH 1 0x220d5a7cbbbc8a205cdde09,ihH 1 0x220e13dd6d068a2060fde09,ihH 1 0x220ed218fef48a20651de09,ihH 1 0x220f954420048a20693de0a,ihH 1 0x22105d71cb608a206d5de0a,ihH 1 0x22126542a6ff8a20717de0a,ihH 1 0x2213436153a68a20759de0b,ihH 1 0x221426d44d228a2079bde0b,ihH 1 0x22950faa26038a207ddde0b,ihH 1 0x2295fdf0280d8a2081fde0c,ihH 1 0x2296f1b268c78a20861de0c,ihH 1 0x209449589bcc8a22288de0c,ihH 1 0x209521818c028a22288de0d,ihH 1 0x2095fe6ac7858a22288de0d,ihH 1 0x2096e01b15f48a22288de0d,ihH 1 0x2097c698841a8a22288de0e,ihH 1 0x2098b1e8705a8a22288de0e,ihH 1 0x2099a20f96658a22288de0e,ihH 1 0x209a97121a1d8a22288de0f,ihH 1 0x209b90f391d18a22288de0f,ihH 1 0x209c8fb70fc38a22288de0f,ihH 1 0x209d935f2b038a22288de10,ihH 1 0x209e9bee07bc8a22288de10,ihH 1 0x209fa9655edd8a22288de10,ihH 1 0x20a0bbc685428a22288de11,ihH 1 0x20a1d31272588a22288de11,ihH 1 0x20a4041740c18a22288de11,ihH 1 0x20a52c4d3a708a22288de12,ihH 1 0x20a6598671498a22288de12,ihH 1 0x20a78bc2d2a28a22288de12,ihH 1 0x20a8c30205478a22288de13,ihH 1 0x20a9ff436ddc8a22288de13,ihH 1 0x20ab408632f78a22288de13,ihH 1 0x20ac86c940eb8a22288de14,ihH 1 0x20add20b4d498a22288de14,ihH 1 0x20af224ada278a22288de14,ihH 1 0x20b0778639268a22288de15,ihH 1 0x20b1d1bb8e488a22288de15,ihH 1 0x20b330e8d2838a22288de15,ihH 1 0x20b4950bd6388a22288de16,ihH 1 0x20b5fe22436b8a22288de16,ihH 1 0x20b76c299fe18a22288de16,ihH 1 0x20b8df1f4f0d8a22288de17,ihH 1 0x20ba570093db8a22288de17,ihH 1 0x20bbd3ca92658a22288de17,ihH 1 0x20bd557a51798a22288de18,ihH 1 0x20bedc0cbc128a22288de18,ihH 1 0x20c0677ea2ab8a22288de18,ihH 1 0x20c1f7ccbc828a22288de19,ihH 1 0x20c38cf3a8c28a22288de19,ihH 1 0x20c526efef948a22288de19,ihH 1 0x20c6c5be03278a22288de1a,ihH 1 0x20c8695a40988a22288de1a,ihH 1 0x20ca11c0f0d98a22288de1a,ihH 1 0x20cbbeee49788a22288de1b,ihH 1 0x20cd70de6d6a8a22288de1b,ihH 1 0x20cf278d6db58a22288de1b,ihH 1 0x20d0e2f74a1e8a22288de1c,ihH 1 0x20d2a317f1c68a22288de1c,ihH 1 0x20d467eb43b58a22288de1c,ihH 1 0x20d6f93c2d898a22288de1d,ihH 1 0x20d8cb18633d8a22288de1d,ihH 1 0x20daa1a372628a22288de1d,ihH 1 0x20dc7cd8f9568a22288de1e,ihH 1 0x20de5cb488718a22288de1e,ihH 1 0x20e04131a2668a22288de1e,ihH 1 0x20e22a4bbca18a22288de1f,ihH 1 0x20e417fe3f968a22288de1f,ihH 1 0x20e60a4487188a22288de1f,ihH 1 0x20e80119e29c8a22288de20,ihH 1 0x2569fc79957f8a22288de20]
def oiv:List (List aj0):=[ihH 1 0x7c01,ihH 1 0x7c02,ihH 1 0x7c02,ihH 1 0x7c02,ihH 1 0x7c03,ihH 1 0x7c03,ihH 1 0x7c03,ihH 1 0x7c04,ihH 1 0x7c04,ihH 1 0x7c04,ihH 1 0x7c05,ihH 1 0x7c05,ihH 1 0x7c05,ihH 1 0x7c06,ihH 1 0x7c06,ihH 1 0x7c06,ihH 1 0x7c07,ihH 1 0x7c07,ihH 1 0x7c07,ihH 1 0x7c08,ihH 1 0x7c08,ihH 1 0x7c08,ihH 1 0x7c09,ihH 1 0x7c09,ihH 1 0x7c09,ihH 1 0x7c0a,ihH 1 0x7c0a,ihH 1 0x7c0a,ihH 1 0x7c0b,ihH 1 0x7c0b,ihH 1 0x7c0b,ihH 1 0x7c0c,ihH 1 0x7c0c,ihH 1 0x7c0c,ihH 1 0x7c0d,ihH 1 0x220b7c4b7e534ce09277c0d,ihH 1 0x220be68fa1014ce09697c0d,ihH 1 0x220c529d5eac4ce09ab7c0e,ihH 1 0x220cc076a8e34ce09ed7c0e,ihH 1 0x220d301d1fb84ce0a2f7c0e,ihH 1 0x220da192156a4ce0a717c0f,ihH 1 0x220e14d691df4ce0ab37c0f,ihH 1 0x220e89eb56054ce0af57c0f,ihH 1 0x220f00d0defd4ce0b377c10,ihH 1 0x220f7987692e4ce0b797c10]
theorem oix:Trimmed oiu 222 95:=aSS.sound (M:=oiw) (N:=oiv) Kq
end aaa.aaq
namespace aaa.aaq
open aeP
def oiy:aEl:=⟨2433,2,6,35,[45,42,40,38,36,33,30,35,31,26]⟩
def oiA:List (List aj0):=[ihH 1 0x2080e30de2df8d40708e32e,ihH 1 0x20813da2f4fb8d40690e32b,ihH 1 0x2081989013168d40640e329,ihH 1 0x2081f44870478d405f0e327,ihH 1 0x208253d656458d405a0e325,ihH 1 0x2082b27776808d40528e322,ihH 1 0x208312b96d5f8d404b0e31f,ihH 1 0x208374d6f4198d40578e324,ihH 1 0x2083d907696b8d404d8e320,ihH 1 0x20843f7f2e728d40410e31b,ihH 1 0x82057de3ba338d402b5e305,ihH 1 0x2205fcbe9cb98d402f7e305,ihH 1 0x22070ea7331e8d40339e305,ihH 1 0x22079e66a0268d4037be306,ihH 1 0x220831e5e4e48d403bde306,ihH 1 0x2208c95189d78d403ffe306,ihH 1 0x220964d3436b8d40441e307,ihH 1 0x220a049206ea8d40483e307,ihH 1 0x220aa8b222098d404c5e307,ihH 1 0x220b515554a58d40507e308,ihH 1 0x220bfe9aec2f8d40549e308,ihH 1 0x220cb09fe0538d4058be308,ihH 1 0x220d677ef06e8d405cde309,ihH 1 0x220e2350c14a8d4060fe309,ihH 1 0x220ee42bfae78d40651e309,ihH 1 0x220faa2565e58d40693e30a,ihH 1 0x2210755008528d406d5e30a,ihH 1 0x22127fa93be28d40717e30a,ihH 1 0x2213612f21e98d40759e30b,ihH 1 0x22144839ed518d4079be30b,ihH 1 0x229534d81d478d407dde30b,ihH 1 0x22962716e07d8d4081fe30c,ihH 1 0x22971f022b0c8d40861e30c,ihH 1 0x209473775da48d42350e30c,ihH 1 0x20954f7926458d42350e30d,ihH 1 0x20963063c26e8d42350e30d,ihH 1 0x2097163dd0e98d42350e30d,ihH 1 0x2098010d34448d42350e30e,ihH 1 0x2098f0d71fcb8d42350e30e,ihH 1 0x2099e5a023a18d42350e30e,ihH 1 0x209adf6c38158d42350e30f,ihH 1 0x209bde3ec8218d42350e30f,ihH 1 0x209ce21abb368d42350e30f,ihH 1 0x209deb027e5a8d42350e310,ihH 1 0x209ef8f80c968d42350e310,ihH 1 0x20a00bfcf6cd8d42350e310,ihH 1 0x20a124126b018d42350e311,ihH 1 0x20a241393b0c8d42350e311,ihH 1 0x20a47927f25c8d42350e311,ihH 1 0x20a5a79fd6ce8d42350e312,ihH 1 0x20a6db4226a98d42350e312,ihH 1 0x20a8140eae208d42350e312,ihH 1 0x20a95204f4488d42350e313,ihH 1 0x20aa95243f7b8d42350e313,ihH 1 0x20abdd6b99768d42350e313,ihH 1 0x20ad2ad9d3188d42350e314,ihH 1 0x20ae7d6d87ea8d42350e314,ihH 1 0x20afd525215e8d42350e314,ihH 1 0x20b131fed9cc8d42350e315,ihH 1 0x20b293f8bf418d42350e315,ihH 1 0x20b3fb10b6128d42350e315,ihH 1 0x20b567447b3f8d42350e316,ihH 1 0x20b6d891a6af8d42350e316,ihH 1 0x20b84ef5ad3a8d42350e316,ihH 1 0x20b9ca6de2948d42350e317,ihH 1 0x20bb4af77b118d42350e317,ihH 1 0x20bcd08f8d4a8d42350e317,ihH 1 0x20be5b3313a18d42350e318,ihH 1 0x20bfeadeedab8d42350e318,ihH 1 0x20c17f8fe1828d42350e318,ihH 1 0x20c319429cfb8d42350e319,ihH 1 0x20c4b7f3b6c68d42350e319,ihH 1 0x20c65b9faf7e8d42350e319,ihH 1 0x20c80442f2a38d42350e31a,ihH 1 0x20c9b1d9d7808d42350e31a,ihH 1 0x20cb6460a2028d42350e31a,ihH 1 0x20cd1bd383888d42350e31b,ihH 1 0x20ced82e9b958d42350e31b,ihH 1 0x20d0996df8828d42350e31b,ihH 1 0x20d25f8d98218d42350e31c,ihH 1 0x20d42a8968518d42350e31c,ihH 1 0x20d5fa5d478a8d42350e31c,ihH 1 0x20d89940b12e8d42350e31d,ihH 1 0x20da767d186a8d42350e31d,ihH 1 0x20dc588e0f158d42350e31d,ihH 1 0x20de3f6f355e8d42350e31e,ihH 1 0x20e02b1c1e098d42350e31e,ihH 1 0x20e21b904ecd8d42350e31e,ihH 1 0x20e410c740a88d42350e31f,ihH 1 0x20e60abc60348d42350e31f,ihH 1 0x20e8096b0def8d42350e31f,ihH 1 0x20ea0cce9e838d42350e320,ihH 1 0x256c14e25b078d42350e320,ihH 1 0x256e21a1813f8d42350e320,ihH 1 0x25f0330743cd8d42350e321]
def oiz:List (List aj0):=[ihH 1 0x7c01,ihH 1 0x7c02,ihH 1 0x7c02,ihH 1 0x7c02,ihH 1 0x7c03,ihH 1 0x7c03,ihH 1 0x7c03,ihH 1 0x7c04,ihH 1 0x7c04,ihH 1 0x7c04,ihH 1 0x7c05,ihH 1 0x7c05,ihH 1 0x7c05,ihH 1 0x7c06,ihH 1 0x7c06,ihH 1 0x7c06,ihH 1 0x7c07,ihH 1 0x7c07,ihH 1 0x7c07,ihH 1 0x7c08,ihH 1 0x7c08,ihH 1 0x7c08,ihH 1 0x7c09,ihH 1 0x7c09,ihH 1 0x7c09,ihH 1 0x7c0a,ihH 1 0x7c0a,ihH 1 0x7c0a,ihH 1 0x7c0b,ihH 1 0x7c0b,ihH 1 0x7c0b,ihH 1 0x7c0c,ihH 1 0x7c0c,ihH 1 0x7c0c,ihH 1 0x220aeef20ae94ce08e57c0d,ihH 1 0x220b5ea91c894ce09277c0d,ihH 1 0x220bc86276074ce09697c0d,ihH 1 0x220c33e855e94ce09ab7c0e,ihH 1 0x220ca13c98c94ce09ed7c0e,ihH 1 0x220d1060c9ad4ce0a2f7c0e,ihH 1 0x220d815625c54ce0a717c0f,ihH 1 0x220df41d9ffe4ce0ab37c0f,ihH 1 0x220e68b7e46a4ce0af57c0f,ihH 1 0x220edf255b814ce0b377c10,ihH 1 0x220f57662d404ce0b797c10,ihH 1 0x220fd17a44164ce0bbb7c10]
theorem oiB:Trimmed oiy 227 97:=aSS.sound (M:=oiA) (N:=oiz) Kq
end aaa.aaq
namespace aaa.aaq
open aeP Raw adI Biv
theorem ohJ{b:ℕ}(hd:3≤3*b)(hb:b≤a6i.limit 3):oaP b 3:=by
 rw[show a6i.limit 3=8 by decide+kernel] at hb
 have hlow:1≤b:=by omega
 interval_cases b
 · exact Or.inl Kq
 · exact Or.inl Kq
 · exact Or.inl Kq
 · exact Or.inl Kq
 · exact Or.inl Kq
 · exact Or.inl Kq
 · exact Or.inl Kq
 · exact Or.inl Kq
def oeD:List aVO:=[⟨902326,8230,3336,6280,35,173,2,1,648585,192949824060799⟩,⟨999028,10857,4494,8395,62,181,3,1,1282840,464845173410630⟩,⟨1146780,8057,3473,6172,32,176,2,1,701980,213255693994010⟩,⟨1385966,10796,5143,8320,43,178,2,1,2936581,896469025723807⟩,⟨1604484,7862,4055,6061,28,181,2,1,987308,310071984004729⟩]
theorem oeE:aVN 5 4 (a6m 5 4) 220 94:=aaa.Biv.jq2 (xs:=oeD) Kq
def oeF:List aVO:=[⟨1019995,11518,4680,8929,67,180,3,1,1550359,560512958114857⟩,⟨1112601,8555,3639,6647,49,182,3,1,532643,193790914033609⟩,⟨1282150,7435,3358,5710,29,178,2,1,572695,176536826165736⟩,⟨1572152,10720,5091,8276,40,181,2,1,2807006,888782357504685⟩,⟨1782760,7111,4082,5469,22,183,2,1,837405,267769053383262⟩]
theorem oeG:aVN 6 4 (a6m 6 4) 220 94:=aaa.Biv.jq2 (xs:=oeF) Kq
def oeH:List aVO:=[⟨1042694,9851,4058,7642,57,181,3,1,857590,312140798034167⟩,⟨1132927,11440,4849,8904,66,182,3,1,1686927,615244069238465⟩,⟨1268953,11904,5191,9307,68,184,3,1,2128210,787199634549905⟩,⟨1476808,10957,5227,8451,42,181,2,1,3083380,975995216932150⟩,⟨1845382,8262,4666,6409,31,185,2,1,1497947,485938689470195⟩,⟨1961036,8758,5063,6828,32,186,2,1,1614975,575773817934242⟩]
theorem oeI:aVN 7 4 (a6m 7 4) 220 94:=aaa.Biv.jq2 (xs:=oeH) Kq
def oeJ:List aVO:=[⟨1284212,11752,5012,9054,47,178,2,1,3056730,956573394532790⟩,⟨1650711,5141,2397,3987,20,180,2,1,142011,44724324685759⟩,⟨2139312,6091,3343,4741,21,185,2,1,415960,135830320643922⟩]
theorem oeK:aVN 8 4 (a6m 8 4) 222 94:=aaa.Biv.jq2 (xs:=oeJ) Kq
def oeL:List aVO:=[⟨1415808,11505,5011,8892,46,178,2,1,2988694,931134722291149⟩,⟨1802009,8255,3844,6458,35,181,2,1,927543,297512827645870⟩,⟨2317588,10346,5754,8241,45,185,2,1,3527474,1164784344475171⟩]
theorem oeM:aVN 9 4 (a6m 9 4) 220 94:=aaa.Biv.jq2 (xs:=oeL) Kq
def oez:List aVO:=[⟨1771559,10751,5125,8382,43,180,2,1,2889448,907716776773019⟩,⟨2495864,6883,3886,5485,30,186,2,1,712584,237720862001361⟩]
theorem oeA:aVN 10 4 (a6m 10 4) 220 94:=aaa.Biv.jq2 (xs:=oez) Kq
def oeB:List aVO:=[⟨2016596,11841,5789,9393,56,182,2,1,4378123,1423263189763668⟩,⟨2674140,7406,4001,5672,14,176,1,1,1867545,504025747111297⟩]
theorem oeC:aVN 11 4 (a6m 11 4) 220 94:=aaa.Biv.jq2 (xs:=oeB) Kq
theorem ohK{b:ℕ}(hd:4≤3*b)(hb:b≤a6i.limit 4):oaP b 4:=by
 rw[show a6i.limit 4=11 by decide+kernel] at hb
 have hlow:2≤b:=by omega
 interval_cases b
 · exact Or.inl Kq
 · exact Or.inl Kq
 · exact Or.inl Kq
 · exact Or.inr ⟨oim,220,94,oip,oeE,by decide+kernel⟩
 · exact Or.inr ⟨oim,220,94,oip,oeG,by decide+kernel⟩
 · exact Or.inr ⟨oim,220,94,oip,oeI,by decide+kernel⟩
 · exact Or.inr ⟨oiq,222,94,oit,oeK,by decide+kernel⟩
 · exact Or.inr ⟨oim,220,94,oip,oeM,by decide+kernel⟩
 · exact Or.inr ⟨oim,220,94,oip,oeA,by decide+kernel⟩
 · exact Or.inr ⟨oim,220,94,oip,oeC,by decide+kernel⟩
def oeV:List aVO:=[⟨752514,5778,2285,4423,35,177,3,1,83469,32928762075980⟩,⟨1037225,8526,3342,6474,29,177,2,1,644009,218471629753310⟩,⟨1247932,9952,4236,7544,26,178,2,1,1527744,509233091831698⟩]
theorem oeW:aVN 2 5 (a6m 2 5) 222 95:=aaa.Biv.jq2 (xs:=oeV) Kq
def oeX:List aVO:=[⟨871982,9958,3624,7687,63,179,3,1,560410,239642938271594⟩,⟨1208370,5495,2155,4214,22,178,2,1,108269,37584982213439⟩,⟨1426208,7685,3338,5817,17,180,2,1,576046,194880849067509⟩]
theorem oeY:aVN 3 5 (a6m 3 5) 222 95:=aaa.Biv.jq2 (xs:=oeX) Kq
def oeZ:List aVO:=[⟨1006861,10499,4261,8019,44,176,2,1,1594670,534112421201541⟩,⟨1346822,9761,4146,7504,37,178,2,1,1372323,462935426510407⟩,⟨1604484,7777,3561,5936,21,182,2,1,681876,234386705823597⟩]
theorem oe0:aVN 4 5 (a6m 4 5) 222 95:=aaa.Biv.jq2 (xs:=oeZ) Kq
def oe1:List aVO:=[⟨1170418,6454,2574,4969,29,177,2,1,212684,73160263926837⟩,⟨1504411,8915,3793,6901,36,180,2,1,939803,326455601184634⟩,⟨1782760,10353,5391,8061,39,183,2,1,2917477,999420755690917⟩]
theorem oe2:aVN 5 5 (a6m 5 5) 222 95:=aaa.Biv.jq2 (xs:=oe1) Kq
def oe3:List aVO:=[⟨1302966,7020,2869,5426,31,178,2,1,319486,110352712272930⟩,⟨1645828,9798,4394,7596,38,182,2,1,1579444,552599736536553⟩,⟨1961036,9707,5212,7573,36,184,2,1,2417473,835738392566005⟩]
theorem oe4:aVN 6 5 (a6m 6 5) 222 95:=aaa.Biv.jq2 (xs:=oe3) Kq
def oe5:List aVO:=[⟨1369846,9059,3512,6987,36,180,2,1,770702,275367926363244⟩,⟨1734490,10857,4889,8460,44,182,2,1,2398789,841690042771017⟩,⟨2139312,10215,5816,7900,30,186,2,1,3489462,1211593786703925⟩]
theorem oe6:aVN 7 5 (a6m 7 5) 222 95:=aaa.Biv.jq2 (xs:=oe5) Kq
def oe7:List aVO:=[⟨1581683,10049,4257,7819,42,180,2,1,1494400,522068014498400⟩,⟨1991737,6216,3067,4732,13,175,1,1,710677,199307273427159⟩,⟨2317588,4383,2533,3505,21,186,2,1,111403,40342767126219⟩]
theorem oe8:aVN 8 5 (a6m 8 5) 222 95:=aaa.Biv.jq2 (xs:=oe7) Kq
def oe9:List aVO:=[⟨1709226,5448,2391,4245,22,181,2,1,142530,49822115550882⟩,⟨2495844,7555,3758,5781,15,176,1,1,1593328,452322324003483⟩,⟨2495864,4310,2441,3339,10,186,1,1,110461,43622813037099⟩]
theorem ofa:aVN 9 5 (a6m 9 5) 222 95:=aaa.Biv.jq2 (xs:=oe9) Kq
def oeN:List aVO:=[⟨1810776,6099,2695,4766,25,183,2,1,224505,80402796406885⟩,⟨2671476,3974,2110,3035,8,178,1,1,140416,40683083311200⟩,⟨2674140,5123,2939,3929,9,186,1,1,232363,91673457351124⟩]
theorem oeO:aVN 10 5 (a6m 10 5) 222 95:=aaa.Biv.jq2 (xs:=oeN) Kq
def oeP:List aVO:=[⟨2217396,6357,2895,5035,26,184,2,1,290569,104882177651979⟩,⟨2852416,3653,2115,2816,7,178,1,1,124095,35890620160053⟩]
theorem oeQ:aVN 11 5 (a6m 11 5) 222 95:=aaa.Biv.jq2 (xs:=oeP) Kq
def oeR:List aVO:=[⟨2114401,4612,2160,3618,18,186,2,1,85315,31161429737853⟩,⟨3030692,4609,2664,3512,8,180,1,1,310844,91761600106850⟩]
theorem oeS:aVN 12 5 (a6m 12 5) 222 95:=aaa.Biv.jq2 (xs:=oeR) Kq
def oeT:List aVO:=[⟨2333368,4180,2011,3295,16,186,2,1,62444,22685436313300⟩,⟨3208968,2502,1409,1940,6,179,1,1,24599,7269051840050⟩]
theorem oeU:aVN 13 5 (a6m 13 5) 222 95:=aaa.Biv.jq2 (xs:=oeT) Kq
theorem ohL{b:ℕ}(hd:5≤3*b)(hb:b≤a6i.limit 5):oaP b 5:=by
 rw[show a6i.limit 5=13 by decide+kernel] at hb
 have hlow:2≤b:=by omega
 interval_cases b
 · exact Or.inr ⟨oiu,222,95,oix,oeW,by decide+kernel⟩
 · exact Or.inr ⟨oiu,222,95,oix,oeY,by decide+kernel⟩
 · exact Or.inr ⟨oiu,222,95,oix,oe0,by decide+kernel⟩
 · exact Or.inr ⟨oiu,222,95,oix,oe2,by decide+kernel⟩
 · exact Or.inr ⟨oiu,222,95,oix,oe4,by decide+kernel⟩
 · exact Or.inr ⟨oiu,222,95,oix,oe6,by decide+kernel⟩
 · exact Or.inr ⟨oiu,222,95,oix,oe8,by decide+kernel⟩
 · exact Or.inr ⟨oiu,222,95,oix,ofa,by decide+kernel⟩
 · exact Or.inr ⟨oiu,222,95,oix,oeO,by decide+kernel⟩
 · exact Or.inr ⟨oiu,222,95,oix,oeQ,by decide+kernel⟩
 · exact Or.inr ⟨oiu,222,95,oix,oeS,by decide+kernel⟩
 · exact Or.inr ⟨oiu,222,95,oix,oeU,by decide+kernel⟩
def ofq:List aVO:=[⟨854443,5211,1963,3952,22,179,2,1,68695,27416987618410⟩,⟨1426208,9955,3882,7679,38,181,2,1,1049825,421331955295093⟩]
theorem ofr:aVN 2 6 (a6m 2 6) 227 97:=aaa.Biv.jq2 (xs:=ofq) Kq
def ofs:List aVO:=[⟨933080,6537,2432,5020,36,185,3,1,99730,50802423430958⟩,⟨1604484,5907,2341,4473,11,176,1,1,301476,95399800135369⟩]
theorem oft:aVN 3 6 (a6m 3 6) 227 97:=aaa.Biv.jq2 (xs:=ofs) Kq
def ofu:List aVO:=[⟨1062230,7375,2713,5693,40,186,3,1,156844,81387925070683⟩,⟨1524895,7520,2969,5809,29,184,2,1,345406,143130803085258⟩,⟨1782760,5182,2213,3931,10,186,2,1,103756,41553063124281⟩]
theorem ofv:aVN 4 6 (a6m 4 6) 227 97:=aaa.Biv.jq2 (xs:=ofu) Kq
def ofw:List aVO:=[⟨1377110,5707,2213,4388,22,183,2,1,108938,44875895911976⟩,⟨1961036,6778,2928,5140,12,178,1,1,656250,209533978553337⟩]
theorem ofx:aVN 5 6 (a6m 5 6) 227 97:=aaa.Biv.jq2 (xs:=ofw) Kq
def ofy:List aVO:=[⟨1416811,5061,1909,3892,19,184,2,1,62116,26142278675871⟩,⟨1810190,7299,3057,5682,28,186,2,1,360974,150107839535724⟩,⟨2139312,6188,2762,4728,13,181,1,1,474036,157659889337674⟩]
theorem ofz:aVN 6 6 (a6m 6 6) 227 97:=aaa.Biv.jq2 (xs:=ofy) Kq
def ofA:List aVO:=[⟨1522890,7762,3038,6015,32,185,2,1,373363,158231011094434⟩,⟨1970331,5921,2632,4634,23,186,2,1,185326,75679152788191⟩,⟨2317588,4826,2388,3661,7,181,1,1,235756,76833303254829⟩]
theorem ofB:aVN 7 6 (a6m 7 6) 227 97:=aaa.Biv.jq2 (xs:=ofA) Kq
def ofC:List aVO:=[⟨1585494,5990,2381,4623,22,186,2,1,141386,59552849748310⟩,⟨2003250,5836,2634,4577,23,186,2,1,182016,74124069652241⟩,⟨2495864,4610,2376,3498,7,181,1,1,218640,70806482516167⟩]
theorem ofD:aVN 8 6 (a6m 8 6) 227 97:=aaa.Biv.jq2 (xs:=ofC) Kq
def ofE:List aVO:=[⟨1812622,4489,1839,3494,17,186,2,1,48561,20357348057610⟩,⟨2674140,6057,2920,4646,12,180,1,1,552361,178512370292749⟩]
theorem ofF:aVN 9 6 (a6m 9 6) 227 97:=aaa.Biv.jq2 (xs:=ofE) Kq
def ofb:List aVO:=[⟨1900016,5005,2114,3809,10,178,1,1,181880,58464837817033⟩,⟨2852416,3551,1811,2728,7,180,1,1,75415,24206472284581⟩]
theorem ofc:aVN 10 6 (a6m 10 6) 227 97:=aaa.Biv.jq2 (xs:=ofb) Kq
def ofd:List aVO:=[⟨2003514,5244,2168,3992,10,179,1,1,206758,67509048094811⟩,⟨3028519,3381,1803,2578,6,183,1,1,67969,22487808501847⟩,⟨3030692,4245,2433,3169,1,186,1,1,108628,46239012767169⟩]
theorem ofe:aVN 11 6 (a6m 11 6) 227 97:=aaa.Biv.jq2 (xs:=ofd) Kq
def ofg:List aVO:=[⟨2358238,4349,1881,3334,9,180,1,1,109186,35943305713894⟩,⟨3208968,2808,1444,2150,5,184,1,1,29106,9832400189450⟩]
theorem ofh:aVN 12 6 (a6m 12 6) 227 97:=aaa.Biv.jq2 (xs:=ofg) Kq
def ofi:List aVO:=[⟨2329567,3787,1631,2936,10,180,1,1,59887,19950622954573⟩,⟨3387244,3005,1686,2333,7,183,1,1,46709,15561278501779⟩]
theorem ofj:aVN 13 6 (a6m 13 6) 227 97:=aaa.Biv.jq2 (xs:=ofi) Kq
def ofk:List aVO:=[⟨2798130,3181,1420,2443,6,181,1,1,34194,11327563360713⟩,⟨3565520,3460,1954,2702,8,185,1,1,81350,27975933716347⟩]
theorem ofl:aVN 14 6 (a6m 14 6) 227 97:=aaa.Biv.jq2 (xs:=ofk) Kq
def ofm:List aVO:=[⟨2814186,3581,1607,2751,7,182,1,1,55016,18457930266706⟩,⟨3743796,3330,1844,2615,7,185,1,1,69183,23691107744738⟩]
theorem ofn:aVN 15 6 (a6m 15 6) 227 97:=aaa.Biv.jq2 (xs:=ofm) Kq
def ofo:List aVO:=[⟨3275092,3166,1473,2438,6,184,1,1,36690,12549559951764⟩,⟨3922072,3169,1829,2573,11,186,1,1,54303,19653948178171⟩]
theorem ofp:aVN 16 6 (a6m 16 6) 227 97:=aaa.Biv.jq2 (xs:=ofo) Kq
theorem ohM{b:ℕ}(hd:6≤3*b)(hb:b≤a6i.limit 6):oaP b 6:=by
 rw[show a6i.limit 6=16 by decide+kernel] at hb
 have hlow:2≤b:=by omega
 interval_cases b
 · exact Or.inr ⟨oiy,227,97,oiB,ofr,by decide+kernel⟩
 · exact Or.inr ⟨oiy,227,97,oiB,oft,by decide+kernel⟩
 · exact Or.inr ⟨oiy,227,97,oiB,ofv,by decide+kernel⟩
 · exact Or.inr ⟨oiy,227,97,oiB,ofx,by decide+kernel⟩
 · exact Or.inr ⟨oiy,227,97,oiB,ofz,by decide+kernel⟩
 · exact Or.inr ⟨oiy,227,97,oiB,ofB,by decide+kernel⟩
 · exact Or.inr ⟨oiy,227,97,oiB,ofD,by decide+kernel⟩
 · exact Or.inr ⟨oiy,227,97,oiB,ofF,by decide+kernel⟩
 · exact Or.inr ⟨oiy,227,97,oiB,ofc,by decide+kernel⟩
 · exact Or.inr ⟨oiy,227,97,oiB,ofe,by decide+kernel⟩
 · exact Or.inr ⟨oiy,227,97,oiB,ofh,by decide+kernel⟩
 · exact Or.inr ⟨oiy,227,97,oiB,ofj,by decide+kernel⟩
 · exact Or.inr ⟨oiy,227,97,oiB,ofl,by decide+kernel⟩
 · exact Or.inr ⟨oiy,227,97,oiB,ofn,by decide+kernel⟩
 · exact Or.inr ⟨oiy,227,97,oiB,ofp,by decide+kernel⟩
end aaa.aaq
end
section
namespace aaa.aaq
open aeP
def oiC:aEl:=⟨2384,3,7,56,[45,42,40,38,36,33,30,35,31,26]⟩
def oiE:List (List aj0):=[ihH 1 0x2080e1c0210e8e80708e52e,ihH 1 0x20813bd353fd8e80690e52b,ihH 1 0x20819642e68d8e80640e529,ihH 1 0x2081f18334078e805f0e527,ihH 1 0x20824de740038e805a0e525,ihH 1 0x2082abb59e438e80528e522,ihH 1 0x20830b2e79ec8e804b0e51f,ihH 1 0x2083707b8e688e80578e524,ihH 1 0x2083d46137d08e804d8e520,ihH 1 0x20843a9a99fc8e80410e51b,ihH 2 0x82128d687bce3a08343974c220530f743bc82a02b5d205,ihH 1 0x2205f6968dcf8e802f7e505,ihH 1 0x22070797155e8e80339e505,ihH 1 0x2207974381a28e8037be506,ihH 1 0x22082ac2cd4b8e803bde506,ihH 1 0x2208c2420b648e803ffe506,ihH 1 0x22095deb63c68e80441e507,ihH 1 0x2209fde629c38e80483e507,ihH 1 0x220aa256f58a8e804c5e507,ihH 1 0x220b4b5fbfb78e80507e508,ihH 1 0x220bf91ffe9c8e80549e508,ihH 1 0x220cabb4c4b28e8058be508,ihH 1 0x220d6338dfbb8e805cde509,ihH 1 0x220e1fc4f82b8e8060fe509,ihH 1 0x220ee16fb0688e80651e509,ihH 1 0x220fa84dc3988e80693e50a,ihH 1 0x2210747223bc8e806d5e50a,ihH 1 0x22127e733c008e80717e50a,ihH 1 0x2213611a29198e80759e50b,ihH 1 0x2214495bc0d18e8079be50b,ihH 1 0x2215374662218e807dde50b,ihH 1 0x22162ae718b78e8081fe50c,ihH 1 0x22172449b38c8e80861e50c,ihH 1 0x22982378da388e808a3e50c,ihH 1 0x2299287e211b8e808e5e50d,ihH 1 0x229a33621c4e8e80927e50d,ihH 1 0x209720640f538e823a0e50d,ihH 1 0x20980cca67b58e823a0e50e,ihH 1 0x2098fe3c9b688e823a0e50e,ihH 1 0x2099f4bf19078e823a0e50e,ihH 1 0x209af055b7f98e823a0e50f,ihH 1 0x209bf103c3138e823a0e50f,ihH 1 0x209cf6cc02828e823a0e50f,ihH 1 0x209e01b0c4f28e823a0e510,ihH 1 0x209f11b3e8138e823a0e510,ihH 1 0x20a026d6e07b8e823a0e510,ihH 1 0x20a1411ac0ec8e823a0e511,ihH 1 0x20a2608041158e823a0e511,ihH 1 0x20a49a53b5e48e823a0e511,ihH 1 0x20a5cb32f9638e823a0e512,ihH 1 0x20a7014d19b88e823a0e512,ihH 1 0x20a83ca1cc398e823a0e512,ihH 1 0x20a97d3082258e823a0e513,ihH 1 0x20aac2f86d0a8e823a0e513,ihH 1 0x20ac0df882d48e823a0e513,ihH 1 0x20ad5e2f818f8e823a0e514,ihH 1 0x20aeb39bf2e28e823a0e514,ihH 1 0x20b00e3c2f498e823a0e514,ihH 1 0x20b16e0e610e8e823a0e515,ihH 1 0x20b2d310870e8e823a0e515,ihH 1 0x20b43d4077408e823a0e515,ihH 1 0x20b5ac9be11c8e823a0e516,ihH 1 0x20b721204fc48e823a0e516,ihH 1 0x20b89acb2c0d8e823a0e516,ihH 1 0x20ba1999be628e823a0e517,ihH 1 0x20bb9d8930818e823a0e517,ihH 1 0x20bd26968f158e823a0e517,ihH 1 0x20beb4becb3b8e823a0e518,ihH 1 0x20c047febbe08e823a0e518,ihH 1 0x20c1e0531f0e8e823a0e518,ihH 1 0x20c37db89b1c8e823a0e519,ihH 1 0x20c5202bbfc88e823a0e519,ihH 1 0x20c6c7a907458e823a0e519,ihH 1 0x20c8742cd7298e823a0e51a,ihH 1 0x20ca25b381538e823a0e51a,ihH 1 0x20cbdc3944be8e823a0e51a,ihH 1 0x20cd97ba4e468e823a0e51b,ihH 1 0x20cf5832b95c8e823a0e51b,ihH 1 0x20d11d9e90b48e823a0e51b,ihH 1 0x20d2e7f9cedd8e823a0e51c,ihH 1 0x20d4b7405ed88e823a0e51c,ihH 1 0x20d68b6e1c9e8e823a0e51c,ihH 1 0x20d92f614dbb8e823a0e51d,ihH 1 0x20db111dcf8a8e823a0e51d,ihH 1 0x20dcf7be1b018e823a0e51d,ihH 1 0x20dee33dcf0f8e823a0e51e,ihH 1 0x20e0d3987d8d8e823a0e51e,ihH 1 0x20e2c8c9ab8f8e823a0e51e,ihH 1 0x20e4c2ccd1c18e823a0e51f,ihH 1 0x20e6c19d5cb38e823a0e51f,ihH 1 0x20e8c536ad1f8e823a0e51f,ihH 1 0x20eacd9418338e823a0e520,ihH 1 0x20ecdab0e7ca8e823a0e520,ihH 1 0x24eeec885aae8e823a0e520,ihH 1 0x24f10315a4c88e823a0e521,ihH 1 0x24f31e53ef588e823a0e521]
def oiD:List (List aj0):=[ihH 1 0x7c01,ihH 1 0x7c02,ihH 1 0x7c02,ihH 1 0x7c02,ihH 1 0x7c03,ihH 1 0x7c03,ihH 1 0x7c03,ihH 1 0x7c04,ihH 1 0x7c04,ihH 1 0x7c04,ihH 1 0x7c05,ihH 1 0x7c05,ihH 1 0x7c05,ihH 1 0x7c06,ihH 1 0x7c06,ihH 1 0x7c06,ihH 1 0x7c07,ihH 1 0x7c07,ihH 1 0x7c07,ihH 1 0x7c08,ihH 1 0x7c08,ihH 1 0x7c08,ihH 1 0x7c09,ihH 1 0x7c09,ihH 1 0x7c09,ihH 1 0x7c0a,ihH 1 0x7c0a,ihH 1 0x7c0a,ihH 1 0x7c0b,ihH 1 0x7c0b,ihH 1 0x7c0b,ihH 1 0x7c0c,ihH 1 0x7c0c,ihH 1 0x7c0c,ihH 1 0x220ae3d11d014ce08e57c0d,ihH 1 0x220b4b64aaaa4ce09277c0d,ihH 1 0x220bb4c4844a4ce09697c0d,ihH 1 0x220c1ff2cdef4ce09ab7c0e,ihH 1 0x220c8cf156184ce09ed7c0e,ihH 1 0x220cfbc199ac4ce0a2f7c0e,ihH 1 0x220d6c64c7c14ce0a717c0f,ihH 1 0x220ddedbc53c4ce0ab37c0f,ihH 1 0x220e532730424ce0af57c0f,ihH 1 0x220ec94763884ce0b377c10,ihH 1 0x220f413c79734ce0b797c10,ihH 1 0x220fbb064f104ce0bbb7c10,ihH 1 0x221036a486ee4ce0bfd7c11]
theorem oiF:Trimmed oiC 229 98:=aSS.sound (M:=oiE) (N:=oiD) Kq
end aaa.aaq
namespace aaa.aaq
open aeP
def oiG:aEl:=⟨2360,3,8,81,[45,42,40,38,36,33,30,35,31,26]⟩
def oiI:List (List aj0):=[ihH 1 0x2080e09cbebb8e80708e52e,ihH 1 0x2080b01a038a8e80690e52b,ihH 1 0x2080e2fccd9d8e80640e529,ihH 1 0x2081ef0aceed8e805f0e527,ihH 1 0x20824b0004128e805a0e525,ihH 1 0x2082a8614aa48e80528e522,ihH 1 0x2083076f07228e804b0e51f,ihH 1 0x20836c4e05368e80578e524,ihH 1 0x2083cfcc8f2d8e804d8e520,ihH 1 0x208435a1587e8e80410e51b,ihH 2 0x821277fbb7123a08703976422053f8c8edc86602b5d805,ihH 2 0x82142453f3f23a0852397582205ad3b009484802f7d505,ihH 1 0x2206ffb29e908e80339e505,ihH 1 0x22078ee970dd8e8037be506,ihH 1 0x220821f6ba038e803bde506,ihH 1 0x2208b90795338e803ffe506,ihH 1 0x220954462c818e80441e507,ihH 1 0x2209f3d9d0238e80483e507,ihH 1 0x220a97e7106a8e804c5e507,ihH 1 0x220b408fd9f08e80507e508,ihH 1 0x220bedf3936d8e80549e508,ihH 1 0x220ca02f3cbb8e8058be508,ihH 1 0x220d575d8e808e805cde509,ihH 1 0x220e13971a0a8e8060fe509,ihH 1 0x220ed4f269048e80651e509,ihH 1 0x220f9b841cab8e80693e50a,ihH 1 0x2210675f0c418e806d5e50a,ihH 1 0x22126fac50c78e80717e50a,ihH 1 0x221352056dd68e80759e50b,ihH 1 0x221439fc0fa58e8079be50b,ihH 1 0x2215279e79bb8e807dde50b,ihH 1 0x22161af99c7b8e8081fe50c,ihH 1 0x221714192bd78e80861e50c,ihH 1 0x22981307b4cb8e808a3e50c,ihH 1 0x229917ceb1a48e808e5e50d,ihH 1 0x229a22769d048e80927e50d,ihH 1 0x229b330703c18e80969e50d,ihH 1 0x229c498695988e809abe50e,ihH 1 0x2098ef5472f18e823a0e50e,ihH 1 0x2099e5aac20e8e823a0e50e,ihH 1 0x209ae116b39b8e823a0e50f,ihH 1 0x209be19b80ca8e823a0e50f,ihH 1 0x209ce73be0d88e823a0e50f,ihH 1 0x209df1fa12328e823a0e510,ihH 1 0x209f01d7e2fd8e823a0e510,ihH 1 0x20a016d6b8ee8e823a0e510,ihH 1 0x20a130f798918e823a0e511,ihH 1 0x20a2503b2c038e823a0e511,ihH 1 0x20a488f26ba78e823a0e511,ihH 1 0x20a5b9aefe018e823a0e512,ihH 1 0x20a6efa76e598e823a0e512,ihH 1 0x20a82adb66368e823a0e512,ihH 1 0x20a96b4a4b958e823a0e513,ihH 1 0x20aab0f345478e823a0e513,ihH 1 0x20abfbd53eff8e823a0e513,ihH 1 0x20ad4beeed088e823a0e514,ihH 1 0x20aea13ecfc38e823a0e514,ihH 1 0x20affbc336d58e823a0e514,ihH 1 0x20b15b7a441b8e823a0e515,ihH 1 0x20b2c061ee6e8e823a0e515,ihH 1 0x20b42a7804258e823a0e515,ihH 1 0x20b599ba2d728e823a0e516,ihH 1 0x20b70e25ee8c8e823a0e516,ihH 1 0x20b887b8a9b28e823a0e516,ihH 1 0x20ba066fa1078e823a0e517,ihH 1 0x20bb8a47f8508e823a0e517,ihH 1 0x20bd133eb6888e823a0e517,ihH 1 0x20bea150c75f8e823a0e518,ihH 1 0x20c0347afc978e823a0e518,ihH 1 0x20c1ccba0f4d8e823a0e518,ihH 1 0x20c36a0aa1278e823a0e519,ihH 1 0x20c50c693d6c8e823a0e519,ihH 1 0x20c6b3d25a088e823a0e519,ihH 1 0x20c8604258818e823a0e51a,ihH 1 0x20ca11b586d48e823a0e51a,ihH 1 0x20cbc82820488e823a0e51a,ihH 1 0x20cd83964e308e823a0e51b,ihH 1 0x20cf43fc289f8e823a0e51b,ihH 1 0x20d10955b70d8e823a0e51b,ihH 1 0x20d2d39ef0f68e823a0e51c,ihH 1 0x20d4a2d3be6a8e823a0e51c,ihH 1 0x20d676eff8948e823a0e51c,ihH 1 0x20d91a696dc48e823a0e51d,ihH 1 0x20dafc146eab8e823a0e51d,ihH 1 0x20dce2a3721b8e823a0e51d,ihH 1 0x20dece12149b8e823a0e51e,ihH 1 0x20e0be5be5b08e823a0e51e,ihH 1 0x20e2b37c683c8e823a0e51e,ihH 1 0x20e4ad6f12c98e823a0e51f,ihH 1 0x20e6ac2f4fe08e823a0e51f,ihH 1 0x20e8afb87e498e823a0e51f,ihH 1 0x20eab805f1528e823a0e520,ihH 1 0x20ecc512f10e8e823a0e520,ihH 1 0x20eed6daba8e8e823a0e520,ihH 1 0x2470ed5880148e823a0e521,ihH 1 0x24f30887694b8e823a0e521]
def oiH:List (List aj0):=[ihH 1 0x7c01,ihH 1 0x7c02,ihH 1 0x7c02,ihH 1 0x7c02,ihH 1 0x7c03,ihH 1 0x7c03,ihH 1 0x7c03,ihH 1 0x7c04,ihH 1 0x7c04,ihH 1 0x7c04,ihH 1 0x7c05,ihH 1 0x7c05,ihH 1 0x7c05,ihH 1 0x7c06,ihH 1 0x7c06,ihH 1 0x7c06,ihH 1 0x7c07,ihH 1 0x7c07,ihH 1 0x7c07,ihH 1 0x7c08,ihH 1 0x7c08,ihH 1 0x7c08,ihH 1 0x7c09,ihH 1 0x7c09,ihH 1 0x7c09,ihH 1 0x7c0a,ihH 1 0x7c0a,ihH 1 0x7c0a,ihH 1 0x7c0b,ihH 1 0x7c0b,ihH 1 0x7c0b,ihH 1 0x7c0c,ihH 1 0x7c0c,ihH 1 0x7c0c,ihH 1 0x220ada8200614ce08e57c0d,ihH 1 0x220b41e8be784ce09277c0d,ihH 1 0x220bab1cc19e4ce09697c0d,ihH 1 0x220c162026d64ce09ab7c0e,ihH 1 0x220c82f4b58e4ce09ed7c0e,ihH 1 0x220cf19be3974ce0a2f7c0e,ihH 1 0x220d6216d8f74ce0a717c0f,ihH 1 0x220dd466738d4ce0ab37c0f,ihH 1 0x220e488b4a894ce0af57c0f,ihH 1 0x220ebe85b1c04ce0b377c10,ihH 1 0x220f3655bccd4ce0b797c10,ihH 1 0x220faffb42154ce0bbb7c10,ihH 1 0x22102b75dd954ce0bfd7c11]
theorem oiJ:Trimmed oiG 229 98:=aSS.sound (M:=oiI) (N:=oiH) Kq
end aaa.aaq
namespace aaa.aaq
open aeP
def oiK:aEl:=⟨2360,3,9,108,[45,42,40,38,36,33,30,35,31,26]⟩
def oiM:List (List aj0):=[ihH 1 0x20807d29d2188d40708e32e,ihH 1 0x2080af52ce898d40690e32b,ihH 1 0x2080e1f9f5028d40640e329,ihH 1 0x2081157ad52c8d405f0e327,ihH 1 0x20814a1d15598d405a0e325,ihH 1 0x8081801fc9728d40528e322,ihH 1 0x208303e234278d404b0e31f,ihH 1 0x2083683eac738d40578e324,ihH 1 0x2083cb37c1658d404d8e320,ihH 1 0x2084307fa2ca8d40410e31b,ihH 2 0x82126121179e3508b638f80a2031be53e828ac02b5df05,ihH 2 0x82140b0334e635089838f742205c7b5a36188e02f7dc05,ihH 1 0x2206f6d7f21e8d40339e305,ihH 1 0x220785337e838d4037be306,ihH 1 0x2208175991dc8d403bde306,ihH 1 0x2208ad76cf4c8d403ffe306,ihH 1 0x220947b4f4518d40441e307,ihH 1 0x2209e63aef658d40483e307,ihH 1 0x220a892cf9438d404c5e307,ihH 1 0x220b30acb0598d40507e308,ihH 1 0x220bdcd935e68d40549e308,ihH 1 0x220c8dcf4c468d4058be308,ihH 1 0x220d43a975df8d405cde309,ihH 1 0x220dfe80145a8d4060fe309,ihH 1 0x220ebe6987ac8d40651e309,ihH 1 0x220f837a4cb08d40693e30a,ihH 1 0x22104dc51b098d406d5e30a,ihH 1 0x221252f8806c8d40717e30a,ihH 1 0x2213339127a58d40759e30b,ihH 1 0x221419b74a7a8d4079be30b,ihH 1 0x2215057917228d407dde30b,ihH 1 0x2215f6e36b8d8d4081fe30c,ihH 1 0x2216ee01ebca8d40861e30c,ihH 1 0x2217eadf172d8d408a3e30c,ihH 1 0x2218ed845c4e8d408e5e30d,ihH 1 0x2299f5fa2bd38d40927e30d,ihH 1 0x229b04480a118d40969e30d,ihH 1 0x229c18749f8c8d409abe30e,ihH 1 0x229d3285c8648d409ede30e,ihH 1 0x229e5280a2b28d40a2fe30e,ihH 1 0x229f78699bec8d40a71e30f,ihH 1 0x209baf8e49128d42350e30f,ihH 1 0x209cb2effd6f8d42350e30f,ihH 1 0x209dbb6179998d42350e310,ihH 1 0x209ec8e489da8d42350e310,ihH 1 0x209fdb7a92578d42350e310,ihH 1 0x20a0f32496468d42350e311,ihH 1 0x20a20fe33e9d8d42350e311,ihH 1 0x20a444742ce88d42350e311,ihH 1 0x20a57281895e8d42350e312,ihH 1 0x20a6a5bc60c78d42350e312,ihH 1 0x20a7de245bad8d42350e312,ihH 1 0x20a91bb8df1c8d42350e313,ihH 1 0x20aa5e7910fb8d42350e313,ihH 1 0x20aba663dc0f8d42350e313,ihH 1 0x20acf377f3b78d42350e314,ihH 1 0x20ae45b3d75d8d42350e314,ihH 1 0x20af9d15d5a38d42350e314,ihH 1 0x20b0f99c0f5a8d42350e315,ihH 1 0x20b25b447a3a8d42350e315,ihH 1 0x20b3c20ce36a8d42350e315,ihH 1 0x20b52df2f1d78d42350e316,ihH 1 0x20b69ef4285f8d42350e316,ihH 1 0x20b8150de7ce8d42350e316,ihH 1 0x20b9903d70c48d42350e317,ihH 1 0x20bb107fe5628d42350e317,ihH 1 0x20bc95d24aec8d42350e317,ihH 1 0x20be20318b3e8d42350e318,ihH 1 0x20bfaf9a76308d42350e318,ihH 1 0x20c14409c2d68d42350e318,ihH 1 0x20c2dd7c10b58d42350e319,ihH 1 0x20c47bede8d88d42350e319,ihH 1 0x20c61f5bbed38d42350e319,ihH 1 0x20c7c7c1f1b98d42350e31a,ihH 1 0x20c9751cccfb8d42350e31a,ihH 1 0x20cb276889348d42350e31a,ihH 1 0x20ccdea14cf58d42350e31b,ihH 1 0x20ce9ac32d6f8d42350e31b,ihH 1 0x20d05bca2f218d42350e31b,ihH 1 0x20d221b246708d42350e31c,ihH 1 0x20d3ec77583b8d42350e31c,ihH 1 0x20d5bc153a5e8d42350e31c,ihH 1 0x20d859863b538d42350e31d,ihH 1 0x20da368cad288d42350e31d,ihH 1 0x20dc18685d3f8d42350e31d,ihH 1 0x20ddff14e4618d42350e31e,ihH 1 0x20dfea8dce3e8d42350e31e,ihH 1 0x20e1dace99c18d42350e31e,ihH 1 0x20e3cfd2b9688d42350e31f,ihH 1 0x20e5c99593918d42350e31f,ihH 1 0x20e7c81282c08d42350e31f,ihH 1 0x20e9cb44d5e38d42350e320,ihH 1 0x20ebd327d0948d42350e320,ihH 1 0x20eddfb6ab4d8d42350e320,ihH 1 0x20eff0ec93a08d42350e321]
def oiL:List (List aj0):=[ihH 1 0x7c01,ihH 1 0x7c02,ihH 1 0x7c02,ihH 1 0x7c02,ihH 1 0x7c03,ihH 1 0x7c03,ihH 1 0x7c03,ihH 1 0x7c04,ihH 1 0x7c04,ihH 1 0x7c04,ihH 1 0x7c05,ihH 1 0x7c05,ihH 1 0x7c05,ihH 1 0x7c06,ihH 1 0x7c06,ihH 1 0x7c06,ihH 1 0x7c07,ihH 1 0x7c07,ihH 1 0x7c07,ihH 1 0x7c08,ihH 1 0x7c08,ihH 1 0x7c08,ihH 1 0x7c09,ihH 1 0x7c09,ihH 1 0x7c09,ihH 1 0x7c0a,ihH 1 0x7c0a,ihH 1 0x7c0a,ihH 1 0x7c0b,ihH 1 0x7c0b,ihH 1 0x7c0b,ihH 1 0x7c0c,ihH 1 0x7c0c,ihH 1 0x7c0c,ihH 1 0x220ada8200614ce08e57c0d,ihH 1 0x220b41e8be784ce09277c0d,ihH 1 0x220bab1cc19e4ce09697c0d,ihH 1 0x220c162026d64ce09ab7c0e,ihH 1 0x220c82f4b58e4ce09ed7c0e,ihH 1 0x220cf19be3974ce0a2f7c0e,ihH 1 0x220d6216d8f74ce0a717c0f,ihH 1 0x220dd466738d4ce0ab37c0f,ihH 1 0x220e488b4a894ce0af57c0f,ihH 1 0x220ebe85b1c04ce0b377c10,ihH 1 0x220f3655bccd4ce0b797c10,ihH 1 0x220faffb42154ce0bbb7c10]
theorem oiN:Trimmed oiK 227 97:=aSS.sound (M:=oiM) (N:=oiL) Kq
end aaa.aaq
namespace aaa.aaq
open aeP Raw adI Biv
def of3:List aVO:=[⟨1055436,5238,1932,3988,21,183,2,1,60961,28021799035239⟩,⟨1782760,3393,1303,2572,6,179,1,1,28302,9881896336784⟩]
theorem of4:aVN 3 7 (a6m 3 7) 229 98:=aaa.Biv.jq2 (xs:=of3) Kq
def of5:List aVO:=[⟨1185609,4114,1457,3134,15,184,2,1,20988,9874460525467⟩,⟨1961036,5029,1978,3825,9,179,1,1,146950,51030341811933⟩]
theorem of6:aVN 4 7 (a6m 4 7) 229 98:=aaa.Biv.jq2 (xs:=of5) Kq
def of7:List aVO:=[⟨1466387,3878,1537,2975,14,186,2,1,23113,10523375795135⟩,⟨2139312,2817,1239,2142,5,180,1,1,19412,6669006824080⟩]
theorem of8:aVN 5 7 (a6m 5 7) 229 98:=aaa.Biv.jq2 (xs:=of7) Kq
def of9:List aVO:=[⟨1413799,5455,2057,4185,20,186,2,1,77832,36349234326777⟩,⟨2317588,2828,1216,2155,5,180,1,1,18641,6432865418264⟩]
theorem oga:aVN 6 7 (a6m 6 7) 229 98:=aaa.Biv.jq2 (xs:=of9) Kq
def ogb:List aVO:=[⟨1475657,5440,2189,4199,22,186,2,1,90705,41654778165691⟩,⟨2408610,3821,1682,2913,7,181,1,1,65680,22845140025684⟩,⟨2495864,4294,2343,3202,1,185,1,1,148439,55509777881783⟩]
theorem ogc:aVN 7 7 (a6m 7 7) 229 98:=aaa.Biv.jq2 (xs:=ogb) Kq
def ogd:List aVO:=[⟨1611700,3862,1593,2997,16,186,2,1,24585,11244638698735⟩,⟨2483965,3701,1536,2837,7,181,1,1,49307,17401340009540⟩,⟨2674140,2946,1666,2271,6,185,1,1,38330,13997632119250⟩]
theorem oge:aVN 8 7 (a6m 8 7) 229 98:=aaa.Biv.jq2 (xs:=ogd) Kq
def ogf:List aVO:=[⟨1733944,3784,1529,2933,14,186,2,1,22207,10106598252845⟩,⟨2590677,4831,2187,3693,9,182,1,1,179972,63106774881708⟩,⟨2852416,3379,1927,2612,7,186,1,1,69191,25389284983207⟩]
theorem ogg:aVN 9 7 (a6m 9 7) 229 98:=aaa.Biv.jq2 (xs:=ogf) Kq
def ofG:List aVO:=[⟨2162278,4441,1830,3402,10,181,1,1,97259,34561992849575⟩,⟨3030692,1872,988,1428,3,183,1,1,6015,2083700866943⟩]
theorem ofH:aVN 10 7 (a6m 10 7) 229 98:=aaa.Biv.jq2 (xs:=ofG) Kq
def ofI:List aVO:=[⟨2199635,2157,886,1640,4,182,1,1,5410,1935750532576⟩,⟨3208968,3474,1740,2658,6,186,1,1,61404,22233023924831⟩]
theorem ofK:aVN 11 7 (a6m 11 7) 229 98:=aaa.Biv.jq2 (xs:=ofI) Kq
def ofL:List aVO:=[⟨2397742,3154,1319,2407,6,183,1,1,25961,9370734038198⟩,⟨3387244,1660,879,1283,3,185,1,1,3691,1317160395637⟩]
theorem ofN:aVN 12 7 (a6m 12 7) 229 98:=aaa.Biv.jq2 (xs:=ofL) Kq
def ofO:List aVO:=[⟨2327715,2487,1120,1931,7,181,1,1,11670,4132129669443⟩,⟨3565520,1776,862,1363,3,186,1,1,3851,1404356562052⟩]
theorem ofP:aVN 13 7 (a6m 13 7) 229 98:=aaa.Biv.jq2 (xs:=ofO) Kq
def ofR:List aVO:=[⟨2739090,2577,1135,1975,5,184,1,1,13192,4782699219250⟩,⟨3743796,2334,1254,1793,4,186,1,1,14762,5329641383875⟩]
theorem ofS:aVN 14 7 (a6m 14 7) 229 98:=aaa.Biv.jq2 (xs:=ofR) Kq
def ofT:List aVO:=[⟨3348295,2178,993,1681,4,184,1,1,7494,2701248858957⟩,⟨3922072,1834,1059,1463,5,186,1,1,6092,2274553788837⟩]
theorem ofU:aVN 15 7 (a6m 15 7) 229 98:=aaa.Biv.jq2 (xs:=ofT) Kq
def ofV:List aVO:=[⟨3279076,2250,987,1732,4,185,1,1,7658,2810230458755⟩,⟨4100348,1330,768,1048,3,186,1,1,1762,646408265326⟩]
theorem ofW:aVN 16 7 (a6m 16 7) 229 98:=aaa.Biv.jq2 (xs:=ofV) Kq
def ofX:List aVO:=[⟨3344847,2483,1118,1920,5,186,1,1,11880,4416378575876⟩,⟨4278624,1665,947,1295,3,186,1,1,4333,1572633616929⟩]
theorem ofY:aVN 17 7 (a6m 17 7) 229 98:=aaa.Biv.jq2 (xs:=ofX) Kq
def ofZ:List aVO:=[⟨3360645,1724,790,1322,3,186,1,1,2915,1075038333844⟩,⟨4456900,1007,565,792,2,186,1,1,552,201957509483⟩]
theorem of0:aVN 18 7 (a6m 18 7) 229 98:=aaa.Biv.jq2 (xs:=ofZ) Kq
def of1:List aVO:=[⟨3647264,2132,963,1652,4,186,1,1,6588,2445781931341⟩,⟨4635176,1134,653,886,2,186,1,1,952,347066877704⟩]
theorem of2:aVN 19 7 (a6m 19 7) 229 98:=aaa.Biv.jq2 (xs:=of1) Kq
theorem ohN{b:ℕ}(hd:7≤3*b)(hb:b≤a6i.limit 7):oaP b 7:=by
 rw[show a6i.limit 7=19 by decide+kernel] at hb
 have hlow:3≤b:=by omega
 interval_cases b
 · exact Or.inr ⟨oiC,229,98,oiF,of4,by decide+kernel⟩
 · exact Or.inr ⟨oiC,229,98,oiF,of6,by decide+kernel⟩
 · exact Or.inr ⟨oiC,229,98,oiF,of8,by decide+kernel⟩
 · exact Or.inr ⟨oiC,229,98,oiF,oga,by decide+kernel⟩
 · exact Or.inr ⟨oiC,229,98,oiF,ogc,by decide+kernel⟩
 · exact Or.inr ⟨oiC,229,98,oiF,oge,by decide+kernel⟩
 · exact Or.inr ⟨oiC,229,98,oiF,ogg,by decide+kernel⟩
 · exact Or.inr ⟨oiC,229,98,oiF,ofH,by decide+kernel⟩
 · exact Or.inr ⟨oiC,229,98,oiF,ofK,by decide+kernel⟩
 · exact Or.inr ⟨oiC,229,98,oiF,ofN,by decide+kernel⟩
 · exact Or.inr ⟨oiC,229,98,oiF,ofP,by decide+kernel⟩
 · exact Or.inr ⟨oiC,229,98,oiF,ofS,by decide+kernel⟩
 · exact Or.inr ⟨oiC,229,98,oiF,ofU,by decide+kernel⟩
 · exact Or.inr ⟨oiC,229,98,oiF,ofW,by decide+kernel⟩
 · exact Or.inr ⟨oiC,229,98,oiF,ofY,by decide+kernel⟩
 · exact Or.inr ⟨oiC,229,98,oiF,of0,by decide+kernel⟩
 · exact Or.inr ⟨oiC,229,98,oiF,of2,by decide+kernel⟩
def ogH:List aVO:=[⟨1195077,2641,986,2002,9,185,2,1,4043,1967283494491⟩,⟨1961036,2978,1141,2257,5,180,1,1,16366,5951254639084⟩]
theorem ogI:aVN 3 8 (a6m 3 8) 229 98:=aaa.Biv.jq2 (xs:=ogH) Kq
def ogJ:List aVO:=[⟨1260663,3039,1139,2314,11,185,2,1,7067,3465072423940⟩,⟨2139312,1855,755,1408,3,180,1,1,2919,1045241396252⟩]
theorem ogK:aVN 4 8 (a6m 4 8) 229 98:=aaa.Biv.jq2 (xs:=ogJ) Kq
def ogL:List aVO:=[⟨1316861,3463,1299,2646,13,186,2,1,11767,5866718927153⟩,⟨2317550,3485,1452,2659,6,180,1,1,39211,13959283630060⟩,⟨2317588,2643,1370,1976,1,186,1,1,11951,5443312877011⟩]
theorem ogM:aVN 5 8 (a6m 5 8) 229 98:=aaa.Biv.jq2 (xs:=ogL) Kq
def ogN:List aVO:=[⟨1475679,3959,1514,3033,14,186,2,1,21899,10714276085364⟩,⟨2495731,2805,1110,2143,5,182,1,1,13958,5170623641345⟩,⟨2495864,2928,1640,2189,1,186,1,1,21931,9899749483459⟩]
theorem ogO:aVN 6 8 (a6m 6 8) 229 98:=aaa.Biv.jq2 (xs:=ogN) Kq
def ogP:List aVO:=[⟨1602579,3582,1407,2777,15,186,2,1,15001,7478983284570⟩,⟨2674140,2692,1148,2061,5,182,1,1,14492,5279675769872⟩]
theorem ogQ:aVN 7 8 (a6m 7 8) 229 98:=aaa.Biv.jq2 (xs:=ogP) Kq
def ogR:List aVO:=[⟨1737096,2588,1048,2007,10,186,2,1,4609,2235775566485⟩,⟨2827158,2208,987,1688,4,183,1,1,7392,2695949579917⟩,⟨2852416,2561,1377,1967,4,186,1,1,11132,5258376797397⟩]
theorem ogS:aVN 8 8 (a6m 8 8) 229 98:=aaa.Biv.jq2 (xs:=ogR) Kq
def ogT:List aVO:=[⟨1949303,3553,1366,2696,7,182,1,1,32381,12103838350379⟩,⟨2946902,3507,1579,2697,7,184,1,1,47453,17554020158261⟩,⟨3030692,2975,1620,2309,6,186,1,1,25713,11134239075270⟩]
theorem ogU:aVN 9 8 (a6m 9 8) 229 98:=aaa.Biv.jq2 (xs:=ogT) Kq
def ogh:List aVO:=[⟨2190312,2288,939,1747,5,182,1,1,6545,2423688472973⟩,⟨3208968,1738,838,1328,3,186,1,1,3393,1264626226860⟩]
theorem ogi:aVN 10 8 (a6m 10 8) 229 98:=aaa.Biv.jq2 (xs:=ogh) Kq
def ogj:List aVO:=[⟨2508431,2163,884,1650,4,183,1,1,5288,1970647675908⟩,⟨3387244,1532,776,1184,3,185,1,1,2309,850380044401⟩]
theorem ogk:aVN 11 8 (a6m 11 8) 229 98:=aaa.Biv.jq2 (xs:=ogj) Kq
def ogl:List aVO:=[⟨2535336,3103,1232,2374,6,184,1,1,20554,7818365106421⟩,⟨3565520,2356,1177,1811,4,186,1,1,12747,4725124809485⟩]
theorem ogm:aVN 12 8 (a6m 12 8) 229 98:=aaa.Biv.jq2 (xs:=ogl) Kq
def ogn:List aVO:=[⟨2572623,1994,803,1545,5,184,1,1,3446,1332219903009⟩,⟨3702985,1949,875,1496,3,186,1,1,4546,1715987996395⟩,⟨3743796,2160,1232,2135,25,186,1,1,1909,2114486572036⟩]
theorem ogo:aVN 13 8 (a6m 13 8) 229 98:=aaa.Biv.jq2 (xs:=ogn) Kq
def ogp:List aVO:=[⟨2486192,2608,1060,2037,8,184,1,1,9846,3860464772717⟩,⟨3604936,1788,893,1369,3,186,1,1,4186,1552021952706⟩,⟨3922072,1906,1105,1668,12,186,1,1,4310,2052011852006⟩]
theorem ogq:aVN 14 8 (a6m 14 8) 229 98:=aaa.Biv.jq2 (xs:=ogp) Kq
def ogr:List aVO:=[⟨2964382,1545,660,1187,3,185,1,1,1512,575166162001⟩,⟨4100348,1248,648,962,2,186,1,1,1095,405549944390⟩]
theorem ogs:aVN 15 8 (a6m 15 8) 229 98:=aaa.Biv.jq2 (xs:=ogr) Kq
def ogt:List aVO:=[⟨3076842,2154,935,1653,4,186,1,1,6028,2302091361009⟩,⟨4278624,1624,930,1263,3,186,1,1,3998,1466813774928⟩]
theorem ogu:aVN 16 8 (a6m 16 8) 229 98:=aaa.Biv.jq2 (xs:=ogt) Kq
def ogv:List aVO:=[⟨2936388,1195,502,931,3,186,1,1,482,190537398203⟩,⟨4416440,1281,692,984,2,186,1,1,1346,494689170083⟩,⟨4456900,1687,976,1736,19,186,1,1,619,859320419271⟩]
theorem ogw:aVN 17 8 (a6m 17 8) 229 98:=aaa.Biv.jq2 (xs:=ogv) Kq
def ogx:List aVO:=[⟨3104330,2051,905,1596,5,186,1,1,4902,1903328930427⟩,⟨4632361,1151,623,892,2,186,1,1,866,320968343603⟩,⟨4635176,1427,819,1491,16,186,1,1,263,435090508198⟩]
theorem ogy:aVN 18 8 (a6m 18 8) 229 98:=aaa.Biv.jq2 (xs:=ogx) Kq
def ogz:List aVO:=[⟨3265566,1564,678,1206,3,186,1,1,1643,632007158349⟩,⟨4482682,1672,916,1297,3,186,1,1,4010,1482243142043⟩,⟨4813452,1366,780,1379,14,186,1,1,237,357152298361⟩]
theorem ogA:aVN 19 8 (a6m 19 8) 229 98:=aaa.Biv.jq2 (xs:=ogz) Kq
def ogB:List aVO:=[⟨3898365,1554,743,1208,3,186,1,1,2098,793059763566⟩,⟨4991728,1278,736,995,2,186,1,1,1561,575473550653⟩]
theorem ogC:aVN 20 8 (a6m 20 8) 229 98:=aaa.Biv.jq2 (xs:=ogB) Kq
def ogD:List aVO:=[⟨3804493,1305,605,1004,2,186,1,1,988,371696371816⟩,⟨5148874,947,546,774,3,186,1,1,383,153510978697⟩,⟨5170004,1356,777,1338,11,186,1,1,450,422795679545⟩]
theorem ogE:aVN 21 8 (a6m 21 8) 229 98:=aaa.Biv.jq2 (xs:=ogD) Kq
def ogF:List aVO:=[⟨4398757,1585,786,1244,3,186,1,1,2539,955310624507⟩,⟨5348280,977,561,781,2,186,1,1,501,190188521272⟩]
theorem ogG:aVN 22 8 (a6m 22 8) 229 98:=aaa.Biv.jq2 (xs:=ogF) Kq
theorem ohO{b:ℕ}(hd:8≤3*b)(hb:b≤a6i.limit 8):oaP b 8:=by
 rw[show a6i.limit 8=22 by decide+kernel] at hb
 have hlow:3≤b:=by omega
 interval_cases b
 · exact Or.inr ⟨oiG,229,98,oiJ,ogI,by decide+kernel⟩
 · exact Or.inr ⟨oiG,229,98,oiJ,ogK,by decide+kernel⟩
 · exact Or.inr ⟨oiG,229,98,oiJ,ogM,by decide+kernel⟩
 · exact Or.inr ⟨oiG,229,98,oiJ,ogO,by decide+kernel⟩
 · exact Or.inr ⟨oiG,229,98,oiJ,ogQ,by decide+kernel⟩
 · exact Or.inr ⟨oiG,229,98,oiJ,ogS,by decide+kernel⟩
 · exact Or.inr ⟨oiG,229,98,oiJ,ogU,by decide+kernel⟩
 · exact Or.inr ⟨oiG,229,98,oiJ,ogi,by decide+kernel⟩
 · exact Or.inr ⟨oiG,229,98,oiJ,ogk,by decide+kernel⟩
 · exact Or.inr ⟨oiG,229,98,oiJ,ogm,by decide+kernel⟩
 · exact Or.inr ⟨oiG,229,98,oiJ,ogo,by decide+kernel⟩
 · exact Or.inr ⟨oiG,229,98,oiJ,ogq,by decide+kernel⟩
 · exact Or.inr ⟨oiG,229,98,oiJ,ogs,by decide+kernel⟩
 · exact Or.inr ⟨oiG,229,98,oiJ,ogu,by decide+kernel⟩
 · exact Or.inr ⟨oiG,229,98,oiJ,ogw,by decide+kernel⟩
 · exact Or.inr ⟨oiG,229,98,oiJ,ogy,by decide+kernel⟩
 · exact Or.inr ⟨oiG,229,98,oiJ,ogA,by decide+kernel⟩
 · exact Or.inr ⟨oiG,229,98,oiJ,ogC,by decide+kernel⟩
 · exact Or.inr ⟨oiG,229,98,oiJ,ogE,by decide+kernel⟩
 · exact Or.inr ⟨oiG,229,98,oiJ,ogG,by decide+kernel⟩
def ohp:List aVO:=[⟨1103608,2528,888,1926,11,182,2,1,2532,1361769242434⟩,⟨2139312,2639,1028,2009,5,179,1,1,10611,3824304393741⟩]
theorem ohq:aVN 3 9 (a6m 3 9) 227 97:=aaa.Biv.jq2 (xs:=ohp) Kq
def ohr:List aVO:=[⟨1309773,2624,962,2002,10,184,2,1,3562,1838417301817⟩,⟨2317494,1835,752,1397,3,179,1,1,2911,1029441072949⟩,⟨2317588,1926,855,1453,1,186,1,1,2290,1099601904768⟩]
theorem ohs:aVN 4 9 (a6m 4 9) 227 97:=aaa.Biv.jq2 (xs:=ohr) Kq
def oht:List aVO:=[⟨1414689,2543,968,1949,10,185,2,1,3471,1780748626078⟩,⟨2495864,2215,875,1696,4,180,1,1,5510,2002150830057⟩]
theorem ohu:aVN 5 9 (a6m 5 9) 227 97:=aaa.Biv.jq2 (xs:=oht) Kq
def ohv:List aVO:=[⟨1555770,2297,850,1758,8,186,2,1,2208,1141229609986⟩,⟨2674140,1376,565,1042,2,182,1,1,907,331416135312⟩]
theorem ohw:aVN 6 9 (a6m 6 9) 227 97:=aaa.Biv.jq2 (xs:=ohv) Kq
def ohx:List aVO:=[⟨1660414,2661,968,2042,9,186,2,1,3852,2001552950839⟩,⟨2765236,2170,903,1659,4,182,1,1,5743,2107660290225⟩,⟨2852416,2408,1210,1822,2,185,1,1,11886,4638720283181⟩]
theorem ohy:aVN 7 9 (a6m 7 9) 227 97:=aaa.Biv.jq2 (xs:=ohx) Kq
def ohz:List aVO:=[⟨1786694,2041,770,1572,7,186,2,1,1477,755324961399⟩,⟨2796523,2711,1110,2093,6,182,1,1,13049,4866841472106⟩,⟨3030692,1640,872,1269,3,185,1,1,3332,1232111017569⟩]
theorem ohA:aVN 8 9 (a6m 8 9) 227 97:=aaa.Biv.jq2 (xs:=ohz) Kq
def ohB:List aVO:=[⟨1874236,2249,873,1741,8,186,2,1,2358,1194204164383⟩,⟨3077237,2130,893,1639,4,183,1,1,5430,2017658888742⟩,⟨3208968,2218,1236,1880,13,186,1,1,7444,3437863224909⟩]
theorem ohC:aVN 9 9 (a6m 9 9) 227 97:=aaa.Biv.jq2 (xs:=ohB) Kq
def ogV:List aVO:=[⟨2531647,2665,1011,2054,6,182,1,1,9756,3728606496002⟩,⟨3387244,2434,1144,1889,5,184,1,1,12416,4571895561668⟩]
theorem ogW:aVN 10 9 (a6m 10 9) 227 97:=aaa.Biv.jq2 (xs:=ogV) Kq
def ogX:List aVO:=[⟨2399580,2448,990,1869,5,182,1,1,8413,3125614966323⟩,⟨3565520,2285,991,1762,4,185,1,1,7902,2975131111208⟩]
theorem ogY:aVN 11 9 (a6m 11 9) 227 97:=aaa.Biv.jq2 (xs:=ogX) Kq
def ogZ:List aVO:=[⟨2392803,2005,758,1531,4,183,1,1,3100,1190878873551⟩,⟨3661108,1710,773,1315,3,186,1,1,2719,1026902480601⟩,⟨3743796,1631,924,1550,16,186,1,1,781,730622499248⟩]
theorem og0:aVN 12 9 (a6m 12 9) 227 97:=aaa.Biv.jq2 (xs:=ogZ) Kq
def og1:List aVO:=[⟨2969458,1589,653,1221,3,183,1,1,1567,587423908935⟩,⟨3922072,1597,846,1238,3,186,1,1,3094,1140792861419⟩]
theorem og2:aVN 13 9 (a6m 13 9) 227 97:=aaa.Biv.jq2 (xs:=og1) Kq
def og3:List aVO:=[⟨2851985,2006,838,1540,4,184,1,1,4115,1554764952368⟩,⟨4015624,1587,742,1231,3,186,1,1,2172,822135132657⟩,⟨4100348,1518,871,1548,18,186,1,1,247,509269900443⟩]
theorem og4:aVN 14 9 (a6m 14 9) 227 97:=aaa.Biv.jq2 (xs:=og3) Kq
def og5:List aVO:=[⟨2819622,1858,777,1430,4,184,1,1,2974,1131102377179⟩,⟨4056186,1197,548,924,2,186,1,1,671,253913880850⟩,⟨4278624,1543,851,1547,17,186,1,1,255,504854859960⟩]
theorem og6:aVN 15 9 (a6m 15 9) 227 97:=aaa.Biv.jq2 (xs:=og5) Kq
def og7:List aVO:=[⟨2980219,1515,624,1184,4,184,1,1,1193,466777778893⟩,⟨4252277,1224,594,944,2,186,1,1,859,320760177708⟩,⟨4456900,1554,884,1571,17,186,1,1,304,571726170040⟩]
theorem og8:aVN 16 9 (a6m 16 9) 227 97:=aaa.Biv.jq2 (xs:=og7) Kq
def og9:List aVO:=[⟨3379924,1736,731,1333,3,186,1,1,2384,915456630233⟩,⟨4635176,1312,710,1020,2,186,1,1,1545,564485671027⟩]
theorem oha:aVN 17 9 (a6m 17 9) 227 97:=aaa.Biv.jq2 (xs:=og9) Kq
def ohb:List aVO:=[⟨3434829,1705,714,1312,3,186,1,1,2178,839380086329⟩,⟨4749367,1028,579,827,3,186,1,1,534,207705152596⟩,⟨4813452,958,538,991,10,186,1,1,41,85332778412⟩]
theorem ohc:aVN 18 9 (a6m 18 9) 227 97:=aaa.Biv.jq2 (xs:=ohb) Kq
def ohd:List aVO:=[⟨3638090,1500,644,1165,3,186,1,1,1359,527003519004⟩,⟨4991728,1075,572,843,2,186,1,1,631,235802918362⟩]
theorem ohe:aVN 19 9 (a6m 19 9) 227 97:=aaa.Biv.jq2 (xs:=ohd) Kq
def ohf:List aVO:=[⟨4367476,1229,572,956,2,186,1,1,796,299792804785⟩,⟨5170004,781,452,688,4,186,1,1,130,62176111816⟩]
theorem ohg:aVN 20 9 (a6m 20 9) 227 97:=aaa.Biv.jq2 (xs:=ohf) Kq
def ohh:List aVO:=[⟨4091974,1311,600,1011,2,186,1,1,989,371945317801⟩,⟨5348280,1114,625,878,2,186,1,1,841,312234841878⟩]
theorem ohi:aVN 21 9 (a6m 21 9) 227 97:=aaa.Biv.jq2 (xs:=ohh) Kq
def ohj:List aVO:=[⟨4377353,1252,582,977,2,186,1,1,861,324531857530⟩,⟨5526556,902,520,752,3,186,1,1,310,127170801559⟩]
theorem ohk:aVN 22 9 (a6m 22 9) 227 97:=aaa.Biv.jq2 (xs:=ohj) Kq
def ohl:List aVO:=[⟨4299479,1255,579,979,2,186,1,1,852,321626804023⟩,⟨5704832,797,461,646,2,186,1,1,209,81732199766⟩]
theorem ohm:aVN 23 9 (a6m 23 9) 227 97:=aaa.Biv.jq2 (xs:=ohl) Kq
def ohn:List aVO:=[⟨4010910,1206,552,933,2,186,1,1,694,262839112008⟩,⟨5743281,869,502,699,2,186,1,1,309,118324822837⟩,⟨5883108,1042,595,1112,10,186,1,1,59,139232168256⟩]
theorem oho:aVN 24 9 (a6m 24 9) 227 97:=aaa.Biv.jq2 (xs:=ohn) Kq
theorem ohP{b:ℕ}(hd:9≤3*b)(hb:b≤a6i.limit 9):oaP b 9:=by
 rw[show a6i.limit 9=24 by decide+kernel] at hb
 have hlow:3≤b:=by omega
 interval_cases b
 · exact Or.inr ⟨oiK,227,97,oiN,ohq,by decide+kernel⟩
 · exact Or.inr ⟨oiK,227,97,oiN,ohs,by decide+kernel⟩
 · exact Or.inr ⟨oiK,227,97,oiN,ohu,by decide+kernel⟩
 · exact Or.inr ⟨oiK,227,97,oiN,ohw,by decide+kernel⟩
 · exact Or.inr ⟨oiK,227,97,oiN,ohy,by decide+kernel⟩
 · exact Or.inr ⟨oiK,227,97,oiN,ohA,by decide+kernel⟩
 · exact Or.inr ⟨oiK,227,97,oiN,ohC,by decide+kernel⟩
 · exact Or.inr ⟨oiK,227,97,oiN,ogW,by decide+kernel⟩
 · exact Or.inr ⟨oiK,227,97,oiN,ogY,by decide+kernel⟩
 · exact Or.inr ⟨oiK,227,97,oiN,og0,by decide+kernel⟩
 · exact Or.inr ⟨oiK,227,97,oiN,og2,by decide+kernel⟩
 · exact Or.inr ⟨oiK,227,97,oiN,og4,by decide+kernel⟩
 · exact Or.inr ⟨oiK,227,97,oiN,og6,by decide+kernel⟩
 · exact Or.inr ⟨oiK,227,97,oiN,og8,by decide+kernel⟩
 · exact Or.inr ⟨oiK,227,97,oiN,oha,by decide+kernel⟩
 · exact Or.inr ⟨oiK,227,97,oiN,ohc,by decide+kernel⟩
 · exact Or.inr ⟨oiK,227,97,oiN,ohe,by decide+kernel⟩
 · exact Or.inr ⟨oiK,227,97,oiN,ohg,by decide+kernel⟩
 · exact Or.inr ⟨oiK,227,97,oiN,ohi,by decide+kernel⟩
 · exact Or.inr ⟨oiK,227,97,oiN,ohk,by decide+kernel⟩
 · exact Or.inr ⟨oiK,227,97,oiN,ohm,by decide+kernel⟩
 · exact Or.inr ⟨oiK,227,97,oiN,oho,by decide+kernel⟩
end aaa.aaq
end
section
namespace aaa.aaq
open aeP
def ohQ:aEl:=⟨2360,4,10,144,[45,42,40,38,36,33,30,35,31,26]⟩
def ohS:List (List aj0):=[ihH 1 0x20807c544a958b60708e02e,ihH 1 0x2080ae2660068b60690e02b,ihH 1 0x2080e073a3e18b60640e029,ihH 1 0x208113963a9b8b605f0e027,ihH 1 0x208147d48c848b605a0e025,ihH 1 0x80817d6c8c338b60528e022,ihH 1 0x8081b496d93f8b604b0e01f,ihH 1 0x20835e429bf58b60578e024,ihH 1 0x2083c00cf27d8b604d8e020,ihH 1 0x2084241b604f8b60410e01b,ihH 1 0xa2031dfcc2338b602b5e005,ihH 1 0x2085d6b63f308b602f7e005,ihH 2 0x82177369a82e2d88b6383802086dee9b0478ac0339df05,ihH 1 0x22077695df6d8b6037be006,ihH 1 0x22080760cb648b603bde006,ihH 1 0x22089c1055cb8b603ffe006,ihH 1 0x220934cd98b18b60441e007,ihH 1 0x2209d1beef498b60483e007,ihH 1 0x220a73080e2b8b604c5e007,ihH 1 0x220b18ca1db58b60507e008,ihH 1 0x220bc323d61a8b60549e008,ihH 1 0x220c72319c938b6058be008,ihH 1 0x220d260da14c8b605cde009,ihH 1 0x220ddecffd938b6060fe009,ihH 1 0x220e9c8ed1f08b60651e009,ihH 1 0x220f5f5e63d58b60693e00a,ihH 1 0x221027513aa88b606d5e00a,ihH 1 0x221227dc1a868b60717e00a,ihH 1 0x221305d457628b60759e00b,ihH 1 0x2213e942089d8b6079be00b,ihH 1 0x2214d2333bba8b607dde00b,ihH 1 0x2215c0b4b2578b6081fe00c,ihH 1 0x2216b4d1f8098b60861e00c,ihH 1 0x2217ae95770e8b608a3e00c,ihH 1 0x2218ae088be38b608e5e00d,ihH 1 0x2219b33397ad8b60927e00d,ihH 1 0x221abe1e11818b60969e00d,ihH 1 0x221bcece969c8b609abe00e,ihH 1 0x229ce54af98a8b609ede00e,ihH 1 0x229e019850428b60a2fe00e,ihH 1 0x229f23bb015b8b60a71e00f,ihH 1 0x22a04bb6d0468b60ab3e00f,ihH 1 0x22a1798ee8b78b60af5e00f,ihH 1 0x22a2ad45e9338b60b37e010,ihH 1 0x209e7370a22a8b622d8e010,ihH 1 0x209f8269d1f88b622d8e010,ihH 1 0x20a09661e6f28b622d8e011,ihH 1 0x20a1af5988208b622d8e011,ihH 1 0x20a3ddb0a6558b622d8e011,ihH 1 0x20a507b78eba8b622d8e012,ihH 1 0x20a636d65c028b622d8e012,ihH 1 0x20a76b0cb5128b622d8e012,ihH 1 0x20a8a459fd658b622d8e013,ihH 1 0x20a9e2bd59578b622d8e013,ihH 1 0x20ab2635b22a8b622d8e013,ihH 1 0x20ac6ec1b9b38b622d8e014,ihH 1 0x20adbc5fedc58b622d8e014,ihH 1 0x20af0f0e9b608b622d8e014,ihH 1 0x20b066cbe19e8b622d8e015,ihH 1 0x20b1c395b4678b622d8e015,ihH 1 0x20b32569defb8b622d8e015,ihH 1 0x20b48c46063e8b622d8e016,ihH 1 0x20b5f827aae88b622d8e016,ihH 1 0x20b7690c2b808b622d8e016,ihH 1 0x20b8def0c6388b622d8e017,ihH 1 0x20ba59d29aa58b622d8e017,ihH 1 0x20bbd9aeab548b622d8e017,ihH 1 0x20bd5e81df488b622d8e018,ihH 1 0x20bee84903538b622d8e018,ihH 1 0x23cc0121cd7a8b611ebe018,ihH 1 0x23cddd0805188b6122de019,ihH 1 0x20c3a334a1ae8b622d8e019,ihH 1 0x20c540a9a56a8b622d8e019,ihH 1 0x20c6e3013a1e8b622d8e01a,ihH 1 0x20c88a37a7458b622d8e01a,ihH 1 0x20ca364921598b622d8e01a,ihH 1 0x20cbe731ca9f8b622d8e01b,ihH 1 0x20cd9cedb3d68b622d8e01b,ihH 1 0x20cf5778dcdd8b622d8e01b,ihH 1 0x20d116cf35548b622d8e01c,ihH 1 0x20d2daec9d268b622d8e01c,ihH 1 0x20d4a3cce5188b622d8e01c,ihH 1 0x20d7383124b68b622d8e01d,ihH 1 0x20d90e409f7b8b622d8e01d,ihH 1 0x20dae90f2be48b622d8e01d,ihH 1 0x20dcc8985cf18b622d8e01e,ihH 1 0x20deacd7b8628b622d8e01e,ihH 1 0x20e095c8b7088b622d8e01e,ihH 1 0x20e28366c51d8b622d8e01f,ihH 1 0x20e475ad42908b622d8e01f,ihH 1 0x20e66c9783518b622d8e01f,ihH 1 0x20e86820cf8d8b622d8e020,ihH 1 0x20ea684463f18b622d8e020,ihH 1 0x20ec6cfd71e68b622d8e020]
def ohR:List (List aj0):=[ihH 1 0x7b01,ihH 1 0x7b02,ihH 1 0x7b02,ihH 1 0x7b02,ihH 1 0x7b03,ihH 1 0x7b03,ihH 1 0x7b03,ihH 1 0x7b04,ihH 1 0x7b04,ihH 1 0x7b04,ihH 1 0x7b05,ihH 1 0x7b05,ihH 1 0x7b05,ihH 1 0x7b06,ihH 1 0x7b06,ihH 1 0x7b06,ihH 1 0x7b07,ihH 1 0x7b07,ihH 1 0x7b07,ihH 1 0x7b08,ihH 1 0x7b08,ihH 1 0x7b08,ihH 1 0x7b09,ihH 1 0x7b09,ihH 1 0x7b09,ihH 1 0x7b0a,ihH 1 0x7b0a,ihH 1 0x7b0a,ihH 1 0x7b0b,ihH 1 0x7b0b,ihH 1 0x7b0b,ihH 1 0x7b0c,ihH 1 0x7b0c,ihH 1 0x7b0c,ihH 1 0x220acb4c98154c408e57b0d,ihH 1 0x220b31f85cb84c409277b0d,ihH 1 0x220b9a6c05344c409697b0d,ihH 1 0x220c04a9a51a4c409ab7b0e,ihH 1 0x220c70b2fb024c409ed7b0e,ihH 1 0x220cde89747a4c40a2f7b0e,ihH 1 0x220d4e2e31c54c40a717b0f,ihH 1 0x220dbfa209764c40ab37b0f,ihH 1 0x220e32e58bda4c40af57b0f,ihH 1 0x220ea7f906404c40b377b10,ihH 1 0x220f1edc86134c40b797b10,ihH 1 0x220f978fdbcb4c40bbb7b10]
theorem ohT:Trimmed ohQ 224 96:=aSS.sound (M:=ohS) (N:=ohR) Kq
end aaa.aaq
namespace aaa.aaq
open aeP
def ohU:aEl:=⟨2360,4,11,185,[45,42,40,38,36,33,30,35,31,26]⟩
def ohW:List (List aj0):=[ihH 1 0x20807b7d541c8980708dd2e,ihH 1 0x2080acf7f67a8980690dd2b,ihH 1 0x2080deead2388980640dd29,ihH 1 0x208111aea22189805f0dd27,ihH 1 0x20814588920189805a0dd25,ihH 1 0x20817ab574538980528dd22,ihH 1 0x8081b16ce16389804b0dd1f,ihH 1 0x208358223edb8980578dd24,ihH 1 0x2083b923d28d89804d8dd20,ihH 1 0x20841c5e6cf78980410dd1b,ihH 1 0x820317b4275589802b5dd05,ihH 1 0x2085cb77fce389802f7dd05,ihH 1 0x2086d601e2b98980339dd05,ihH 1 0x220767e8b23d898037bdd06,ihH 1 0x2207f7580b5a89803bddd06,ihH 1 0x22088a998b1889803ffdd06,ihH 1 0x220921d5a76b8980441dd07,ihH 1 0x2209bd3227758980483dd07,ihH 1 0x220a5cd23ac489804c5dd07,ihH 1 0x220b00d692b08980507dd08,ihH 1 0x220ba95d7d558980549dd08,ihH 1 0x220c568301c3898058bdd08,ihH 1 0x220d0860fcdb89805cddd09,ihH 1 0x220dbf0f3e80898060fdd09,ihH 1 0x220e7aa3a6c18980651dd09,ihH 1 0x220f3b3242a38980693dd0a,ihH 1 0x221000cd685489806d5dd0a,ihH 1 0x2211fcada7348980717dd0a,ihH 1 0x2212d805cee18980759dd0b,ihH 1 0x2213b8bb6bb7898079bdd0b,ihH 1 0x22149edc69aa89807dddd0b,ihH 1 0x22158a756d30898081fdd0c,ihH 1 0x22167b91e89c8980861dd0c,ihH 1 0x2217723c306089808a3dd0c,ihH 1 0x22186e7d8e2b89808e5dd0d,ihH 1 0x2219705e52fd8980927dd0d,ihH 1 0x221a77e5e8128980969dd0d,ihH 1 0x221b851aded389809abdd0e,ihH 1 0x229c9802ffae89809eddd0e,ihH 1 0x229db0a358008980a2fdd0e,ihH 1 0x229ecf00470b8980a71dd0f,ihH 1 0x229ff31d8a068980ab3dd0f,ihH 1 0x22a11cfe47548980af5dd0f,ihH 1 0x22a24ca518f48980b37dd10,ihH 1 0x22a38214162d8980b79dd10,ihH 1 0x209f295101568982260dd10,ihH 1 0x20a0399796e78982260dd11,ihH 1 0x20a14ec89f2c8982260dd11,ihH 1 0x20a376e582e88982260dd11,ihH 1 0x20a49ce669928982260dd12,ihH 1 0x20a5c7e99d428982260dd12,ihH 1 0x20a6f7eec3038982260dd12,ihH 1 0x20a82cf53c8a8982260dd13,ihH 1 0x20a966fc2c7d8982260dd13,ihH 1 0x20aaa6027a688982260dd13,ihH 1 0x20abea06d6688982260dd14,ihH 1 0x20ad3307bc918982260dd14,ihH 1 0x20ae810378158982260dd14,ihH 1 0x20afd3f8262b8982260dd15,ihH 1 0x20b12be3b8c68982260dd15,ihH 1 0x20b288c3f9128982260dd15,ihH 1 0x20b3ea9689c68982260dd16,ihH 1 0x20b55158e94c8982260dd16,ihH 1 0x20b6bd0873bd8982260dd16,ihH 1 0x20b82da264b98982260dd17,ihH 1 0x20b9a323d91e8982260dd17,ihH 1 0x20bb1d89d09d8982260dd17,ihH 1 0x23c77669cef38981167dd18,ihH 1 0x23c9400a5a9689811a9dd18,ihH 1 0x23cb0f64431689811ebdd18,ihH 1 0x23cce4738532898122ddd19,ihH 1 0x23cebf3402c9898126fdd19,ihH 1 0x24509fa1840a89812b1dd19,ihH 1 0x245285b7b89589812f3dd1a,ihH 1 0x24547172387f8981335dd1a,ihH 1 0x245662cc854b8981377dd1a,ihH 1 0x245859c20acf89813b9dd1b,ihH 1 0x24da564e200389813fbdd1b,ihH 1 0x24dc586c07ce898143ddd1b,ihH 1 0x24de6016f1b7898147fdd1c,ihH 1 0x20d1c961b8198982260dd1c,ihH 1 0x20d38b844a538982260dd1c,ihH 1 0x20d616dbb1028982260dd1d,ihH 1 0x20d7e5f40c668982260dd1d,ihH 1 0x20d9b9b545158982260dd1d,ihH 1 0x20db921ae8158982260dd1e,ihH 1 0x20dd6f2074fb8982260dd1e,ihH 1 0x20df50c15e468982260dd1e,ihH 1 0x20e136f909b28982260dd1f,ihH 1 0x20e321c2d0868982260dd1f,ihH 1 0x20e51119ffdd8982260dd1f,ihH 1 0x20e704f9d8e68982260dd20,ihH 1 0x20e8fd5d91288982260dd20]
def ohV:List (List aj0):=[ihH 1 0x7b01,ihH 1 0x7b02,ihH 1 0x7b02,ihH 1 0x7b02,ihH 1 0x7b03,ihH 1 0x7b03,ihH 1 0x7b03,ihH 1 0x7b04,ihH 1 0x7b04,ihH 1 0x7b04,ihH 1 0x7b05,ihH 1 0x7b05,ihH 1 0x7b05,ihH 1 0x7b06,ihH 1 0x7b06,ihH 1 0x7b06,ihH 1 0x7b07,ihH 1 0x7b07,ihH 1 0x7b07,ihH 1 0x7b08,ihH 1 0x7b08,ihH 1 0x7b08,ihH 1 0x7b09,ihH 1 0x7b09,ihH 1 0x7b09,ihH 1 0x7b0a,ihH 1 0x7b0a,ihH 1 0x7b0a,ihH 1 0x7b0b,ihH 1 0x7b0b,ihH 1 0x7b0b,ihH 1 0x7b0c,ihH 1 0x7b0c,ihH 1 0x7b0c,ihH 1 0x220acb4c98154c408e57b0d,ihH 1 0x220b31f85cb84c409277b0d,ihH 1 0x220b9a6c05344c409697b0d,ihH 1 0x220c04a9a51a4c409ab7b0e,ihH 1 0x220c70b2fb024c409ed7b0e,ihH 1 0x220cde89747a4c40a2f7b0e,ihH 1 0x220d4e2e31c54c40a717b0f,ihH 1 0x220dbfa209764c40ab37b0f,ihH 1 0x220e32e58bda4c40af57b0f,ihH 1 0x220ea7f906404c40b377b10,ihH 1 0x220f1edc86134c40b797b10]
theorem ohX:Trimmed ohU 221 95:=aSS.sound (M:=ohW) (N:=ohV) Kq
end aaa.aaq
namespace aaa.aaq
open aeP Raw adI Biv
def obr:List aVO:=[⟨1286968,1416,518,1089,7,186,3,1,168,124392138370⟩,⟨2495864,1379,563,1043,2,178,1,1,935,326111569120⟩]
theorem obt:aVN 4 10 (a6m 4 10) 224 96:=aaa.Biv.jq2 (xs:=obr) Kq
def obu:List aVO:=[⟨1386404,2287,827,1775,12,183,2,1,1574,962511639234⟩,⟨2674140,1792,707,1366,3,179,1,1,2397,860123023951⟩]
theorem obv:aVN 5 10 (a6m 5 10) 224 96:=aaa.Biv.jq2 (xs:=obu) Kq
def obw:List aVO:=[⟨1543504,1921,690,1480,8,185,2,1,882,506452915390⟩,⟨2834933,1905,734,1452,3,180,1,1,2880,1050692278730⟩,⟨2852416,1794,878,1369,2,183,1,1,2264,1059119663774⟩]
theorem obx:aVN 6 10 (a6m 6 10) 224 96:=aaa.Biv.jq2 (xs:=obw) Kq
def oby:List aVO:=[⟨1852962,1339,495,1035,5,186,2,1,238,132253372948⟩,⟨3030692,1294,532,984,2,182,1,1,714,261895036697⟩]
theorem obz:aVN 7 10 (a6m 7 10) 224 96:=aaa.Biv.jq2 (xs:=oby) Kq
def obA:List aVO:=[⟨1909074,1742,645,1344,6,186,2,1,724,390678959604⟩,⟨2874853,1668,710,1292,4,181,1,1,2044,754256131885⟩,⟨3208968,1301,631,1004,2,183,1,1,1123,404995354251⟩]
theorem obB:aVN 8 10 (a6m 8 10) 224 96:=aaa.Biv.jq2 (xs:=obA) Kq
def obC:List aVO:=[⟨2047131,927,349,716,3,186,2,2,121,64926463334⟩,⟨3280628,1731,708,1328,3,183,1,1,2245,838217470082⟩,⟨3387244,1607,876,1219,1,186,1,1,3043,1172918954830⟩]
theorem obD:aVN 9 10 (a6m 9 10) 224 96:=aaa.Biv.jq2 (xs:=obC) Kq
def oaQ:List aVO:=[⟨2059704,1964,784,1526,7,186,2,1,1472,760105333338⟩,⟨3244817,1673,713,1284,3,182,1,1,2192,800937995533⟩,⟨3565520,1502,804,1232,6,186,1,1,1964,797478333929⟩]
theorem oaR:aVN 10 10 (a6m 10 10) 224 96:=aaa.Biv.jq2 (xs:=oaQ) Kq
def oaS:List aVO:=[⟨2143368,1973,757,1537,7,179,1,1,2592,1020020130950⟩,⟨3410636,1338,578,1020,2,183,1,1,941,343731327293⟩,⟨3743796,1643,804,1341,6,186,1,1,2251,934042166147⟩]
theorem oaT:aVN 11 10 (a6m 11 10) 224 96:=aaa.Biv.jq2 (xs:=oaS) Kq
def oaU:List aVO:=[⟨2352151,1480,610,1156,5,179,1,1,1032,392468806941⟩,⟨3714909,1229,540,943,2,184,1,1,688,254847346760⟩,⟨3922072,1361,782,1186,8,186,1,1,1041,520574244209⟩]
theorem oaV:aVN 12 10 (a6m 12 10) 224 96:=aaa.Biv.jq2 (xs:=oaU) Kq
def oaW:List aVO:=[⟨2542528,1708,666,1329,5,181,1,1,1623,633971145684⟩,⟨4074646,1266,564,974,2,185,1,1,808,301340906208⟩,⟨4100348,1187,676,1144,11,186,1,1,199,216417395520⟩]
theorem oaX:aVN 13 10 (a6m 13 10) 224 96:=aaa.Biv.jq2 (xs:=oaW) Kq
def oaY:List aVO:=[⟨2812098,1687,700,1304,4,182,1,1,1970,741840070885⟩,⟨4274470,1081,495,839,2,186,1,1,441,167955613766⟩,⟨4278624,1306,752,1271,12,186,1,1,302,333235643666⟩]
theorem oaZ:aVN 14 10 (a6m 14 10) 224 96:=aaa.Biv.jq2 (xs:=oaY) Kq
def oa0:List aVO:=[⟨3122444,1272,510,970,2,183,1,1,617,231204844282⟩,⟨4456900,1172,562,910,2,186,1,1,708,264870524464⟩]
theorem oa1:aVN 15 10 (a6m 15 10) 224 96:=aaa.Biv.jq2 (xs:=oa0) Kq
def oa2:List aVO:=[⟨2848772,1555,625,1208,4,183,1,1,1246,486752984486⟩,⟨4071334,1324,621,1038,3,186,1,1,1025,393709052499⟩,⟨4635176,1119,641,953,5,186,1,1,629,274444664655⟩]
theorem oa3:aVN 16 10 (a6m 16 10) 224 96:=aaa.Biv.jq2 (xs:=oa2) Kq
def oa4:List aVO:=[⟨3230747,1183,474,906,2,184,1,1,450,171898796677⟩,⟨4740176,1142,569,887,2,186,1,1,696,259458388562⟩,⟨4813452,1263,700,1306,13,186,1,1,72,250977941933⟩]
theorem oa5:aVN 17 10 (a6m 17 10) 224 96:=aaa.Biv.jq2 (xs:=oa4) Kq
def oa6:List aVO:=[⟨3820910,1292,541,993,2,185,1,1,741,280944309830⟩,⟨4991728,807,448,671,3,186,1,1,170,71273964423⟩]
theorem oa7:aVN 18 10 (a6m 18 10) 224 96:=aaa.Biv.jq2 (xs:=oa6) Kq
def oa8:List aVO:=[⟨3581528,1212,523,929,2,185,1,1,610,230224994028⟩,⟨5170004,1122,609,876,2,186,1,1,806,296821325420⟩]
theorem oa9:aVN 19 10 (a6m 19 10) 224 96:=aaa.Biv.jq2 (xs:=oa8) Kq
def oba:List aVO:=[⟨3827004,1284,545,985,2,186,1,1,741,283275709190⟩,⟨5301347,907,484,720,2,186,1,1,304,116392823861⟩,⟨5348280,882,479,876,7,186,1,1,49,66249427643⟩]
theorem obb:aVN 20 10 (a6m 20 10) 224 96:=aaa.Biv.jq2 (xs:=oba) Kq
def obc:List aVO:=[⟨3885559,960,409,750,2,186,1,1,216,85354023679⟩,⟨5474675,856,478,683,2,186,1,1,264,101338133101⟩,⟨5526556,958,552,971,8,186,1,1,78,106777806735⟩]
theorem obd:aVN 21 10 (a6m 21 10) 224 96:=aaa.Biv.jq2 (xs:=obc) Kq
def obe:List aVO:=[⟨4168249,1020,443,797,2,186,1,1,297,115994223709⟩,⟨5704832,735,414,598,2,186,1,1,136,54222801050⟩]
theorem obf:aVN 22 10 (a6m 22 10) 224 96:=aaa.Biv.jq2 (xs:=obe) Kq
def obg:List aVO:=[⟨4467483,751,335,579,1,186,1,1,99,37499451134⟩,⟨5883108,768,442,603,1,186,1,1,214,77623263145⟩]
theorem obh:aVN 23 10 (a6m 23 10) 224 96:=aaa.Biv.jq2 (xs:=obg) Kq
def obi:List aVO:=[⟨4425702,782,353,600,1,186,1,2,241,90751589685⟩,⟨6061384,851,489,692,2,186,1,1,283,108923854513⟩]
theorem obk:aVN 24 10 (a6m 24 10) 224 96:=aaa.Biv.jq2 (xs:=obi) Kq
def obl:List aVO:=[⟨4645785,777,356,603,1,186,1,1,124,46683499287⟩,⟨6224700,735,424,603,2,186,1,1,140,57003500245⟩,⟨6239660,601,343,601,4,186,1,1,14,17692621276⟩]
theorem obm:aVN 25 10 (a6m 25 10) 224 96:=aaa.Biv.jq2 (xs:=obl) Kq
def obn:List aVO:=[⟨4555280,989,455,779,2,186,1,1,304,118024035483⟩,⟨6004543,585,336,491,2,186,1,2,95,41717831648⟩,⟨6417936,786,451,799,6,186,1,1,32,49620085484⟩]
theorem obo:aVN 26 10 (a6m 26 10) 224 96:=aaa.Biv.jq2 (xs:=obn) Kq
def obp:List aVO:=[⟨5079460,682,336,535,1,186,1,2,173,65045736462⟩,⟨6258084,533,309,519,4,186,1,1,2,8770313800⟩,⟨6596212,728,419,767,6,186,1,1,16,36507577512⟩]
theorem obq:aVN 27 10 (a6m 27 10) 224 96:=aaa.Biv.jq2 (xs:=obp) Kq
theorem ohD{b:ℕ}(hd:10≤3*b)(hb:b≤a6i.limit 10):oaP b 10:=by
 rw[show a6i.limit 10=27 by decide+kernel] at hb
 have hlow:4≤b:=by omega
 interval_cases b
 · exact Or.inr ⟨ohQ,224,96,ohT,obt,by decide+kernel⟩
 · exact Or.inr ⟨ohQ,224,96,ohT,obv,by decide+kernel⟩
 · exact Or.inr ⟨ohQ,224,96,ohT,obx,by decide+kernel⟩
 · exact Or.inr ⟨ohQ,224,96,ohT,obz,by decide+kernel⟩
 · exact Or.inr ⟨ohQ,224,96,ohT,obB,by decide+kernel⟩
 · exact Or.inr ⟨ohQ,224,96,ohT,obD,by decide+kernel⟩
 · exact Or.inr ⟨ohQ,224,96,ohT,oaR,by decide+kernel⟩
 · exact Or.inr ⟨ohQ,224,96,ohT,oaT,by decide+kernel⟩
 · exact Or.inr ⟨ohQ,224,96,ohT,oaV,by decide+kernel⟩
 · exact Or.inr ⟨ohQ,224,96,ohT,oaX,by decide+kernel⟩
 · exact Or.inr ⟨ohQ,224,96,ohT,oaZ,by decide+kernel⟩
 · exact Or.inr ⟨ohQ,224,96,ohT,oa1,by decide+kernel⟩
 · exact Or.inr ⟨ohQ,224,96,ohT,oa3,by decide+kernel⟩
 · exact Or.inr ⟨ohQ,224,96,ohT,oa5,by decide+kernel⟩
 · exact Or.inr ⟨ohQ,224,96,ohT,oa7,by decide+kernel⟩
 · exact Or.inr ⟨ohQ,224,96,ohT,oa9,by decide+kernel⟩
 · exact Or.inr ⟨ohQ,224,96,ohT,obb,by decide+kernel⟩
 · exact Or.inr ⟨ohQ,224,96,ohT,obd,by decide+kernel⟩
 · exact Or.inr ⟨ohQ,224,96,ohT,obf,by decide+kernel⟩
 · exact Or.inr ⟨ohQ,224,96,ohT,obh,by decide+kernel⟩
 · exact Or.inr ⟨ohQ,224,96,ohT,obk,by decide+kernel⟩
 · exact Or.inr ⟨ohQ,224,96,ohT,obm,by decide+kernel⟩
 · exact Or.inr ⟨ohQ,224,96,ohT,obo,by decide+kernel⟩
 · exact Or.inr ⟨ohQ,224,96,ohT,obq,by decide+kernel⟩
def ocl:List aVO:=[⟨1202482,1464,504,1135,9,185,3,1,111,119042269058⟩,⟨2567662,1175,436,893,2,178,1,1,367,134301160965⟩,⟨2674140,1470,672,1129,2,180,1,1,1535,551017624859⟩]
theorem ocm:aVN 4 11 (a6m 4 11) 221 95:=aaa.Biv.jq2 (xs:=ocl) Kq
def ocn:List aVO:=[⟨1400822,1422,519,1097,7,186,3,1,162,130472853623⟩,⟨2675285,1674,640,1275,3,178,1,1,1662,600697968990⟩,⟨2852416,1444,615,1140,4,180,1,1,1053,405580102294⟩]
theorem oco:aVN 5 11 (a6m 5 11) 221 95:=aaa.Biv.jq2 (xs:=ocn) Kq
def ocp:List aVO:=[⟨1415199,1438,511,1128,9,186,3,1,113,120706364215⟩,⟨2641253,1467,568,1122,3,178,1,1,980,357347505929⟩,⟨3030692,1456,639,1117,2,180,1,1,1429,503747781549⟩]
theorem ocq:aVN 6 11 (a6m 6 11) 221 95:=aaa.Biv.jq2 (xs:=ocp) Kq
def ocr:List aVO:=[⟨1715976,1712,627,1323,7,184,2,1,582,342335172522⟩,⟨3075426,1227,487,936,2,180,1,1,531,193409891588⟩,⟨3208968,1460,711,1178,5,182,1,1,1392,557251170920⟩]
theorem ocs:aVN 7 11 (a6m 7 11) 221 95:=aaa.Biv.jq2 (xs:=ocr) Kq
def oct:List aVO:=[⟨2031440,1159,430,895,4,186,2,1,136,77395692562⟩,⟨3368713,1567,641,1190,2,180,1,1,1619,574298581252⟩,⟨3387244,1359,737,1075,3,184,1,1,919,449735686752⟩]
theorem ocu:aVN 8 11 (a6m 8 11) 221 95:=aaa.Biv.jq2 (xs:=oct) Kq
def ocv:List aVO:=[⟨1915422,1674,616,1316,8,186,2,1,472,308652309939⟩,⟨3155836,1532,600,1181,3,180,1,1,1214,450919357138⟩,⟨3565520,1369,647,1112,5,183,1,1,1020,410976223793⟩]
theorem ocw:aVN 9 11 (a6m 9 11) 221 95:=aaa.Biv.jq2 (xs:=ocv) Kq
def obE:List aVO:=[⟨2216145,1513,554,1174,5,186,2,1,400,225185118658⟩,⟨3720449,1260,527,970,2,181,1,1,693,251015283529⟩,⟨3743796,1287,703,1010,2,186,1,1,783,387323643196⟩]
theorem obF:aVN 10 11 (a6m 10 11) 221 95:=aaa.Biv.jq2 (xs:=obE) Kq
def obG:List aVO:=[⟨2321163,1097,426,859,4,186,2,1,123,69556635350⟩,⟨3754658,1351,591,1033,2,182,1,1,1040,373206942922⟩,⟨3922072,1284,734,1005,2,186,1,1,1436,547877750483⟩]
theorem obH:aVN 11 11 (a6m 11 11) 221 95:=aaa.Biv.jq2 (xs:=obG) Kq
def obI:List aVO:=[⟨2336244,1517,573,1181,5,178,1,1,871,345674298353⟩,⟨3670654,1326,547,1014,2,183,1,1,809,299822389820⟩,⟨4100348,1367,696,1064,2,186,1,1,1567,578779149574⟩]
theorem obJ:aVN 12 11 (a6m 12 11) 221 95:=aaa.Biv.jq2 (xs:=obI) Kq
def obK:List aVO:=[⟨2573216,1156,451,909,4,178,1,1,311,124314186453⟩,⟨3730069,1378,592,1075,3,183,1,1,984,372235621657⟩,⟨4278624,1045,577,868,4,186,1,1,498,203962031242⟩]
theorem obL:aVN 13 11 (a6m 13 11) 221 95:=aaa.Biv.jq2 (xs:=obK) Kq
def obM:List aVO:=[⟨2613208,1469,581,1154,5,179,1,1,861,342342156277⟩,⟨4135303,1274,560,980,2,184,1,1,815,300742667616⟩,⟨4456900,889,515,718,2,186,1,1,343,131303086761⟩]
theorem obN:aVN 14 11 (a6m 14 11) 221 95:=aaa.Biv.jq2 (xs:=obM) Kq
def obO:List aVO:=[⟨2921498,1311,548,1012,3,180,1,1,741,273413463401⟩,⟨4432888,1219,557,940,2,186,1,1,739,277507390521⟩,⟨4635176,997,567,952,8,186,1,1,109,116315935872⟩]
theorem obP:aVN 15 11 (a6m 15 11) 221 95:=aaa.Biv.jq2 (xs:=obO) Kq
def obQ:List aVO:=[⟨3053530,903,354,699,2,181,1,1,135,52107785266⟩,⟨4543279,1244,565,960,2,186,1,1,793,298071474724⟩,⟨4813452,977,566,994,10,186,1,1,26,96955500130⟩]
theorem obR:aVN 16 11 (a6m 16 11) 221 95:=aaa.Biv.jq2 (xs:=obQ) Kq
def obS:List aVO:=[⟨3637611,1263,503,972,2,182,1,1,604,225265049373⟩,⟨4991728,811,413,649,2,186,1,1,169,65863651849⟩]
theorem obT:aVN 17 11 (a6m 17 11) 221 95:=aaa.Biv.jq2 (xs:=obS) Kq
def obU:List aVO:=[⟨3377234,1082,452,832,2,182,1,1,352,131197966258⟩,⟨4997862,1077,512,843,2,186,1,1,485,183886264629⟩,⟨5170004,978,519,992,9,186,1,1,25,86104642016⟩]
theorem obV:aVN 18 11 (a6m 18 11) 221 95:=aaa.Biv.jq2 (xs:=obU) Kq
def obW:List aVO:=[⟨3607636,1116,450,861,2,183,1,1,363,138366074891⟩,⟨5348280,714,342,556,1,186,1,1,98,36710615937⟩]
theorem obX:aVN 19 11 (a6m 19 11) 221 95:=aaa.Biv.jq2 (xs:=obW) Kq
def obY:List aVO:=[⟨3865894,1142,475,882,2,184,1,1,436,165906379442⟩,⟨5526556,632,334,496,1,186,1,1,75,27888339364⟩]
theorem obZ:aVN 20 11 (a6m 20 11) 221 95:=aaa.Biv.jq2 (xs:=obY) Kq
def ob0:List aVO:=[⟨3936109,978,415,763,2,184,1,1,236,91208484795⟩,⟨5704832,791,417,614,1,186,1,1,196,71040531035⟩]
theorem ob1:aVN 21 11 (a6m 21 11) 221 95:=aaa.Biv.jq2 (xs:=ob0) Kq
def ob2:List aVO:=[⟨4162805,975,429,763,2,185,1,1,257,99379222083⟩,⟨5883108,565,310,448,1,186,1,1,51,19125183388⟩]
theorem ob3:aVN 22 11 (a6m 22 11) 221 95:=aaa.Biv.jq2 (xs:=ob2) Kq
def ob4:List aVO:=[⟨4317973,756,315,580,1,186,1,2,169,65119775872⟩,⟨6061384,715,372,560,1,186,1,1,123,45361213673⟩]
theorem ob5:aVN 23 11 (a6m 23 11) 221 95:=aaa.Biv.jq2 (xs:=ob4) Kq
def ob6:List aVO:=[⟨4407897,942,411,741,2,186,1,1,213,84482423331⟩,⟨5888782,794,424,644,2,186,1,1,167,66791355521⟩,⟨6239660,481,268,505,4,186,1,1,1,6042995829⟩]
theorem ob7:aVN 24 11 (a6m 24 11) 221 95:=aaa.Biv.jq2 (xs:=ob6) Kq
def ob8:List aVO:=[⟨4946951,747,332,579,1,186,1,1,97,36847264478⟩,⟨6382527,735,426,637,3,186,1,1,103,50848508655⟩,⟨6417936,674,390,698,5,186,1,1,15,28673348343⟩]
theorem ob9:aVN 25 11 (a6m 25 11) 221 95:=aaa.Biv.jq2 (xs:=ob8) Kq
def oca:List aVO:=[⟨4787235,781,346,601,1,186,1,2,231,87286773118⟩,⟨6596212,617,354,491,1,186,1,1,83,30899465536⟩]
theorem ocb:aVN 26 11 (a6m 26 11) 221 95:=aaa.Biv.jq2 (xs:=oca) Kq
def ocd:List aVO:=[⟨5051838,686,317,533,1,186,1,1,74,28180458112⟩,⟨6409374,668,383,589,3,186,1,1,59,32117517435⟩,⟨6774488,590,332,633,5,186,1,1,2,14705683157⟩]
theorem oce:aVN 27 11 (a6m 27 11) 221 95:=aaa.Biv.jq2 (xs:=ocd) Kq
def ocf:List aVO:=[⟨5004691,777,349,603,1,186,1,1,119,44859990625⟩,⟨6420627,462,263,405,2,186,1,2,25,13918947646⟩,⟨6952764,552,319,570,4,186,1,1,6,12670374542⟩]
theorem ocg:aVN 28 11 (a6m 28 11) 221 95:=aaa.Biv.jq2 (xs:=ocf) Kq
def och:List aVO:=[⟨4781928,780,346,601,1,186,1,2,231,87290135077⟩,⟨6452293,525,289,421,1,186,1,2,71,27784059452⟩,⟨7131040,448,227,455,3,186,1,1,1,3917066504⟩]
theorem oci:aVN 29 11 (a6m 29 11) 221 95:=aaa.Biv.jq2 (xs:=och) Kq
def ocj:List aVO:=[⟨5055095,729,340,565,1,186,1,1,99,37281802438⟩,⟨6119370,429,248,410,3,186,1,4,5,14937137804⟩,⟨7309316,421,236,428,3,186,1,2,1,7168263092⟩]
theorem ock:aVN 30 11 (a6m 30 11) 221 95:=aaa.Biv.jq2 (xs:=ocj) Kq
theorem ohE{b:ℕ}(hd:11≤3*b)(hb:b≤a6i.limit 11):oaP b 11:=by
 rw[show a6i.limit 11=30 by decide+kernel] at hb
 have hlow:4≤b:=by omega
 interval_cases b
 · exact Or.inr ⟨ohU,221,95,ohX,ocm,by decide+kernel⟩
 · exact Or.inr ⟨ohU,221,95,ohX,oco,by decide+kernel⟩
 · exact Or.inr ⟨ohU,221,95,ohX,ocq,by decide+kernel⟩
 · exact Or.inr ⟨ohU,221,95,ohX,ocs,by decide+kernel⟩
 · exact Or.inr ⟨ohU,221,95,ohX,ocu,by decide+kernel⟩
 · exact Or.inr ⟨ohU,221,95,ohX,ocw,by decide+kernel⟩
 · exact Or.inr ⟨ohU,221,95,ohX,obF,by decide+kernel⟩
 · exact Or.inr ⟨ohU,221,95,ohX,obH,by decide+kernel⟩
 · exact Or.inr ⟨ohU,221,95,ohX,obJ,by decide+kernel⟩
 · exact Or.inr ⟨ohU,221,95,ohX,obL,by decide+kernel⟩
 · exact Or.inr ⟨ohU,221,95,ohX,obN,by decide+kernel⟩
 · exact Or.inr ⟨ohU,221,95,ohX,obP,by decide+kernel⟩
 · exact Or.inr ⟨ohU,221,95,ohX,obR,by decide+kernel⟩
 · exact Or.inr ⟨ohU,221,95,ohX,obT,by decide+kernel⟩
 · exact Or.inr ⟨ohU,221,95,ohX,obV,by decide+kernel⟩
 · exact Or.inr ⟨ohU,221,95,ohX,obX,by decide+kernel⟩
 · exact Or.inr ⟨ohU,221,95,ohX,obZ,by decide+kernel⟩
 · exact Or.inr ⟨ohU,221,95,ohX,ob1,by decide+kernel⟩
 · exact Or.inr ⟨ohU,221,95,ohX,ob3,by decide+kernel⟩
 · exact Or.inr ⟨ohU,221,95,ohX,ob5,by decide+kernel⟩
 · exact Or.inr ⟨ohU,221,95,ohX,ob7,by decide+kernel⟩
 · exact Or.inr ⟨ohU,221,95,ohX,ob9,by decide+kernel⟩
 · exact Or.inr ⟨ohU,221,95,ohX,ocb,by decide+kernel⟩
 · exact Or.inr ⟨ohU,221,95,ohX,oce,by decide+kernel⟩
 · exact Or.inr ⟨ohU,221,95,ohX,ocg,by decide+kernel⟩
 · exact Or.inr ⟨ohU,221,95,ohX,oci,by decide+kernel⟩
 · exact Or.inr ⟨ohU,221,95,ohX,ock,by decide+kernel⟩
end aaa.aaq
end
section
namespace aaa.aaq
open aeP
def ohY:aEl:=⟨2360,4,12,201,[45,42,40,38,36,33,30,35,31,26]⟩
def oh0:List (List aj0):=[ihH 1 0x20807b3559c788e0708dc2e,ihH 1 0x2080ac92b62888e0690dc2b,ihH 1 0x2080de67510988e0640dc29,ihH 1 0x2081110b6d0088e05f0dc27,ihH 1 0x208144c3ccad88e05a0dc25,ihH 1 0x208179cce2c788e0528dc22,ihH 1 0x8081b05df00a88e04b0dc1f,ihH 1 0x208356157e3788e0578dc24,ihH 1 0x2083b6d3ff7088e04d8dc20,ihH 1 0x208419c7dad488e0410dc1b,ihH 1 0x8203159a910b88e02b5dc05,ihH 1 0x2085c7b5a36188e02f7dc05,ihH 1 0x2086d18b6f9f88e0339dc05,ihH 1 0x20876300c8ea88e037bdc06,ihH 1 0x2207f1fc2dd688e03bddc06,ihH 1 0x220884c395ed88e03ffdc06,ihH 1 0x22091b7f404988e0441dc07,ihH 1 0x2209b654c28388e0483dc07,ihH 1 0x220a55671f9f88e04c5dc07,ihH 1 0x220af8d6e10f88e0507dc08,ihH 1 0x220ba0c2315d88e0549dc08,ihH 1 0x220c4d44f7f588e058bdc08,ihH 1 0x220cfe78f5b988e05cddc09,ihH 1 0x220db475e1d888e060fdc09,ihH 1 0x220e6f5186a788e0651dc09,ihH 1 0x220f2f1fde2288e0693dc0a,ihH 1 0x220ff3f32dd488e06d5dc0a,ihH 1 0x2211ee44bc9488e0717dc0a,ihH 1 0x2212c8bcf04288e0759dc0b,ihH 1 0x2213a88a9b3388e079bdc0b,ihH 1 0x22148dbb9df988e07dddc0b,ihH 1 0x2215785c932488e081fdc0c,ihH 1 0x22166878e46e88e0861dc0c,ihH 1 0x22175e1aded988e08a3dc0c,ihH 1 0x2218594bc5aa88e08e5dc0d,ihH 1 0x22195a13e45788e0927dc0d,ihH 1 0x221a607a9f5f88e0969dc0d,ihH 1 0x221b6c86841688e09abdc0e,ihH 1 0x221c7e3d576e88e09eddc0e,ihH 1 0x229d95a423ca88e0a2fdc0e,ihH 1 0x229eb2bf45df88e0a71dc0f,ihH 1 0x229fd59278b788e0ab3dc0f,ihH 1 0x22a0fe20e0da88e0af5dc0f,ihH 1 0x22a22c6d16af88e0b37dc10,ihH 1 0x22a36079302088e0b79dc10,ihH 1 0x22a49a46c98388e0bbbdc10,ihH 1 0x22a5d9d70dec88e0bfddc11,ihH 1 0x22a71f2abed088e0c3fdc11,ihH 1 0x22a9a7a9ca5588e0c81dc11,ihH 1 0x22ab00b6d9c588e0cc3dc12,ihH 1 0x22ac5fa3434788e0d05dc12,ihH 1 0x20a6d18e028b88e2238dc12,ihH 1 0x20a80527a52588e2238dc13,ihH 1 0x20a93dba893988e2238dc13,ihH 1 0x20aa7b4595b888e2238dc13,ihH 1 0x20abbdc77a2388e2238dc14,ihH 1 0x20ad053eb1ee88e2238dc14,ihH 1 0x20ae51a987a688e2238dc14,ihH 1 0x20afa30617d988e2238dc15,ihH 1 0x20b0f95253c888e2238dc15,ihH 1 0x20b2548c03e688e2238dc15,ihH 1 0x20b3b4b0ca2788e2238dc16,ihH 1 0x20b519be242688e2238dc16,ihH 1 0x20b683b16d2488e2238dc16,ihH 1 0x20b7f287dfdd88e2238dc17,ihH 1 0x20b9663e983d88e2238dc17,ihH 1 0x23c5689551e288e1125dc17,ihH 1 0x23c72a4aa91c88e1167dc18,ihH 1 0x23c8f1b4b70988e11a9dc18,ihH 1 0x23cabecf933688e11ebdc18,ihH 1 0x23cc919738f988e122ddc19,ihH 1 0x23ce6a0788b588e126fdc19,ihH 1 0x23d0481c491188e12b1dc19,ihH 1 0x24522bd1281088e12f3dc1a,ihH 1 0x24541521bc1c88e1335dc1a,ihH 1 0x2456040984fb88e1377dc1a,ihH 1 0x2457f883ecb588e13b9dc1b,ihH 1 0x2459f28c486588e13fbdc1b,ihH 1 0x24dbf21dd90088e143ddc1b,ihH 1 0x24ddf733cc0e88e147fdc1c,ihH 1 0x24e001c93c5388e14c1dc1c,ihH 1 0x24e211d9326e88e1503dc1c,ihH 1 0x24650e3a0a3f88e1545dc1d,ihH 1 0x24672d7b1cc488e1587dc1d,ihH 1 0x20d9549723e988e2238dc1d,ihH 1 0x20db2a9b8abb88e2238dc1e,ihH 1 0x20dd05386ec088e2238dc1e,ihH 1 0x20dee469404e88e2238dc1e,ihH 1 0x20e0c82962eb88e2238dc1f,ihH 1 0x20e2b0742d9688e2238dc1f,ihH 1 0x20e49d44eb1788e2238dc1f,ihH 1 0x20e68e96da3a88e2238dc20]
def ohZ:List (List aj0):=[ihH 1 0x7b01,ihH 1 0x7b02,ihH 1 0x7b02,ihH 1 0x7b02,ihH 1 0x7b03,ihH 1 0x7b03,ihH 1 0x7b03,ihH 1 0x7b04,ihH 1 0x7b04,ihH 1 0x7b04,ihH 1 0x7b05,ihH 1 0x7b05,ihH 1 0x7b05,ihH 1 0x7b06,ihH 1 0x7b06,ihH 1 0x7b06,ihH 1 0x7b07,ihH 1 0x7b07,ihH 1 0x7b07,ihH 1 0x7b08,ihH 1 0x7b08,ihH 1 0x7b08,ihH 1 0x7b09,ihH 1 0x7b09,ihH 1 0x7b09,ihH 1 0x7b0a,ihH 1 0x7b0a,ihH 1 0x7b0a,ihH 1 0x7b0b,ihH 1 0x7b0b,ihH 1 0x7b0b,ihH 1 0x7b0c,ihH 1 0x7b0c,ihH 1 0x7b0c,ihH 1 0x220acb4c98154c408e57b0d,ihH 1 0x220b31f85cb84c409277b0d,ihH 1 0x220b9a6c05344c409697b0d,ihH 1 0x220c04a9a51a4c409ab7b0e,ihH 1 0x220c70b2fb024c409ed7b0e,ihH 1 0x220cde89747a4c40a2f7b0e,ihH 1 0x220d4e2e31c54c40a717b0f,ihH 1 0x220dbfa209764c40ab37b0f,ihH 1 0x220e32e58bda4c40af57b0f,ihH 1 0x220ea7f906404c40b377b10,ihH 1 0x220f1edc86134c40b797b10]
theorem oh1:Trimmed ohY 220 94:=aSS.sound (M:=oh0) (N:=ohZ) Kq
end aaa.aaq
namespace aaa.aaq
open aeP
def oh2:aEl:=⟨2360,5,13,192,[45,42,40,38,36,33,30,35,31,26]⟩
def oh4:List (List aj0):=[ihH 1 0x20807aa4e72587a0708da2e,ihH 1 0x2080abc7877187a0690da2b,ihH 1 0x2080dd5f72b487a0640da29,ihH 1 0x20810fc3fba387a05f0da27,ihH 1 0x20814339130487a05a0da25,ihH 1 0x208177fa6c7287a0528da22,ihH 1 0x2081ae3e99da87a04b0da1f,ihH 1 0x208351f8ff9b87a0578da24,ihH 1 0x2083b231209987a04d8da20,ihH 1 0x20841497482d87a0410da1b,ihH 1 0x8203116547ee87a02b5da05,ihH 1 0x2085c02c7a0887a02f7da05,ihH 1 0x2086c899600287a0339da05,ihH 1 0x2087592b99be87a037bda06,ihH 1 0x2087e73ef08187a03bdda06,ihH 1 0x208879120a4c87a03ffda06,ihH 1 0x20890eccb84e87a0441da07,ihH 1 0x2209a8942cce87a0483da07,ihH 1 0x220a468b116c87a04c5da07,ihH 1 0x220ae8d19f8187a0507da08,ihH 1 0x220b8f85ba1287a0549da08,ihH 1 0x220c3ac308f587a058bda08,ihH 1 0x220ceaa314ac87a05cdda09,ihH 1 0x220d9f3d62a287a060fda09,ihH 1 0x220e58a7915f87a0651da09,ihH 1 0x220f16f5747487a0693da0a,ihH 1 0x220fda392fd587a06d5da0a,ihH 1 0x2211d16ca33687a0717da0a,ihH 1 0x2212aa250bab87a0759da0b,ihH 1 0x22138822f26d87a079bda0b,ihH 1 0x22146b7420fe87a07ddda0b,ihH 1 0x221554251dd587a081fda0c,ihH 1 0x22164241413b87a0861da0c,ihH 1 0x221735d2c90f87a08a3da0c,ihH 1 0x22182ee2eb8487a08e5da0d,ihH 1 0x22192d79e8c987a0927da0d,ihH 1 0x221a319f1ba687a0969da0d,ihH 1 0x221b3b59091887a09abda0e,ihH 1 0x221c4aad6ee887a09edda0e,ihH 1 0x221d5fa1515987a0a2fda0e,ihH 1 0x221e7a3907df87a0a71da0f,ihH 1 0x221f9a78490687a0ab3da0f,ihH 1 0x22a0c062357a87a0af5da0f,ihH 1 0x22a1ebf9625287a0b37da10,ihH 1 0x22a31d3fe29a87a0b79da10,ihH 1 0x22a45437502f87a0bbbda10,ihH 1 0x22a590e0d3f387a0bfdda11,ihH 1 0x22a6d33d2d7087a0c3fda11,ihH 1 0x22a956d6c21287a0c81da11,ihH 1 0x22aaacbaa6f887a0cc3da12,ihH 1 0x22ac086ceb5d87a0d05da12,ihH 1 0x22ad69ed219187a0d47da12,ihH 1 0x22aed13a8ca087a0d89da13,ihH 1 0x22b03e54254b87a0dcbda13,ihH 1 0x22b1b1389eae87a0e0dda13,ihH 1 0x22b329e66a8887a0e4fda14,ihH 1 0x22b4a85bbd3787a0e91da14,ihH 1 0x22b62c96916387a0ed3da14,ihH 1 0x22b7b694ab6f87a0f15da15,ihH 1 0x233946539c9e87a0f57da15,ihH 1 0x233adbd0c60287a0f99da15,ihH 1 0x233c77095b3587a0fdbda16,ihH 1 0x233e17fa64e187a101dda16,ihH 1 0x233fbea0c31187a105fda16,ihH 1 0x23416af92f5e87a10a1da17,ihH 1 0x23431d003ef587a10e3da17,ihH 1 0x2344d4b2646f87a1125da17,ihH 1 0x2346920bf18f87a1167da18,ihH 1 0x2348550918de87a11a9da18,ihH 1 0x23ca1da5ef2687a11ebda18,ihH 1 0x23cbebde6cd987a122dda19,ihH 1 0x23cdbfae6f5487a126fda19,ihH 1 0x23cf9911ba1687a12b1da19,ihH 1 0x23d17803f7db87a12f3da1a,ihH 1 0x23d35c80bba387a1335da1a,ihH 1 0x23d5468381a887a1377da1a,ihH 1 0x23d73607b04287a13b9da1b,ihH 1 0x24592b0898bc87a13fbda1b,ihH 1 0x245b2581781a87a143dda1b,ihH 1 0x245d256d77cc87a147fda1c,ihH 1 0x245f2ac7ae6087a14c1da1c,ihH 1 0x24e1358b201c87a1503da1c,ihH 1 0x23e42aced46887a1545da1d,ihH 1 0x23e6449635e387a1587da1d,ihH 1 0x246863c1c4d387a15c9da1d,ihH 1 0x246a884c3b0887a160bda1e,ihH 1 0x246cb230424587a164dda1e,ihH 1 0x246ee16874ad87a168fda1e,ihH 1 0x247115ef5d2187a16d1da1f,ihH 1 0x24f34fbf77a287a1713da1f,ihH 1 0x24f58ed3319e87a1755da1f]
def oh3:List (List aj0):=[ihH 1 0x7b01,ihH 1 0x7b02,ihH 1 0x7b02,ihH 1 0x7b02,ihH 1 0x7b03,ihH 1 0x7b03,ihH 1 0x7b03,ihH 1 0x7b04,ihH 1 0x7b04,ihH 1 0x7b04,ihH 1 0x7b05,ihH 1 0x7b05,ihH 1 0x7b05,ihH 1 0x7b06,ihH 1 0x7b06,ihH 1 0x7b06,ihH 1 0x7b07,ihH 1 0x7b07,ihH 1 0x7b07,ihH 1 0x7b08,ihH 1 0x7b08,ihH 1 0x7b08,ihH 1 0x7b09,ihH 1 0x7b09,ihH 1 0x7b09,ihH 1 0x7b0a,ihH 1 0x7b0a,ihH 1 0x7b0a,ihH 1 0x7b0b,ihH 1 0x7b0b,ihH 1 0x7b0b,ihH 1 0x7b0c,ihH 1 0x7b0c,ihH 1 0x7b0c,ihH 1 0x220acb4c98154c408e57b0d,ihH 1 0x220b31f85cb84c409277b0d,ihH 1 0x220b9a6c05344c409697b0d,ihH 1 0x220c04a9a51a4c409ab7b0e,ihH 1 0x220c70b2fb024c409ed7b0e,ihH 1 0x220cde89747a4c40a2f7b0e,ihH 1 0x220d4e2e31c54c40a717b0f,ihH 1 0x220dbfa209764c40ab37b0f,ihH 1 0x220e32e58bda4c40af57b0f,ihH 1 0x208ea7f906404c40b377b10]
theorem oh5:Trimmed oh2 218 93:=aSS.sound (M:=oh4) (N:=oh3) Kq
end aaa.aaq
namespace aaa.aaq
open aeP
def oh6:aEl:=⟨2360,5,14,182,[45,42,40,38,36,33,30,35,31,26]⟩
def oh8:List (List aj0):=[ihH 1 0x208079cafbe285c0708d72e,ihH 1 0x2080aa95081785c0690d72b,ihH 1 0x2080dbd1778d85c0640d729,ihH 1 0x20810dd6367885c05f0d727,ihH 1 0x208140e5fc1a85c05a0d725,ihH 1 0x2081753b5e7285c0528d722,ihH 1 0x2081ab0be9fa85c04b0d71f,ihH 1 0x20834bc6ac6585c0578d724,ihH 1 0x2083ab34a64385c04d8d720,ihH 1 0x20840cc5b73785c0410d71b,ihH 1 0x22030b0ffd0585c02b5d705,ihH 1 0x2085b4d367ed85c02f7d705,ihH 1 0x2086bb212d9585c0339d705,ihH 1 0x20874a5e356685c037bd706,ihH 1 0x2087d715161c85c03bdd706,ihH 1 0x208867796ad585c03ffd706,ihH 1 0x2088fbb25f5785c0441d707,ihH 1 0x208993e4904285c0483d707,ihH 1 0x220a3032206985c04c5d707,ihH 1 0x220ad0bad03085c0507d708,ihH 1 0x220b759c167e85c0549d708,ihH 1 0x220c1ef13adf85c058bd708,ihH 1 0x220cccd3706785c05cdd709,ihH 1 0x220d7f59f0f485c060fd709,ihH 1 0x220e369a187785c0651d709,ihH 1 0x220ef2a7800085c0693d70a,ihH 1 0x220fb394184985c06d5d70a,ihH 1 0x2211a618860d85c0717d70a,ihH 1 0x22127c31860685c0759d70b,ihH 1 0x22135778162085c079bd70b,ihH 1 0x221437f9dc8285c07ddd70b,ihH 1 0x22151dc340cb85c081fd70c,ihH 1 0x221608df806785c0861d70c,ihH 1 0x2216f958c1e185c08a3d70c,ihH 1 0x2217ef38273585c08e5d70d,ihH 1 0x2218ea85df1385c0927d70d,ihH 1 0x2219eb49352d85c0969d70d,ihH 1 0x221af188a17b85c09abd70e,ihH 1 0x221bfd49d69485c09edd70e,ihH 1 0x221d0e91cf1985c0a2fd70e,ihH 1 0x221e2564da3785c0a71d70f,ihH 1 0x221f41c6a75a85c0ab3d70f,ihH 1 0x222063ba510a85c0af5d70f,ihH 1 0x22218b42671185c0b37d710,ihH 1 0x22a2b860f7e185c0b79d710,ihH 1 0x22a3eb17995185c0bbbd710,ihH 1 0x22a5236770b985c0bfdd711,ihH 1 0x22a661513a7a85c0c3fd711,ihH 1 0x22a8dd922c8685c0c81d711,ihH 1 0x22aa2eb8c96485c0cc3d712,ihH 1 0x22ab85944c2085c0d05d712,ihH 1 0x22ace224445585c0d47d712,ihH 1 0x22ae4467f27685c0d89d713,ihH 1 0x22afac5e4cc385c0dcbd713,ihH 1 0x22b11a0603dd85c0e0dd713,ihH 1 0x22b28d5d870a85c0e4fd714,ihH 1 0x22b40663082785c0e91d714,ihH 1 0x22b585147f4f85c0ed3d714,ihH 1 0x22b7096fae4485c0f15d715,ihH 1 0x22b89372238c85c0f57d715,ihH 1 0x22ba23193d6485c0f99d715,ihH 1 0x22bbb8622c6e85c0fdbd716,ihH 1 0x233d5349f63685c101dd716,ihH 1 0x233ef3cd778685c105fd716,ihH 1 0x234099e9668b85c10a1d717,ihH 1 0x2342459a54d985c10e3d717,ihH 1 0x2343f6dcb14685c1125d717,ihH 1 0x2345adacc9a485c1167d718,ihH 1 0x23476a06cc5985c11a9d718,ihH 1 0x23492be6c9de85c11ebd718,ihH 1 0x234af348b61e85c122dd719,ihH 1 0x234cc02869c485c126fd719,ihH 1 0x23ce9281a36685c12b1d719,ihH 1 0x23d06a5008a385c12f3d71a,ihH 1 0x23d2478f272e85c1335d71a,ihH 1 0x23d42a3a75bc85c1377d71a,ihH 1 0x23d6124d54f085c13b9d71b,ihH 1 0x23d7ffc3102985c13fbd71b,ihH 1 0x23d9f296de4b85c143dd71b,ihH 1 0x245beac3e27485c147fd71c,ihH 1 0x245de8452ca885c14c1d71c,ihH 1 0x245feb15ba6e85c1503d71c,ihH 1 0x23e2d5ada04085c1545d71d,ihH 1 0x23e4e73e4d1685c1587d71d,ihH 1 0x23e6fe18e62885c15c9d71d,ihH 1 0x23e91a381dab85c160bd71e,ihH 1 0x23eb3b96959285c164dd71e,ihH 1 0x246d622edffa85c168fd71e,ihH 1 0x246f8dfb7f8a85c16d1d71f,ihH 1 0x2471bef6e7d385c1713d71f]
def oh7:List (List aj0):=[ihH 1 0x7b01,ihH 1 0x7b02,ihH 1 0x7b02,ihH 1 0x7b02,ihH 1 0x7b03,ihH 1 0x7b03,ihH 1 0x7b03,ihH 1 0x7b04,ihH 1 0x7b04,ihH 1 0x7b04,ihH 1 0x7b05,ihH 1 0x7b05,ihH 1 0x7b05,ihH 1 0x7b06,ihH 1 0x7b06,ihH 1 0x7b06,ihH 1 0x7b07,ihH 1 0x7b07,ihH 1 0x7b07,ihH 1 0x7b08,ihH 1 0x7b08,ihH 1 0x7b08,ihH 1 0x7b09,ihH 1 0x7b09,ihH 1 0x7b09,ihH 1 0x7b0a,ihH 1 0x7b0a,ihH 1 0x7b0a,ihH 1 0x7b0b,ihH 1 0x7b0b,ihH 1 0x7b0b,ihH 1 0x7b0c,ihH 1 0x7b0c,ihH 1 0x7b0c,ihH 1 0x220acb4c98154c408e57b0d,ihH 1 0x220b31f85cb84c409277b0d,ihH 1 0x220b9a6c05344c409697b0d,ihH 1 0x220c04a9a51a4c409ab7b0e,ihH 1 0x220c70b2fb024c409ed7b0e,ihH 1 0x220cde89747a4c40a2f7b0e,ihH 1 0x208d4e2e31c54c40a717b0f,ihH 1 0x208dbfa209764c40ab37b0f,ihH 1 0x208e32e58bda4c40af57b0f,ihH 1 0x208ea7f906404c40b377b10]
theorem oh9:Trimmed oh6 215 92:=aSS.sound (M:=oh8) (N:=oh7) Kq
end aaa.aaq
namespace aaa.aaq
open aeP
def oii:aEl:=⟨2360,5,15,200,[45,42,40,38,36,33,30,35,31,26]⟩
def oik:List (List aj0):=[ihH 1 0x20807938dc058480708d52e,ihH 1 0x2080a9c7882b8480690d52b,ihH 1 0x2080dac6ab838480640d529,ihH 1 0x20810c8b442784805f0d527,ihH 1 0x20813f57392c84805a0d525,ihH 1 0x2081736462df8480528d522,ihH 1 0x2081a8e79ff684804b0d51f,ihH 1 0x2083479ffb188480578d524,ihH 1 0x2083a686c9a784804d8d520,ihH 1 0x208407896e4f8480410d51b,ihH 1 0x208306d37b7484802b5d505,ihH 1 0x2085ad3b009484802f7d505,ihH 1 0x2086b21d7b9d8480339d505,ihH 1 0x20874076b38b848037bd506,ihH 1 0x2087cc45032184803bdd506,ihH 1 0x20885bb49dab84803ffd506,ihH 1 0x2088eeec404c8480441d507,ihH 1 0x2089861023748480483d507,ihH 1 0x208a21420f9c84804c5d507,ihH 1 0x208ac0a173f98480507d508,ihH 1 0x220b644b7ecf8480549d508,ihH 1 0x220c0c5b36e4848058bd508,ihH 1 0x220cb8e995bc84805cdd509,ihH 1 0x220d6a0da23d848060fd509,ihH 1 0x220e1fdc8b5c8480651d509,ihH 1 0x220eda69c2928480693d50a,ihH 1 0x220f99c715e184806d5d50a,ihH 1 0x2211892ae5d68480717d50a,ihH 1 0x22125d847b618480759d50b,ihH 1 0x221336fbb1ee848079bd50b,ihH 1 0x2214159e179184807ddd50b,ihH 1 0x2214f977fedb848081fd50c,ihH 1 0x2215e29492db8480861d50c,ihH 1 0x2216d0fdea1f84808a3d50c,ihH 1 0x2217c4bd18bd84808e5d50d,ihH 1 0x2218bdda415c8480927d50d,ihH 1 0x2219bc5ca53f8480969d50d,ihH 1 0x221ac04ab35c84809abd50e,ihH 1 0x221bc9aa168184809edd50e,ihH 1 0x221cd87fc2968480a2fd50e,ihH 1 0x221decd000fc8480a71d50f,ihH 1 0x221f069e7c1c8480ab3d50f,ihH 1 0x222025ee4a2a8480af5d50f,ihH 1 0x22214ac1f72c8480b37d510,ihH 1 0x2222751b8e4a8480b79d510,ihH 1 0x22a3a4fca27a8480bbbd510,ihH 1 0x22a4da6656898480bfdd511,ihH 1 0x22a61559648f8480c3fd511,ihH 1 0x22a88cb448018480c81d511,ihH 1 0x22a9dab25bfa8480cc3d512,ihH 1 0x22ab2e5458e38480d05d512,ihH 1 0x22ac8799cc618480d47d512,ihH 1 0x22ade681f5068480d89d513,ihH 1 0x22af4b0bc73f8480dcbd513,ihH 1 0x22b0b535f1e38480e0dd513,ihH 1 0x22b224fee2718480e4fd514,ihH 1 0x22b39a64c8f98480e91d514,ihH 1 0x22b515659bc28480ed3d514,ihH 1 0x22b695ff1aab8480f15d515,ihH 1 0x22b81c2ed24b8480f57d515,ihH 1 0x22b9a7f21eda8480f99d515,ihH 1 0x22bb39462ee38480fdbd516,ihH 1 0x233cd02805bf848101dd516,ihH 1 0x233e6c947ded848105fd516,ihH 1 0x23400e884b3584810a1d517,ihH 1 0x2341b5fffca884810e3d517,ihH 1 0x234362f7fe7b8481125d517,ihH 1 0x2345156c9bc08481167d518,ihH 1 0x2346cd59fffd84811a9d518,ihH 1 0x23488abc38ab84811ebd518,ihH 1 0x234a4d8f3694848122dd519,ihH 1 0x234c15cecf1f848126fd519,ihH 1 0x234de376bd7b84812b1d519,ihH 1 0x23cfb682a3c184812f3d51a,ihH 1 0x23d18eee0bf68481335d51a,ihH 1 0x23d36cb469058481377d51a,ihH 1 0x23d54fd1179c84813b9d51b,ihH 1 0x23d7383f5f0784813fbd51b,ihH 1 0x23d925fa71f1848143dd51b,ihH 1 0x23db18fd6f1b848147fd51c,ihH 1 0x245d1143620984814c1d51c,ihH 1 0x245f0ec7439e8481503d51c,ihH 1 0x23e1f241e3c78481545d51d,ihH 1 0x23e3fe58a5358481587d51d,ihH 1 0x23e60fa7cc5d84815c9d51d,ihH 1 0x23e8262a0637848160bd51e,ihH 1 0x23ea41d9ef59848164dd51e,ihH 1 0x23ec62b2145a848168fd51e,ihH 1 0x246e88acf23b84816d1d51f]
def oij:List (List aj0):=[ihH 1 0x7b01,ihH 1 0x7b02,ihH 1 0x7b02,ihH 1 0x7b02,ihH 1 0x7b03,ihH 1 0x7b03,ihH 1 0x7b03,ihH 1 0x7b04,ihH 1 0x7b04,ihH 1 0x7b04,ihH 1 0x7b05,ihH 1 0x7b05,ihH 1 0x7b05,ihH 1 0x7b06,ihH 1 0x7b06,ihH 1 0x7b06,ihH 1 0x7b07,ihH 1 0x7b07,ihH 1 0x7b07,ihH 1 0x7b08,ihH 1 0x7b08,ihH 1 0x7b08,ihH 1 0x7b09,ihH 1 0x7b09,ihH 1 0x7b09,ihH 1 0x7b0a,ihH 1 0x7b0a,ihH 1 0x7b0a,ihH 1 0x7b0b,ihH 1 0x7b0b,ihH 1 0x7b0b,ihH 1 0x7b0c,ihH 1 0x7b0c,ihH 1 0x7b0c,ihH 1 0x220acb4c98154c408e57b0d,ihH 1 0x220b31f85cb84c409277b0d,ihH 1 0x220b9a6c05344c409697b0d,ihH 1 0x220c04a9a51a4c409ab7b0e,ihH 1 0x220c70b2fb024c409ed7b0e,ihH 1 0x220cde89747a4c40a2f7b0e,ihH 1 0x208d4e2e31c54c40a717b0f,ihH 1 0x208dbfa209764c40ab37b0f,ihH 1 0x208e32e58bda4c40af57b0f]
theorem oil:Trimmed oii 213 91:=aSS.sound (M:=oik) (N:=oij) Kq
end aaa.aaq
namespace aaa.aaq
open aeP
def oie:aEl:=⟨2386,6,15,190,[45,42,40,38,36,33,30,35,31,26]⟩
def oig:List (List aj0):=[ihH 1 0x20807870bc2a8160708d02e,ihH 1 0x2080a8abf6618160690d02b,ihH 1 0x2080d951dd7b8160640d029,ihH 1 0x20810ab4fe5581605f0d027,ihH 1 0x20813d15083781605a0d025,ihH 1 0x208170a9c8cf8160528d022,ihH 1 0x2081a5a6406981604b0d01f,ihH 1 0x2083417ac3608160578d024,ihH 1 0x20839f79480881604d8d020,ihH 1 0x2083ff7f3db78160410d01b,ihH 1 0x2082ffb339b881602b5d005,ihH 1 0x2085a11d0c0681602f7d005,ihH 1 0x2086a39eff648160339d005,ihH 1 0x2087304232d1816037bd006,ihH 1 0x2087ba42dac081603bdd006,ihH 1 0x208847c3102a81603ffd006,ihH 1 0x2088d8e874618160441d007,ihH 1 0x20896dd642f78160483d007,ihH 1 0x208a06ad647e81604c5d007,ihH 1 0x208aa38c832f8160507d008,ihH 1 0x208b4490211f8160549d008,ihH 1 0x220be9d2af9e816058bd008,ihH 1 0x220c936ca76681605cdd009,ihH 1 0x220d4174a13b816060fd009,ihH 1 0x220df3ff6eb98160651d009,ihH 1 0x220eab2033008160693d00a,ihH 1 0x220f66e87b0481606d5d00a,ihH 1 0x22115040b7ec8160717d00a,ihH 1 0x22122092034c8160759d00b,ihH 1 0x2212f5d642d7816079bd00b,ihH 1 0x2213d01adfda81607ddd00b,ihH 1 0x2214af6c0fe6816081fd00c,ihH 1 0x221593d4e7cd8160861d00c,ihH 1 0x22167d5f6dbb81608a3d00c,ihH 1 0x22176c14aa6c81608e5d00d,ihH 1 0x22185ffcb9768160927d00d,ihH 1 0x2219591ed8ae8160969d00d,ihH 1 0x221a578176aa81609abd00e,ihH 1 0x221b5b2a406181609edd00e,ihH 1 0x221c641e2dfa8160a2fd00e,ihH 1 0x221d72618ec18160a71d00f,ihH 1 0x221e85f8145e8160ab3d00f,ihH 1 0x221f9ee4dd4b8160af5d00f,ihH 1 0x2220bd2a7e948160b37d010,ihH 1 0x2221e0cb0cf08160b79d010,ihH 1 0x222309c825358160bbbd010,ihH 1 0x22243822f4388160bfdd011,ihH 1 0x22a56bdc3e1c8160c3fd011,ihH 1 0x22a7d85d55388160c81d011,ihH 1 0x22a91ea64e778160cc3d012,ihH 1 0x22aa6a676bbc8160d05d012,ihH 1 0x22abbba0439b8160d47d012,ihH 1 0x22ad12501d388160d89d013,ihH 1 0x22ae6e75f5228160dcbd013,ihH 1 0x22afd01081d68160e0dd013,ihH 1 0x22b1371e37f18160e4fd014,ihH 1 0x22b2a39d4e158160e91d014,ihH 1 0x22b4158bc0848160ed3d014,ihH 1 0x22b58ce7547d8160f15d015,ihH 1 0x22b709ad9b588160f57d015,ihH 1 0x22b88bdbf56c8160f99d015,ihH 1 0x22ba136f94be8160fdbd016,ihH 1 0x22bba0657f81816101dd016,ihH 1 0x22bd32ba9263816105fd016,ihH 1 0x22beca6b82bb81610a1d017,ihH 1 0x23406774e08181610e3d017,ihH 1 0x234209d3182e8161125d017,ihH 1 0x2343b18274788161167d018,ihH 1 0x23455e7f1fe681611a9d018,ihH 1 0x234710c5265481611ebd018,ihH 1 0x2348c8507652816122dd019,ihH 1 0x234a851ce271816126fd019,ihH 1 0x234c4726227581612b1d019,ihH 1 0x234e0e67d46f81612f3d01a,ihH 1 0x234fdadd7dcc8161335d01a,ihH 1 0x23d1ac828c498161377d01a,ihH 1 0x23d3835256d981613b9d01b,ihH 1 0x23d55f481e7b81613fbd01b,ihH 1 0x23d7405f0f04816143dd01b,ihH 1 0x23d926923fd3816147fd01c,ihH 1 0x23db11dcb48081614c1d01c,ihH 1 0x23dd02395d7e8161503d01c,ihH 1 0x235fd487dbc38161545d01d,ihH 1 0x23e1d30629308161587d01d,ihH 1 0x23e3d690ac3581615c9d01d,ihH 1 0x23e5df220754816160bd01e,ihH 1 0x23e7ecb4cc28816164dd01e,ihH 1 0x23e9ff437bd2816168fd01e]
def oif:List (List aj0):=[ihH 1 0x7a01,ihH 1 0x7a02,ihH 1 0x7a02,ihH 1 0x7a02,ihH 1 0x7a03,ihH 1 0x7a03,ihH 1 0x7a03,ihH 1 0x7a04,ihH 1 0x7a04,ihH 1 0x7a04,ihH 1 0x7a05,ihH 1 0x7a05,ihH 1 0x7a05,ihH 1 0x7a06,ihH 1 0x7a06,ihH 1 0x7a06,ihH 1 0x7a07,ihH 1 0x7a07,ihH 1 0x7a07,ihH 1 0x7a08,ihH 1 0x7a08,ihH 1 0x7a08,ihH 1 0x7a09,ihH 1 0x7a09,ihH 1 0x7a09,ihH 1 0x7a0a,ihH 1 0x7a0a,ihH 1 0x7a0a,ihH 1 0x7a0b,ihH 1 0x7a0b,ihH 1 0x7a0b,ihH 1 0x7a0c,ihH 1 0x7a0c,ihH 1 0x7a0c,ihH 1 0x208ac61cb9874ba08e57a0d,ihH 1 0x220b2c3e45474ba09277a0d,ihH 1 0x220b94214b914ba09697a0d,ihH 1 0x208bfdc7ddc74ba09ab7a0e,ihH 1 0x208c6933b9044ba09ed7a0e,ihH 1 0x208cd66649ea4ba0a2f7a0e,ihH 1 0x208d4560b0554ba0a717a0f,ihH 1 0x208db623c2d84ba0ab37a0f,ihH 1 0x208e28b0121d4ba0af57a0f]
theorem oih:Trimmed oie 208 90:=aSS.sound (M:=oig) (N:=oif) Kq
end aaa.aaq
namespace aaa.aaq
open aeP
def oia:aEl:=⟨2360,9,15,197,[45,42,40,38,36,33,30,35,31,26]⟩
def oic:List (List aj0):=[ihH 1 0x2080777e528f80c0708cf2e,ihH 1 0x2080a759472780c0690cf2b,ihH 1 0x2080d79f010580c0640cf29,ihH 1 0x208108a1b83680c05f0cf27,ihH 1 0x20813aa0e77580c05a0cf25,ihH 1 0x20816dd4316880c0528cf22,ihH 1 0x2081a26e6e2080c04b0cf1f,ihH 1 0x20833b12895d80c0578cf24,ihH 1 0x20839861d9aa80c04d8cf20,ihH 1 0x2083f7b76aaa80c0410cf1b,ihH 1 0x2082fa0bef8280c02b5cf05,ihH 1 0x2085964bcce080c02f7cf05,ihH 1 0x208696e66f1f80c0339cf05,ihH 1 0x20872292796180c037bcf06,ihH 1 0x2087aba5c7d780c03bdcf06,ihH 1 0x208838361f1a80c03ffcf06,ihH 1 0x2088c868eec480c0441cf07,ihH 1 0x20895c6140af80c0483cf07,ihH 1 0x2089f43fcbf080c04c5cf07,ihH 1 0x208a902309ab80c0507cf08,ihH 1 0x208b30274b7f80c0549cf08,ihH 1 0x208bd466d30880c058bcf08,ihH 1 0x220c7cf9ea3e80c05cdcf09,ihH 1 0x220d29f6fc3280c060fcf09,ihH 1 0x220ddb72adfb80c0651cf09,ihH 1 0x220e917ff77b80c0693cf0a,ihH 1 0x220f4c303bc180c06d5cf0a,ihH 1 0x2211322be45580c0717cf0a,ihH 1 0x22120148260a80c0759cf0b,ihH 1 0x2212d552549180c079bcf0b,ihH 1 0x2213ae57b34180c07ddcf0b,ihH 1 0x22148c64532080c081fcf0c,ihH 1 0x22156f8325db80c0861cf0c,ihH 1 0x221657be0fe280c08a3cf0c,ihH 1 0x2217451df99780c08e5cf0d,ihH 1 0x221837aadf9280c0927cf0d,ihH 1 0x22192f6be20180c0969cf0d,ihH 1 0x221a2c67531d80c09abcf0e,ihH 1 0x221b2ea2c4c380c09edcf0e,ihH 1 0x221c3623153680c0a2fcf0e,ihH 1 0x221d42ec7b0d80c0a71cf0f,ihH 1 0x221e5502905880c0ab3cf0f,ihH 1 0x221f6c685d1280c0af5cf0f,ihH 1 0x2220892060ce80c0b37cf10,ihH 1 0x2221ab2c9bc880c0b79cf10,ihH 1 0x2222d28e974c80c0bbbcf10,ihH 1 0x2223ff476d8b80c0bfdcf11,ihH 1 0x22253157d0df80c0c3fcf11,ihH 1 0x222799ff076980c0c81cf11,ihH 1 0x2228de8518a180c0cc3cf12,ihH 1 0x22aa287c165f80c0d05cf12,ihH 1 0x22ab77e3879680c0d47cf12,ihH 1 0x22acccbaa47180c0d89cf13,ihH 1 0x22ae27005b2b80c0dcbcf13,ihH 1 0x22af86b3548880c0e0dcf13,ihH 1 0x22b0ebd1f7f980c0e4fcf14,ihH 1 0x22b2565a6f8180c0e91cf14,ihH 1 0x22b3c64aab4180c0ed3cf14,ihH 1 0x22b53ba064d180c0f15cf15,ihH 1 0x22b6b659225680c0f57cf15,ihH 1 0x22b83672395d80c0f99cf15,ihH 1 0x22b9bbe8d18880c0fdbcf16,ihH 1 0x22bb46b9e70280c101dcf16,ihH 1 0x22bcd6e24cd080c105fcf16,ihH 1 0x22be6c5eaeec80c10a1cf17,ihH 1 0x22c0072b944380c10e3cf17,ihH 1 0x2341a745608f80c1125cf17,ihH 1 0x23434ca8560380c1167cf18,ihH 1 0x2344f75096eb80c11a9cf18,ihH 1 0x2346a73a271f80c11ebcf18,ihH 1 0x23485c60ed6580c122dcf19,ihH 1 0x234a16c0b4b480c126fcf19,ihH 1 0x234bd6552d6980c12b1cf19,ihH 1 0x234d9b19ee5b80c12f3cf1a,ihH 1 0x234f650a75e580c1335cf1a,ihH 1 0x235134222ada80c1377cf1a,ihH 1 0x2353085c5d6480c13b9cf1b,ihH 1 0x23d4e1b447dd80c13fbcf1b,ihH 1 0x23d6c0250f9080c143dcf1b,ihH 1 0x23d8a3a9c56e80c147fcf1c,ihH 1 0x23da8c3d66be80c14c1cf1c,ihH 1 0x23dc79daddb580c1503cf1c,ihH 1 0x235f47fd555f80c1545cf1d,ihH 1 0x236143a5beeb80c1587cf1d,ihH 1 0x23634451dddf80c15c9cf1d,ihH 1 0x236549fc4eb080c160bcf1e,ihH 1 0x23e7549f9cfc80c164dcf1e,ihH 1 0x23e9643643f280c168fcf1e,ihH 1 0x23eb78baaeb780c16d1cf1f]
def oib:List (List aj0):=[ihH 1 0x7901,ihH 1 0x7902,ihH 1 0x7902,ihH 1 0x7902,ihH 1 0x7903,ihH 1 0x7903,ihH 1 0x7903,ihH 1 0x7904,ihH 1 0x7904,ihH 1 0x7904,ihH 1 0x7905,ihH 1 0x7905,ihH 1 0x7905,ihH 1 0x7906,ihH 1 0x7906,ihH 1 0x7906,ihH 1 0x7907,ihH 1 0x7907,ihH 1 0x7907,ihH 1 0x7908,ihH 1 0x7908,ihH 1 0x7908,ihH 1 0x7909,ihH 1 0x7909,ihH 1 0x7909,ihH 1 0x790a,ihH 1 0x790a,ihH 1 0x790a,ihH 1 0x790b,ihH 1 0x790b,ihH 1 0x790b,ihH 1 0x790c,ihH 1 0x790c,ihH 1 0x790c,ihH 1 0x208aacd644ed4b008e5790d,ihH 1 0x208b120c56a84b00927790d,ihH 1 0x208b78ff8e8e4b00969790d,ihH 1 0x208be1b1ecec4b009ab790e,ihH 1 0x208c4c251e554b009ed790e,ihH 1 0x208cb85a7f754b00a2f790e,ihH 1 0x208d265320b34b00a71790f,ihH 1 0x208d960fc9b14b00ab3790f,ihH 1 0x208e0790fc9e4b00af5790f]
theorem oid:Trimmed oia 207 91:=aSS.sound (M:=oic) (N:=oib) Kq
end aaa.aaq
namespace aaa.aaq
open aeP Raw adI Biv
def oc9:List aVO:=[⟨1053910,1048,372,833,10,186,1,1,1,28019084378⟩,⟨2439647,1308,515,1001,3,175,1,1,640,227972138583⟩,⟨2852416,1245,476,960,2,178,1,1,516,188986433322⟩]
theorem oda:aVN 4 12 (a6m 4 12) 220 94:=aaa.Biv.jq2 (xs:=oc9) Kq
def odb:List aVO:=[⟨1357832,1098,390,858,7,186,3,1,31,40938345783⟩,⟨2885070,1212,479,921,2,178,1,1,506,180717714217⟩,⟨3030692,1253,544,957,1,181,1,1,780,278025645321⟩]
theorem odc:aVN 5 12 (a6m 5 12) 220 94:=aaa.Biv.jq2 (xs:=odb) Kq
def odf:List aVO:=[⟨1362822,1234,430,985,10,186,3,1,16,57291016580⟩,⟨2876876,781,301,589,1,178,1,2,163,58384538247⟩,⟨3208968,1219,532,978,4,180,1,1,542,214588974355⟩]
theorem odg:aVN 6 12 (a6m 6 12) 220 94:=aaa.Biv.jq2 (xs:=odf) Kq
def odh:List aVO:=[⟨1800334,1263,470,986,6,184,2,1,151,101960293010⟩,⟨3356096,762,304,579,1,180,1,2,161,58528238562⟩,⟨3387244,1098,482,825,0,183,1,1,266,128359330658⟩]
theorem odi:aVN 7 12 (a6m 7 12) 220 94:=aaa.Biv.jq2 (xs:=odh) Kq
def odj:List aVO:=[⟨1883748,1199,430,931,5,185,2,1,119,78933077641⟩,⟨3156099,1079,425,827,2,180,1,1,300,111741449965⟩,⟨3565520,1114,520,871,2,182,1,1,554,200436966714⟩]
theorem odk:aVN 8 12 (a6m 8 12) 220 94:=aaa.Biv.jq2 (xs:=odj) Kq
def odl:List aVO:=[⟨2126261,1157,422,895,4,186,2,1,124,75278392382⟩,⟨3544970,1297,509,993,2,181,1,1,654,242048227331⟩,⟨3743796,1157,553,910,2,184,1,1,665,248358304313⟩]
theorem odm:aVN 9 12 (a6m 9 12) 220 94:=aaa.Biv.jq2 (xs:=odl) Kq
def ocx:List aVO:=[⟨2252319,1240,470,959,4,186,2,1,197,111631778567⟩,⟨3778780,1265,518,971,2,182,1,1,662,244337117131⟩,⟨3922072,1099,563,847,1,186,1,1,640,240626270181⟩]
theorem ocy:aVN 10 12 (a6m 10 12) 220 94:=aaa.Biv.jq2 (xs:=ocx) Kq
def ocz:List aVO:=[⟨2362016,1283,499,994,4,186,2,1,252,138015976597⟩,⟨3762208,1128,472,871,2,182,1,1,431,160018890002⟩,⟨4100348,992,489,767,1,186,1,1,419,153130005548⟩]
theorem ocA:aVN 11 12 (a6m 11 12) 220 94:=aaa.Biv.jq2 (xs:=ocz) Kq
def ocB:List aVO:=[⟨2432347,1087,421,853,4,177,1,1,223,92011528614⟩,⟨3808032,1080,458,837,2,181,1,1,374,137518807678⟩,⟨4278624,1108,529,917,4,186,1,1,425,184001720797⟩]
theorem ocC:aVN 12 12 (a6m 12 12) 220 94:=aaa.Biv.jq2 (xs:=ocB) Kq
def ocD:List aVO:=[⟨2939669,1137,431,867,2,180,1,1,335,125853551581⟩,⟨4456900,757,338,583,1,184,1,1,106,39015768979⟩]
theorem ocE:aVN 13 12 (a6m 13 12) 220 94:=aaa.Biv.jq2 (xs:=ocD) Kq
def ocF:List aVO:=[⟨2762506,964,391,755,3,178,1,1,173,67764803791⟩,⟨4122957,1189,496,918,2,184,1,1,527,199761623218⟩,⟨4635176,942,537,732,1,186,1,1,495,175644315347⟩]
theorem ocG:aVN 14 12 (a6m 14 12) 220 94:=aaa.Biv.jq2 (xs:=ocF) Kq
def ocH:List aVO:=[⟨3028982,1056,402,809,2,181,1,1,244,93730503163⟩,⟨4556302,1135,504,882,2,185,1,1,513,193856977975⟩,⟨4813452,582,325,470,1,186,1,1,60,22849240358⟩]
theorem ocI:aVN 15 12 (a6m 15 12) 220 94:=aaa.Biv.jq2 (xs:=ocH) Kq
def ocJ:List aVO:=[⟨3049488,910,359,702,2,181,1,1,141,54641784019⟩,⟨4433702,1020,473,797,2,184,1,1,367,137083872745⟩,⟨4991728,742,419,587,1,186,1,1,180,65190939744⟩]
theorem ocK:aVN 16 12 (a6m 16 12) 220 94:=aaa.Biv.jq2 (xs:=ocJ) Kq
def ocL:List aVO:=[⟨3317842,1122,445,860,2,182,1,1,356,135009305790⟩,⟨4989115,780,340,601,1,186,1,1,111,42093829100⟩,⟨5170004,935,520,848,5,186,1,1,149,105495391335⟩]
theorem ocM:aVN 17 12 (a6m 17 12) 220 94:=aaa.Biv.jq2 (xs:=ocL) Kq
def ocN:List aVO:=[⟨3590296,993,400,770,2,182,1,1,220,84692117218⟩,⟨5348280,817,385,631,1,186,1,1,169,62274307285⟩]
theorem ocO:aVN 18 12 (a6m 18 12) 220 94:=aaa.Biv.jq2 (xs:=ocN) Kq
def ocP:List aVO:=[⟨3669752,1005,394,781,2,183,1,1,213,83915594556⟩,⟨5526556,739,353,576,1,186,1,1,115,42700473309⟩]
theorem ocQ:aVN 19 12 (a6m 19 12) 220 94:=aaa.Biv.jq2 (xs:=ocP) Kq
def ocR:List aVO:=[⟨3701951,607,247,469,1,182,1,2,63,24097137558⟩,⟨5425648,748,347,581,1,186,1,1,111,41560307354⟩,⟨5704832,644,361,614,4,186,1,1,22,22537433071⟩]
theorem ocS:aVN 20 12 (a6m 20 12) 220 94:=aaa.Biv.jq2 (xs:=ocR) Kq
def ocT:List aVO:=[⟨3744522,865,354,678,2,183,1,1,123,49180804702⟩,⟨5628200,738,361,573,1,186,1,1,121,44630246097⟩,⟨5883108,690,389,558,1,186,1,1,127,48175328747⟩]
theorem ocU:aVN 21 12 (a6m 21 12) 220 94:=aaa.Biv.jq2 (xs:=ocT) Kq
def ocV:List aVO:=[⟨4344262,722,302,557,1,184,1,1,72,27261178859⟩,⟨5866581,779,400,636,2,186,1,1,142,57268181459⟩,⟨6061384,743,416,732,5,186,1,1,29,39621263843⟩]
theorem ocW:aVN 22 12 (a6m 22 12) 220 94:=aaa.Biv.jq2 (xs:=ocV) Kq
def ocX:List aVO:=[⟨4537871,736,318,566,1,185,1,2,169,63892443857⟩,⟨6149062,634,323,503,1,186,1,1,70,26384100591⟩,⟨6239660,650,347,671,5,186,1,1,4,19493047831⟩]
theorem ocY:aVN 23 12 (a6m 23 12) 220 94:=aaa.Biv.jq2 (xs:=ocX) Kq
def ocZ:List aVO:=[⟨4632119,723,317,557,1,186,1,1,81,30909304435⟩,⟨6150357,664,375,551,2,186,1,1,84,35382983992⟩,⟨6417936,571,326,578,4,186,1,1,7,14102937193⟩]
theorem oc0:aVN 24 12 (a6m 24 12) 220 94:=aaa.Biv.jq2 (xs:=ocZ) Kq
def oc1:List aVO:=[⟨4799852,728,310,563,1,186,1,1,77,29751751313⟩,⟨6168409,558,307,475,2,186,1,1,33,15460450631⟩,⟨6596212,620,346,650,5,186,1,1,2,17563679749⟩]
theorem oc2:aVN 25 12 (a6m 25 12) 220 94:=aaa.Biv.jq2 (xs:=oc1) Kq
def oc3:List aVO:=[⟨4905833,758,327,586,1,186,1,2,191,73039427470⟩,⟨6774488,506,289,410,1,186,1,1,34,13213508108⟩]
theorem oc4:aVN 26 12 (a6m 26 12) 220 94:=aaa.Biv.jq2 (xs:=oc3) Kq
def oc5:List aVO:=[⟨4867886,738,318,571,1,186,1,1,85,32583139096⟩,⟨6155098,573,313,486,2,186,1,2,73,34036212726⟩,⟨6952764,528,302,546,4,186,1,1,2,9819300291⟩]
theorem oc6:aVN 27 12 (a6m 27 12) 220 94:=aaa.Biv.jq2 (xs:=oc5) Kq
def oc7:List aVO:=[⟨4653710,717,306,553,1,186,1,1,72,27865514421⟩,⟨6034238,572,299,454,1,186,1,1,46,17743695735⟩,⟨7131040,573,322,541,3,186,1,1,20,15902937990⟩]
theorem oc8:aVN 28 12 (a6m 28 12) 220 94:=aaa.Biv.jq2 (xs:=oc7) Kq
theorem ohF{b:ℕ}(hd:12≤3*b)(hb:b≤a6i.limit 12):oaP b 12:=by
 rw[show a6i.limit 12=28 by decide+kernel] at hb
 have hlow:4≤b:=by omega
 interval_cases b
 · exact Or.inr ⟨ohY,220,94,oh1,oda,by decide+kernel⟩
 · exact Or.inr ⟨ohY,220,94,oh1,odc,by decide+kernel⟩
 · exact Or.inr ⟨ohY,220,94,oh1,odg,by decide+kernel⟩
 · exact Or.inr ⟨ohY,220,94,oh1,odi,by decide+kernel⟩
 · exact Or.inr ⟨ohY,220,94,oh1,odk,by decide+kernel⟩
 · exact Or.inr ⟨ohY,220,94,oh1,odm,by decide+kernel⟩
 · exact Or.inr ⟨ohY,220,94,oh1,ocy,by decide+kernel⟩
 · exact Or.inr ⟨ohY,220,94,oh1,ocA,by decide+kernel⟩
 · exact Or.inr ⟨ohY,220,94,oh1,ocC,by decide+kernel⟩
 · exact Or.inr ⟨ohY,220,94,oh1,ocE,by decide+kernel⟩
 · exact Or.inr ⟨ohY,220,94,oh1,ocG,by decide+kernel⟩
 · exact Or.inr ⟨ohY,220,94,oh1,ocI,by decide+kernel⟩
 · exact Or.inr ⟨ohY,220,94,oh1,ocK,by decide+kernel⟩
 · exact Or.inr ⟨ohY,220,94,oh1,ocM,by decide+kernel⟩
 · exact Or.inr ⟨ohY,220,94,oh1,ocO,by decide+kernel⟩
 · exact Or.inr ⟨ohY,220,94,oh1,ocQ,by decide+kernel⟩
 · exact Or.inr ⟨ohY,220,94,oh1,ocS,by decide+kernel⟩
 · exact Or.inr ⟨ohY,220,94,oh1,ocU,by decide+kernel⟩
 · exact Or.inr ⟨ohY,220,94,oh1,ocW,by decide+kernel⟩
 · exact Or.inr ⟨ohY,220,94,oh1,ocY,by decide+kernel⟩
 · exact Or.inr ⟨ohY,220,94,oh1,oc0,by decide+kernel⟩
 · exact Or.inr ⟨ohY,220,94,oh1,oc2,by decide+kernel⟩
 · exact Or.inr ⟨ohY,220,94,oh1,oc4,by decide+kernel⟩
 · exact Or.inr ⟨ohY,220,94,oh1,oc6,by decide+kernel⟩
 · exact Or.inr ⟨ohY,220,94,oh1,oc8,by decide+kernel⟩
def odP:List aVO:=[⟨1268293,1145,416,913,10,186,1,1,2,45389405445⟩,⟨2536556,1009,377,782,3,186,2,2,167,98085932218⟩,⟨3208968,663,282,515,1,177,1,1,56,19612922821⟩]
theorem odQ:aVN 5 13 (a6m 5 13) 218 93:=aaa.Biv.jq2 (xs:=odP) Kq
def odR:List aVO:=[⟨1387209,898,341,714,7,186,3,1,7,19927168682⟩,⟨3008202,758,285,573,1,177,1,2,135,48746831256⟩,⟨3387244,953,427,751,2,180,1,1,259,94605950299⟩]
theorem odS:aVN 6 13 (a6m 6 13) 218 93:=aaa.Biv.jq2 (xs:=odR) Kq
def odT:List aVO:=[⟨1558629,953,346,761,7,186,3,1,8,23839140713⟩,⟨3009949,1036,391,794,2,177,1,1,226,84003524648⟩,⟨3565520,926,416,714,1,180,1,1,265,91415482780⟩]
theorem odU:aVN 7 13 (a6m 7 13) 218 93:=aaa.Biv.jq2 (xs:=odT) Kq
def odV:List aVO:=[⟨1658555,1128,398,915,9,181,2,1,5,43711549424⟩,⟨3223040,680,263,519,1,178,1,1,46,16844826109⟩,⟨3743796,788,375,613,1,181,1,1,158,54676229534⟩]
theorem odW:aVN 8 13 (a6m 8 13) 218 93:=aaa.Biv.jq2 (xs:=odV) Kq
def odX:List aVO:=[⟨1851106,1039,383,836,7,183,2,1,28,39416309785⟩,⟨3214736,606,238,465,1,178,1,1,29,10757902458⟩,⟨3922072,1003,426,789,2,181,1,1,275,103330896698⟩]
theorem odY:aVN 9 13 (a6m 9 13) 218 93:=aaa.Biv.jq2 (xs:=odX) Kq
def odn:List aVO:=[⟨2306569,848,321,659,3,186,2,2,75,47465297698⟩,⟨3484543,1040,400,802,2,181,1,1,236,91493207014⟩,⟨4100348,917,393,729,2,182,1,1,189,73097850800⟩]
theorem odo:aVN 10 13 (a6m 10 13) 218 93:=aaa.Biv.jq2 (xs:=odn) Kq
def odp:List aVO:=[⟨2329958,992,367,779,4,186,2,1,59,41288602452⟩,⟨3958537,763,321,582,1,181,1,1,95,34240244682⟩,⟨4278624,959,455,768,2,185,1,1,299,115363746749⟩]
theorem odq:aVN 11 13 (a6m 11 13) 218 93:=aaa.Biv.jq2 (xs:=odp) Kq
def odr:List aVO:=[⟨2730126,1036,388,806,3,177,1,1,186,75214505388⟩,⟨3901079,892,378,698,2,182,1,1,159,61554522585⟩,⟨4456900,919,455,758,3,185,1,1,237,98048520782⟩]
theorem ods:aVN 12 13 (a6m 12 13) 218 93:=aaa.Biv.jq2 (xs:=odr) Kq
def odt:List aVO:=[⟨2662511,937,356,732,3,177,1,1,120,49971702355⟩,⟨3735071,845,360,662,2,181,1,1,127,49089346169⟩,⟨4635176,855,411,686,2,184,1,1,191,73116010480⟩]
theorem odu:aVN 13 13 (a6m 13 13) 218 93:=aaa.Biv.jq2 (xs:=odt) Kq
def odv:List aVO:=[⟨2909472,705,282,551,2,177,1,1,47,18627998536⟩,⟨4588181,765,317,588,1,184,1,2,181,68242499308⟩,⟨4813452,840,463,662,1,186,1,1,272,100435861293⟩]
theorem odw:aVN 14 13 (a6m 14 13) 218 93:=aaa.Biv.jq2 (xs:=odv) Kq
def odx:List aVO:=[⟨2947410,905,345,715,3,178,1,1,102,43906792951⟩,⟨4640840,742,317,571,1,184,1,2,173,64715529002⟩,⟨4991728,701,393,561,1,186,1,1,143,51792288996⟩]
theorem ody:aVN 15 13 (a6m 15 13) 218 93:=aaa.Biv.jq2 (xs:=odx) Kq
def odz:List aVO:=[⟨3103016,909,340,702,2,180,1,1,119,47541670347⟩,⟨4696914,781,320,600,1,185,1,1,95,36327309132⟩,⟨5170004,801,382,660,2,186,1,1,136,55768110691⟩]
theorem odA:aVN 16 13 (a6m 16 13) 218 93:=aaa.Biv.jq2 (xs:=odz) Kq
def odB:List aVO:=[⟨3683935,708,287,541,1,180,1,1,62,22670475416⟩,⟨5113610,860,413,685,2,186,1,1,186,73531268181⟩,⟨5348280,601,332,576,4,186,1,1,15,16260786148⟩]
theorem odC:aVN 17 13 (a6m 17 13) 218 93:=aaa.Biv.jq2 (xs:=odB) Kq
def odD:List aVO:=[⟨3679135,765,291,584,1,181,1,2,143,53926287581⟩,⟨5469028,610,292,479,1,186,1,1,50,19087465762⟩,⟨5526556,760,425,641,2,186,1,1,89,52863344694⟩]
theorem odE:aVN 18 13 (a6m 18 13) 218 93:=aaa.Biv.jq2 (xs:=odD) Kq
def odF:List aVO:=[⟨3734368,860,338,676,2,181,1,1,108,43519997397⟩,⟨5704832,751,352,583,1,186,1,1,117,43547271144⟩]
theorem odG:aVN 19 13 (a6m 19 13) 218 93:=aaa.Biv.jq2 (xs:=odF) Kq
def odH:List aVO:=[⟨4096581,765,301,586,1,183,1,1,78,29703419731⟩,⟨5449477,799,373,646,2,186,1,1,121,50238366040⟩,⟨5883108,566,321,558,4,186,1,1,6,12727759166⟩]
theorem odI:aVN 20 13 (a6m 20 13) 218 93:=aaa.Biv.jq2 (xs:=odH) Kq
def odJ:List aVO:=[⟨3779266,865,338,679,2,182,1,1,107,43859409706⟩,⟨5399695,613,282,480,1,186,1,2,91,35208657435⟩,⟨6061384,655,370,653,5,186,1,1,6,21713140313⟩]
theorem odK:aVN 21 13 (a6m 21 13) 218 93:=aaa.Biv.jq2 (xs:=odJ) Kq
def odL:List aVO:=[⟨4442311,651,276,507,1,183,1,2,97,36818846093⟩,⟨6239660,638,319,506,1,186,1,1,69,26040707926⟩]
theorem odM:aVN 22 13 (a6m 22 13) 218 93:=aaa.Biv.jq2 (xs:=odL) Kq
def odN:List aVO:=[⟨4476972,741,304,570,1,184,1,2,153,58190057775⟩,⟨5742141,691,316,544,1,186,1,1,77,29377645652⟩,⟨6417936,439,253,437,3,186,1,1,2,4807044758⟩]
theorem odO:aVN 23 13 (a6m 23 13) 218 93:=aaa.Biv.jq2 (xs:=odN) Kq
theorem ohG{b:ℕ}(hd:13≤3*b)(hb:b≤a6i.limit 13):oaP b 13:=by
 rw[show a6i.limit 13=23 by decide+kernel] at hb
 have hlow:5≤b:=by omega
 interval_cases b
 · exact Or.inr ⟨oh2,218,93,oh5,odQ,by decide+kernel⟩
 · exact Or.inr ⟨oh2,218,93,oh5,odS,by decide+kernel⟩
 · exact Or.inr ⟨oh2,218,93,oh5,odU,by decide+kernel⟩
 · exact Or.inr ⟨oh2,218,93,oh5,odW,by decide+kernel⟩
 · exact Or.inr ⟨oh2,218,93,oh5,odY,by decide+kernel⟩
 · exact Or.inr ⟨oh2,218,93,oh5,odo,by decide+kernel⟩
 · exact Or.inr ⟨oh2,218,93,oh5,odq,by decide+kernel⟩
 · exact Or.inr ⟨oh2,218,93,oh5,ods,by decide+kernel⟩
 · exact Or.inr ⟨oh2,218,93,oh5,odu,by decide+kernel⟩
 · exact Or.inr ⟨oh2,218,93,oh5,odw,by decide+kernel⟩
 · exact Or.inr ⟨oh2,218,93,oh5,ody,by decide+kernel⟩
 · exact Or.inr ⟨oh2,218,93,oh5,odA,by decide+kernel⟩
 · exact Or.inr ⟨oh2,218,93,oh5,odC,by decide+kernel⟩
 · exact Or.inr ⟨oh2,218,93,oh5,odE,by decide+kernel⟩
 · exact Or.inr ⟨oh2,218,93,oh5,odG,by decide+kernel⟩
 · exact Or.inr ⟨oh2,218,93,oh5,odI,by decide+kernel⟩
 · exact Or.inr ⟨oh2,218,93,oh5,odK,by decide+kernel⟩
 · exact Or.inr ⟨oh2,218,93,oh5,odM,by decide+kernel⟩
 · exact Or.inr ⟨oh2,218,93,oh5,odO,by decide+kernel⟩
def oed:List aVO:=[⟨1379121,796,279,630,6,186,1,2,1,21132252154⟩,⟨2959929,961,361,738,2,174,1,1,163,60059510187⟩,⟨3387244,854,375,661,1,177,1,1,183,61756458508⟩]
theorem oee:aVN 5 14 (a6m 5 14) 215 92:=aaa.Biv.jq2 (xs:=oed) Kq
def oef:List aVO:=[⟨1585790,880,327,709,7,185,3,2,1,35993422549⟩,⟨3089568,946,355,729,2,175,1,1,150,56364725790⟩,⟨3565520,914,376,706,1,178,1,1,201,70129921025⟩]
theorem oeg:aVN 6 14 (a6m 6 14) 215 92:=aaa.Biv.jq2 (xs:=oef) Kq
def oeh:List aVO:=[⟨1441840,771,277,615,6,186,1,2,1,19677692989⟩,⟨2678635,742,272,573,2,186,2,4,91,55821725504⟩,⟨3743796,881,339,693,2,178,1,1,116,45859180463⟩]
theorem oei:aVN 7 14 (a6m 7 14) 215 92:=aaa.Biv.jq2 (xs:=oeh) Kq
def oej:List aVO:=[⟨1820698,923,351,738,6,181,2,1,19,26790904955⟩,⟨2911547,662,254,520,2,186,2,2,31,19465826146⟩,⟨3922072,764,312,592,1,178,1,1,92,32683517569⟩]
theorem oek:aVN 8 14 (a6m 8 14) 215 92:=aaa.Biv.jq2 (xs:=oej) Kq
def oel:List aVO:=[⟨1968011,704,257,560,4,183,2,4,27,34577411309⟩,⟨3719171,797,310,606,1,178,1,2,187,67155637630⟩,⟨4100348,841,377,657,1,182,1,1,178,63338671128⟩]
theorem oem:aVN 9 14 (a6m 9 14) 215 92:=aaa.Biv.jq2 (xs:=oel) Kq
def odZ:List aVO:=[⟨1919462,799,312,653,6,182,2,1,4,14678951107⟩,⟨3445916,750,283,569,1,178,1,2,131,48017363686⟩,⟨4278624,755,343,590,1,180,1,1,118,41199917947⟩]
theorem od0:aVN 10 14 (a6m 10 14) 215 92:=aaa.Biv.jq2 (xs:=odZ) Kq
def od1:List aVO:=[⟨2517945,908,335,706,3,186,2,1,46,30616289876⟩,⟨4139319,714,306,551,1,178,1,2,157,54860257727⟩,⟨4456900,754,362,596,1,184,1,1,134,48346012782⟩]
theorem od2:aVN 11 14 (a6m 11 14) 215 92:=aaa.Biv.jq2 (xs:=od1) Kq
def od3:List aVO:=[⟨2496145,789,300,619,3,186,2,1,25,17898326671⟩,⟨4084861,699,285,537,1,180,1,2,121,44332667932⟩,⟨4635176,781,363,615,1,184,1,1,143,51778143975⟩]
theorem od4:aVN 12 14 (a6m 12 14) 215 92:=aaa.Biv.jq2 (xs:=od3) Kq
def od5:List aVO:=[⟨2415934,887,329,719,5,186,2,1,19,23947500908⟩,⟨3916885,687,287,526,1,179,1,1,60,21570551130⟩,⟨4813452,831,351,671,2,183,1,1,114,47048182167⟩]
theorem od6:aVN 13 14 (a6m 13 14) 215 92:=aaa.Biv.jq2 (xs:=od5) Kq
def od7:List aVO:=[⟨2683242,805,314,635,3,186,2,1,31,21063424910⟩,⟨4284854,736,300,564,1,181,1,2,149,54984037822⟩,⟨4991728,704,358,558,1,185,1,1,116,41829265909⟩]
theorem od8:aVN 14 14 (a6m 14 14) 215 92:=aaa.Biv.jq2 (xs:=od7) Kq
def od9:List aVO:=[⟨2784457,834,320,676,4,186,2,1,24,21975412962⟩,⟨4401929,760,312,582,1,182,1,1,87,32198894778⟩,⟨5170004,767,363,606,1,185,1,1,138,50483798761⟩]
theorem oea:aVN 15 14 (a6m 15 14) 215 92:=aaa.Biv.jq2 (xs:=od9) Kq
def oeb:List aVO:=[⟨3175966,727,286,569,2,177,1,1,50,20403745846⟩,⟨4829947,794,324,611,1,183,1,2,207,77416092796⟩,⟨5348280,689,359,553,1,186,1,1,113,41316050198⟩]
theorem oec:aVN 16 14 (a6m 16 14) 215 92:=aaa.Biv.jq2 (xs:=oeb) Kq
theorem ohH{b:ℕ}(hd:14≤3*b)(hb:b≤a6i.limit 14):oaP b 14:=by
 rw[show a6i.limit 14=16 by decide+kernel] at hb
 have hlow:5≤b:=by omega
 interval_cases b
 · exact Or.inr ⟨oh6,215,92,oh9,oee,by decide+kernel⟩
 · exact Or.inr ⟨oh6,215,92,oh9,oeg,by decide+kernel⟩
 · exact Or.inr ⟨oh6,215,92,oh9,oei,by decide+kernel⟩
 · exact Or.inr ⟨oh6,215,92,oh9,oek,by decide+kernel⟩
 · exact Or.inr ⟨oh6,215,92,oh9,oem,by decide+kernel⟩
 · exact Or.inr ⟨oh6,215,92,oh9,od0,by decide+kernel⟩
 · exact Or.inr ⟨oh6,215,92,oh9,od2,by decide+kernel⟩
 · exact Or.inr ⟨oh6,215,92,oh9,od4,by decide+kernel⟩
 · exact Or.inr ⟨oh6,215,92,oh9,od6,by decide+kernel⟩
 · exact Or.inr ⟨oh6,215,92,oh9,od8,by decide+kernel⟩
 · exact Or.inr ⟨oh6,215,92,oh9,oea,by decide+kernel⟩
 · exact Or.inr ⟨oh6,215,92,oh9,oec,by decide+kernel⟩
def oep:List aVO:=[⟨1306314,770,289,609,6,186,1,4,1,43260900798⟩,⟨2762284,652,249,509,2,184,2,1,14,9028344568⟩,⟨3565520,755,306,586,1,175,1,1,88,30458997198⟩]
theorem oeq:aVN 5 15 (a6m 5 15) 213 91:=aaa.Biv.jq2 (xs:=oep) Kq
def oer:List aVO:=[⟨1522611,674,222,528,4,181,3,1,1,5293922227⟩,⟨3008910,735,280,572,2,184,2,4,103,60343452898⟩,⟨3743796,766,312,612,2,173,1,1,78,29003718168⟩]
theorem oes:aVN 6 15 (a6m 6 15) 208 90:=aaa.Biv.jq2 (xs:=oer) Kq
def oet:List aVO:=[⟨1625047,695,255,555,5,186,1,4,1,28652441381⟩,⟨2924463,759,287,588,2,186,2,4,111,67771420933⟩,⟨3922072,706,320,549,1,176,1,1,91,30370055253⟩]
theorem oeu:aVN 7 15 (a6m 7 15) 213 91:=aaa.Biv.jq2 (xs:=oet) Kq
def oev:List aVO:=[⟨1700780,569,206,459,4,186,1,16,1,51222031437⟩,⟨3459694,652,259,498,1,175,1,2,85,30159987719⟩,⟨4100348,722,307,566,1,179,1,1,82,29283475482⟩]
theorem oew:aVN 8 15 (a6m 8 15) 213 91:=aaa.Biv.jq2 (xs:=oev) Kq
def oex:List aVO:=[⟨1787935,684,253,555,5,186,1,8,1,56293292585⟩,⟨3491958,686,262,523,1,172,1,2,97,33604726106⟩,⟨4278624,729,310,571,1,175,1,1,89,30137426538⟩]
theorem oey:aVN 9 15 (a6m 9 15) 207 91:=aaa.Biv.jq2 (xs:=oex) Kq
def oen:List aVO:=[⟨1918181,676,257,553,5,186,1,4,1,28771575473⟩,⟨3189977,750,281,587,2,174,1,1,50,20633666352⟩,⟨4456900,679,283,531,1,179,1,2,117,42624878188⟩]
theorem oeo:aVN 10 15 (a6m 10 15) 213 91:=aaa.Biv.jq2 (xs:=oen) Kq
theorem ohI{b:ℕ}(hd:15≤3*b)(hb:b≤a6i.limit 15):oaP b 15:=by
 rw[show a6i.limit 15=10 by decide+kernel] at hb
 have hlow:5≤b:=by omega
 interval_cases b
 · exact Or.inr ⟨oii,213,91,oil,oeq,by decide+kernel⟩
 · exact Or.inr ⟨oie,208,90,oih,oes,by decide+kernel⟩
 · exact Or.inr ⟨oii,213,91,oil,oeu,by decide+kernel⟩
 · exact Or.inr ⟨oii,213,91,oil,oew,by decide+kernel⟩
 · exact Or.inr ⟨oia,207,91,oid,oey,by decide+kernel⟩
 · exact Or.inr ⟨oii,213,91,oil,oeo,by decide+kernel⟩
end aaa.aaq
end
section
namespace aaa.adI
open aeP aaq Raw
theorem m8l{b u:ℕ}(hp:possible a6i b u):oaP b u:=by
 obtain⟨lo,_,hd,hb⟩:=hp
 have hi:u≤15:=by
  by_contra! hh
  have he:a6i.limit u=0:=by
   unfold a6i aEl.limit
   rw[List.getElem?_eq_none (by simp;omega)]
   rfl
  omega
 interval_cases u
 · exact ohJ hd hb
 · exact ohK hd hb
 · exact ohL hd hb
 · exact ohM hd hb
 · exact ohN hd hb
 · exact ohO hd hb
 · exact ohP hd hb
 · exact ohD hd hb
 · exact ohE hd hb
 · exact ohF hd hb
 · exact ohG hd hb
 · exact ohH hd hb
 · exact ohI hd hb
end aaa.adI
end
end
end
end
section
set_option backward.isDefEq.respectTransparency false
section
noncomputable section
namespace aaa.aaq
open aeP
def otU:aEl:=⟨1500,27,10,74,[6,3,1]⟩
def otW:List (List aj0):=[ihH 2 0x8202380a15c56304b023de42200486cb7914a600f07807,ihH 1 0x220076b65ced58c00788f04,ihH 1 0x2080a87e25e458c00a58f02,ihH 1 0x2080ceec7ec358c00e78f02,ihH 1 0x2080f631fc1c58c01298f03,ihH 1 0x20811e7c577b58c016b8f03,ihH 1 0x208147f5254758c01ad8f03,ihH 1 0x208172c2a38758c01ef8f04,ihH 1 0x20819f080b3d58c02318f04,ihH 1 0x20831caa857c58c02738f04,ihH 1 0x208369c0ca0358c02b58f05,ihH 1 0x2083bce80f5158c02f78f05,ihH 1 0x20846810387258c03398f05,ihH 1 0x2084c1fb7f0258c037b8f06,ihH 1 0x20851e3cac2f58c03bd8f06,ihH 1 0x20857cedc9ea58c03ff8f06,ihH 1 0x2085de27093358c04418f07,ihH 1 0x208641fed20858c04838f07,ihH 1 0x2086a889d4c358c04c58f07,ihH 1 0x208711db1c8058c05078f08,ihH 1 0x20877e04225958c05498f08,ihH 1 0x2087ed14e11958c058b8f08,ihH 1 0x20885f1be92f58c05cd8f09,ihH 1 0x2088d426749658c060f8f09,ihH 1 0x20894c407a8358c06518f09,ihH 1 0x2089c774c2a858c06938f0a,ihH 1 0x220a45ccf7eb58c06d58f0a,ihH 1 0x208b8bb72a4f58c07178f0a,ihH 1 0x220c17d07dcc58c07598f0b,ihH 1 0x220ca73aae0458c079b8f0b,ihH 1 0x220d39fc6c6758c07dd8f0b,ihH 1 0x220dd01b95ee58c081f8f0c,ihH 1 0x220e699d40e258c08618f0c,ihH 1 0x220f0685c9da58c08a38f0c,ihH 1 0x220fa6d8dffd58c08e58f0d,ihH 1 0x22104a99907a58c09278f0d,ihH 1 0x2210f1ca514f58c09698f0d,ihH 1 0x22119c6d0b5658c09ab8f0e,ihH 1 0x22124a8323a858c09ed8f0e,ihH 1 0x2212fc0d845658c0a2f8f0e,ihH 1 0x2213b10ca48e58c0a718f0f,ihH 1 0x22146980901e58c0ab38f0f,ihH 1 0x22152568ee7c58c0af58f0f,ihH 1 0x2215e4c5093a58c0b378f10,ihH 1 0x2216a793d20b58c0b798f10,ihH 1 0x22176dd3e84f58c0bbb8f10,ihH 1 0x221837839e3658c0bfd8f11,ihH 1 0x221904a0fd7b58c0c3f8f11,ihH 1 0x221aa19394ef58c0c818f11,ihH 1 0x221b7abe711f58c0cc38f12,ihH 1 0x221c575ffc1958c0d058f12,ihH 1 0x221d37755a0258c0d478f12,ihH 1 0x221e1afb767858c0d898f13,ihH 1 0x221f01ef07a258c0dcb8f13,ihH 1 0x221fec4c910358c0e0d8f13,ihH 1 0x2220da10661558c0e4f8f14]
def otV:List (List aj0):=[ihH 1 0x7001,ihH 1 0x7002,ihH 1 0x7002,ihH 1 0x7002,ihH 1 0x7003,ihH 1 0x7003,ihH 1 0x7003,ihH 1 0x7004,ihH 1 0x7004,ihH 1 0x7004,ihH 1 0x7005,ihH 1 0x7005,ihH 1 0x7005,ihH 1 0x7006,ihH 1 0x7006,ihH 1 0x7006,ihH 1 0x7007,ihH 1 0x7007,ihH 1 0x7007,ihH 1 0x7008,ihH 1 0x7008,ihH 1 0x7008,ihH 1 0x7009,ihH 1 0x7009,ihH 1 0x7009,ihH 1 0x700a,ihH 1 0x700a,ihH 1 0x700a,ihH 1 0x2086d8d60db84560759700b,ihH 1 0x208727137a1e456079b700b,ihH 1 0x208776f7fe0645607dd700b,ihH 1 0x2087c8864508456081f700c,ihH 1 0x20881bc08e234560861700c,ihH 1 0x208870a8b1d045608a3700c,ihH 1 0x2088c74027ce45608e5700d,ihH 1 0x20891f880c9f4560927700d,ihH 1 0x2089798126b44560969700d,ihH 1 0x2089d52beb5645609ab700e,ihH 1 0x208a3288833d45609ed700e,ihH 1 0x208a9196cee44560a2f700e,ihH 1 0x208af2566a984560a71700f,ihH 1 0x208b54c6b2424560ab3700f,ihH 1 0x208bb8e6c4f44560af5700f,ihH 1 0x208c1eb5883b4560b377010,ihH 1 0x208c8631ab304560b797010,ihH 1 0x208cef59a95d4560bbb7010,ihH 1 0x208d5a2bcd694560bfd7011]
theorem otX:aWE otU 143 58:=aXD.sound (M:=otW) (N:=otV) Kq
end aaa.aaq
end
section
section BevelChordProof
/-! Pass a chord to a split divisor of degree exactly equal to the gap. -/
noncomputable section
namespace aaa.aap
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module abk.Geometry abk.agR
open aeP Raw aae adI aab aaq
open ProximityPrize.Benchmark abk.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:ahI k}{D:Polynomial k}{S:ajz k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
open abk.a5m abk.a5m.Orbit
variable{B V:Polynomial K}{F:a5j}{w₀:K}
theorem otQ[IsAlgClosed k](ρ:K →+* k)
  (h:Chord fam.r fam.g fam.aaR B V F a w₀)
  (lo:a+1≤B.natDegree)(hi:B.natDegree≤a+890):
  ∃D:Polynomial k,D.natDegree=B.natDegree-a∧Trace ρ fam D (axis ρ F V w₀):=by
 have ht:B.natDegree-a≤(B.map ρ).natDegree:=by
  rw[Polynomial.natDegree_map]
  exact Nat.sub_le ..
 obtain⟨D,hD,he⟩:=a5v ht
 refine⟨D,he,by omega,by omega,?_,?_,?_,?_⟩
 · intro z hz
   exact(h.degree z hz).trans (by omega)
 · intro i
   apply IsCoprime.of_isCoprime_of_dvd_left _ hD
   apply IsCoprime.symm
   refine(Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr ?_
   intro hx
   have hv:(B.map ρ).eval (aSW ρ i)=0:=Polynomial.dvd_iff_isRoot.mp hx
   rw[aSW,Polynomial.eval_map_apply] at hv
   exact(h.agI i) (ρ.injective (hv.trans (map_zero ρ).symm))
 · have ha:=(Polynomial.isCoprime_map ρ).mpr (h.clean w₀ h.anchor)
   rw[h.affine w₀,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C] at ha
   exact IsCoprime.of_isCoprime_of_dvd_left
    (((Polynomial.isCoprime_map ρ).mpr h.slope).mul_right ha) hD
 · intro z hz
   have ht:=(Polynomial.map_dvd_map' ρ).mpr (h.residue z hz)
   rw[h.affine z,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,map_sub ρ,
    Polynomial.map_mul,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C] at ht
   unfold ajz.residue ajz.aH9 axis
   dsimp only
   apply hD.trans
   convert dvd_neg.mpr ht using 1
   rw[map_sub]
   ring
end aaa.aap
end
end BevelChordProof
end
noncomputable section
namespace m70
open ProximityPrize.Benchmark aaa abk.Protocol abk.a5m abk.a5m.Orbit
open aaa.Raw aaa.aaq aaa.adI aaa.aeP
open scoped Classical
local notation "baseK" => AlgebraicClosure K
local notation "extK" => FractionRing (Polynomial baseK)
local notation "embedK" => algebraMap K baseK
local notation "sitesK" => ajD extK embedK
def otO(m:ℕ):Prop:=
 ∃(fam:Family) (D:Polynomial baseK) (S:aab.ajz baseK)
  (R H:ahI baseK),D.natDegree≤ m∧aap.Trace embedK fam D S ∧
  Source embedK fam R extK∧ajh fam 131961 ∧
  aTe fam (sitesK fam) R H∧aVM fam (sitesK fam) R H ∧
  5≤Raw.index H∧Raw.index H≤12∧a4j H.totalDegree (Raw.index H)
private theorem otY{e v:ℕ}(h:possible otU e v):
  aPo e v (otU.agx v) true:=
 of_decide_eq_true (aP7
  (by decide+kernel:aEO otU (fun e v=>decide (aPo e v (otU.agx v) true))=true) h)
private theorem otT{k E:Type} [Field k][Field E]
  [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  [CharP k 2130706433][CharP E 2130706433][Infinite E]
  {ρ:K →+* k}{f:Family}{R H:ahI k}
  (src:Source ρ f R E)(fit:ajh f 131961)
  (apE:Rich f (ajD E ρ f) R H (primary.agx (Raw.index H)))
  (hb:aTK H.totalDegree (Raw.index H)):False:=by
 have fSm:bgO ρ f R E:=⟨src.seed,fit,src.table⟩
 obtain⟨q⟩:=src.table
 rcases hb with ⟨hu7,hb25⟩ | ⟨hu12,hlo8,hhi11⟩
 · have hrich66:Rich f (ajD E ρ f) R H 66000000000000000:=by
    refine⟨apE.toAtom,apE.full,lt_of_not_ge fun hn₀=> ?_⟩
    have htw:aVN H.totalDegree (Raw.index H) (primary.agx (Raw.index H)) 145 61:=by
     rw[hu7,hb25];exact Biv.fXo
    obtain⟨F,hF,hbF,huF⟩:=htw.seed src apE fit
    have hnF:=right_ne_zero_of_mul hF.ne
    have hx:(H*F).totalDegree≤145+H.totalDegree:=by
     rw[MvPolynomial.totalDegree_mul_of_isDomain apE.prime.ne_zero hnF,add_comm]
     exact Nat.add_le_add_right hbF _
    have hy:Raw.index (H*F)≤61+Raw.index H:=by
     rw[aGc apE.prime.ne_zero hnF,add_comm]
     exact Nat.add_le_add_right huF _
    have h':Rich f (ajD E ρ f) (H*F) H (primary.agx (Raw.index H)):=
     ⟨⟨apE.prime,dvd_mul_right ..,apE.positive⟩,apE.full,apE.aaS⟩
    have hre:fZi.r≤H.totalDegree:=by rw[hb25];decide
    have hte:fZi.t≤Raw.index H:=by rw[hu7];decide
    have hah:aPe H.totalDegree (Raw.index H) (primary.agx (Raw.index H)) fZi.z:=by
     rw[hu7,hb25];decide+kernel
    have hbd:66000000000000000+251+fZi.agx 61<target:=by decide+kernel
    obtain⟨G,hG⟩:=hF.aXB (W:=fZi) q.toSetup h'.divides hy
     (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hn₀ 251) _) hbd)
    obtain⟨hg,hk⟩:=hG.focus q hF fZg.valid (h'.aK5 q.toSetup hre hte hah.sound)
    by_cases hgr0:aPo G.totalDegree (Raw.index G) (fZi.agx (Raw.index G)) true
    · exact hg.aPM q hF (aPt hgr0)
    have hposG:=hg.possible hF hk
    have hsmall:=fZk hposG
    have hG_info:(Raw.index G=3∧10≤G.totalDegree∧G.totalDegree≤14) ∨
      (Raw.index G=4∧5≤G.totalDegree∧G.totalDegree≤10) ∨
      (Raw.index G=5∧2≤G.totalDegree∧G.totalDegree≤5 ∧
       aPo G.totalDegree 5 35487508103831250 true):=by
     rcases hsmall with hgr | ⟨hv4,he14⟩ | h5
     · exact(hgr0 hgr).elim
     · have hv3:=hg.full.low
       have hpos_lim:=hposG.2.2.2
       have hpos_lo:=hposG.2.2.1
       generalize G.totalDegree=e at hgr0 hv4 he14 hpos_lim hpos_lo ⊢
       generalize Raw.index G=v at hgr0 hv4 hv3 hpos_lim hpos_lo ⊢
       interval_cases v
       · have:1≤e:=by omega
         by_contra! hc
         have:e≤9:=by omega
         interval_cases e<;>exact hgr0 Kq
       · have hlim4:fZi.limit 4=10:=by decide+kernel
         rw[hlim4] at hpos_lim
         have:2≤e:=by omega
         by_contra! hc
         have:e≤4:=by omega
         interval_cases e<;>exact hgr0 Kq
     · exact Or.inr (Or.inr h5)
    have hG_card:(akt f (ajD E ρ f) G).card≤51309319695991200:=by
     rcases hG_info with ⟨hv,_,he⟩ | ⟨hv,_,he⟩ | ⟨hv,_,_,hgr5⟩
     · have h1:=bgO.bmi ⟨hF,fit,src.table⟩ hg (by omega) (by omega)
       rw[hv] at h1;exact h1.trans Kq
     · have h1:=bgO.bmi ⟨hF,fit,src.table⟩ hg (by omega) (by omega)
       rw[hv] at h1;exact h1.trans Kq
     · have h1:=hg.graph q hF (aPt (by rwa[hv])) (fun _=>rfl)
       exact h1.trans Kq
    have hd1:otU.r≤H.totalDegree+G.totalDegree:=by
     rcases hG_info with ⟨_,hl,_⟩ | ⟨_,hl,_⟩ | ⟨_,hl,_,_⟩<;>rw[hb25]<;>change 27≤_<;>omega
    have hd2:otU.t≤Raw.index H+Raw.index G:=by
     rcases hG_info with ⟨hv,_,_⟩ | ⟨hv,_,_⟩ | ⟨hv,_,_,_⟩<;>rw[hu7,hv]<;>decide
    have hf1:aPe H.totalDegree (Raw.index H) (primary.agx (Raw.index H)) otU.z:=by
     rw[hu7,hb25];decide+kernel
    have hf2:aPe G.totalDegree (Raw.index G) (fZi.agx (Raw.index G)) otU.z:=by
     rcases hG_info with ⟨hv,hl,hr⟩ | ⟨hv,hl,hr⟩ | ⟨hv,hl,hr,_⟩ <;>
      (rw[hv];generalize G.totalDegree=e at hl hr ⊢;interval_cases e<;>decide+kernel)
    have hp:asc f (ajD E ρ f) (H*F) (H*G) otU:=
     hG.aK5 q.toSetup h' hg hd1 hd2 hf1.sound hf2.sound
    have hu':Raw.index (H*F)≤61-Raw.index G+Raw.index (H*G):=by
     rw[aGc apE.prime.ne_zero hg.prime.ne_zero]
     have:Raw.index G≤5:=by rcases hG_info with ⟨hv,_,_⟩|⟨hv,_,_⟩|⟨hv,_,_,_⟩<;>omega
     omega
    have hc:(akt f (ajD E ρ f) (H*G)).card+251+otU.agx (61-Raw.index G)<target:=by
     rw[akt,aPy]
     have hsum:=(Finset.card_union_le (akt f (ajD E ρ f) H) (akt f (ajD E ρ f) G)).trans
      (Nat.add_le_add hn₀ hG_card)
     unfold akt at hsum
     have hpr:otU.agx (61-Raw.index G)≤87000000000000000:=by
      rcases hG_info with ⟨hv,_,_⟩|⟨hv,_,_⟩|⟨hv,_,_,_⟩<;>rw[hv]<;>decide+kernel
     unfold target;omega
    obtain⟨Q,hQ⟩:=hF.aXB (W:=otU) q.toSetup hG.joint hu' hc
    obtain⟨hq,hq'⟩:=hQ.aWG q hF otX (by decide) (by decide)
     (by
      rw[aSH,if_neg (by decide:¬143=0),
        MvPolynomial.totalDegree_mul_of_isDomain apE.prime.ne_zero hg.prime.ne_zero]
      have:2≤G.totalDegree:=by rcases hG_info with ⟨_,hl,_⟩|⟨_,hl,_⟩|⟨_,hl,_,_⟩<;>omega
      omega)
     (by
      rw[aSI,if_neg (by decide:¬58=0),aGc apE.prime.ne_zero hg.prime.ne_zero]
      have:3≤Raw.index G:=hg.full.low
      omega)
     hp
    exact hq.aPM q hF (aPt (otY (hq.possible hF hq')))
   exact fSm.aTm hrich66 (by rw[hu7,hb25];exact Biv.j38) le_rfl fit
 · have hrich145:Rich f (ajD E ρ f) R H 145000000000000000:=by
    refine⟨apE.toAtom,apE.full,lt_of_not_ge fun hn₀=> ?_⟩
    have htw:aVN H.totalDegree (Raw.index H) (primary.agx (Raw.index H)) 151 63:=by
     rw[hu12]
     generalize H.totalDegree=b at hlo8 hhi11 ⊢
     interval_cases b
     · exact Biv.fXm
     · exact Biv.fXn
     · exact Biv.fXi
     · exact Biv.fXj
    obtain⟨F,hF,_,huF⟩:=htw.seed src apE fit
    have hnF:=right_ne_zero_of_mul hF.ne
    have hy:Raw.index (H*F)≤63+Raw.index H:=by
     rw[aGc apE.prime.ne_zero hnF,add_comm]
     exact Nat.add_le_add_right huF _
    have h':Rich f (ajD E ρ f) (H*F) H (primary.agx (Raw.index H)):=
     ⟨⟨apE.prime,dvd_mul_right ..,apE.positive⟩,apE.full,apE.aaS⟩
    have hre:fZh.r≤H.totalDegree:=by change 8≤_;omega
    have hte:fZh.t≤Raw.index H:=by rw[hu12];decide
    have hah:aPe H.totalDegree (Raw.index H) (primary.agx (Raw.index H)) fZh.z:=by
     rw[hu12];generalize H.totalDegree=b at hlo8 hhi11 ⊢;interval_cases b<;>decide+kernel
    have hbd:145000000000000000+251+fZh.agx 63<target:=by decide+kernel
    obtain⟨G,hG⟩:=hF.aXB (W:=fZh) q.toSetup h'.divides hy
     (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hn₀ 251) _) hbd)
    obtain⟨hg,hk⟩:=hG.focus q hF fZf.valid (h'.aK5 q.toSetup hre hte hah.sound)
    exact hg.aPM q hF (aPt (fZj (hg.possible hF hk)))
   have hcert:aTf 131961 H.totalDegree (Raw.index H) 145000000000000000:=by
    rw[hu12]
    generalize H.totalDegree=b at hlo8 hhi11 ⊢
    interval_cases b
    · exact Biv.j36
    · exact Biv.j37
    · exact Biv.j34
    · exact Biv.j35
   exact fSm.aTm hrich145 hcert le_rfl fit
theorem otR{m:ℕ}(hm₀:m≤890)(move:a5Z embedK extK)
  (inside:¬ otO m):
  jYK.jYJ 264940000000000000 1 m:=by
 intro r g t B V F a w h hn hm lo hi
 have hd:131071+B.natDegree-a≤131961:=by omega
 let fam:Family:=⟨r,g,t,by rw[←hn];decide,hm,fun {_} hz=>
  (h.degree _ hz).trans (hd.trans (by decide)),h.inj⟩
 let k:=AlgebraicClosure K
 let ρ:=algebraMap K k
 let E:=FractionRing (Polynomial k)
 let _:CharP k 2130706433:=charP_of_injective_ringHom ρ.injective 2130706433
 let _:CharP E 2130706433:=
  charP_of_injective_ringHom (afd E (F:=k)).injective 2130706433
 let _:Infinite E:=Infinite.of_injective (algebraMap (Polynomial k) E)
  (IsFractionRing.injective ..)
 obtain⟨D,hD,τ⟩:=aap.otQ (fam:=fam) ρ h lo (by omega)
 have hs:ajh fam 131961:=fun z hz=>(h.degree z hz).trans hd
 obtain⟨R,src,hit⟩:=a6e (E:=E) ρ fam hs hn.symm τ move
 let f:=fam
 have fit:=hs
 have τ':=τ
 have fSm:bgO ρ f R E:=⟨src.seed,fit,src.table⟩
 obtain⟨q⟩:=src.table
 obtain⟨H,apE,cap,high,pick⟩:=src.seed.a6p q hit
 rcases aVF cap high with hg|hg|hg|hg
 · have hlo:5≤Raw.index H:=by
    by_cases h5:5≤Raw.index H
    · exact h5
    exfalso
    have hdegH:H.totalDegree≤17:=by unfold aVE at hg;omega
    have h5':=bgO.bmg src fit apE pick (fun {S₀ Q} hS₀ hQ h5Q h12Q hlimQ=>by
     have safeQ:=of_decide_eq_true (aP7 a6d (hQ.possible (W:=aSA) hS₀ hlimQ))
     have hQR:aPg f (ajD E ρ f) R 1 Q primary:=
      (show aPg f (ajD E ρ f) S₀ 1 Q primary from
       ⟨hQ.toAtom,by simpa using hQ.divides,by rw[aPT];exact hQ.aaS⟩).a4F
       src.seed (one_dvd _) q.toSetup hQ safeQ
     exact hQ.aaS.not_ge (pick.1 Q hQR.toAtom ⟨h12Q,hlimQ⟩ (by unfold priority;omega))) hg
    omega
   have hh:aTe f (ajD E ρ f) R H:=⟨apE,cap,fun h=>False.elim (by omega)⟩
   exact inside ⟨f,D,_,R,H,by omega,τ',src,fit,hh,pick,hlo,high,a4i hg hlo⟩
 · exact apE.aPM q src.seed (aPt hg)
 · exact fSm.aTm apE hg le_rfl fit
 · exact otT src fit apE hg
def otP:Prop:=
 ∀{f:Family} {D:Polynomial baseK} {S:aab.ajz baseK} {R G:ahI baseK},
  aap.Trace embedK f D S→ bgO embedK f R extK→aTz f (sitesK f) R G→False
abbrev Transfer:=a5Z embedK extK
def m72(m:ℕ):Prop:=
 ∀{f:Family} {D:Polynomial baseK} {S:aab.ajz baseK} {R G:ahI baseK},
  D.natDegree≤ m→aap.Trace embedK f D S→ bgO embedK f R extK →
   aTz f (sitesK f) R G→False
theorem otS{m:ℕ}(hm₀:m≤890)(move:Transfer)(close:m72 m):
  jYK.jYJ 264940000000000000 1 m:=by
 apply otR hm₀ move
 rintro ⟨f,D,S,R,H,hd,τ,src,fit,first,pick,lo,hi,hg⟩
 let _:CharP baseK 2130706433:=charP_of_injective_ringHom (algebraMap K baseK).injective 2130706433
 let _:CharP extK 2130706433:=
  charP_of_injective_ringHom (afd extK (F:=baseK)).injective 2130706433
 let _:Infinite extK:=Infinite.of_injective (algebraMap (Polynomial baseK) extK)
  (IsFractionRing.injective ..)
 obtain⟨G,hh⟩:=gjz src fit τ first pick hg
 have g:bgO embedK f R extK:=⟨src.seed,fit,src.table⟩
 exact close hd τ g hh
theorem lower(move:Transfer)(close:otP):
  jYK.jYJ 264940000000000000 1 890:=
 otS le_rfl move (fun _ τ g hh=>close τ g hh)
end m70
end
end
section
section
section
noncomputable section
namespace m70
open ProximityPrize.Benchmark aaa abk.Protocol abk.a5m abk.a5m.Orbit
open aaa.Raw aaa.aaq aaa.adI aaa.aeP
open scoped Classical
local notation "baseK" => AlgebraicClosure K
local notation "extK" => FractionRing (Polynomial baseK)
local notation "embedK" => algebraMap K baseK
local notation "sitesK" => ajD extK embedK
open aaa.aap aaa.adH
/-- Heights up to this bound are excluded by a separate interpolation
calculation for the given total degree and index. -/
def ahw(_b _u:ℕ):ℕ:=560
def osn(b u h:ℕ):Prop:=
 560<h∧ahw b u<h ∧
  ((u=5∧b=15)∨(u=6∧2≤b∧b≤17)∨(u=7∧9≤b∧b≤17))
def oA9(b u h:ℕ):Prop:=
 n4I b u h∨ ∃U,0<U∧U≤890∧h≤U∧otr U b u h
theorem khH{b u h:ℕ}(hm:h≤890)(hc:n0S b u):
  oA9 b u h∨osn b u h:=by
 rcases hc with ⟨rfl,rfl⟩ | ⟨rfl,hl,hr⟩ | ⟨rfl,hl,hr⟩
 · by_cases hh:h≤560
   · exact Or.inl (.inl (opK.apply Dp hh))
   · exact Or.inr ⟨by omega,by change 560<h;omega,by decide+kernel⟩
 · interval_cases b
   · by_cases hh:h≤560
     · exact Or.inl (.inr ⟨560,by decide,by decide,hh,opO.apply Dp hh⟩)
     · exact Or.inr ⟨by omega,by change 560<h;omega,by decide+kernel⟩
   · by_cases hh:h≤560
     · exact Or.inl (.inr ⟨560,by decide,by decide,hh,opP.apply Dp hh⟩)
     · exact Or.inr ⟨by omega,by change 560<h;omega,by decide+kernel⟩
   · by_cases hh:h≤560
     · exact Or.inl (.inr ⟨560,by decide,by decide,hh,opQ.apply Dp hh⟩)
     · exact Or.inr ⟨by omega,by change 560<h;omega,by decide+kernel⟩
   · by_cases hh:h≤560
     · exact Or.inl (.inr ⟨560,by decide,by decide,hh,opR.apply Dp hh⟩)
     · exact Or.inr ⟨by omega,by change 560<h;omega,by decide+kernel⟩
   · by_cases hh:h≤560
     · exact Or.inl (.inr ⟨560,by decide,by decide,hh,opS.apply Dp hh⟩)
     · exact Or.inr ⟨by omega,by change 560<h;omega,by decide+kernel⟩
   · by_cases hh:h≤560
     · exact Or.inl (.inr ⟨560,by decide,by decide,hh,opT.apply Dp hh⟩)
     · exact Or.inr ⟨by omega,by change 560<h;omega,by decide+kernel⟩
   · by_cases hh:h≤560
     · exact Or.inl (.inr ⟨560,by decide,by decide,hh,opU.apply Dp hh⟩)
     · exact Or.inr ⟨by omega,by change 560<h;omega,by decide+kernel⟩
   · by_cases hh:h≤560
     · exact Or.inl (.inr ⟨560,by decide,by decide,hh,opV.apply Dp hh⟩)
     · exact Or.inr ⟨by omega,by change 560<h;omega,by decide+kernel⟩
   · by_cases hh:h≤560
     · exact Or.inl (.inr ⟨560,by decide,by decide,hh,opL.apply Dp hh⟩)
     · exact Or.inr ⟨by omega,by change 560<h;omega,by decide+kernel⟩
   · by_cases hh:h≤560
     · exact Or.inl (.inr ⟨560,by decide,by decide,hh,opM.apply Dp hh⟩)
     · exact Or.inr ⟨by omega,by change 560<h;omega,by decide+kernel⟩
   · by_cases hh:h≤560
     · exact Or.inl (.inr ⟨560,by decide,by decide,hh,opN.apply Dp hh⟩)
     · exact Or.inr ⟨by omega,by change 560<h;omega,by decide+kernel⟩
   · by_cases hh:h≤560
     · exact Or.inl (.inr ⟨560,by decide,by decide,hh,or4.apply Dp hh⟩)
     · exact Or.inr ⟨by omega,by change 560<h;omega,by decide+kernel⟩
   · by_cases hh:h≤560
     · exact Or.inl (.inr ⟨560,by decide,by decide,hh,or5.apply Dp hh⟩)
     · exact Or.inr ⟨by omega,by change 560<h;omega,by decide+kernel⟩
   · by_cases hh:h≤560
     · exact Or.inl (.inr ⟨560,by decide,by decide,hh,or6.apply Dp hh⟩)
     · exact Or.inr ⟨by omega,by change 560<h;omega,by decide+kernel⟩
   · by_cases hh:h≤560
     · exact Or.inl (.inr ⟨560,by decide,by decide,hh,or7.apply Dp hh⟩)
     · exact Or.inr ⟨by omega,by change 560<h;omega,by decide+kernel⟩
   · by_cases hh:h≤560
     · exact Or.inl (.inr ⟨560,by decide,by decide,hh,or8.apply Dp hh⟩)
     · exact Or.inr ⟨by omega,by change 560<h;omega,by decide+kernel⟩
 · interval_cases b
   · by_cases hh:h≤560
     · exact Or.inl (.inr ⟨560,by decide,by decide,hh,osh.apply Dp hh⟩)
     · exact Or.inr ⟨by omega,by change 560<h;omega,by decide+kernel⟩
   · by_cases hh:h≤560
     · exact Or.inl (.inr ⟨560,by decide,by decide,hh,or9.apply Dp hh⟩)
     · exact Or.inr ⟨by omega,by change 560<h;omega,by decide+kernel⟩
   · by_cases hh:h≤560
     · exact Or.inl (.inr ⟨560,by decide,by decide,hh,osa.apply Dp hh⟩)
     · exact Or.inr ⟨by omega,by change 560<h;omega,by decide+kernel⟩
   · by_cases hh:h≤560
     · exact Or.inl (.inr ⟨560,by decide,by decide,hh,osb.apply Dp hh⟩)
     · exact Or.inr ⟨by omega,by change 560<h;omega,by decide+kernel⟩
   · by_cases hh:h≤560
     · exact Or.inl (.inr ⟨560,by decide,by decide,hh,osc.apply Dp hh⟩)
     · exact Or.inr ⟨by omega,by change 560<h;omega,by decide+kernel⟩
   · by_cases hh:h≤560
     · exact Or.inl (.inr ⟨560,by decide,by decide,hh,osd.apply Dp hh⟩)
     · exact Or.inr ⟨by omega,by change 560<h;omega,by decide+kernel⟩
   · by_cases hh:h≤560
     · exact Or.inl (.inr ⟨560,by decide,by decide,hh,ose.apply Dp hh⟩)
     · exact Or.inr ⟨by omega,by change 560<h;omega,by decide+kernel⟩
   · by_cases hh:h≤560
     · exact Or.inl (.inr ⟨560,by decide,by decide,hh,osf.apply Dp hh⟩)
     · exact Or.inr ⟨by omega,by change 560<h;omega,by decide+kernel⟩
   · by_cases hh:h≤560
     · exact Or.inl (.inl (osg.apply Dp hh))
     · exact Or.inr ⟨by omega,by change 560<h;omega,by decide+kernel⟩
   · exact Or.inl (.inl (fun L g hd hL hg=>oDC h L g hm hd hL hg))
def oBb:Prop:=
 ∀{f:Family} {D:Polynomial baseK} {S:aab.ajz baseK} {R H:ahI baseK},
  aap.Trace embedK f D S→ bgO embedK f R extK→aTz f (sitesK f) R H →
   osn H.totalDegree (Raw.index H) D.natDegree→False
theorem oDA{f:Family}{D:Polynomial baseK}{S:aab.ajz baseK}
  {R H:ahI baseK}(τ:aap.Trace embedK f D S)(g:bgO embedK f R extK)
  (hh:aTz f (sitesK f) R H):
  osn H.totalDegree (Raw.index H) D.natDegree:=by
 let _:CharP baseK 2130706433:=charP_of_injective_ringHom (algebraMap K baseK).injective 2130706433
 let _:CharP extK 2130706433:=
  charP_of_injective_ringHom (afd extK (F:=baseK)).injective 2130706433
 let _:Infinite extK:=Infinite.of_injective (algebraMap (Polynomial baseK) extK)
  (IsFractionRing.injective ..)
 have hu:=(aap.aay hh.band).2.2.2.1
 by_cases hex:H.totalDegree=8∧Raw.index H=7
 · exact(τ.hVL g hh hex.1 hex.2).elim
 rcases n0U hh.band hex with hp | hp
 · exact(τ.oC0 g hh hu (fun L g hd hL hg=>hp _ L g τ.short hd hL hg)).elim
 rcases khH τ.short hp with hr | hr
 · rcases hr with hr | ⟨U,hU,hlim,ht,hp⟩
   · exact(τ.oC0 g hh hu hr).elim
   let _:NeZero U:=⟨hU.ne'⟩
   exact(τ.oty hlim ht g hh hu hp).elim
 exact hr
theorem finish(close:oBb):otP:=by
 intro f D S R H τ g hh
 exact close τ g hh (oDA τ g hh)
theorem m8s:m72 560:=by
 intro f D S R H hd τ g hh
 exact(oDA τ g hh).1.not_ge hd
end m70
end
end
section
/- Finish the short-height certificates before opening the two region
branches, limiting the number of simultaneous interpolation checks. -/
noncomputable section
namespace aaa.aap
open Finset aab adH
open scoped Classical
variable{a b c d e h i j k l m n p q r s t u v w x y z Q:ℕ}{xs:List Node}
/-- The sample bound needs the actual width of the selected form only. -/
structure oBa(b u Q a w l e c:ℕ):Prop extends Basics b u a w l e where
 abd:∀q,start u≤q→ q≤Q→ ∃r:ℕ→ℕ,
  (∑t∈range (w+1),increment a w b u q t*r t)≤c ∧
   ∀t≤w,Mixed b u a w l e q t (r t)
theorem oDD(h:aa1 b u a w l e i x xs=true)
  (hQ:Q≤u)(hs:∀q,start u≤q→ q≤Q→fRG (count a w b u q) w u q 0 i x xs≤c):
  oBa b u Q a w l e c:=by
 obtain⟨ha,hc⟩:=aa2 h
 refine⟨ha,fun q hq hk=>⟨bdr u q i x xs,?_,fun t ht=>aat ha.positive (hk.trans hQ) ht hc⟩⟩
 have hp:0<q:=by unfold start at hq;split at hq<;>omega
 have hv:=hs q hq hk
 rw[fRH _ hp (Nat.zero_le _),←range_eq_Ico] at hv
 rw[a5h ha.aaS ha.residual,total,adI.loop_eq]
 exact hv
theorem oDB(hp:aa1 b u a w l e i x xs=true)(hb:b≤a)(hu:u≤w)
  (hs:2≤ start u)(hd:u≤3*b)
  (hQ:Q≤u)(hc:∀q,start u≤q→ q≤Q→hWL a w b u q i x c xs=true):
  oBa b u Q a w l e c:=by
 have hp':=hp
 simp only[aa1,Bool.and_eq_true,decide_eq_true_eq] at hp'
 obtain⟨⟨_,_,_,_,_,ha,ht⟩,_⟩:=hp'
 refine oDD hp hQ ?_
 intro q hq hk
 refine hWK ha ht hb hu (by omega) (hk.trans hQ) ?_ (hc q hq hk)
 rcases (show q%3=0∨q%3=1∨q%3=2 by omega) with h|h|h
 · exact⟨0,q/3,by omega⟩
 · exact⟨2,q/3-1,by omega⟩
 exact⟨1,q/3,by omega⟩
/-- Cover the half-open altitude interval from i through j - 1, for widths at most Q. -/
def oso(b u Q i j:ℕ):=
 ∃a w l d c,oBa b u Q a w l d c ∧
  adH.Coverage b u a w w w u u l d c i j 0 u
end aaa.aap
end
noncomputable section
namespace aaa.aap
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module abk.Geometry abk.agR
open aeP Raw aae adI aab aaq
open ProximityPrize.Benchmark abk.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:ahI k}{D:Polynomial k}{S:ajz k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => ajD E ρ fam
open bgm adH
theorem Trace.osO{Q:ℕ}(τ:Trace ρ fam D S)(g:bgO ρ fam R E)
  (hh:aTz fam jets R H)(hu:Raw.index H≤12)
  (hp:oso H.totalDegree (Raw.index H) Q i j)
  (hw:aab.width (toE H)≤Q)
  (hi:i≤altitude (131071+D.natDegree) H)
  (hj:altitude (131071+D.natDegree) H<j):False:=by
 let d:=131071+D.natDegree
 have⟨hlo,hhi⟩:=aTr H
 obtain⟨a,w,l,d₀,c,p,hfund⟩:=hp
 obtain⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩:=
  hfund D.natDegree (altitude d H) (aTw H-H.totalDegree) τ.short
   (aFu d hh.prime.ne_zero) hi hj (Nat.zero_le _) (by omega)
 rw[Nat.add_sub_of_le hlo] at hS hS'
 obtain⟨r,hr,hs⟩:=p.abd _ (a5D hh hu) hw
 obtain⟨L,hL',hAL,φ,hφ,hf⟩:=field hh.full.prime
 choose μ hμ using fun i=>aIG hh.toAtom (aSW ρ i) (word ρ fam i)
 obtain⟨n,hn,y,hy,hroof,h₀⟩:=adH.bh8 hh.toAtom τ.positive
  (adH.bh5 H).1 le_rfl (adH.bh5 H).2 le_rfl hS hS'
  (bdr:=r) (π:=S.swap l) (fun P hv=>adH.bic S P hv) hμ IRSProfile.card_index hφ hF hr
 obtain⟨table⟩:=g.table
 exact bh9 hh.full table hh.aaS hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
  ρ h₀ hroof p.toBasics (hs n hn) τ.short he
  (fun z hz i j h₁ h₂=>τ.a5E hh hu hμ hφ hallow hy hz h₁ h₂)
end aaa.aap
end
end
end
namespace aaa.adH
open aap
private def oC1:List Node:=hWO 51 0 8 18 64 1 8613425 0x261adcc961ab324ec5cc3a614cd5b38668e93b31c073991bc0002242bcc861c73069d700689ae65ff9acc4b2c198c5c7337935f31d6b5cc7204731b8e8cc2b000ccfd396666407313b2d99134580176fccc594bb3045400043662654000cc2daf59875e7334632f310477cc18990cc5f093316e9ccc583e3315338cc5158331376ccc4a593311b3ccc4340330feaccc3c12330e1cccc34ce330c498cc2d78330a71ccc26123308964cc1e9c3300fe0cc00003300000cc00003300000cc00003300000ccb011332bc60ccac6d32 (hWO 50 32444 10 19 40 9690 12169387 0x770968cfb4b1c65d951a32ec1d91975c4e8cbabb4465d48ce32e995519746c58cba03dc65ce71e32e65371972aef8cb915c465c679a32e20dd19709618cf7d9f465bbd9e32dc535196d4c08cb62dfc65ad5ce32d477b19690748cb3db6465991ce32c96ab1962fd08cb08d24657c20a32b98311929a78405060d99a000000030b904d9fc9f3347d470ce1ec7434 ([]))
private theorem oBd:oBa 15 5 5 153000 73448 1192527 2398 5893077159689102287357:=by
 have hp:aa1 15 5 153000 73448 1192527 2398 0 8612989 oC1=true:=by decide+kernel
 refine oDB hp Dp Dp Dp Dp Dp ?_
 intro q hq ht
 change 5≤q at hq
 interval_cases q<;>decide+kernel
private theorem oBD:Coverage 15 5 153000 73448 73448 73448 5 5 1192527 2398 5893077159689102287357 2104000 2923226 0 5:=
 agreeS (xs:=hWN 152985 2398 65 0 0 10 0x248d668526eac165659164d6cc6435b4bd607c43b0e02a02c8899795029acc5fcc1c0516d810daacb5913e072684389daade1102d99a2ba207968713241840d2f7a4a4d1d42d8ff2525a87d6b71252ef0f2ba270466736f67fe147e4f40e9b4e088ea55e44c8c6051e9a1029590a0c73beb1ef5e485538252b20b04a) Kq
private theorem oBE:Coverage 15 5 153000 73448 73448 73448 5 5 1192527 2398 5893077159689102287357 2923226 3565521 0 5:=
 agreeS (xs:=hWN 152985 2398 65 0 0 5 0x53d130249830eca8c0db667d0a56db261b5e71c3500f6adb053e2bb2f3ff78178e18ec9c3fe62967c54843bab9a44d7c2f64aacff564bb13ccac89ae1063) Kq
theorem oDE:oso 15 5 5 2104000 3565521:=
 ⟨_,_,_,_,_,oBd,(oBD.join oBE)⟩
private def oDa:List Node:=hWO 1 0 9 19 64 1 8264953 0x63000c2ecff8c1b57f84d1f8c97347f2ebf017f897ba7932626265bbe2df8ba25df825024649344193b6413f86c5112e481c6cab1b5df8af287f8ac64ff8a965df842dd2c9639c12fa29d1f87f591931f6f4649a9f5f8961a9f81d7206474093948bdd7f8512dd2e34ea6c97fd8df87918df82ea88ca2d3a2c92bfe2c92ab92c9296b2c92813ec926b38c92549cc923d70c9225b0c920d62c91f484c91db1ac91c128c91a6b0c918d9aca17020c915432c9137d6c911b0ec90fde2c90e05ac9086d2c900000c900000c900000c900000c900000c92bc32c92b0e0c8 (hWO 100 81220 11 20 41 18692 18547993 0xf3b5b8b3e6fbb163ced462cf9be9458f3b458b3e6f8b163c899e2cf7b59c58ef6fc8b3de069163bc00a2cf745ac58ee7ec8b3dbffb163b79f62cf6ae3458ed3638b3d9367163b18da2cf5da7458eb6698b3d53e7163a8d0e2cf4a65c58e88718b1cfbf71679acf62c72e99c59e46598b1c66dd16785baa2c6fe9bc59652303f4a180065800000001e27a9314fb3632a4f55232c4ef3c33275e2195 ([]))
private theorem oBm:oBa 2 6 6 153000 60624 496520 2014 4672790500802155844208:=by
 have hp:aa1 2 6 153000 60624 496520 2014 0 8264517 oDa=true:=by decide+kernel
 refine oDB hp Dp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private theorem oB0:Coverage 2 6 153000 60624 60624 60624 6 6 496520 2014 4672790500802155844208 1391000 1426209 0 6:=
 agreeS (xs:=hWN 152998 2014 64 0 0 4 0x8f986419826c3b94000570c823cce065572c41b2800158e768ece15775b2ef9ae00055672e3abe7674db2af15c001549b1) Kq
theorem oDN:oso 2 6 6 1391000 1426209:=
 ⟨_,_,_,_,_,oBm,oB0⟩
private def oDb:List Node:=hWO 1 0 10 19 64 1 6978974 0x6ad2984f52e4c26a8fe8d37f3ba9fe954284e9dd7b505413c6ad03e909e771284ca4318d348b6da9cbcc509bcaf74f944349ab9040a13c5a9309002f60030ef0c27826de134c3ce69b91a24feed8d4272696da824b96355a25d84ec0b64264525469890b4d4d348284d84e827c7f788d49ac0f09c9f0684ce4789a86fb34d4368806a1a948350cef09a8640bcd330ba06a17913350b5ef1a8578c8d42a0186a13ff634c99351a848b70d4225ac6a1025d35078b81a837c4cd319ccc6a0bc3d35054d91a825b38d4107326a06f9e34c2e371a8121c8d40688e6a0142d35000001a85a868d2 (hWO 105 87971 11 21 42 19155 18399119 0x8019ec957ffe0c947ffdfc947ee004947ec664947eb85c947ea954947e993c947e8804947e7584947e619c947e4c2c947e3514947e1c04947e00f4947de384947dc37c947da08c947d7a54947d5064947d2254947cef84947cb73c947c78c4947c3334947be55c947b8dec947b2b54947abb84947a3c349479aa5c947902549436e89a162bdcc1ac0000000020de91422b7221ab159150d50af7486d2b1619ab2ac949aa ([]))
private theorem oBn:oBa 3 6 6 153000 63851 729035 2280 5388190753335983057314:=by
 have hp:aa1 3 6 153000 63851 729035 2280 0 6978538 oDb=true:=by decide+kernel
 refine oDB hp Dp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private theorem oB1:Coverage 3 6 153000 63851 63851 63851 6 6 729035 2280 5388190753335983057314 1570000 1604485 0 6:=
 agreeS (xs:=hWN 152997 2280 64 0 0 3 0x29d24edfed17c710000187b84a695964f939240b500060cb86989b2b3d67dd561000180612) Kq
theorem oDO:oso 3 6 6 1570000 1604485:=
 ⟨_,_,_,_,_,oBn,oB1⟩
private def oDc:List Node:=hWO 109 0 9 19 64 1 5912060 0xe0cebb4e0949b5dfe3bb5592fa6d858c4dade559b5b0e9f472c8a801dc18db4db75bb52badc00aea4b48d8ae5b4815d0da565986ed6363b5d42afb4d2ba9b5d0b39b552b646d7b5c8dacbf25b5a0dcd472848801c5a6fb4c27fdb5265ec00982bf48b9be3b46d680db47a446daf587b5a8959b441bde6e403706d3eed86d3ddae6e3c2646d3aa8a6d391846d37b446e35b9e6d33ece6d320a86d3049a6e2e01a6d2bdcc6d29a146d277c06e24e406d226526d1ff4c6e1d2466d1a6726d1796a6d14cb26e11bee6d0ebe46d0bb0c6d05b046e000006d000006d2e9fe6c (hWO 109 93030 11 21 40 20735 19361765 0x82f624b182f614b182da3cb082f5fcb182f5ecb182da0cb082f5ccb182f5bcb182d9d4b082f594b182f57cb182d994b082f544b182af04b0818facb1817accb1814894b0814b44b181301cb180f6e4b080f17cb180cd44b18089c4b0807874b1802b64b0800edcb17fcffcb17f6ddcb07f3844b17edc0cb17e5724b07df78cb1391a12222d9851b500000000222081482d4279b4168d68da0b53986e ([]))
private theorem oBo:oBa 4 6 6 153000 65482 516137 1801 5868812500143388542136:=by
 have hp:aa1 4 6 153000 65482 516137 1801 0 5911624 oDc=true:=by decide+kernel
 refine oDB hp Dp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private theorem oB2:Coverage 4 6 153000 65482 65482 65482 6 6 516137 1801 5868812500143388542136 1650000 1696613 0 6:=
 agreeS (xs:=hWN 152996 1801 64 0 0 10 0xb4da57a077c610d5830678d92d256c5ddb7a8ff6e0c19ce97b451462a8665402f82c66e726d03fb13bf8e64ba20b19a61cb3cedaf2404064948286649bece52d7a462cae28e0a1980a6b35a57422332090082465bb76cc86fd7f0d64a07609195da6b2e92f266db20d0f8226531bacad75eabafbb72f208993cdf) Kq
private theorem oB3:Coverage 4 6 153000 65482 65482 65482 6 6 516137 1801 5868812500143388542136 1696613 1782761 0 6:=
 agreeS (xs:=hWN 152996 1801 64 0 0 10 0xb85aaff0d1840ad80006ccfa2ddaceb3ffc05d57c001ac298b7131801079d16978406a383edb2d8d31495efe0e101a78a2b6839d099d9c98a783c698cd6d8ed216ccaee566a0f1a4d51b5f1e0856d0a984783868ddb2d6b3dff27d25e16e0e1a2295b566d55342b50dcf8346836f6d484f907d2a0d86e0d19f891) Kq
theorem oDP:oso 4 6 6 1650000 1782761:=
 ⟨_,_,_,_,_,oBo,(oB2.join oB3)⟩
private def oDd:List Node:=hWO 1 0 10 19 64 1 8883004 0x68cc387b4124c3ca4f00d77c69ca366b0287a8a7a360524846dca0590f641368789e4b8d73d1f9b2c3f610f3a16951135be9b37e25e1ebbfbb0e802c0002e56843d6c40a1e477dc6bb591651abb5243d10f31b0223b436d31d387a8574c3c3e6086a7ce52d9cb2d58795c35288722e8d9896b70f40f60874c85b1b261234d82f3e46c16f0b360b1eb1b056140d829bfe6c9404c36099ed9b049c70d82341e6c10cb6360801b9b23c450d81c5c06c0d46536062d49b02dab4d8150626c897f136044249b01e1c8d8091b66c0000036000001b200000d8000006c00000360bbed9b05c79cd7 (hWO 108 87720 11 21 42 19547 19502031 0x82f0d4ac82d4c4ab82d484ab82d444ab82d3f4ab82d3a4ab82ef24ac82d2f4ab82d294ab82d22cab82d1b4ab82d13cab82ec84ac829c8cab7fb924ab7f8b6cab7f59c4ab7f23acab7f0394ac7ea7dcab7e60d4ab7e12acab7dbc5cab7d5cc4ab7cf284ab7c968cac7bf75cab7b6244ab7aba14ab79fb64ab79222cab78431cac365e0a202b4281b300000000205491472acd69b3153340d90aa4906e2a4879b329e661b2 ([]))
private theorem oBp:oBa 5 6 6 153000 65158 1047912 1811 6403441198325499783611:=by
 have hp:aa1 5 6 153000 65158 1047912 1811 0 8882568 oDd=true:=by decide+kernel
 refine oDB hp Dp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev oDu:=Coverage 5 6 153000 65158 65158 65158 6 6 1047912 1811 6403441198325499783611
private theorem oB4:oDu 1750000 1821151 0 6:=
 agreeS (xs:=hWN 152995 1811 64 0 0 10 0xb93a3dda96a5c3d373a6f277ae30fd324af28eaedcd1ba545b862d40a3c3da0327346e1bf2e0051738bc5c9a09cb9b68b3b7a02b9423ed861672e6d2952dcfbba1661a3a695ca1b2bf5b6ea09c4ad3aaf7a7286c44eeda53117836372bedc91af680b64ef9a9035a1b9e7246b820ad821ab1d18f31da5c81aca84) Kq
private theorem oB5:oDu 1821151 1931250 0 6:=
 agreeS (xs:=hWN 152995 1811 64 0 0 10 0xbe6b6c440e77492d00075dfc6f7aaeafba8d7df29d61d39b0bd641ce1f295b789758744222f36e63e0ad275c15d41ce75fbc4c2fc65eb9d8f975072ede2eef1e0ffa8c04fedd21c8f90bb383586c2d0d4a3748719c2aeace775a5ad60055d09c3e83ba32cd5a695ff4557427059f6e6c15f4369e53525ce9bee76) Kq
private theorem oB6:oDu 1931250 1961037 0 6:=
 agreeS (xs:=[⟨132896,1811,1961036,13792566429754937857,0⟩]) Kq
theorem oDQ:oso 5 6 6 1750000 1961037:=
 ⟨_,_,_,_,_,oBp,(oB4.join (oB5.join oB6))⟩
private def oDe:List Node:=hWO 1 0 10 19 64 1 8339169 0x6afe289155979b6ff66949d3b9512d3f806d8a93a0dda14c625ceed912946581b29118371955f22478cc4a4a809d36f1a06c4b8728e24005aa0060914896f859c4a958fcda6ffbea55b91c8963d6a36c470206daedc712d511089485af8db0715db79f50b12ae314520f3099b924d2e258ad4f121ab8836cd07e9b66586cdb315be6d97f4736cb9aa9b659c14db2b4b06d94d4e36c9ff39b64c88cdb245706d0014c0008ac49b641ad4db1ece46d0e81d36c6c251b6320acdb16f7c6d8a70c36c4b0b1b62138cdb0a5b26d8000036c00001b600000db000006d8000036cbec59b65d5e8d9 (hWO 1 804 11 21 43 19794 19461584 0x8f4aed278f4abd278f4a85278f2e7d268f4a0d278f49cd278f2db5268f493d278f48ed278f2ccd268f4835278f47cd278f4765278f2b1d268f4665278e0fdd278c23fd268c0fad278bdbad278b87ad268b643d278b1f55278ad32d278a63e5268a20dd2789b805278927dd2688be45278828b52787649d2686bd152785de85274284ca933735fa250af0a86d2bf921b736cc8a2520a2094815d758dc3654722535f8fa2400000000 ([]))
private theorem oBq:oBa 6 6 6 153000 65985 952101 1748 6792617910735987808443:=by
 have hp:aa1 6 6 153000 65985 952101 1748 0 8338733 oDe=true:=by decide+kernel
 refine oDB hp Dp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev oxN:=Coverage 6 6 153000 65985 65985 65985 6 6 952101 1748 6792617910735987808443
private theorem oB7:oxN 1770000 1830207 0 6:=
 agreeS (xs:=hWN 152994 1748 64 0 0 10 0xbe78f5ba9344c15a7e46fb4faf81ec036dd319ce5f79bcb39bda1a7cc7452d5c07de6eb286f4ee5d03c3346191f69b8e09bce6541cc6dc37907da6dd062f23fc287aca5ae3df51b5a27bc42abfdd8e709e17d46d0b3aefd5be806fa2600df41b2b75bbb915949d97c34e7d06c6536edf7ba6db11289a1f39b0724) Kq
private theorem oB8:oxN 1830207 1929242 0 6:=
 agreeS (xs:=hWN 152994 1748 64 0 0 10 0xc38ce42f2800eaef71e75c0670c2d9d79bd349f0e009d479bc28195a9b601551e802747c0307db905b4fb86455fe9cf664c16fce7c8761af367fa733967039d273b32f562a1fc9ca64ec0648decdd82c9ba7f271fe2aff86b57bd7844a3dfb1c58c6bf668389d93492217ec70d016fbac60743db1a559f91c0f43) Kq
private theorem oB9:oxN 1929242 2072508 0 6:=
 agreeS (xs:=hWN 152994 1748 64 0 0 10 0xcad9f787aa4a847d7547e7eef282a4c90e9e01e6dd21f62e1c9351fef5ebe60867487c8d8f2179ec2dd8dff035cf1ee3e4c78b9be56c48893073c7a92bb1ae0dcb196bfed45cc1e6577c606e361603f373e73078bfd315531ba7b54e688dc99dfa71c4b38b0d9ffa18d77267726131047d11425bb5165c79d9896) Kq
private theorem oCa:oxN 2072508 2139313 0 6:=
 agreeS (xs:=hWN 152994 1748 64 0 0 3 0x335dc1af0023814cc0020a4b0cc54940ba465dd210008089372e9d4cd077a6ca29d51fdc94) Kq
theorem oDR:oso 6 6 6 1770000 2139313:=
 ⟨_,_,_,_,_,oBq,((oB7.join oB8).join (oB9.join oCa))⟩
private def oDf:List Node:=hWO 1 0 10 19 64 1 6909954 0x6fcd98a37adfc50b0af4db856b4a66e2a289ebe7e37257f946eda659146c8a28a0ac0d8db5943dbad6155143faab529542c1bba504e28d0167138030000338dac5196bea2750ace6e3c2b452f17fe45137be9b926c9c375f7ac8a2eb65450494646d91a40dd589868a19d8ba948845cdda5357144ef2d89cf5671ba7789cdc3a6926e1c7f6370de141b86bf80dc3462e6e19799374c3f61b85e64cdc2d5686e15b4b370a5ab9b84eb6cdc253ac6e1198537483129b83ce54dc1c1106e0cd043705c881b8292ccdc121206e87ac537032b01b813edcdc073aa6e0073437000001b85e600db (hWO 110 92653 11 21 42 19904 18992411 0x84da1cc184da0cc184d9f4c184d9dcc184d9ccc184d9acc184d994c184d97cc184d95cc184d934c184cfbcc18340d4c1832aecc1831344c182f99cc182ddc4c182bf74c1829e64c1827a2cc1825274c18226ccc181f694c181c144c18185fcc18143ecc180f9fcc180a6e4c180491cc17fdeb4c17f656cc17eda5cc17e39f4c1393e7a2a2da279bb00000000222dd94d2d5579bb1683f0dd0b5780702cfd31bb2cb231ba ([]))
private theorem oBr:oBa 7 6 6 153000 66349 913390 1974 6945008527791576032427:=by
 have hp:aa1 7 6 153000 66349 913390 1974 0 6909518 oDf=true:=by decide+kernel
 refine oDB hp Dp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev hV9:=Coverage 7 6 153000 66349 66349 66349 6 6 913390 1974 6945008527791576032427
private theorem oCb:hV9 1810000 1876902 0 6:=
 agreeS (xs:=hWN 152993 1974 64 0 0 10 0xc30d7803d7a8181763c728e970a8d65f1ba26230d8f1c8484c23871c4b5a8bf6563671958f073d0348b17b722d8d9c4642c164ac201428ae77630709c8704102a97fca8d5098c1c0a98c0a27640c9966bd962c6fb83f014ded2207b90af18b1bd6b6c00496902a44e26d6266efd76ff337af863c5e735899baed6) Kq
private theorem oCc:hV9 1876902 1967217 0 6:=
 agreeS (xs:=hWN 152993 1974 64 0 0 10 0xc7b6807daee438625707811c31c69cbf79250dd1d5c1dd5bfc67dcddcbe7f5ddd568769c371813ea315eb34aa55a1d82bcc5917b94c3b0bad16487579af14979c9f7cd4a9dd921d3f4ac4ba6ba7b43dcbdb6467480a7113d170420e00351919d0108c3e3bfa6cae92a9d64273879f0de62b7db7d92095909cc2c6) Kq
private theorem oCd:hV9 1967217 2121359 0 6:=
 agreeS (xs:=hWN 152993 1974 64 0 0 10 0xcfb0db7eb06911a04ca817a3b3b7c730f03a198f532a01f99ce0ccf8a738e920a59c7f829334c5b8d47ce58ced671fa0afcc53d8de5be094085907d82eb2dfa4e6e59b75665641f21e5caa71111c1620a085847b8c3f27776a60ecda2af9611ea7a1c913b27e75383c3357a79b0cf21973d7a86d50a055e9e3852) Kq
private theorem oCe:hV9 2121359 2317589 0 6:=
 agreeS (xs:=hWN 152993 1974 64 0 0 7 0x36539209a805dca2000235d14d76673b7994c93955028a8a9f58ed4775443224393ca24c93d405c0b4113ae6524e6869d3b4b8b3b8a3bb93c8939a15114d1bce2828193a6454d483eb6b42dc3ef3a5bf92d13520acb4) Kq
theorem oDS:oso 7 6 6 1810000 2317589:=
 ⟨_,_,_,_,_,oBr,((oCb.join oCc).join (oCd.join oCe))⟩
private def oDg:List Node:=hWO 1 744 10 19 64 1 7791753 0x6ecba8b773b045caf320de83cfea7ed1288b6b555b7a5702070d75f316eb1928b8a82d0dd536e1bed2aa3173e93c5394c959bf9c3b22dcbbef1680000003249bc5b8d5822e4e2f26f3a54953b0091c5d2dc61be2522c37dbf6b8b6cedac5c45a0c6e8b380df549918b98981a9c802ecde9c701174a68e8b4e5351be6f6acde3691a6f9a71a378ce889be63b94de307ce6f974fe378b3b59bc56bc8df295d26f13d7037c96549bc478c0df2196a6f0fc24378761b1be36708de191d26f8b5e437852191be242d4de0fb6e6f06aec37c2b761bc10e20df05eb46f01b7d37c026a1bc5e658dd (hWO 111 92308 11 21 42 20109 19492787 0x8667fcce8667ccce864bcccd86676cce866734ce864b2ccd8666bcce864aaccd866634ce8665e4ce8649c4cd86653cce8664d4ce8648a4cd8663f4ce8647accd8662f4ce866254ce8645e4cd834bb4ce83091cce82b214cd828afcce822674cd81ef9cce819414ce81129ccd80b9a4ce801c04cd7fa17cce7ef6dcce7e1864cd393112302d9539c000000000222349512d1db1bf167ca8e00b42b0712cb301bf2c77e9bf ([]))
private theorem oBs:oBa 8 6 6 153000 67031 934830 1600 7536423919047832734711:=by
 have hp:aa1 8 6 153000 67031 934830 1600 0 7791317 oDg=true:=by decide+kernel
 refine oDB hp Dp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev oDr:=Coverage 8 6 153000 67031 67031 67031 6 6 934830 1600 7536423919047832734711
private theorem oCf:oDr 1890000 1960752 0 6:=
 agreeS (xs:=hWN 152992 1600 64 0 0 10 0xcb9aacb3a02cb61487677acbf2c7b37346665586a1d9dc6decaa180848ee859c3870768a3728dbdb83dd1ccc921c1d836cc9cc855c49b2072187275912f25f68ba1ac7531121c9d4cf2c92deb170813f45895274d667236adb423accb89e549d1e40c88873cbe93e2bfe94e741b9f20d574b3d9b8cb4a539cef8e) Kq
private theorem oCg:oDr 1960752 2104193 0 6:=
 agreeS (xs:=hWN 152992 1600 64 0 0 10 0xd3459fd028b4c8418a8806e0349a6e40c655733722a1fdd3ed18b8ba2e717f77789e7e7bf342c4b037299988f2279f60bacfd4cbcabae0d1ea8927c89e33c376cbad564769e249ee967ce4599209384062a8887ac15736496cfe69e50e0a221e7c74ccdd9966045d4b5787e79224b30f2316dd49dce121f9e19e1) Kq
private theorem oCh:oDr 2104193 2322765 0 6:=
 agreeS (xs:=hWN 152992 1600 64 0 0 10 0xded0c7a4213660d673c8dc533762655de6e3eff2dcf231231dc45f571fc93b8c18028acc576c2399840926281e00a258d9d9c86d55eeca18e57f287fa7362749543bd543dadfca1a8b3d76f6f04e2c75afc7e2854b275942cdc3503ee229f8a0ffc7d530f28d79af70d97d882b31350dd90179ca07e65f6206422) Kq
private theorem oCi:oDr 2322765 2495865 0 6:=
 agreeS (xs:=hWN 152992 1600 64 0 0 6 0xe81b2ee62ea4d24577a9855e39a122e3cb8cde995dea5a24be4e5d8d724bc304376294bc7b8d3384ccc4d42c55d8a4ba5be1b1484e1ea3f19375091165f8106148e0cb6d52dd423db72) Kq
theorem oDT:oso 8 6 6 1890000 2495865:=
 ⟨_,_,_,_,_,oBs,((oCf.join oCg).join (oCh.join oCi))⟩
private def oDh:List Node:=hWO 113 0 9 19 64 1 8326928 0xe1241c7e0729c8dee29c7591ee7384e66e4dc479c7af69b562bcc001d940fc7d7ef9c82aab400ab0cd56d419dc87e15ae4537b872cf957c8cca97c7ca3b5c8c6d61c74ee5c7374f5ee4bfe19c796dbd562560201b78bbc7b3151c823436018a44155a8145c861bdce43fbf0729add3c8930d5c738c1673372507235f90733447c7232c747231712732f9f2722e2bc732c43c722a83a7228e3c7326db272251d673230027221012721f182731cdde721ad9873188e2721658272142e47311ce2720b6d8730000072000007200000730000072000007331398723064271 (hWO 113 93360 11 21 40 21603 20923323 0x88e374e488c77ce388e32ce488c734e388e2dce488c6dce388c6a4e388e24ce488c63ce388a684e486a664e386a574e4866b84e3864a8ce3864224e4860004e385f114e485a7d4e385758ce385599ce48501e4e384da3ce484755ce3843e84e483c87ce38362d4e3830b6ce4827034e381f964e481399ce3809714e47fa3ece339c39a392e1ab9c800000000226989562db399c816b770e40b443072 ([]))
private theorem oBt:oBa 9 6 6 153000 68221 935531 2093 8277827323001618264706:=by
 have hp:aa1 9 6 153000 68221 935531 2093 0 8326493 oDh=true:=by decide+kernel
 refine oDB hp Dp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev oDs:=Coverage 9 6 153000 68221 68221 68221 6 6 935531 2093 8277827323001618264706
private theorem oCj:oDs 1950000 2062372 0 6:=
 agreeS (xs:=hWN 152991 2093 64 0 0 10 0xd8b9cdf264760f5d4f67de08f5fa5d93c544964cd3d9f3f12d7165c707356e49c4ec7c180359666c60634a94853b1ed21fd59abbf822877c0a4e27a78f753c77f71233547ad389e6f8cd447a2f658d24cbf4da79036b4f11a89a130bd8fd369e1c89d341c6d0ab1615f34d277e0e34b76e58397df5f2d349ddcb4) Kq
private theorem oCk:oDs 2062372 2269564 0 6:=
 agreeS (xs:=hWN 152991 2093 64 0 0 10 0xe442ebbbafc934024588a85ef8b15094f42407c29162239b8e14430982d41b5c44468747d77fc34b86e29b7df511a17493de9ac7f876235758434845cc375bcb1e2835508650d20c42edc436e34f573c79442881c4af6d94c56663adb8150a2032e9da875273e182571a5027fd29f668aeee4b8a98f85409fb665) Kq
private theorem oCl:oDs 2269564 2635828 0 6:=
 agreeS (xs:=hWN 152991 2093 64 0 0 10 0xf8a48ecc15c668fd33aa0e0cfd9c9c65ef00823f0c727a28af44a05f5dab4097331c9c2cbbc880128d4be7957cc0a673d1f0306bbe36de571930297a8dfb9095dea38fbcee8ef25609deab52d504be53e0a3a891a823a3c5ee8a1de61ad0ea23ed85e72b34cbb8801a8638e8dc40796da5f464bdb9ed8e3a3093e) Kq
private theorem oCm:oDs 2635828 2674141 0 6:=
 agreeS (xs:=[⟨150750,2506,2674140,18072229742449434187,0⟩]) Kq
theorem oDU:oso 9 6 6 1950000 2674141:=
 ⟨_,_,_,_,_,oBt,((oCj.join oCk).join (oCl.join oCm))⟩
private def oC2:List Node:=hWO 1 0 10 19 64 1 8418279 0x2c87f38e19792b1bb5963bb070ae49612e1cb6bfa479b28c23c2aa20385663a72f5416476fd689565480a72e869b8f33783c7600b7000cb69f1e63fe68ed3c919c8ebab157c14c51e4ba6272097e58e771b963cb3b811d9199f1c62e25b9551dd23c621dcab2039f3966e68c79277923b391c6729bbe6390d8459c869338e43315a7218a7538c00da0005fcf4e42e3d87216434390ab0a1c8523d0e526e767180155000949f1c846620e4212e0720f8fb39074139c835bf0e418af8720b3ac390511d1ca23c64e40b41c720000039000001c800000e4000007200000390c69b1c861a04e3 (hWO 1 810 11 21 44 20047 19697705 0x95457d5e95455d5e95452d5e9545055e95290d5d9544a55e95446d5e95443d5e95282d5d9543b55e95436d5e9371ad5e92c5755d92bf5d5e929b155e9273bd5e922dad5d921a4d5e91e7455e91af5d5e9156dd5d912e455e90e3755e9090755e90193d5d8fccfd5e8f593d5e8ed6ed5e8e43855e8d819d5d8cdca55e8c00b55e45a3c2af39c7923c0b64a0712e1719ca395f1a3c2218b95516f378e638ce8a3b388cda3b00000000385f823c ([]))
private theorem oBe:oBa 10 6 6 153000 68738 853740 2042 8762679148890627113938:=by
 have hp:aa1 10 6 153000 68738 853740 2042 0 8417843 oC2=true:=by decide+kernel
 refine oDB hp Dp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev oyQ:=Coverage 10 6 153000 68738 68738 68738 6 6 853740 2042 8762679148890627113938
private theorem oBF:oyQ 1990000 2094775 0 6:=
 agreeS (xs:=hWN 152990 2042 64 0 0 10 0xde05c28716f25d395787fdadb75091b78a11477055e1fc2d5dc7d5eacbcfce50d56e7e3bcf6f38a2322b2a0f615b9f6042db1e5dbd1873e6c15667cc6436a0f08709782f5a5599f080fd9e7795d9952878a55e7b7a37658385082abb5429579eba3cd8d95e32cc0cbeb15587a57af61c23c4bab8465c9561e79ad) Kq
private theorem oBG:oyQ 2094775 2304622 0 6:=
 agreeS (xs:=hWN 152990 2042 64 0 0 10 0xe9f32d957a7432d24da8ca9b7a1aed9c7f300226936a2c2aae6dee67956470d204c8896b9f9609d524e715b9553221fd85e422beb30103241c4b686808b8bbb08be2df740492da14d20e1baef58d7ba7c5f4ac83e87782bdf287b7a338752b20b17bdfa3992c6104f5ba49a81a3677b5025bb1339a77d26a02fc8) Kq
private theorem oBH:oyQ 2304622 2824194 0 6:=
 agreeS (xs:=hWN 152990 2042 65 0 0 10 0x20eb2b8d782c32eda62958c00c0949ee4b61d29fa8bd29c2667fe23d88e94ff7ee17a52228afd4381b0ec4941ac3a2a1808df5e299e4383a76b47453e0db3e2613d9ce98ccd98e0a723497a3ee5c7682259b6a1e4c0182f0cc1288df1671e6428941ee9da504c37027afb6082120759bae0da19c9d99e25d04239c90) Kq
private theorem oBI:oyQ 2824194 2852417 0 6:=
 agreeS (xs:=[⟨145710,2042,2852416,19062576666533180349,0⟩]) Kq
theorem oDF:oso 10 6 6 1990000 2852417:=
 ⟨_,_,_,_,_,oBe,((oBF.join oBG).join (oBH.join oBI))⟩
private def oC3:List Node:=hWO 1 0 10 19 64 1 9843882 0x6e1648ff6ac8c7eadc84e582398aceb8658faac7439854fe472d3a951fe8c898fca4dc0e34c335cdcc8951f3cbe156143301cd8eed23fc41531f002b5003048947f7a82e3e4aa5a72b78c9566d65a47f1b9bdcb2348c39d61c38fe9aaac7c415547280996e64d8e38fd6706ab0756c8e68d4f51fc2b188f8cd349cc63720e53055472978db398b5bd9ca57de0e52a934731467e3949ccb1ca4b190e524040731111339481839ca3d6f4e61cc1e728d739394647c9cc2e304e5152707289978394450c1cc1e55ce509674728000039800001ca00000e5000007300000394c6d79ca61ea4e4 (hWO 115 92688 11 21 41 21304 21326214 0x8ace6cf38ace2cf38acde4f38acd94f38acd4cf38accecf38acc94f38acc2cf38acbbcf38acb4cf388e25cf387be8cf38779dcf2876844f38737bcf387032cf386c9fcf3868bc4f38647c4f385fd64f385abccf38551fcf384eedcf3848124f383ecd4f2837f9cf382e7bcf3823d3cf3817cf4f380a334f37fab8cf37e9064f33928e2402d8129cd0000000021f0415a2cfc51cd164598e60b1d58742c4d11cc ([]))
private theorem oBf:oBa 11 6 6 153000 69096 1053204 2107 9438693665899786462025:=by
 have hp:aa1 11 6 153000 69096 1053204 2107 0 9843446 oC3=true:=by decide+kernel
 refine oDB hp Dp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev orY:=Coverage 11 6 153000 69096 69096 69096 6 6 1053204 2107 9438693665899786462025
private theorem oBJ:orY 2050000 2158694 0 6:=
 agreeS (xs:=hWN 152989 2107 64 0 0 10 0xe4112310824c99c842c83c1978ca2dd089aa62af50b20b223e240e43cea2e47e242081cf87864eb5fac35e5bd108204530e0edb6babd92405a4fe8059fb818a35503014ca953f9ff22ddfd6f92ca1bc919f4f87f37737d3142636c381c953e1fa98bdec0d2d4c1d5906a4f27e14eb792f2b502048c2bd3c9f6685) Kq
private theorem oBK:orY 2158694 2461511 0 6:=
 agreeS (xs:=hWN 152989 2107 64 0 0 10 0xf58a86f0402339a03c6963d1bcd586423b75d35eceaa4fe02efa623647697a81b3949013efb7edb5f4b9ba10c8e52392d8ec65677254372cc345e8c82d7ab62556444fa38a517a2b8f2e946c71985dddc3e44a8944bf9f950e395bf30b7d12a1f3cde681684cd6c6645143a8659ab95267c4695ccdc3d0ea14368) Kq
private theorem oBL:orY 2461511 3030693 0 6:=
 agreeS (xs:=hWN 152989 2107 65 0 0 10 0x22c74cf076dd60b6e42971f5244a6f54c73fe41024812d4db9865cedf08c191f64953576b8f09cdb6a146f63b492a6abc7de0dad2cc682cf0f7a505517134106122aebabdad60a0a9736180b9a319b48fbd6f996517138fc785b5d4b2db1df30e9db24df40fdffb376e0f9e61d36347bded5c15b334aa884f1a6208a) Kq
theorem oDG:oso 11 6 6 2050000 3030693:=
 ⟨_,_,_,_,_,oBf,(oBJ.join (oBK.join oBL))⟩
private def oC4:List Node:=hWO 1 0 10 19 64 1 8542820 0x7284c9138f58c88b53f0e787ec8ae70944912cc873a059d4074de0b9226e269910ad8b8e55e0ddd1d85e5224045e56d57e01d3a776e44d0bfd21802dc00338fc4899640644502cc73bbf0f5770fedc8933355cf264c43a5db76912da23c8847a24738da62e8d5a289118e242b682928e89dc31224b05e910e7661d0706b8e73701c741aa4539ccfe19d064524e730bba74176b039cb52b1d0569dce729a587413c9c39c97311d0474a0e7219c4738fd493a075931ce36abce819004738b6bd3a051cd1ce24660e80b95673800003a000001ce00000e80000073800003a0c92b9ce62e50e6 (hWO 115 94967 11 21 42 20923 20456599 0x8bf215008bf1ed008bf1ad008bf175008bf13d008bf0f5008bf0ad008bf05d008bf00d008befad008bef55008beee5008bd2acff8bedf5008bed75008becdd008bec3d00891d550088887500884fb50088116d0087ccbd008780c500872c9d0086b404ff86663d0085f0d500856c9d0084d70d00842d0500836acd00828ba5003b28a2472f31b9d300000000234cd95f2eadf1d21733c0e90ba810762e3529d22df261d2 ([]))
private theorem oBg:oBa 12 6 6 153000 69746 824846 1766 9779208809597659512220:=by
 have hp:aa1 12 6 153000 69746 824846 1766 0 8542385 oC4=true:=by decide+kernel
 refine oDB hp Dp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev oAg:=Coverage 12 6 153000 69746 69746 69746 6 6 824846 1766 9779208809597659512220
private theorem oBM:oAg 2120000 2340304 0 6:=
 agreeS (xs:=hWN 152988 1766 64 0 0 10 0xf34212f88e0dfd9b6548ed73fc5f0539ba111bfa1c723394bf00dd0526d1d9e4171c8b6fa7ba6d2e4a1e2c08fdc3227e86ed3052704e8eb0c770c888493af096a26b20e90bdbf21c3c1e990971062f9a68c6ee84c9f7a2888b646836b7e9bba0f43be7b30cedf46a218a6e482d7e79c53d7f8a812f67db9208c78) Kq
private theorem oBN:oAg 2340304 2914060 0 6:=
 agreeS (xs:=hWN 152988 1766 65 0 0 10 0x229f7ec930668397c95563b85c3b2ac93879722bf952aad80085d28f6f3f29a3a2aa55410f708aca75bdab184bd5f4a4e3d60b9d30557134da5ebe943f1840b9443606c7ced017427c36b7eef94ee409bd8f5adb4ceec4f98c5df1b4df065e66e955369eeaec508b7bb0edacdd261cb3d47ee79691de89dd95243252) Kq
private theorem oBO:oAg 2914060 3208969 0 6:=
 agreeS (xs:=hWN 152988 1766 65 0 0 3 0x1266ea41690cefe56440c3dc223e8d082aea4df37e88179078c6e7d6d7554743c1d34ae2892) Kq
theorem oDH:oso 12 6 6 2120000 3208969:=
 ⟨_,_,_,_,_,oBg,(oBM.join (oBN.join oBO))⟩
private def oC5:List Node:=hWO 1 0 10 19 64 1 8930048 0x2d6b03a625852c5c4b824bb42f6eb167cf1d77dcf499bb3764c2bc9c3a57e9c75f65d449901b515f56440766a4a693345e2c9600b5000ced3726659bc92d40f89d4ef86961c41ed264cbc7754999f8ed767c64cb62cf2611c5a1d2345ebaf552aa4c62d34afa092a3b27308499294ea4b394f4759bf263acd8d01d469daceb3327e7518c833a800d48005fd58ea2e6c275963e13a8ab839d651b80ea26fa8750014b000942b9d4466d4eb210a6750f8d63ac73eb9d635698ea189ea758b24d3a850711d623768ea0ae9875800003a800001d600000ea0000075800003a8cc7e9d66424ce9 (hWO 1 805 11 21 44 20610 20368023 0x9980558599644d84997fd5859963cd8499637d84997efd859962dd84997e558599621d849961bd84997d15859960cd8499604d84997b8585995f1d84997a3d85995dad84975ded8495d42585957c158495393d84950a8585949e0d84945e9d8593df4584936f1d84930bfd859263cd8491de3585910e0584903e95848f6a6d85474402c23b229a4c0ba498742f2e31d73ab1b24c22ec295f176e38ec3a311a4c39d0e24b00000000399dea4c ([]))
private theorem oBh:oBa 13 6 6 153000 70669 809460 1776 10561772745302843343071:=by
 have hp:aa1 13 6 153000 70669 809460 1776 0 8929612 oC5=true:=by decide+kernel
 refine oDB hp Dp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private theorem oBP:Coverage 13 6 153000 70669 70669 70669 6 6 809460 1776 10561772745302843343071 2160000 2545702 0 6:=
 agreeS (xs:=hWN 152987 1776 65 0 0 10 0x20d2573db2d98d752b8936c12c05e6b2798d1bd12d9ea58c1c7e7199c8195a17f5b3048d328f90383912bac7e9864a8dc235ec516fea5e462aa0e3515ae43d36875a7e6b64151c6a262c679c44ed536968e6c386441f86f26569e40d38410170c871c85e280d015a30a0c7ce010bf3fbc17795a687b41341c021456e) Kq
private theorem oBQ:Coverage 13 6 153000 70669 70669 70669 6 6 809460 1776 10561772745302843343071 2545702 3387245 0 6:=
 agreeS (xs:=hWN 152987 1776 65 0 0 7 0x139df3762cce745c33dacebdb263bacf9a2f0c92468c98d346ca5e781078e84e0ed0d2f996090e342b62f234b042645b4ea71a1c980b42820360562aed51a25b5a479d641295aa714f65d431dc10f39dc4d98578a84daf) Kq
theorem oDI:oso 13 6 6 2160000 3387245:=
 ⟨_,_,_,_,_,oBh,(oBP.join oBQ)⟩
private def oC6:List Node:=hWO 1 0 10 19 64 1 10145078 0x6f6ea9237556490af698e883fe0afecc9b91eb40f3a6561d874d60f32469f2c920a86c8e94eeedd3cf123243d7b557945a91d392f3648c602323802b10030bdcc917dfbe474b71474b7f7f57adc794911e63dd3235103a56c41922a09b49041e50748164ae9ce08f92169b92bc75c34e98e0a9244301491ccd8d9d264070e9309a6749793d3a4b6af1d2584c4e92a97274947f73a49d749d24b648e923fe4749120a3a481ee9d23d5a8e91cd6a748d7c23a464481d22e48ce9152fe74899a83a444cf9d21e5a4e9098e874800003a400001d200000e90000074800003a4ca329d2632a0e7 (hWO 117 94049 11 21 42 21057 21271165 0x8d05cd078d057d078d0515078d04bd078ce875068d03dd078d0355078d02dd078d0245078ce5dd068d0105078d0055078cff8d078cfebd078c228d068911250788d57d0788948d07884d9d0787e5350687aafd07874d550786e5fd078673a50785da35068567450784c91d0784177d07834f5d0782530506816b5d0780450d0739e94a492e13a9d4000000002255d15f2d89d1d4169720ea0b2c18752cedc1d42c7f71d3 ([]))
private theorem oBi:oBa 14 6 6 153000 70190 861398 1911 10896349355996494426471:=by
 have hp:aa1 14 6 153000 70190 861398 1911 0 10144642 oC6=true:=by decide+kernel
 refine oDB hp Dp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev oyR:=Coverage 14 6 153000 70190 70190 70190 6 6 861398 1911 10896349355996494426471
private theorem oBR:oyR 2230000 2503382 0 6:=
 agreeS (xs:=hWN 152986 1911 65 0 0 10 0x200bcd39812c7c70e9393196abf7836c9c52fc37b553a58cd07dd12c18ab89e4b2aa749f718f95ee30e407ac10153691a921eeeef52d4ca94b0aa6d1f6e2bd6441df5bcacefc9492371417a27b24e42326da9a92463c7ef315cba8eb3453e95ee8b2cf1e43d244ba59e17ecbdd1467d3c49275c7edf8df4179224eb8) Kq
private theorem oBS:oyR 2503382 3386938 0 6:=
 agreeS (xs:=hWN 152986 1911 65 0 0 10 0x26a8b86f5938b784c56d9d71ccb401fc88f1bb9a6ccf318c219297f4f2f4d166af9885f34291d9fc04fad1184a63a4b6a01e339552a38c28b7ec74965780c58587e4b24671c790eabb5fa877ace2ddde09c27a0953dadd0bcbeac839cedcef412a477a611596c45a077c0b497142731c0b90178c6f2c0d352726d8d9) Kq
private theorem oBT:oyR 3386938 3565521 0 6:=
 agreeS (xs:=hWN 152986 1911 65 0 0 2 0x27f2067258ae5501a001b33e84e799f437ddc57e848f34e167) Kq
theorem oDJ:oso 14 6 6 2230000 3565521:=
 ⟨_,_,_,_,_,oBi,(oBR.join (oBS.join oBT))⟩
private def oC7:List Node:=hWO 1 0 10 19 64 1 9482627 0x2dcb03b62b5e2d3c9ae257b578cef16d4b1e3852e4afbea16572c0ac3b589167836b794af044556756982786ad4a95f49854ac00b2800cf8b92be60b495d41101dcf01fd68c43cf2bcce6b77c99310f175daa57b5a4b2b91add1da3220bc153412576245cb3204563c26da94af26c865738cbc781b9013bcd6989de68418ef3290077986013b800cd8005e96cef2d97a7795ec13bca8341de506d0ef262ca770013e000919d1de44de4ef206c0778f2f63bc711d9de344d0ef17fc4778ae4c3bc4e3a9de22988ef0a6b277800003bc00001de00000ef0000077800003bccfc39de663ccee (hWO 1 799 11 21 44 21004 20925163 0x9c6f7da09c53659f9c6efda09c52e59f9c529d9f9c6e1da09c51fd9f9c519d9f9c6d0da09c50d59f9c50659f9c6bb5a09c4f659f9be785a0991e5d9f98ef159f98d6e5a09883b59f98468d9f981e95a097b9fd9f9768f59f972a4da096ac459f963dfd9f95dd8da095390d9f94b86da093eed59f93281d9f925f85a09141ad9f484082d03bf882580bab60752fdf29e13b643a57235f316617a898f03ad8c2573a72d256000000003a396a57 ([]))
private theorem oBj:oBa 15 6 6 153000 72018 584382 2004 11978130580779028320556:=by
 have hp:aa1 15 6 153000 72018 584382 2004 0 9482192 oC7=true:=by decide+kernel
 refine oDB hp Dp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private theorem oBU:Coverage 15 6 153000 72018 72018 72018 6 6 584382 2004 11978130580779028320556 2300000 2977259 0 6:=
 agreeS (xs:=hWN 152985 2004 65 0 0 10 0x25a066a992d4bf8ec62d6b6f54a0fefb03a8ffb8c8c5ac4b6391c7595188a145331d35651b71b86d27d1af51f1c44aa4db3a2f743d081ebd390c8954294444f8cef43f3d40ddd08a76e4286f26ba68696ab2426c4bf171090b82428babac354c09358c209eae282d9884ccc9611ee94c0e71dd112b3612d12c238a27) Kq
private theorem oBV:Coverage 15 6 153000 72018 72018 72018 6 6 584382 2004 11978130580779028320556 2977259 3743797 0 6:=
 agreeS (xs:=hWN 152985 2004 65 0 0 6 0x2bc018a61c76fc7cc281c901a55e61859b811c12d073378c44a63dc2d726b6e6b412169c63741a844275988596c2bec92c2a7830c77383e9ba3c57d87f814d9debcd7a3b3ca94a12fb2f9) Kq
theorem oDK:oso 15 6 6 2300000 3743797:=
 ⟨_,_,_,_,_,oBj,(oBU.join oBV)⟩
private def oC8:List Node:=hWO 1 0 10 19 64 1 10138538 0x2d10f3b620d62d1c075655b2460ef163bc1df72f44adb52ba562b27a3b568ea77f57194acfcfcd6554972786817395b32d34aa00adc00c9a812b62d4e95537a49dce83c967bdbbf2b4a0b377493fa0f16816256ae9672b10ff81da1abebbf4497e565dbd2b29ed453c24fd3cad177065535b28779a2393bcca711dc62a74ef2f97a77170393b800c200058d58ee2af2e77948ab3b89e181de4b308ee23cc4770012b00087d21dc406e4ef1e2be770e2c43bc696e9de307b0ee164be778a11c3b8487f1de1fde0ee09b6877800003b800001de00000ee0000077800003b8cf779de65bdced (hWO 1 787 11 21 44 20960 21192124 0x9c19e59d9bfdc59c9c192d9d9bfd059c9bfc959c9c17ed9d9bfba59c9c16f59d9bfa959c9bf9fd9c9c151d9d9bf8a59c9bf7e59c9c12d59d9bf6259c9c10fd9d98487d9c97a7759c977d0d9d97161d9c96c2cd9c9681ed9d9601d59c95ac759d9515459c948a959c9409ad9d9340fd9c92966d9d919d8d9c90a0359c8f97e59d474592ce3b1852560ba200762f1bb9df3a90325622d301651759d8f039f5da5639884a550000000039462256 ([]))
private theorem oBk:oBa 16 6 6 153000 71869 657027 1886 12392963802833186739615:=by
 have hp:aa1 16 6 153000 71869 657027 1886 0 10138103 oC8=true:=by decide+kernel
 refine oDB hp Dp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private theorem oBW:Coverage 16 6 153000 71869 71869 71869 6 6 657027 1886 12392963802833186739615 2340000 3053757 0 6:=
 agreeS (xs:=hWN 152984 1886 65 0 0 10 0x2617275cf1ccde17c81574c5e49d6d9ec44e04e60d272c53ad913c5f13175956fc24256624d19a097f921674d3746ca456622b3db941cf99a2dea1d40e48c478b19f4ef3f6d1d43a7384b8727da654e0d3077add4ca80b0b905742187b97f35ba96b806118fc3529db7dc46b41283fe412cb2bd291af188563240ef5) Kq
private theorem oBX:Coverage 16 6 153000 71869 71869 71869 6 6 657027 1886 12392963802833186739615 3053757 3922073 0 6:=
 agreeS (xs:=hWN 152984 1886 65 0 0 6 0x2cf92d9ff634ffb7e36ddec4c57a27871b07ffed808b399b5da93754c0c486d56914b6d67e34c48456290678f2d296d4f9a28c86a086ca04179460d9e46f4edf8df235a90c500e1b130cd) Kq
theorem oDL:oso 16 6 6 2340000 3922073:=
 ⟨_,_,_,_,_,oBk,(oBW.join oBX)⟩
private def oC9:List Node:=hWO 1 0 10 19 64 1 9308698 0x7512395fa332caeb8ac0ee8b05ab472e7b95ed919bbc5bbd078e259b2bf035195cb1108ed641e5e0dc10f2bc14205995c6a1e1adefa57d3bd52b002cf00343dbcaf9b20e575135077bc54059f1752caf363cddf265123bde52095edda4cae48070778db10efd5bde95d8eb1ace820f8ef9d5352bcaa7595ce5501de6fc94ef3669a779a7173bccd419de63634ef3007077972813bcb2349de557c8ef28e3277937e23bc94269de46170ef21024778f7703bc733d1de354ccef18740778b1c43bc4fd21de23514ef0ab4c77800003bc00001de00000ef0000077800003bccfd49de663f4ee (hWO 119 97491 11 21 42 21601 21324931 0x90a1952a90858529908545299084fd299084b52990845d29908405299083ad29908345299082d529909e2d2a9081dd29908155299080bd2990801529907f65298d902d298cd85d298c9d45298c5c85298c30652a8bc705298b7075298b108d298aa5d5298a2ec52989a9552989132d2988698d2987a8ed2986e7352a85d0fd293c8aea59305631e200000000241c296a2fc541e117ae60f00beeb87a2f3d99e12ed9a9e0 ([]))
private theorem oBl:oBa 17 6 6 153000 72005 681254 1879 12639885650506077775902:=by
 have hp:aa1 17 6 153000 72005 681254 1879 0 9308262 oC9=true:=by decide+kernel
 refine oDB hp Dp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private theorem oBY:Coverage 17 6 153000 72005 72005 72005 6 6 681254 1879 12639885650506077775902 2390000 3553946 0 6:=
 agreeS (xs:=hWN 152983 1879 65 0 0 10 0x2a3bbb86b22ac5ff6529b1d4cd16a027fad2e1e8a0c2334f869fc18f489f7b3a3d98463b3fb396e78f1641f22f137cc191ce5d32512709c8cd568016e6314a4902c549098f12d002c805a91e2e7f349f13fdb2465668a31a56a7d7fce155f0524a3bd0a241de55e5f53375a9fd37e9ac301e14822f1b478d6c2587ab) Kq
private theorem oBZ:Coverage 17 6 153000 72005 72005 72005 6 6 681254 1879 12639885650506077775902 3553946 4100349 0 6:=
 agreeS (xs:=hWN 152983 1879 65 0 0 4 0xba5e5c1482ca997c0ad7d21f96cee30518efe2d631d2f2ac82befa8b04b085fb32465cbc5756283b030837f246c8cb7d9a4) Kq
theorem oDM:oso 17 6 6 2390000 4100349:=
 ⟨_,_,_,_,_,oBl,(oBY.join oBZ)⟩
private def oDq:List Node:=hWO 1 0 10 19 64 1 11016012 0x2aa9a39e021cabda7d4a46a7e7ee8952641d73e8548d9a86a4628320395144374f200cc8cecb4d5c4ebf874e0fd291af93548a00a6000bb06f235b94c919203b1d0d68395eae8b92343e6874087d30eb493c2469f1ab230f7b81cde8eb3a525bca4654b64ae1bb253a6138dc8cfa67e462ffc074973893a0b44e1d0575bce82a6e474944ee39c00b00004e994e825c7e74123133a48a971d04214ce81f67e740eef03a470301d034aa0e81897a740b6a13a0542c9d0002c400133a67408b363a03e391d01b7f0e909af874000003a000001d000000e90000074000003a0c8f39d0630f4e7 (hWO 1 766 11 21 44 20408 21198470 0x97f7257797dadd7697f6357797d9dd7697f51d7797d8bd7697f3e57797d7657697f27d7797d5dd7697f0d57797d4157697eedd7795dd45769392ad7793379d76930cf57792a66576926e957791f9957691b14d779129ed7690cc9d77902db5768fb52d778ef79d768e5b65778d7525768ca955778b8c65768a7fdd778917ed7644191abc38693a470affc0722ced61d337b51246210ed95b163960ea3705f246368df24500000000363fba46 ([]))
private theorem oBC:oBa 9 7 7 153000 59979 951963 1979 7723241770660356813289:=by
 have hp:aa1 9 7 153000 59979 951963 1979 0 11015577 oDq=true:=by decide+kernel
 refine oDB hp Dp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev orZ:=Coverage 9 7 153000 59979 59979 59979 7 7 951963 1979 7723241770660356813289
private theorem oCT:orZ 1930000 2044732 0 7:=
 agreeS (xs:=hWN 152991 1979 64 0 0 10 0xb3848cd3dc02aa0d21a7ccceecc2b64013a2f9090869f048ab2909d5ed1c4d07d2167b5762c85d58c7cf832664859ea727b19e358e282e35ee21279e1d6c494ee1802d41bf0849e49c4b0ac682beca0acb520e786c4ac1053e6e9f037910839df191afd6559c7908dea420a77203ebde41bf79d9246cc821da3be) Kq
private theorem oCU:orZ 2044732 2164267 0 7:=
 agreeS (xs:=hWN 152991 1979 64 0 0 10 0xb83f90e5efd58fd419e8418aadee5f327012a141467a0d249b7330fa55d6433ab19a82799edaee26562693eef866a06fb6b6435635ba8dbc3119c810412d7649f38d17944ac67201783b56f15f6b77b6e662227fb806d3d1f2f259a53ca0889fbf50b4791c0517ba570721e7e427acffbd98378a6f3b8879f61ed) Kq
private theorem oCV:orZ 2164267 2305050 0 7:=
 agreeS (xs:=hWN 152991 1979 64 0 0 10 0xbdd586e572c3f66512c8cb066f540beeb9153223c4b22f838bccd8ecd775b22981b28b115af115208eba0985586ca29075bbbc4164feb6d9591ae89724eec9ad4bc6ae440b46ba22382ba9103c193f5ce371a887a9c2e7eed59bf45bc3a46a21b15fb96773d67fc006b91a485e136e34cd12f60c78c8469213f3c) Kq
private theorem oCW:orZ 2305050 2459116 0 7:=
 agreeS (xs:=hWN 152991 1979 64 0 0 10 0xc3f5aa385cc75b6f1489617af0d7c507de3b38b0052254cdac2c8fc912c8b864e144944f230897f127ada400d45124d586c182a88b19e6731f13e925d130384565f0a1b2c944fa45902c03e24be6582e02b138906b02fe74819501b508544e23dc7ebefb80d0f1d51e0d1328e78f2f9a1970d3f0e4b904ca3652b) Kq
private theorem oCX:orZ 2459116 2618073 0 7:=
 agreeS (xs:=hWN 152991 1979 64 0 0 10 0xca3e24f8553d867f0e09fcb63264ab493a44eddf83827b133c8e5f5d54051789e0d89dbe3720f7a23bac5297a436272f0fc794df0babdd03a40d29bba471bdc41ae30314ea834a6b192c658bee534e82c210cc99d24b16e00e5968393e4833263650c517189a7e1be2860ca97e03b12140138397356e432a5befd) Kq
private theorem oCY:orZ 2618073 2783883 0 7:=
 agreeS (xs:=hWN 152991 1979 64 0 0 10 0xd0ce2132cf73a93707ca9ea2b40539ddd161fa6581f2a337acf5a73ddf63b5e40074a7b1ab3a9b4b764a23c3701d29a781cdf376438641c74706ea58a63353bf33257406cf41ba922fcccaa0931ecf0c9c4068a38d7f30234d8eff8297441a28a48ccb6d1a2f6404579f0e0a196e72b57df1fca81a71438282c49) Kq
private theorem oCZ:orZ 2783883 2852417 0 7:=
 agreeS (xs:=hWN 152991 1979 64 0 0 4 0xd381b753fe606520000ae19034b61337434c21cd8002b443bd2339a0e79a750fb082ac08d7460578185f8cb45020aabe60) Kq
theorem oD3:oso 9 7 7 1930000 2852417:=
 ⟨_,_,_,_,_,oBC,((oCT.join (oCU.join oCV)).join ((oCW.join oCX).join (oCY.join oCZ)))⟩
private def oDi:List Node:=hWO 1 0 10 19 64 1 9823424 0x71a6494567859d70fb8165e011528d8c29764b3028efb8afe51da44728958ca1d6b3bbbb7ab3de517ecb6b1aa1cb3b740d3ca399a5a500057c0064eff947193c4a29c1fcec7461ab25f2049465388bb449a4476b4c5128d7b5394488ae8eb0ee09dba350b28af53058cf7699db2a44a518d2f5289b19e3b4d3279da663e0ec31d8676980e03b0baf39da5a3d0ed2b47a7614e1e3b49f6e9d84c7eced2446c760013200089b09d841588ed1e9c8760e62d3b46b0f1da31404ec16a9a768a3d63b049c49da20938ed09c9a76000003b400001d800000ed0000076800003b0cdbf1da64dd8eb (hWO 1 791 11 21 43 21384 21378639 0x9accb5919acc65919acc15919aafe5909acb55919acaed919aca7d919aae35909ac97d919ac8fd919aac8d909ac7bd919ac705919ac64d919aa9a5909ac49591971ab59196944d90966d7d919625559195d6159195640590951ea59194b405919422e59093b9759193258d91927f559191a9a59090ef55918ffd3d918ee81d9146f30ac83aefc2520b7ba8742f02d9dc3a540a5122b03962174388ee39c02a513955fa5000000000 ([]))
private theorem oBu:oBa 10 7 7 153000 61103 921777 1871 8150330740524109726382:=by
 have hp:aa1 10 7 153000 61103 921777 1871 0 9822989 oDi=true:=by decide+kernel
 refine oDB hp Dp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev oDt:=Coverage 10 7 153000 61103 61103 61103 7 7 921777 1871 8150330740524109726382
private theorem oCn:oDt 1950000 2090421 0 7:=
 agreeS (xs:=hWN 152990 1871 64 0 0 10 0xbc3e32bf2ee669e23347f96d2ee826d926a73a568cd1faca3bb0267ee9fd6179d3307dce46e99af9107581f1e8cc1f3a80b9c94350f4b70bcd32a7c05bae4b40a8a110704a8ca9ec85db890822fee4619aa3267a3d2ee0102051cac46130c99e5b6ab776456d0ecf6f48320789e22dbe061c6d8e764e8c81df8d7) Kq
private theorem oCo:oDt 2090421 2252455 0 7:=
 agreeS (xs:=hWN 152990 1871 64 0 0 10 0xc2f9bfba0e492cd62be897a9b08c817ec7e822270afa21604c16978ad221a8a222b887358b028f6a17a8b78ce0ae2184c0bfdc586fa57515a62b084f07afccd047b13698868ac20fddcbe8a1d321559908e2aa82fe6af7c04cd4fd02d288aaa08689bd567caf98d4ee9d2b88135def32aaff7e25e7fecae201996) Kq
private theorem oCp:oDt 2252455 2427771 0 7:=
 agreeS (xs:=hWN 152990 1871 64 0 0 10 0xca455d64ecdf15eb250942deb25f537f6f043a8c09424c2d8c8b5a23924a1b6fb24891e8db1fbbae91999a861892243194c7283e7daf47a3322428fa3cb198b24dca39fe2a890a3a050c59dd39e9fa7abba23a8d5ebb13d6721ed353e4d88ea3196cc453043bb0f6ca922c48b6cab0e9bda4550bf6770b1229ce8) Kq
private theorem oCq:oDt 2427771 2629650 0 7:=
 agreeS (xs:=hWN 152990 1871 64 0 0 10 0xd2af70866a2d782e1eca08047472a060c2d9aa9e87b27cd0fd0e4d1cae8f5165e1e49de8334007f86d42425c2c7927270acf1deb272e6d8fdf1de9b501f38f3d285c004152477a68105cd5a9f1d42239f301d698b80b32589e4afd27129c75a5e560cbd75ae57e62835a2569672fb2c3b48230ab893c895a5541c) Kq
private theorem oCr:oDt 2629650 2861519 0 7:=
 agreeS (xs:=hWN 152990 1871 64 0 0 10 0xdc4e7a80ca111df3110aea73b6d4df46fcd8d236c442b4cc0da5ad4d5ac9be17218aabbecb65a0ea5a2f919bdc62aa9768d87345fbd6b942ac180a8fc775dbbc4eec8be7ad86029dffcd6695c0d04e3ecdc176a6036f55aeb4d11b545fa85da92379d46e037be49fc10a16ea3185b4e384b25037a0e885ba87314) Kq
private theorem oCs:oDt 2861519 3030693 0 7:=
 agreeS (xs:=hWN 152990 1871 64 0 0 6 0xe3424738a17714dc000b8fa9385c164abe4c8dc904bad8857e0605be9e43d30b3124b49b577d5bcc1ff27303c0492cc5cade4b7cdb9d869b2c11ab192ff7536bfa237d2435446ac0747) Kq
theorem oDV:oso 10 7 7 1950000 3030693:=
 ⟨_,_,_,_,_,oBu,((oCn.join (oCo.join oCp)).join (oCq.join (oCr.join oCs)))⟩
private def oDj:List Node:=hWO 1 0 10 19 64 1 11069761 0x2d6913ce21a92dfc1dea62b22d8f3968731ef72a1cc5b549a632aeec3c5667b7a755714c6fc6956d543667ae775898b2e1a4c400a9000c7ddf316220298d330b9e4e5dad6fbb6d131c8f7479c923c0f761c7662ab75d319097b1e20f693d33d646635b8b8b69de753d23ffd4c70f4aa6233fe27a1948a3d0c3a29e65f3b0f42de6279962c03cc00b700055d70f4291e07993cef3d097099e6485acf422448798011800081e09e63d8a4f41cca0798d81e3d0645d1e82e194f3152c27a098ca3cc44a39e81e3c4f409d5679800003d000001e600000f4000007a000003ccd35f1e867bf0f2 (hWO 1 775 11 21 44 21404 21986883 0x9f569dbb9f5605bb9f5565bb9f54adbb9f382dba9f532dbb9f5255bb9f516dbb9f5075bb9f33a5ba9f4e45bb9f4d15bb9f4bbdbb9f2e7dba9f48b5bb9f4705bb9f451dbb9f4315bb9f24fdba9f3e4dbb9f3b7dbb99887dbb98515dba97eb15bb975bfdbb96bcbdbb960acdbb95293dba9462adbb9364adbb92443dbb90e205ba48008ade3ba2f2630bae58782f91d9ea3af0a262231cd16d178040f53a43726239e46a6200000000397ef262 ([]))
private theorem oBv:oBa 11 7 7 153000 62905 925562 1665 9311981308184491906948:=by
 have hp:aa1 11 7 153000 62905 925562 1665 0 11069326 oDj=true:=by decide+kernel
 refine oDB hp Dp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev n4F:=Coverage 11 7 153000 62905 62905 62905 7 7 925562 1665 9311981308184491906948
private theorem oCt:n4F 1990000 2130544 0 7:=
 agreeS (xs:=hWN 152989 1665 64 0 0 10 0xc95a52822e4a411b49e8209bf22b779b165dc486d4ca0442dc811f9253044d9a45328041331ddb81f2375f41fd4b9fdc6ac6ccded6f8db340f52e7e8d671889b5d2c826276d4a1f6a47c578d36c1c1e3fbf5287cc4db133cd3d30533245d491ef824c4369a9ab000b6195247b110f0e729b96a27b8bfd479e9061) Kq
private theorem oCu:n4F 2130544 2329767 0 7:=
 agreeS (xs:=hWN 152989 1665 64 0 0 10 0xd24cbfe84562baec4308e329b44f185514b1243ad0d232f43d06960848f3441744348b9a873e53a65ffa3bf30d2da29dffce9e9bc595df88394b6892bf73696f8b38adcc1592ba1f7faccb0d2b223e8e4894ae8693e32eeae90b4e6ec9c529a151f5cae5a2d2058da8134a684254f284030265764b9bd27a0c0b1) Kq
private theorem oCv:n4F 2329767 2613989 0 7:=
 agreeS (xs:=hWN 152989 1665 64 0 0 10 0xdf1728a1560048923d49f8b93771583b6e2449ed4f52770c1dc7135ef9f979bea3c89bfa7b6cffb209b4de3f14f12696dbd8fee50a7959ea1f3c09746db5fc70351c1f659a511257453d6bc858e8d23a93f444943243561a44d04334ee350ea4a4cdd4730feaf3fd70e043a911daf4d7bbc297aa092a10c23ea08) Kq
private theorem oCw:n4F 2613989 2989246 0 7:=
 agreeS (xs:=hWN 152989 1665 64 0 0 10 0xeff78cffa052581130cb672f7b49fdf500e7a147cc02cab46ea4abd0c0b4f45ff2f4aec8ffa3804172e09eca30bd2b35bce77451b48790f1b336eaae4e3980ad4e2e0347084dbaa3cb5e48edf13a6a770b8360a700c78c85120abeab0500d82943aee1c47426bebd11b33dca31cab81b6a82da80666ecf7285507) Kq
private theorem oCx:n4F 2989246 3208969 0 7:=
 agreeS (xs:=hWN 152989 1665 64 0 0 5 0x3e6075bb6fb1a68900030f708f79d9245c23223e72b4c0d467d81954aada5c11c4a9afad9ef308ba8779fce52b298baa8efc5fa7ef7c43a2050a62e237c) Kq
theorem oDW:oso 11 7 7 1990000 3208969:=
 ⟨_,_,_,_,_,oBv,((oCt.join oCu).join (oCv.join (oCw.join oCx)))⟩
private def oDk:List Node:=hWO 1 0 10 19 64 1 11580406 0x72f5e99f8f0b4ccb527cf587a4cb8efe8c99ac5fd3d6590387bdb517336c97499caacf0f356ec9ecd34f7333eaa65c14d051ed99ec266c96f933002990031693ccd83c76674bea27a38a4c5c6e337ccf1f655ea23c283dd729599ea0e6ccc41d2c7a81580f64da86999672f2e0753e8f68c8e53342391998cb2f9ec625a8f52fbb67a9720a3d4b2fa9ea56678f529cb07b1401b3d4997f1ea49684f52300c7a90a2c3d47e8b9ec3b6e8f51be667a8d0763d460c29ea2c988f51476a7b093863d441f11ea1d068f50a2da7a800003d400001ec00000f5000007a800003d4d40a9ea688bcf4 (hWO 122 96486 11 21 42 22157 22820119 0x94bd054c94a0954b949fe54b949f2d4b949e654b949d954b949cad4b94b78d4c949ab54b94999d4b9498654b9497254b9495b54b94942d4b94ae554c9490b54b948ebd4b948c8d4b948a1d4b8fdbdd4b8e14954b8dbd2d4c8d24fd4b8c9a2d4b8c00454b8b55154b8a95ed4b89bfd54b88e8ad4c87bee54b868a8d4b852b4d4b3c2b52692fdfc9ee0000000023b0b1732f3c79ee174fe0f60bb3c07d2e8449ee2def41ec ([]))
private theorem oBw:oBa 12 7 7 153000 63306 925158 1781 9816875568045069509140:=by
 have hp:aa1 12 7 153000 63306 925158 1781 0 11579972 oDk=true:=by decide+kernel
 refine oDB hp Dp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev oDv:=Coverage 12 7 153000 63306 63306 63306 7 7 925158 1781 9816875568045069509140
private theorem oCy:oDv 2120000 2292116 0 7:=
 agreeS (xs:=hWN 152988 1781 64 0 0 10 0xd35b7e39456b45813528be64f4a17be55e5813808f7a2b0f1d1aa7c6082cda33c3de89a13f43348627446fccdcf5a21fadcff246d608458df13d6875c2f3c5bab4af05b37b4f4218e69ce3d95ca22df57803d085171f3590dabfa52bd09cf220fd25ccaa80a5502a3ef13c882fb8f2fc65ab69f1bf0a0f0a080a1) Kq
private theorem oCz:oDv 2292116 2547120 0 7:=
 agreeS (xs:=hWN 152988 1781 64 0 0 10 0xdeff424f7cd907dc2f29b76bf769dfefdb05ad944b9a66b8cdc742539902457392e6980f276d1943ccc8404bc0dba59c06da0c4b6dbf56d39836e94d10f633d2e995474252cd8a4cc80d79768adff43c8ff3629192f7597d07b694178634d623fcfad5486b417096ed7e3588e7e6350c97c3df77ab9d0d4a34235) Kq
private theorem oCA:oDv 2547120 2921656 0 7:=
 agreeS (xs:=hWN 152988 1781 64 0 0 10 0xf01d9a1e7a0f24e822ab252dfb9a02dc3f39fe56486ac0373eb89dad050524fc5296ac29b3a8398cdb41694bf4a42a8de9e720d78e9f7ed54c28aa6538b96ac0ac2b14c66949f29185ee458608779864f0d27ca298ef8c229bf1709980a8bfa83418e1b08a8b5e64405f2fe9f07d781513584d4151c70bca74fd2) Kq
private theorem oCB:oDv 2921656 3387245 0 7:=
 agreeS (xs:=hWN 152988 1781 65 0 0 10 0x20aeae53ece1c31a82fd9d7b640a5a0a5433f9ee0c5cb2bea3805e40ab12307e8e8b964422afee09ba5a434fe7b162c60e19fa581cee29e5e8e02c5878673edef406c9d35925874b05e167c0f85a2325a175b0e35e8314f66d34eabc4628521c6bac119e991e115b894dd9a46970f813c74b42ab3fc381108aad25fb) Kq
theorem oDX:oso 12 7 7 2120000 3387245:=
 ⟨_,_,_,_,_,oBw,((oCy.join oCz).join (oCA.join oCB))⟩
private def oDl:List Node:=hWO 125 0 9 19 64 1 11915097 0xea267f4e86a3f4e632bf35baec7d88ea2fae2223f3b3967772ca9e00ddd9bf4daef5f32b88a00ad01b77d5421f37ea98fa53c987dcf11bf4cb1edf3c78edf4c312df34ceb27d71fd2faba191f490e477623c2200af68bf4a935bf3212600081fbd779c563f45a1c4f93abc27d8d5a5f484ea5f332d627d316847d2ff1c7d2e7307d2cec07d2b3127c29c6e7d282767d267fc7d24d067d231927d213947c1f9627d1dc907d1bf4e7d1a1a27d183927d163c27c146747d127547d107e47d0e82c7d0a8307d000007c000007d000007d000007d000007d35d967d34e5a7b (hWO 124 97776 11 21 40 23734 24201418 0x96f6056096d9755f96d8ad5f96d7cd5f96d6e55f96d5f55f96d4e55f96d3c55f96d2955f96d14d5f96cfdd5f96ce5d5f96ccbd5f96caed5f96c8fd5f96c6e55f96e0556096c1fd5f96bf2d5f96bc0d5f95c4755f8f936d5f8f10dd5f8e808d5f8de09d5f8d2ebd5f8c683d5f8b89e55f8a8ff55f8975dd5f8836255f86ca2d5f3ce14a723069b9f500000000242831792fa849f417b4c0fb0bc0387e ([]))
private theorem oBx:oBa 13 7 7 153000 64246 922174 1721 10571247544064921373146:=by
 have hp:aa1 13 7 153000 64246 922174 1721 0 11914662 oDl=true:=by decide+kernel
 refine oDB hp Dp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev oDw:=Coverage 13 7 153000 64246 64246 64246 7 7 922174 1721 10571247544064921373146
private theorem oCC:oDw 2160000 2359005 0 7:=
 agreeS (xs:=hWN 152987 1721 64 0 0 10 0xdcfb404c514014333fc8ffb736ee14b5937c3db28fca39719dab7bfeae04a18a43f28d105f67017b2e519c62c520a2f114d8dacdaa89c6d65a4828aa1cb5fcec736b0f6b1751f225fd0d710ac276a20c16147c885cbb58ae9e04d0e3a9151d21ce8cd549457f3522e6f04748617ab51994b07d6eb320d1b213d48) Kq
private theorem oCD:oDw 2359005 2725573 0 7:=
 agreeS (xs:=hWN 152987 1721 64 0 0 10 0xee65bc800970367a326a65b13b2849a13dc8a7c4cc6a90580e9a0940a9a00f599398a031e79a4561ab6de0f9c4e3271372e50ed15516ffc7e638c9a5bbf8e7ce9f74fbd12d504a61a6be256d52016825b7c41296caa3842fe71f883fc44d02254ae5dfa5b5f4ad023f2040893630b78f9a74fae60f4c8ff24669f) Kq
private theorem oCE:oDw 2725573 3251517 0 7:=
 agreeS (xs:=hWN 152987 1721 65 0 0 10 0x20ebe0a436ae5e3303f18ce9e40d802a4d8e5c03989ab051337fa68be52a011bf492d5e0a54fd4aff5602385f4525ab97c99f69b791a384dea385996dc90be516d22f80049ac0b32d131d7b9c53615963967015d58da30f3c0a0f6243549a0336ad2a41e3eeb075b2d5fa2266d55ca63c0a722544dac4250c9aa2808) Kq
private theorem oCF:oDw 3251517 3565521 0 7:=
 agreeS (xs:=hWN 152987 1721 65 0 0 5 0x4586b21e9a122cb14003667d08930b90d442e7b150db6a47f50ff4250baa759c531a2d17bd61b90dd25c0c3e5f63459d59c42e79ae00bf7c47448332f77b) Kq
theorem oDY:oso 13 7 7 2160000 3565521:=
 ⟨_,_,_,_,_,oBx,((oCC.join oCD).join (oCE.join oCF))⟩
private def oDm:List Node:=hWO 1 0 10 19 64 1 13040611 0x2cdc13ea1b312f5bbb1274afa48fb160b51fb6467cebac992752a2bc3e549227e33f334e8f6869795178e7de48e09d713b8ce8009ec00c11c33ade33f9d128bc1f6dba4979b2fcd3ac58a67d88a390fd4fdf275a19d53a0fce81f5ef3cbef292367555750bc1bec23f21672ceafa992742fd4c7d973793ecb40b1f6571e4fb2a1467d943553e800a18004e154fb257b87d91f2e3ec889e1f441510fb1effe7d8ea893ec6e729f633c4cfb182307d8b2f43ec52049f4002800012c727d887253e83c831f61a8e4fb0b6a27d8047f3ec00001f600000fb000007d800003ecd8c09f66a8c4f9 (hWO 1 746 11 21 44 22042 23500620 0xa4189de7a417b5e7a3fafde6a415c5e7a3f8dde6a41385e7a3f67de6a410ede7a3f3b5e6a40dede7a3f07de6a40a75e7a4087de7a3ea8de6a403fde7a3e5ade6a3feade7a3dfd5e69dfdc5e79c780de69c14dde79b7085e69af315e79a3165e699921de798c445e797c54de696def5e795a66de6947c95e792f6a5e691717de7480032f33b9c8a750bb6607c2f7269f83ade4a7522ffb978175fa0fc39f14a74397d2a74000000003918d275 ([]))
private theorem oBy:oBa 14 7 7 153000 64781 988884 1896 11321507518501421227090:=by
 have hp:aa1 14 7 153000 64781 988884 1896 0 13040177 oDm=true:=by decide+kernel
 refine oDB hp Dp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev oDx:=Coverage 14 7 153000 64781 64781 64781 7 7 988884 1896 11321507518501421227090
private theorem oCG:oDx 2280000 2573695 0 7:=
 agreeS (xs:=hWN 152986 1896 64 0 0 10 0xeb38bb511dcdd80624a9d15fba599757f44c3dea88ea6b43ae7dc8cf685ba300a23a98dedf99750148219d41a0b0a5bb33e4ed1bac52b26b942c29524438dec374e576ea304ae24d6ede20f05ca22efdd192b891932b8284615070945f20ab23f2a7df79fc5be5a47db02ac8e5517794a6a62388fd260a8a337e2) Kq
private theorem oCH:oDx 2573695 3062451 0 7:=
 agreeS (xs:=hWN 152986 1896 65 0 0 10 0x205e21519bb12223e21d75d59402b40ad7da5c87c060adffed7e3e7ae3c714d4cd8b85967c8fa6dd90c84c95b5d170b03781f0dc9ce39043215c3d55b3edbd961418868e0aa487aaac1d77a1e697b6703aacb8ec5437a4f0b8b490083a732a25aa3e529ddc5e0fa54bf5dce4b5434033b420ef5325f7686c92a7d6c2) Kq
private theorem oCI:oDx 3062451 3711037 0 7:=
 agreeS (xs:=hWN 152986 1896 65 0 0 10 0x244ed81dca078d678021c501e475e6fdbdc6b89f2000b7120d8d76771040ff516f0016c872f185c868b13bc52e7060d5d4822b8c3f227c8a39820c1a52cdc4d16afc64aaa69183233d6158745e2eaaf7f6f2485a64c11709f910d2c4ff3ff4124c3ac060f4053d5b67a5b3a2498181e41509ab67a2a3ee1043af7577) Kq
private theorem oCJ:oDx 3711037 3743797 0 7:=
 agreeS (xs:=[⟨152817,1896,3743796,21046189012131845838,0⟩]) Kq
theorem oDZ:oso 14 7 7 2280000 3743797:=
 ⟨_,_,_,_,_,oBy,((oCG.join oCH).join (oCI.join oCJ))⟩
private def oDn:List Node:=hWO 1 0 10 19 64 1 12818750 0x73ed19e7975d4f2b58a0fb88ee8bef088f9e2c8b9bf259a387fdc69f3cecd3d9e4aa498f95846dfcd33c53c3e9b75ed4bff1fb9940279c87a13c0028200312c2cf38003e784b7427e381695f2da7f4f31bde1f92357c3fd5c8c9e694e4cf0404247d7edf8fdcc0cd9e55dccaf472a20fe88fd53cc04839e0c4b79fa5f244fc2e4f27e9653a3f0ad499fa533dcfc283847e933cc3f094061fa466fcfc21af07e8fedb3f079081fa38cacfc1abc27e8c6bc3f05c7e1fa2a678fc136e27e88be63f03ea99fa1b698fc0b6907e800003f000001fa00000fc000007e800003f0da8c9fa6b6a0fb (hWO 125 97252 11 21 42 22817 23959107 0x9968d575994c3574994b5d74994a75749949757499642d7599474574994615749944bd74994355749941d574995bf575993e6574993c7574993a55749938057499514575982d4d74927d1d74920e55749194f574910fc57490975d758fdb15748f27d5748e60bd748d82d5748ca44d758b7425748a3a8d7488d7ed74874555743d2f8a7d308c81fd00000000245331802fd2d9fd17a060fe0bee20822eea99fc2e78f9fc ([]))
private theorem oBz:oBa 15 7 7 153000 65194 947067 1921 11763225696755025439961:=by
 have hp:aa1 15 7 153000 65194 947067 1921 0 12818316 oDn=true:=by decide+kernel
 refine oDB hp Dp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev hWy:=Coverage 15 7 153000 65194 65194 65194 7 7 947067 1921 11763225696755025439961
private theorem oCK:hWy 2320000 2771570 0 7:=
 agreeS (xs:=hWN 152985 1921 64 0 0 10 0xf820e0deefa7b3b91b4a929c7d016ad90d7703ab88d28fe68f228188f6782506a234a1b493c1174c2ed64a93b08927dbe0ec9436baeb8fa8ae2169ae563a5f9d177e7d4f248a7a5c051e80898d10b42d81d29e9538bb9a3f8ce208fb8818a4a4dc0be51d251ee23c83f429291a7a38ea6eaff20192370a1a3f7c5) Kq
private theorem oCL:hWy 2771570 3472827 0 7:=
 agreeS (xs:=hWN 152985 1921 65 0 0 10 0x23578081f11adcd64061a7edd4562aed7ee8c689b426b35eaf881ec07292e5f235042637f490da25d2a3699bece084c3c07e160ce9a8c7c5a02c1e18104cc218ef1d8c27a1edc3c2f511482edaf871b2eaf2d0b15d031d037101e7d07b906b158b71b25fd5d6fddb208e6be29d6289fbf19b37878d9745ac71ab967a) Kq
private theorem oCM:hWy 3472827 3922073 0 7:=
 agreeS (xs:=hWN 152985 1921 65 0 0 7 0x13147e6518afc3537000ef62625d07c7cabb03e0bc001d82a1caf03e69514bceca4003a31ee932144a241959828800710c912365eedd5b3d69cf000de991e4139040416d66a2e095b6323476bfc61612f9381c12b5e200) Kq
theorem oD0:oso 15 7 7 2320000 3922073:=
 ⟨_,_,_,_,_,oBz,(oCK.join (oCL.join oCM))⟩
private def oDo:List Node:=hWO 1 0 10 19 64 1 13022481 0x76033a13a7f0d08b9fcd018b2dcc1f2c01a12d757c065a68080e06a3426efa6a14ae848ff5dfca04d76e9423fd1a609518b203a0c3284cc7cb42002830032145d0987bc2844d08680b909d60ae93bd0b21d660323aa24057642a12a260d0841e1c80814e3024d7c6a1165bab04742a1018b9af42419e1a10c8f2a0461319012f1f88096cf4404b059202550c90128eec8093a8240496a920247fad01226aa81104694047b302023a08d011b36c808cb1b4045e28a022b57d0113c888088f05404400c2041c03d010b93c808000040400002020000101000008080000404ddfa2026d89100 (hWO 128 99636 11 21 42 23229 24376702 0x9c0ae58d9c09f58d9bed358c9c07f58d9beb158c9c05a58d9c04658d9be73d8c9c01958d9be42d8c9bfe458d9bfc6d8d9bde9d8c9bf8358d9bda0d8c9bf3458d9bf0658d9bd17d8c9be9d58d9af3fd8c9438a58d93b16d8d9302458c92784d8d91a8458c90f84d8d9017058d8f017d8c8e008d8d8ca8ed8c8b5a1d8d89c1358d3e149a86316eaa060000000024d121853099f205181ae1030beed8822fde32062f3b3a04 ([]))
private theorem oBA:oBa 16 7 7 153000 66369 836970 1841 12744054985634077310627:=by
 have hp:aa1 16 7 153000 66369 836970 1841 0 13022047 oDo=true:=by decide+kernel
 refine oDB hp Dp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev oDy:=Coverage 16 7 153000 66369 66369 66369 7 7 836970 1841 12744054985634077310627
private theorem oCN:oDy 2380000 2966789 0 7:=
 agreeS (xs:=hWN 152984 1841 65 0 0 10 0x21775c71eb41af91c42d6a2824193c4d774896ae34a3aba5f981c056aab77d25cd94255ace8fe41566ea6886ac927ca530a5f7af8d0c860a8f125f1448b23dd866bbe77e3cd2cb9a7455b79cfd8a467ebff4b1b84c45a6f21689f4a773068437096c2c1e11305b1092d4e426c929f46bbc0e94ee3d351d70d924cc6a) Kq
private theorem oCO:oDy 2966789 3964552 0 7:=
 agreeS (xs:=hWN 152984 1841 65 0 0 10 0x27ee756934b90da280c9e3f43ce0e10d8738abc6dc11ba66dc98d3dc6238bd8ead85270e99f2b1e97e02e0c91f7106da0b0a493772cfc581a21e2d9a485ac84fc5f5f55174b5c5b3397af8eeda39dd72ae7738a9653d511a8e54411e70ce26152c6968a2e9d5fa1f6c19c763798564dc45678d80c55ddf848b2ee40f) Kq
private theorem oCP:oDy 3964552 4100349 0 7:=
 agreeS (xs:=[⟨155446,1846,4100348,23520245960363858830,0⟩]) Kq
theorem oD1:oso 16 7 7 2380000 4100349:=
 ⟨_,_,_,_,_,oBA,(oCN.join (oCO.join oCP))⟩
private def oDp:List Node:=hWO 1 0 10 19 64 1 13865558 0x2d979406247730bc2f7686b2a5b029647d20771a9d0fb2e4a872a95a3fd5afb81b4bb550ef930d8352bfc81e59c0a1b1cac50c009c000c325343df1faa192b37a04ddab984b46b343c5fd68108b8c105516ba86a2b5f438fce4201f1d3c0d299de8655b58c19bf2f40e1708d0efa9d6862ff0e81972ba408b39a20456de90229f16811422d404009c8004dc3902255068111dc6408886ba0440ee5021ecd8810e8f34086da6a04335f9021807a818b15c40851402020026c001296e81086344083bc9a041a365020b40c8100dc840800002040000102000008100000408de91a046de3101 (hWO 1 739 11 21 44 22669 24420424 0xa8b84612a89b1611a8b55e12a897f611a8b1fe12a8945e11a8ae2e12a8904611a8a9be12a88b7e11a8a49e12a885f611a89e9e12a87f6e11a8977e12a877b611a88f0e12a86e6e11a884de12a8633611a8786e12a8556e11a8690e12a58c36119d429e129c4946119b6a56129a3b4611991db61297a736119635f612945f1611498243093cceea870bfcd0803057ba063c029a872399018217cbe9033b1df2873a8a3286000000003a063286 ([]))
private theorem oBB:oBa 17 7 7 153000 66622 831650 1645 13425575354395692201910:=by
 have hp:aa1 17 7 153000 66622 831650 1645 0 13865124 oDp=true:=by decide+kernel
 refine oDB hp Dp Dp Dp Dp Dp ?_
 intro q hq ht
 change 3≤q at hq
 interval_cases q<;>decide+kernel
private abbrev oDz:=Coverage 17 7 153000 66622 66622 66622 7 7 831650 1645 13425575354395692201910
private theorem oCQ:oDz 2480000 3213447 0 7:=
 agreeS (xs:=hWN 152983 1645 65 0 0 10 0x2359d0181cb993fbe5cd8844345dea4d17b0a374a4cfb00f7f8a11a94b22a447eb19f5e2cf310dee0fbe99224683aeb875ca155f3a24e46500e472d62a7341fb58e05d2abe43ce5ab8561829615ccb33c069b207556bb6ffb497b13617dad948aa45b41f6582f8529f4e9168f53e563bdad8f179c3aef1991aa67ebe) Kq
private theorem oCR:oDz 3213447 4177877 0 7:=
 agreeS (xs:=hWN 152983 1645 65 0 0 10 0x29a5f5a8abf6aa368285fdfea52457a0aaebac4518653e8981a0e1789d2de827290f678c3a33dd2eff07154a8df1ececfd2a74185c11ec3a52be48dd0e614d85e1869e0f1f9bc91b8fa3b990c9ffa31ef98d81136faf672b7a6131c827e7e2288d7969a49c47332ea532e1a5e19f9ccc788c214c562e1b88b9b2018c) Kq
private theorem oCS:oDz 4177877 4278625 0 7:=
 agreeS (xs:=[⟨152415,1645,4278624,24374846399665557206,0⟩]) Kq
theorem oD2:oso 17 7 7 2480000 4278625:=
 ⟨_,_,_,_,_,oBB,(oCQ.join (oCR.join oCS))⟩
end aaa.adH
noncomputable section
namespace m70
open ProximityPrize.Benchmark aaa abk.Protocol abk.a5m abk.a5m.Orbit
open aaa.Raw aaa.aaq aaa.adI aaa.aeP
open scoped Classical
local notation "baseK" => AlgebraicClosure K
local notation "extK" => FractionRing (Polynomial baseK)
local notation "embedK" => algebraMap K baseK
local notation "sitesK" => ajD extK embedK
open aaa.aap aaa.adH
def oBc(b _u:ℕ):ℕ:=131071*b
def osp(b u:ℕ):ℕ:=
 if u=5∧b=15 then 2104000 else
 if u=6∧b=2 then 1391000 else
 if u=6∧b=3 then 1570000 else
 if u=6∧b=4 then 1650000 else
 if u=6∧b=5 then 1750000 else
 if u=6∧b=6 then 1770000 else
 if u=6∧b=7 then 1810000 else
 if u=6∧b=8 then 1890000 else
 if u=6∧b=9 then 1950000 else
 if u=6∧b=10 then 1990000 else
 if u=6∧b=11 then 2050000 else
 if u=6∧b=12 then 2120000 else
 if u=6∧b=13 then 2160000 else
 if u=6∧b=14 then 2230000 else
 if u=6∧b=15 then 2300000 else
 if u=6∧b=16 then 2340000 else
 if u=6∧b=17 then 2390000 else
 if u=7∧b=9 then 1930000 else
 if u=7∧b=10 then 1950000 else
 if u=7∧b=11 then 1990000 else
 if u=7∧b=12 then 2120000 else
 if u=7∧b=13 then 2160000 else
 if u=7∧b=14 then 2280000 else
 if u=7∧b=15 then 2320000 else
 if u=7∧b=16 then 2380000 else
 if u=7∧b=17 then 2480000 else
 (b+u)*178276+1
def otp(_b _u:ℕ):ℕ:=2
theorem regions{b u h:ℕ}(hp:osn b u h):
  oso b u u (osp b u) ((b+u)*178276+1) ∧
  (oBc b u=131071*b∨oso b u u (131071*b) (oBc b u)) ∧
  (otp b u<start u∨oso b u (otp b u) (131071*b) (osp b u)):=by
 rcases hp.2.2 with ⟨rfl,rfl⟩ | ⟨rfl,hl,hr⟩ | ⟨rfl,hl,hr⟩
 · exact⟨oDE, .inl rfl, .inl Kq⟩
 · interval_cases b
   · exact⟨oDN, .inl rfl, .inl Kq⟩
   · exact⟨oDO, .inl rfl, .inl Kq⟩
   · exact⟨oDP, .inl rfl, .inl Kq⟩
   · exact⟨oDQ, .inl rfl, .inl Kq⟩
   · exact⟨oDR, .inl rfl, .inl Kq⟩
   · exact⟨oDS, .inl rfl, .inl Kq⟩
   · exact⟨oDT, .inl rfl, .inl Kq⟩
   · exact⟨oDU, .inl rfl, .inl Kq⟩
   · exact⟨oDF, .inl rfl, .inl Kq⟩
   · exact⟨oDG, .inl rfl, .inl Kq⟩
   · exact⟨oDH, .inl rfl, .inl Kq⟩
   · exact⟨oDI, .inl rfl, .inl Kq⟩
   · exact⟨oDJ, .inl rfl, .inl Kq⟩
   · exact⟨oDK, .inl rfl, .inl Kq⟩
   · exact⟨oDL, .inl rfl, .inl Kq⟩
   · exact⟨oDM, .inl rfl, .inl Kq⟩
 · interval_cases b
   · exact⟨oD3, .inl rfl, .inl Kq⟩
   · exact⟨oDV, .inl rfl, .inl Kq⟩
   · exact⟨oDW, .inl rfl, .inl Kq⟩
   · exact⟨oDX, .inl rfl, .inl Kq⟩
   · exact⟨oDY, .inl rfl, .inl Kq⟩
   · exact⟨oDZ, .inl rfl, .inl Kq⟩
   · exact⟨oD0, .inl rfl, .inl Kq⟩
   · exact⟨oD1, .inl rfl, .inl Kq⟩
   · exact⟨oD2, .inl rfl, .inl Kq⟩
def os3(H:ahI baseK):ℕ:=
 aab.width (MvPolynomial.map (algebraMap (Polynomial baseK) extK) H)
/-- An unresolved prime must lie in a specific half-open altitude interval
and exceed the certified width threshold for its total degree and index. -/
def gaT(H:ahI baseK)(h:ℕ):Prop:=
 osn H.totalDegree (Raw.index H) h ∧
 oBc H.totalDegree (Raw.index H)≤altitude (131071+h) H ∧
 altitude (131071+h) H<osp H.totalDegree (Raw.index H) ∧
 otp H.totalDegree (Raw.index H)<os3 H
def osj:Prop:=
 ∀{f:Family} {D:Polynomial baseK} {S:aab.ajz baseK} {R H:ahI baseK},
  aap.Trace embedK f D S→ bgO embedK f R extK→aTz f (sitesK f) R H →
   gaT H D.natDegree→False
theorem osQ{f:Family}{D:Polynomial baseK}{S:aab.ajz baseK}
  {R H:ahI baseK}(τ:aap.Trace embedK f D S)(g:bgO embedK f R extK)
  (hh:aTz f (sitesK f) R H):gaT H D.natDegree:=by
 let _:CharP baseK 2130706433:=charP_of_injective_ringHom (algebraMap K baseK).injective 2130706433
 let _:CharP extK 2130706433:=
  charP_of_injective_ringHom (afd extK (F:=baseK)).injective 2130706433
 let _:Infinite extK:=Infinite.of_injective (algebraMap (Polynomial baseK) extK)
  (IsFractionRing.injective ..)
 have hu:=(aap.aay hh.band).2.2.2.1
 have hp:=oDA τ g hh
 obtain⟨upper,lower,width⟩:=regions hp
 let d:=131071+D.natDegree
 have hd:d≤131961:=(Nat.add_le_add_left τ.short 131071).trans Dp
 have hm:=aFu d hh.prime.ne_zero
 have hlo:131071*H.totalDegree≤altitude d H:=
  (Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hm
 have htop:altitude d H<(H.totalDegree+Raw.index H)*178276+1:=by
  by_contra! he
  exact hh.high.not_ge (bgO.aTt hh.toRich g (Nat.le_of_succ_le he) hd τ.fits).le
 have hq:os3 H≤Raw.index H:=
  (aab.ahg _).trans hh.full.index.le
 have hx:altitude d H<osp H.totalDegree (Raw.index H):=by
  by_contra! his
  exact τ.osO g hh hu upper hq his htop
 refine⟨hp,?_,hx,?_⟩
 · rcases lower with eq | aXv
   · rw[eq]
     exact hlo
   by_contra! hy
   exact τ.osO g hh hu aXv hq hlo hy
 · rcases width with hs | aXv
   · exact hs.trans_le (a5D hh hu)
   by_contra! hw
   exact τ.osO g hh hu aXv hw hlo hx
theorem m8n(done:osj):oBb:=by
 intro f D S R H τ g hh _
 exact done τ g hh (osQ τ g hh)
end m70
end
end
section
namespace aaa.bdV
open adH d8w
private theorem v0:anK ⟨13,6,3,1,2,2⟩ 3 1703923 1854277:=
 d8y 1750416 [(fef,169235,[0x2f71b4e5716756568ac38f017d6f3b2fe902f3d5d41a5bb5,0x80b1987280e88c06571cf6b2b05d97b85d986edee9634d925000096c3916a59e5aefd345c2215d91a82ed,0x41015933f086f202bc577b72597b97122f46cc82dd7968da52c39320cb8cf72c46b231d5d89a9fd1,0x2f35101ce2cde2aed2c3947283d47e189f633455da1ab58f])] Kq (
 d8y 1782950 [(feg,167452,[0x8295da8e55f7f804590f34631ff1f9905ef89ef3273ff9a620000260399917ec02c4c4ab7e755e39acbe7,0x2f7f59f10f85c3201a039ab7dfaaa053b6bc4c55e49adf04]),(feh,78550,[0x287629a06e1bea0c20030a52bb646dc8ddd27ca7cdafbee,0x2877c4363fffb36520030ad567439987d3ec8ca7d1b05e7,0x5052fc79885b7ed800002e0030bd000a0fdb5dd5c38a7e5b18ad,0x503f32302f11d1200000260030c994dde5ef56200b0a7edb2807,0x2827b677c86fecc1a0030d3ba25fa8af5965f0a7f1b34a5])] Kq (
 d8y 1797614 [(fei,78550,[0x50338673b7cec82c0000260030df25297da06977100a7f9b424e]),(fej,80836,[0x51f7815061be98f6000016003122b136f4b5ed5f6eca7f9b5159]),(fek,79745,[0x705bffea8da10000a118ff559d277dc051b745c1db5dcde400001e003136fea80e6b5ad7644a805b5c13]),(fel,79745,[0x519a0139fa3c417800001e00313c9c8ac9a3f2abdfca809b62d4]),(fem,79676,[0x708b9330c17d400039c576df9e3aed4051d9df6946e6a8e800000e00316dced91f60ef4e230a825b6993]),(fen,78822,[0x70a0d213f23600001865bef6238eeec051e952f73bca0e4c000016003171b49565fd6e39474a831b6ded])] Kq (
 d8x [(feo,79253,[0x3173491a8713874be30a839b71e9]),(fep,181741,[0x568d3a236c2daf7a3d218309b79fd]),(feq,180949,[0x569b27c117248810c24d830db843d]),(fer,78732,[0x3181219619ba1356598a865b93d7,0x319170d61aa71aa3f70a871ba7eb,0x319bd8f2f2322ee1d9ca879bb4b7,0x31b40c10e97abf51e50a879bd24b]),(eQY,77122,[0x32167aa53304ceebb20a8e9bf917,0x323568d797b13ab927ca909c1eb9,0x325a4bfc4ee997f04c0a909c4b44])] Kq)))
private theorem v1:anK ⟨13,6,3,1,2,2⟩ 3 1854277 2160000:=
 d8y 1981065 [(efg,75669,[0x333a6b94f49969dff60a9edc9133,0x337118cfe559d600ed8a9edcd1ce,0x339bd2077995ea986a0aa19d043f,0x33b9d7960c228d25a0caa41d2792]),(efh,76240,[0x349f837255f0a26f6cca501d4728,0x34cbb63800c0a8288cca501d7b72]),(eI2,76240,[0x34be4cb1d79136e3020a541d8526,0x35026a3d41c5c6d5d64a541dd58a,0x35581c63805608e7008a54de3a88])] Kq (
 d8x [(eI2,76240,[0x356547626071b1f96c0a57de4a7a,0x35cf4a128785d084970a57dec69b,0x35e031ac835ebd91fdca5ededb0f,0x362188ac85755bfa140a3b9f2471,0x36551521198af7725c0a5d5f62ea,0x36a4fba50758d3259aca38dfbee7,0x36ada7599f3b504ba68a449fc93f,0x3705948197a387a8584a3da03002,0x376b70c2ac32d263848a0ca0aa2f,0x140037ab9cf45e2fd1a0ce8a0ca0f57f])] Kq)
theorem fdZ:anK ⟨13,6,3,1,2,2⟩ 3 1703923 2160000:=(v0.join v1)
private theorem v2:anK ⟨4,6,3,1,0,0⟩ 1 524284 1314311:=
 d8y 898599 [(fes,70384,[0x1f363459e972b9dd5d4c6309bf29,0x1fde1a62726cdde66d8c2c0ab4f8,0x5b8c191cfee8be80e0203341fe0957fc8d7b4c16cb3009,0x351b7669fafb77da006872f562a46028a0e020aa7da58dc318cc2fcc16cbdd58,0x20d3eff91522d8bff50c2b0c1aae,0x2144326266eae713018c26ccbbcd,0x2168fe25d2292c2dc50bc68cf0dd,0x21a7324ccb9f043066cbc28d4c98,0x2004bcebf60155d80050b126359d791f70e021e4e60f2c84850dc4cbb38da6ac,0x1ea09fdbe3a227178e021f1139e1d17512f00cb630db626])] Kq (
 d8y 1012170 [(fes,70384,[0x1e8f10ad929cc78b8e02211e37521dc2fa92a0b644de697,0x131aacddd62084d18e0221e5f3ba3f53f7700cb88cdf9cb,0x8526f962d3914e820171f73835f9c01450e0224ceec217f825f1f94b7d8e3dcb,0x32ff27ac293d40060e022670cee819471a8240b26ce6304,0x108c0dd85cbe32bcc030e98776e2e8e7e50e02289d49f7cc1d16ffa0b2e8e9647,0x207dc2f5c6874c790e02291e2396132c7122b8b624ea256,0x237f8cca38fd79ad0e022bd6d3cf807a296a58b5a4ee1dc,0x47b778f99118a5fd8e022d2b03d502d22707f0ae9cf017e,0x1d17dc599c4c4c0800613584b2b6e0543d0e022f5d018eea2ad41f28a9b8f3617,0x3f308344faf006aa8e0231f7b62581a0b10b40b074f71c9])] Kq (
 d8y 1138006 [(fet,70644,[0xccadc6bf3dc91455000194e02388b8ee073f40b3ed8a9b8fb19c]),(feu,71221,[0x6d519b2dcd8c4f7f0e0243e21db4727fb3b514aa74ff316]),(fev,71544,[0x6cc03f1892218fe50e0249241ea0c1b3569818ab50ffd00,0xd965ff0ef432504c00007ce024c875b8c1bfee05008ab7904832]),(fex,71891,[0x2b831859d043baab00cc0adf96d31e2b3c000134e02556b91d8c2ec45c340ad050967d,0x55f4aff18a123cf08e02592e947dee5454eda8aea10eb6a]),(fey,72536,[0x303bd5ccb6b9b5550e02640603c49069f66948b38d0fc67,0xa27e382fd41b75e203da93027b539eae78e02688506b053e1194ed4b28515d55])] Kq (
 d8x [(fez,72902,[0x7e572f644fd09f3a000044e02741d25fa477d1f7b18b33d1c034]),(feA,73774,[0x2ea479a14a4aafcb8e0282c82c2305f1431dc8b6b11cc83,0x53bc821b3872f92002f36ec298cac5d170e0288251e2de48fd9de54b6d9239f0,0x320176ea560ff79c0e028d24da5e618537eca8b6cd29f2d,0x2bddfffc5415eb5b0e02921a19ec8adaf4e900b785303ac,0x2b1664644af9f8e18e02959bae1d881829522cb7b934a31,0x2f24cc02a36c84da10029829c9c3164e0163c4b06137aba,0x31c0a1dc32107c970e0299603f055e82db0958b74d394e5,0x2d5a88a65d7e72d610029c1f2347f5b509cad8b0b13ccf8,0x2c18c450af47e28190029f43cd86ba9d9517a0b0ed40e06])] Kq)))
private theorem v3:anK ⟨4,6,3,1,0,0⟩ 1 1314311 1650000:=
 d8y 1388700 [(feB,75627,[0x327e144080c9d94f9002c3c5cd08d02c11a9dcb43d446ce,0x4a093f948650babc0339262d2a0cec8241002c79ebb184615eb0694b45149072]),(fbL,76240,[0x3168f66aa301afa99002d5838dc3ca006327ccb5e54c62a,0x61c0b258e0861390000065002d9eed962ca4ddb473cb621517ef,0x4dc99b91d950d79d9002db793ddb9d9f00f6bcb3ed5309b])] Kq (
 d8y 1508176 [(fbL,76240,[0x34772c3e265c366d1002df51e498108c5fc9b4b61557be5,0x198db8d5387b6ce91202e1bcc5f14f3022a384b2915a3eb,0x2cb6fbdac20ec10f1202e2fec7918ec400ec18afa95b9ce,0x60e62213fdf2ee9e02d41360717ca0a791202e4c627dde680e10280afa95dbcf,0xafcec476931c9d81202e6320ec6c33fbec2dcb5055fa2b,0x1d1b15f6f766ea86010713517c332ef079202e9a37a80a2ad2c1a60b45563ac9,0x2f98adf60c1b55d31202eb7bfcca0ce95e3f40afa165b87,0x31373e807157a66a9202ee3d1b30194a874f18afa168f71,0x30c412551c5eb6079202f145f12513c3d7cf64afcd6c8ee]),(fbM,76240,[0x32f59bc15ed787799202f344bf27c8826260c4afed7034f])] Kq (
 d8x [(fbM,76240,[0x227f1faa7514b5f01202f4111e6bdb23c1cf4cb23d71351,0x2422fde79ce5f3631202f7ce79c83f4d7efdb8b22975949,0x2f3b8d5b1775eb571202fb7354cd882fe6c2d8b0a179d77,0x2ee672e90f45c4099202ff013669f8b8a2c9ecb0d97dfa7,0x3027b2cf32807d13770b09d82040,0x3067017ef5e609f1ee4b0bd86b5a,0x30a55c5393f359fa3ccb0498b38f,0x30c0f9451c86194d5f8ae658cf79,0x30ecfdd5af4fa9fbe38ae65903d1,0x140031106736ad2494dff84ae2992d4f])] Kq))
theorem fd0:anK ⟨4,6,3,1,0,0⟩ 1 524284 1650000:=(v2.join v3)
private theorem v4:anK ⟨5,6,2,2,0,0⟩ 2 655355 1332482:=
 d8y 917376 [(eYE,66472,[0x15fde3481e70da8e01e739d96bb4ee66dbc4a434c00de,0x1edf0aa374cb9e1a5c0a38ccc302,0x1eee168386f8b8e7b60a3d0cde3a,0x1f11fae04a1afccedb49fe0d2060,0x8dc79b3c863608e01f1d216395c3ac123ec9f80d351e,0x205f55da98758b40004e2185774f1a508e01f4c82941f4081d44cc9f80d8c6e,0x853939f75952190e01f582f93e4e72229e349f78da1e3,0xd023461bbda8b40e01f8b35edfb809b42e5c9f78dff7f])] Kq (
 d8y 1072631 [(feC,67806,[0x29020083d38b380e020b6ff91a1360f27224a22ce2305,0x4f2722d3c03afd0800db428faf3cbdd3a8e020de155ec17890c35e49f7ce66e4,0x11d82c446a51e1e28e02103bd357ef12a9669c9eb4ea88d,0x3eb36962aa78bbc28e02114dad11f435da279895b0ec809,0x2b9c0c5e131aaf778e0212cdf752055e5db5409994ef178,0x476f1dec69e694778e0214fdb9739a55191874940cf30fb,0x48c2b2da3c95d3fe8e0216ed0582e4bfa7338093d8f67ce,0x47497d3094ef225e8e0219d27fcf5982a36408943cfb945,0x48df2e4187ecf4ea0e021c593969db54f9fbd894010007a,0x1143793e57bafd1900487b2bc6b79923670e021fb0b3ebad803af030943105df6])] Kq (
 d8y 1142955 [(feD,68532,[0x4d0739cac5b9c5728e022e2f28248834bfb39095bd0b18d,0x9c6554d4a22beec8000024e0231c9336d4edd8459f095bd111cc,0x9bc5a321d183525e000024e02355298dd57a8028ec495e1170aa])] Kq (
 d8x [(feE,68887,[0xb96584c947c4671804e58bb5abda33bca0e023f8a8e78d89cc7c68897491cfc2]),(feF,69287,[0x1deeb2c2c05818140e02466cfb48fbf703cacc9cb51e300,0x46e7b0cdd4870f34026c02ffc7dd0f25b0e024aff547362f5741d609c0525920,0x28ab906b661dec6201dcfc121a5a8177c8e024f9c8e500f0155dea89cfd2d04d]),(feG,71203,[0x2047134e17b1a3228e0270dc26a7e2edde5830a051331d6,0x19a5e82596ff907a028e1d8a577b357d40e0274b660cfbf863e9d009fad38cf1,0xfa5e8797ea4ecf1c0545a9eb59f80bfbe90027874875dfdb035f1cc96b93ee1c,0x1cb9ba850996e7b5c0b31ab600445d22810000550027cbdb4f05840014298966d45501])] Kq)))
private theorem v5:anK ⟨5,6,2,2,0,0⟩ 2 1332482 1750000:=
 d8y 1538059 [(feH,71535,[0xb05cac9226e51ef8051dce7af7a62813e900286b23fde4bc447f49c97ed4be6c,0x553ea5d72683568390028ad77c9ac5c654bdd097c952069]),(feI,71901,[0x3d2cfe9a631891c202ee629fdf5ffe5c0100297c995199ce0e467dc9c8559802]),(feJ,72295,[0x22b6330072fec93c02902f1caba11d45f1002a3c413e4ddf09172489df960d43]),(feK,73504,[0x2407afa050d611849002b7f1a414f6556a1604a039615e3,0x30c03fd8b06f735d1002bcdbe46304c5b752909f5d6801d]),(ee9,75102,[0x293c0e9daffe55721002e0674da4e58a788660a3d56de64,0x2e554c5193cd5511664a32d74448,0x2e7f22983c9d897afa09e6d7780a])] Kq (
 d8x [(ee9,75102,[0x2eba4ac9a6736b99d909e6d7c6ad,0x2f04282cd8bb54067209e9982942,0x2f51aa2749e2dd5152c9ea988fcf,0x2fa69a12951f831c35c9e058fe0a,0x2fc87ee5c8562ee84609b7592523,0x300a1b44176873874809b7597ce7,0x305b36a4add606ecac89cfd9ea8e,0x30b5190a8b75c8018509a69a6073,0x30f1693a58aab955f409e69aafb2,0x140030f4bd37bdd6b3b2fc49e69ab3ef])] Kq)
theorem fd4:anK ⟨5,6,2,2,0,0⟩ 2 655355 1750000:=(v4.join v5)
private theorem v6:anK ⟨10,6,2,1,1,1⟩ 6 1310710 1865885:=
 d8y 1564075 [(feL,92968,[0x330da50c606342149002cd874b2b2d2a27e614b3c55a91b,0xa71535c06d6b25ff001805002db2697a0d6538f6b70b19d680ff]),(feM,227111,[0xa7442c37ddc35db8110397273e00e9ccf5220ad77856e38e,0xa36d16a37a19d28511039bce0cb9947fe7d6839785d7264b,0x14b4267b6a896f4bd800011503a177986dc58eb55f915785d776a2,0xa70b10976d595ac71103a3d0c6c4d1ced9bdc91783d7991c,0x1bae8da1bf5c2d861923a812a5f1cfb49421db5e5ca020fbdd000e7623a88fcb5205684e4891d5d257ddaa])] Kq (
 d8y 1636000 [(feN,227111,[0x1a9933f12c13dcc551ce3dddbe7cbcd0935825c6abb15ab5f800006623ac915cf4d0b29c8a7155f09823b9,0xa3ecab42ff759fefba23ad8665d2c495fb048255cb5832f3,0x1c070abac700884506091dd33c29e659946236594ae91d2fb500003623b16d44e3320a14ec6ed5d2d86b5b,0x13b8de88477ef9e46f00003e23b48aa183faab555ce255df189851,0x8f8e19c4ad4a72b06223b5abff5cbabae676d515fd18a88e,0x7e61b09e27471c903943b84b7f1af7081ab646d62298ce78,0x88c43f98c62641fed943baf1324920e0b62076961058f69f])] Kq (
 d8y 1711932 [(feO,96803,[0x59c2d671e070237a14033ad861d6446e879e44aaa99142f,0x2d948b3c1ea7e0103919818d2235fc805b2916783d4f9aa594033d82ce54bde3f67b00aaa9942da]),(feP,93453,[0x54fd85d8141c152414034b9e2f0bdb0dca4910ac1d97245,0x2689c15ca20e400b98868f969ddf35c04d1382b9441c79ba94034f6b7384fdcaf470d8accd9b38e,0x32bc5bfb3db1f00b140350429274ec02f6475caea59c2a6,0x328f15a5b0009abe940355ac83384ae2aa0fb8aee1a1f3b])] Kq (
 d8x [(ewc,86259,[0x65e3c23ee116f0611403a22f86d3da869c8fb4b14da46a1,0x615b40af82f0245d9403a6c521b96507f2c9d8b1c5a8c4d,0x3e202271a53741781403a8753b9124b36af510b411aa7ab,0x21137dd687574004698c027b021e91604226fbad0eae67789403af03fff94ca6681a44b411b0a95,0x3c2c1c8fbbad7d551403b5d5eb9d063854fec8b4b5b7187,0x400a0042566da8831403bbce986cc65ec39210b4b1bca7c,0x3b04b9b5453d5d583603bd4d3cb10531f3a6bcada5be032,0x6accc08954a9f95a03be6be88adff8e571603c1af597b448a91d18cadb9c23de,0x56e6920bd78dc5c803bda56e6895b516c9603c72e607a8103da33e4adf5c789c])] Kq)))
private theorem v7:anK ⟨10,6,2,1,1,1⟩ 6 1865885 1990000:=
 d8x [(ewd,87141,[0x475343ca2ad671310002a5603e2389399df30d693dcb295cd96d]),(ewe,88207,[0x3ddad128dec380261603fb313773eddbdc08bcb119ce253,0x4092a973dc2a43a616040310587368956f8598b119d539e,0xbcc7765318c254c04811edc054476bf916040ae6193599ee80567cb0f1dc263]),(eah,89626,[0x3f73661be722f886ae0435ef61dc167b9cbaf0ac69e4030,0x424536cc76e04632e0437e321342af2b7e5ccb321e597f,0x159c689b578fdab80087f740e427b49b0000016e04382cdfed2c6166024cb321e5d6f])] Kq
theorem fdV:anK ⟨10,6,2,1,1,1⟩ 6 1310710 1990000:=(v6.join v7)
theorem fd5:anK ⟨9,6,2,2,0,0⟩ 0 1179639 1950000:=
 d8y 1328544 [(feQ,70204,[0x1b224071d326e35f0e025baae98a01633711ac9d552e894,0x1b2a32b1b87957768e0262457bcd3fa3ba62889d7938e22,0x1550cf7bdd2001c790026361ebc20098df3f8099a93aba6,0x2f78b76bff9fe60001a4d01476ec1afc10026980a68af077c51e349d594459f])] Kq (
 d8y 1600463 [(feR,72513,[0x1f325be406c50f8d900293ae549fbabc8c200c9d5547978,0x1c6ba4868cc5fac410029a16ce71b2b0f965c09df950d87,0x1f3c6f363173dd9790029ea56fb70ae4aa95a49da157711,0x282beb8e179410c01ed79552d847d5fc1002a492a9d08a8e1ab3dc9dd95fed9,0x2a8c75d66e6210133289dc96602c,0x2af45ad87a4e437d3709dc96f67f]),(ei2,75102,[0x2e0e2c6b3ecd4734ec4a0997227f,0x2e650c4b5923572feeca0997959a,0x2e975a2de3d61407f9c9e517d856,0x2f053e7d9a14ad7aeb49dad86bce])] Kq (
 d8y 1853662 [(emM,75102,[0x2f77d91a3b934879a889de590458,0x3014c586f57f0096f1c9de59d312,0x30869e6ab375bbd7ac8997da67a5,0x30bb9b43ffcf9e7f4fc9895aac2e,0x313735c8437350fb2e89895b5179,0x31480d260734781de449949b6a0e,0x31f074123076f6617049949c48dd])] Kq (
 d8x [(ei2,75102,[0x3201690cd2893a9edb094c9c58b9,0x327858ecdd03e983de894c9cf8df,0x330a63d7cac5f59752094dddbc90,0x1400330fe9865c650bee0689a29dc12f])] Kq)))
theorem fdW:anK ⟨11,6,2,1,2,2⟩ 5 1441781 2050000:=
 d8y 1591758 [(feS,92646,[0x624f5ea1cb68401e0000c50031a436c366379b49e98ba5970d2c,0x31564c9f1456caf7120321f8620ac295d8dad4b37579b02,0xadb7f8582f94db680657ff19827285ad700004d2032c15f24c1dff3e146cb3b1849cd])] Kq (
 d8y 1723598 [(feS,92646,[0x6a9b5ee0e6d1d1d71203309f926ede667096d0afd989852,0x9cf154ea1a2a116f00002d20335df49d2d6d683da48b2098f1a0,0x31cb119fbd807364120336d82934ea16486aacb41d902d6,0x31a9d994a47ec17f12033b597e4be076fb0160b44594f93,0x31470c015be2466392033d62f6bb51ed0e93d4b45d9722d,0x64526dc7d309310300001d2033f520ea51d61e46eb4b45d992cb,0x859e6307917c400c1992632cd0308b00612d5f4b5288ba8a000036c0341936e5730d8258194ada99bcb3,0x2f79ab81da58bd722c0343b0c4404cd51a850cade59e1fc,0x30c6fdbd820e5ddd2c03468937e742fe2fb50cadd1a13ee]),(feT,94046,[0x8d7a6700f0d6c008dfa3709a1b01c94066e4a800af27a9af0000c6c036380408d9fe22f7db4afbda4ccd])] Kq (
 d8y 1860244 [(feU,94046,[0x33ad89211a141aefac0366ed874c55e298d464afd5a86e1,0x33b27dd492be95feac036993495388e83adeacafedab289,0x33e015066f85341cac036c6608df217337eb78b001ae100]),(feV,85992,[0x6b40bd96ae4eb9c500005de037dba4f5bf94744abfcb121b0f0f]),(feW,84414,[0x36fb4744d6876ce51e038901c35576c0951da0b1d1b26e8,0x6bd6d9d2ec03f50a000075e038bc175427e68131cd8b20db516d]),(feX,85399,[0x3a3a3040951e151189cb361b783a,0x3a7bfae6c8be4a87420b361bb8d4]),(eYZ,86121,[0x3bc8a7cd07a5e7147f0b4b1c02b6,0x3c2d1eb4d8741b03a08b4b1c6293])] Kq (
 d8x [(eY0,90267,[0x4272323f6571917d6d4baadc9bd4,0x42e854feaf912da2548ba99cfee4,0x42fd6d62d7631e9f4c8b709d0fd4,0x4367eb4af3eb4d33974b4d5d6b3d,0x43e622d5164a0254cf0b399dd7ed,0x449591edac60902ea44b399e6d90,0x4572a418b23d2cf71f4b3a9f2941,0x45916e94aa717628280b441f43dc,0x140045963b529fc0d3d2578b441f47cf])] Kq)))
theorem fd1:anK ⟨13,6,2,2,0,0⟩ 0 1703923 2160000:=
 d8y 2020699 [(feY,72986,[0x2d11565acc1afa8fa6c9929a69ef,0x11c002d717e832a5588f10089929af205]),(feZ,87326,[0x5eddcb5a201121c1268b275b2e53,0x5ffe9481b46242f69c0b275bf9b8,0x60a9ea0339d9750cfecb275c71d4,0x61dfb756b617a785824b275d49f7,0x6283e802888dc469624b275dbbfa,0x635341b5ac00df20e04b275e4b70,0x63a148ad9b15d7069c4b275e8146,0x641b60320fb317f08e0b275ed55a])] Kq (
 d8x [(fe0,73082,[0x315704f05420b8f55009035f1688,0x31c730f153aa3f0ad048e79fb642,0x31d962df5ab01407b609035fd0e3,0x32751475ab65f5b38748e7a0b097,0x32a2450c6b7194100bc8e4a0f0b2,0x140032a5b49dc75d7b569fc8e4a0f57f])] Kq)
theorem fdX:anK ⟨11,6,3,1,1,2⟩ 4 1441781 2050000:=
 d8y 1710438 [(e9h,89672,[0x8435c97de9d74d3a000945202e5a72db798bc613e68abfd7049b,0x2a22c801b2e505089202f167712b2e1a625720ae417f6d8,0x3484569378cab2b602b4fc04d4b38da571202fc7c373ecd84ee6c90ae7d8c98a]),(s47,76240,[0x5021a3e5dbb2d68892030eb34357cd182f1e88ad71911cf,0x45c08875efe82cfc0674f6d4feed4561392031252da2c9217a9b8bcabd59531b,0x3028ee8bbd26feb5120314dde8306985e04b8cb009982f7,0x708095b25b9e0009ebc561fdc0a4c74051d1e13be58a2617000376c0318eb6246781685c80caa699ca0d,0x3ea54ce1aa772004a44f8a58998328002d8f7dbb64b3b550ac031cc1e573e03ecc699ca9f1a1965])] Kq (
 d8y 1869533 [(s47,76240,[0x3e3e55637657400366beea2a80c6f5402d449b31103f5ee7ac032146c1f592f2bd0a8caa21a6d49,0x57726bbac4b2259700020ec03259b3a7fa04b849488aa75ab915,0x2cd0badb23fcba7336032786565c5d419afa64a3e9ae06d,0xa6467d105ea4b26602d9c14847079242a36032a81ead135c995e0f0a3e9b17ec,0x111cebf8ea63d2584056af9ba34cca075a0004476032e41dabfadb593e9b4a469b5642,0xe2066ab7144ff4340558ea62d1a08c1bb000077603316545dd47c042dcdca49db9869,0x132f306f1e030306b60331fcbcc6966dfe7f2ca809ba36e,0x3411d2e8acc5f274019f0e56fedc3dae8960335c843ca5962df3ce0a735bea72,0x24251bd4d101eee69603395c417b12143e222ca5e1c2e3c,0x193bb65de626cbea96033e19b5aa3ff4d49aeca7a1c86dc])] Kq (
 d8x [(s47,76240,[0x273ef6465a9b2f642e033fc63d474a0370df58a00dca655,0x2412dded704e6bbf2e0343831d066f1244d038a11dcecd7,0x2bde19a0e8e6249bae03478054909348491e489f15d38c7,0x2c3d9bdc5d5edb36960348b08b615cd7167854a551d4e33,0x2ebfe87b33ae277216034d73a2425d0aa9086ca551da632,0x2878242e1be6e8172e035219f6b57a9ff32ccca001dffaa,0x29be778fe68a60c72e0356e0f44fa77bf36b78a005e58c9,0x2ab10277dd63757318035badc91fda7ce7d494a015eb240,0x1897faa5cb7fb18c98035fff62b320ab3f10e4a2c9f033b,0x45e8207f4de644640334bcd264034d83d00000d80363a7bd50f74a0e52c4a2c9f47cf])] Kq))
theorem fdY:anK ⟨11,6,3,1,2,1⟩ 5 1441781 2050000:=
 d8y 1574739 [(eo3,89333,[0x9d939a998da94bba000215002e4594dde313b71d6c8b0ed759c4,0x794802839b98322a1002e8787c9e3408c2234cadb97ac77,0x14d85b7a769e180457299908d7cacca00f28fcb627b8c902d000496202ed1f6b76916726ee80a14180752])] Kq (
 d8y 1778440 [(eo4,90575,[0x8084d7f78e2d377ca20303a360e7dc30464488a27581e34,0x10063a38b633b533100018e203083036d0068e4b9d3ca2ad86d9c]),(eo5,90575,[0x35563484efc92547a20308d0032d00fc82db34a85588d61,0x2be2d2aa5c6f0011655c3ce6fd30810057c5a554b8ddadd40002b54030e559eecebdf64be48a9398effa,0x160f2a6c62baa007529808435c734dc02c1e54d8c57504bf14031501830c59b8f133a0a971973f1]),(eo5,76240,[0x2f56322675fa2b6014031be34a5d596101c794a97d9f184,0x2d98f83b8c60b0a51403244a512fb5779a7fd4a9eda8ea0,0x2dbf1ab3935d408894032c4bd8ad1c31b6eb48aa35b2307])] Kq (
 d8y 1966717 [(eo5,76240,[0x2c98857b14f365cd94033233810a07666ccf3caa81b8fdc,0x5890ebb2892972160002854033840e55c896808e160aabdbf9b7,0x33d2bcc1f0e90f22e2caac1c5994,0x34148aab583ec03b644aa5dca5a5,0x34458ab8f8ccdc035cca859cdd81,0x345e8ac40809007310cab05cfbc5,0x3489b5f2315c6477004a58dd2d4e,0x34c1538b9b0682cc450a525d6fa1,0x34f8df4e51ece8a1274a509db0cd,0x353e300a48fb5e28fdca509e027c])] Kq (
 d8x [(eo6,76240,[0x35318fc2d9243da3bf0a575e0d9b,0x3587fdebaffb43c6ddca575e7312,0x35b89c731e6746c4914a3b9ea89a,0x35f33777f2947151138a3b9eedd9,0x3635c7566c31be8c51ca3b9f3c55,0xc00363dcab2441f0a942aca5c9f47cf])] Kq)))
theorem feb:anK ⟨9,7,3,2,2,0⟩ 1 1179639 1930000:=
 d8y 1565628 [(fe1,68982,[0x2931e4e55e4e67ffe4897ed47696,0x29f80398dfd2dc6c30496d95a497,0xb1d0b411b963099402a661d92a849daf67bc93c1651f1,0x6ec8e9cd93a0934001eb649f36bad8569402af31e4afc95d0c5ecc93c172a12,0x2b14c1e57846308cb98918175c03,0x2b6c7730a38003fcfd491817e3bb])] Kq (
 d8y 1774833 [(fe1,68982,[0x2b875aea11a2f744d948ff980dff,0x1a19ea53398eaeb600b44bcbe1dae9f141402bca3faeca5092383848e3d8748b,0x1073bda74871261402bd55ce64ade445e10c900d88742,0x7bc69446e343e500049baaf3656330ec1402c33106bb6f6db66d4c8f79917bf,0x1a842c59be613201402c76d4e1a3290c65fa0900d98035,0x2332aec897cfdc01402cd4cb6a9989cbb90ec901da0ffd,0xd1a9a4f5addeca91402cdbcf4999e98997c548e65a1ae4,0x1f565f7870d347e0090c57c45be96a581402d27685de26dc68c83c8f29a8e1a,0x18ede0434979cf6a9402d38612783c7ac082e88cadaa900,0x2d7e0ee498a6b7d43988c7db14f0])] Kq (
 d8x [(fe1,68982,[0x2db0a16b7064597b2b88c95b6364,0x2dfd4571607f2154ea48c95bd96b,0x2e31ee86ee0f04490b88c95c2a4b,0x2e7992c4d62fdf2a6488c95c980a,0x2e8639d1497f8e21b208b2dca9fd,0x2eb97589ae460ff53548a8dcf8bf,0x2ecb526d44e460359a48965d141b,0x2eff7625860aec164a88955d6560,0x2f05770e4c1129f8e908a99d6e35,0x14002f08abc11263a6c71c48a99d730f])] Kq))
theorem fd3:anK ⟨14,6,2,2,0,0⟩ 5 1834994 2230000:=
 d8x [(fe2,86762,[0xd7f2385badb0f1602f46a148f4268fe62309431d5ad7]),(fe3,86762,[0x3af73e6b5d474aef00006d602fc583bd405faa9c4cc8fe9e169a,0x2fda60b40bc452a21848fede3619,0x3070370a077c430b6a48fedf1106,0x30c3205597c703800148fedf8999,0x3136688511b6f2801288f56030dd,0x315126a5ea48875e3b48c4a059f0,0x31c4547ad501e95c3a08c4a1032b,0x3222c08bde76297719c8c4a18d4d,0x1400327645260cbb256a8608c4a206ef])] Kq
theorem fd7:anK ⟨12,7,3,2,2,0⟩ 1 1572852 2120000:=
 d8y 1937527 [(fe4,72503,[0xf023d7a0f4e7269402e5e3ec825db109ca1092a194459,0x3167f42222707081402f4aa8cf365983b502c92a1a9787,0x35c4251a79660f69402f5d5b33b36caa21048929dab22b,0x2fc7b194ada07d374e8928db49a5]),(fe5,72503,[0x3030ed801e4da77243c8ef5be6fd,0x30515fb6e257f1bb7c48ef5c15cc,0x30b73509fd5b609f3d08ef5ca84e,0x30d30d49facd41fc2048ef5cd043,0x31156b6bc1ba2bf8f708d2dd2f3c,0x315803bee60d7a3fae08bc9d9076])] Kq (
 d8x [(fe5,72503,[0x3174d3da2c88c74b7188b59dba98,0x31c4c52edc0d55912a48b59e2e9f,0x31ecff085c7af8426188b59e68de,0x324413852d6aac7aa348b59ee6a7,0x3270ba458205d3bda188b61f2709,0x32c24ff045be56307f08b31f9c2d,0x32d6f01a056fb35d998882dfb8a2,0x331433589e78f834d78882e01270,0x333499a6389d5ef390887fe041b1,0x14003344e07e9d274b373f087fe0593f])] Kq)
theorem fd6:anK ⟨10,7,3,2,2,0⟩ 3 1310710 1950000:=
 d8y 1736420 [(fe6,70373,[0x2b6b1da20bfcc5e18a898f15695f,0x2c5954f93a8769b7e20964d6c80f,0x2c789664b79b5d4c74c95ed6f538,0x2d1191f2a0bfb61df9095b97d2b9,0x2d4a931eb67c05ba51c92158275e,0x24480e2f6f934f60012c5fc190dee5651402dc1ec55ce2e5458a4892158d6c5,0x1158833d5912a379402dffe8fff8144724bdc923193170,0xebcb5007034e7029402e61ef70ca05035453490419bfe7,0xe045b2bd84c6b061402e92756673110b2d21c9071a0680,0x75c3f86187f7a3201aad9ada5c0d1d179402ee51a827eeb114faac8ea5a7ee3])] Kq (
 d8x [(fe6,70373,[0x1ca6411f6b3293569402f0379a23a8160a7ce48e65aab0e,0x2f59948eef3ae8c16ec8e65b290d,0x2f9a0ec60b242d3ecb48e85b87df,0x2ffca94167c1633df888e85c17b3,0x301dd34349536f8f8908cf9c4556,0x306348fcf173c6e47588cf9cab4a,0x307ee3e9edae49f73e48b1dcd26b,0x30bfc0bffb4ba6b5f208b0dd3289,0x30f6c2aec4ba05e22f08aedd83bf,0x14003120abdef234c0c0b9c8aeddc12f])] Kq)
theorem fd8:anK ⟨13,7,3,2,2,0⟩ 5 1703923 2160000:=
 d8y 1941376 [(fe7,85227,[0x303cf90b634837d95d093cda9b47]),(fe8,167812,[0x2840121f0be45b0aee747130e991b11d6]),(fe9,162910,[0x1232ecf9b6487f69a98ce191b9ead,0x1276c794ae0719c38afce191c9c73,0x12a2ff801509f6927c44e191d40d6,0x12bc8fcc0eafe2d98afce1a1d9f7f])] Kq (
 d8x [(ffa,86550,[0x36c8a93431b2f3521bc8ff1e4875,0x36f61129cfeaa3cf7648ff1e825c,0x379190c1fcbf6e84bcc8ff1f47f2,0x37dd5abe5bd85d5accc8ff5fa7df,0x385541be79ca218c62c8c6e04123,0x38994da6c3cccdc6fcc8c4e09838,0x140038e2531a1858662e70c8c4e0f57f])] Kq)
theorem fec:anK ⟨14,7,3,0,1,0⟩ 2 1834994 2280000:=
 d8y 1952089 [(eti,84480,[0x55e46f7faa0bd8070000cd603bfd0ecb1368d59c66898ddc9431,0x2af8bc864f7c646a9603c133b6d0cda609a5bc98e5cadc8,0x142e3062091ca6b801d94c7579e5d8aef9603c9a68484bfe6aa01809ab9d3da7,0xb3c6500ac21b97c0524afc78bca51044000035603d1cbc5c8e0aad5af809985dc958])] Kq (
 d8x [(eti,84480,[0x2ad6ca5d259963269603d27da2c4f41f6f4e7c9955dd5c9,0x4f758a8030005140028261f2e77bf57c2e03de87bbb6480542a8c49955ea5a0,0x220ee5743d3df27d1803e4d80ab6ece2ef350c95c1f1365,0x1ec8e4e3040bd38e0244c6cce160fb8f39803ef8b02d378e55b235c95c5fcb93,0x220ffe49fd68f53f9803f64565fab6865d831c963603e45,0x9096880607c14611a0400d3ba9b27c5f89a58946a0f451,0x2ac04754f2b1f090380404584647675d4a177c909613208,0x43e67f6661a9c00c02c9dd5450c1b52141a040ded8bdb06db9940a090c61d77b,0x1059f860336766259a041888b0c6dd414564b4943628c1d,0x13bb61f7b49786940226707711ea32111000015a041c2ffaa10c532c891894362ca3f])] Kq)
theorem fd2:anK ⟨13,6,2,2,0,0⟩ 5 1703923 2160000:=
 d8x [(e49,86433,[0x1d2dd45ad95c02fe9402da31c7025c88549dd893d5b4d74,0x2e3d8b8b029a62fa5789409c2c87]),(eax,87311,[0x2f9cefb35c99283914c9531ccecf,0x2fe76c4ccfe48e05a889165d383e,0x30481777b7096976f1890eddc3f7]),(eay,76059,[0x31c0c9b946f619b53bc9295df2d5,0x32789ceba33fd0fffa09295ef050,0x32d4ba1b62dd71861bc9041f6c96,0x334eb85423cc5e79d908e86015a1]),(eaz,75102,[0x24c00358da34f32b6371ea048ff60f57f])] Kq
theorem fd9:anK ⟨15,7,3,2,2,0⟩ 1 1966065 2320000:=
 d8x [(ffb,76770,[0x357cf266a32f607efdc8eb1edc00,0x3671f0556f5e6ece4a48eb201ec4,0x36804d1d50f7de547dc8ae60336f,0x3714e57b0bd3e2b5f808ae60f9ef,0x374b3d8c43864c25e488aea14247,0x37fe0f96ed0485ef12c8aea22f36,0x38455c4e6897db12c148ab628d3e,0x38d512a3669450324c087ba34e09,0x38e3fe9c4c0cb30f63c878e3616e,0x140038e7e787f8dd20e7fb8878e3667f])] Kq
theorem fea:anK ⟨17,7,3,2,2,0⟩ 2 2228207 2480000:=
 d8x [(epm,161031,[0x4482d609e2770a6f4cad262629fd6]),(ffc,161031,[0x44a1ee898f7ef891843d25f62c11c,0x45a58c601678713f79ed1ee63dd36]),(epm,161031,[0x46512196960b961797691eae497a7,0x475535557726448d68311eae5aec5,0x477679b81450a68b6f111eae5d256,0xc0477b578b6c88eaf0f6ed1eae5d77f])] Kq
theorem fed:anK ⟨14,7,3,0,2,0⟩ 7 1834994 2280000:=
 d8x [(ffd,95599,[0x3db711162ce301a8944986a08c92,0x3ec14f5db0f0765aa74907e1bb5e,0xc003fafc55bf72a4820870904a2ca3f])] Kq
end aaa.bdV
end
section
section
namespace aaa.aap
open Finset
variable{a b c d e i l q u w x:ℕ}{xs:List Node}
/-- A nonzero mixed derivative assures multiplicity two for the linear case. -/
def osm(b u a w l e q t r:ℕ):=
 (∃(k:ℕ)(y:ℚ),q*t<12*(k+1)∧y<r+1∧aai b u a w l e k y) ∨
 (∃(k:ℕ)(y:ℚ),q*t<12*(k+1)∧y<r+1∧aaj b u a w l e k y)
theorem os6{t:ℕ}(he:0<e)(hq:q≤u)(ht:t≤w)
  (h:aaz b u a w l e i x xs=true):
  osm b u a w l e q t (bdr 5 q i x xs t):=by
 have hm:q*t/12≤u*w/(6*radius u):=by
  have hmul:=Nat.mul_le_mul hq ht
  unfold radius
  split<;>omega
 obtain⟨s,z,hs,hz,hh⟩:=aaV he hm h
 have hx:q*t<12*(s+1):=by omega
 exact hh.imp (fun h=>⟨s,z,hx,hz,h⟩) (fun h=>⟨s,z,hx,hz,h⟩)
/-- Use the measured width and multiplicity two when bounding sample costs. -/
structure osl(b u a w l e c:ℕ):Prop extends Basics b u a w l e where
 abd:∀q,5≤q→ q≤u→ ∃r:ℕ→ℕ,
  (∑t∈range (w+1),aab.increment a w b u q t*r t)≤c ∧
   ∀t≤w,osm b u a w l e q t (r t)
def os5(a w b u q i x c:ℕ)(xs:List Node):=
 match (f1D a w b u q).nSp (oth a w b u q) w 5 q 0 i x xs with
 | none=>false
 | some v=>decide (v≤c)
theorem os4 (hp : aa1 b u a w l e i x xs=true)
    (hb : b ≤ a) (hu : u ≤ w) (hd : u ≤ 3*b)
    (hc : ∀ q, 5 ≤ q → q ≤ u → os5 a w b u q i x c xs=true) :
    osl b u a w l e c := by
  obtain ⟨ha,hc'⟩ := aa2 hp
  refine ⟨ha,fun q hq hk => ⟨bdr 5 q i x xs,?_,fun t ht =>
    os6 ha.positive hk ht hc'⟩⟩
  have he : ∃ c d : ℕ, 2*c+3*d=q ∧ c+d ≤ b := by
    rcases (show q%3=0 ∨ q%3=1 ∨ q%3=2 by omega) with h|h|h
    · exact ⟨0,q/3,by omega⟩
    · exact ⟨2,q/3-1,by omega⟩
    exact ⟨1,q/3,by omega⟩
  have hh := hc q hq hk
  unfold os5 at hh
  split at hh
  · contradiction
  rename_i v hv
  rw [decide_eq_true_eq] at hh
  rw [range_eq_Ico]
  exact (bl7.otj (f0l ha.aaS ha.residual hb hu hk he) (oti ha.aaS ha.residual hb hu hk he)
    (Nat.zero_le _) (by omega : 0<q) hv).trans hh
def osk(b u j:ℕ):=
 ∃a w l d c,osl b u a w l d c ∧
  adH.Coverage b u a w w w u u l d c (131071*b) j 0 u
end aaa.aap
section
/-! Every interpolated polynomial must exhaust the regular sample budget. -/
noncomputable section
namespace aaa.aap
open aaf
open Gauge
open abm
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:abn Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial abk.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
open abk.Protocol
open aeP aae
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable{family:Family}{J:K→ Coord→E}{I₀:Finset K}{ξ:K →+* E}
  {B₁:Box Coord}{u₀:E}{b₀ u₁:ℕ}{r₁:aeQ}{basis:family.Basis}
open aaq
variable{k₀:Type} [Field k₀][Algebra (Polynomial k₀) E]
 [IsFractionRing (Polynomial k₀) E][Infinite E][CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)
theorem otn(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:aaP b u₁<I₀.card)(hx:aaI u₁≤a4T b u₁)
  (hp:core b u₁)(hr:aeU k₀ H)
  (h₇:u₁=6∨u₁=7)(htop:bgm.bgp H≤1)(hmix:pderiv 2 (pderiv 3 H)≠0)
  (hφ:aab.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈aab.afq φ l a w (n+1))
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hu:aab.width H*n<6*2*(k+1))
  (hslant:∀z∈aeZ H J I₀,afy φ (J z) μ τ (algebraMap E Φ (afd E (ρ z))) h):
  1000000*((a4T b u₁:ℚ)+18)<shared l k μ τ (agx b u₁ a w)
   (agx b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  afh hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨δ,hd⟩:=afb hφ hf g.d
 obtain⟨B,v,hB,hSet⟩:=regular hh g hn hx hp hr hφ hf
 have hv:Plane.Multiplicity φ δ 2:=Plane.bmA hφ hf hsep hd htop hmix
 have hv':=hu
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt Dp)
 rw[←hh.degree] at hsmall
 have hguard:=Plane.ae8 hφ hf hsep hd hb hsmall hv hv' h₀ hroof
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=aay hp
 let ζ:K →+* E:=(afd E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.ae1 hf hd ζ.injective hz
  (fun z he=>g.jets.aeW z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ hroof (hl.trans Dp) hμ hk hτ hguard
  hslant
 rw[hB.a5c,hB.a5c] at hsum
 exact lt_of_lt_of_le (ae0 hh g hn hx).1 hsum
theorem otm(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:aaP b u₁<I₀.card)(hx:aaI u₁≤a4T b u₁)
  (hp:core b u₁)(hr:aeU k₀ H)
  (h₇:u₁=6∨u₁=7)(htop:bgm.bgp H≤1)(hmix:pderiv 2 (pderiv 3 H)≠0)
  (hφ:aab.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈aab.afq φ l a w (n+1))
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk₀:0<k)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hu:aab.width H*n<6*2*(k+1))
  (hslant:∀z∈aeZ H J I₀,afy φ (J z) μ τ (algebraMap E Φ (afd E (ρ z))) h):
  1000000*((a4T b u₁:ℚ)+18)<aa6 l k μ τ (agx b u₁ a w)
   (agx b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  afh hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨δ,hd⟩:=afb hφ hf g.d
 obtain⟨B,v,hB,hSet⟩:=regular hh g hn hx hp hr hφ hf
 have hv:Plane.Multiplicity φ δ 2:=Plane.bmA hφ hf hsep hd htop hmix
 have hv':=hu
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt Dp)
 rw[←hh.degree] at hsmall
 have hguard:=Plane.ae8 hφ hf hsep hd hb hsmall hv hv' h₀ hroof
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=aay hp
 let ζ:K →+* E:=(afd E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.ae3 hf hd ζ.injective hz
  (fun z he=>g.jets.aeW z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ hroof (hl.trans Dp) hμ hk₀ hk hτ hguard
  hslant
 rw[hB.a5c,hB.a5c] at hsum
 exact lt_of_lt_of_le (ae0 hh g hn hx).1 hsum
theorem otk(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:aaP b u₁<I₀.card)(hp:core b u₁)(hr:aeU k₀ H)
  (h₇:u₁=6∨u₁=7)(htop:bgm.bgp H≤1)(hmix:pderiv 2 (pderiv 3 H)≠0)
  (hφ:aab.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈aab.afq φ l a w (n+1))
  (page:Basics b u₁ a w l e)
  (hs:osm b u₁ a w l e (aab.width H) n r)
  (hd:d≤890)(he:e≤m)
  (ht:∀z∈aeZ H J I₀,∀i j:ℕ,47205*j+d*i≤r→aaN u₁*j≤m →
   h∈aeV.afM φ (J z) (algebraMap E Φ (afd E (ρ z))) i (j+1)):
  False:=by
 rcases hs with hs | hs
 · obtain⟨k,y,hu,hy,ho⟩:=hs
   obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,ad3⟩:=ho.slope page.positive
   refine(ad3.abe hp page.bound hμ hk).not_gt
    (otn hh g hn page.floor hp hr h₇ htop hmix hφ hf ρ h₀ hroof page.small page.bound
     hμ hk hτ hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:aaN u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.afx h₁ (by exact_mod_cast hκ:(47205:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆
 · obtain⟨k,y,hu,hy,ho⟩:=hs
   obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,ad3⟩:=ho.slope page.positive
   have hk₀:0<k:=by exact_mod_cast ho.step
   refine(ad3.abe hp page.bound hμ hk₀ hk).not_gt
    (otm hh g hn page.floor hp hr h₇ htop hmix hφ hf ρ h₀ hroof page.small page.bound
     hμ hk₀ hk hτ hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:aaN u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.afx h₁ (by exact_mod_cast hκ:(47205:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆
end aaa.aap
end
end
section SeventhHalt
noncomputable section
namespace aaa.aap
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module abk.Geometry abk.agR
open aeP Raw aae adI aab aaq
open ProximityPrize.Benchmark abk.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:ahI k}{D:Polynomial k}{S:ajz k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => ajD E ρ fam
open bgm adH
theorem Trace.osN(τ:Trace ρ fam D S)(g:bgO ρ fam R E)
  (hh:aTz fam jets R H)(hu:Raw.index H≤12)
  (h₇:Raw.index H=6∨Raw.index H=7)
  (htop:bgm.bgp (toE H)≤1)
  (hmix:pderiv 2 (pderiv 3 (toE H))≠0)
  (h1007:D.natDegree≤890)
  (hp:osk H.totalDegree (Raw.index H) j)
  (hj:altitude (131071+D.natDegree) H<j):False:=by
 let d:=131071+D.natDegree
 have⟨hlo,hhi⟩:=aTr H
 have hm:=aFu d hh.prime.ne_zero
 obtain⟨a,w,l,d₀,c,p,hfund⟩:=hp
 obtain⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩:=
  hfund D.natDegree (altitude d H) (aTw H-H.totalDegree) h1007 hm
   ((Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hm) hj (Nat.zero_le _) (by omega)
 rw[Nat.add_sub_of_le hlo] at hS hS'
 have hq:=(aab.ahg (toE H)).trans hh.full.index.le
 obtain⟨r,hr,hs⟩:=p.abd _ (Plane.aPE hmix) hq
 obtain⟨L,hL',hAL,φ,hφ,hf⟩:=field hh.full.prime
 choose μ hμ using fun i=>aIG hh.toAtom (aSW ρ i) (word ρ fam i)
 obtain⟨n,hn,y,hy,hroof,h₀⟩:=adH.bh8 hh.toAtom τ.positive
  (adH.bh5 H).1 le_rfl (adH.bh5 H).2 le_rfl hS hS'
  (bdr:=r) (π:=S.swap l) (fun P hv=>adH.bic S P hv) hμ IRSProfile.card_index hφ hF hr
 obtain⟨table⟩:=g.table
 exact otk hh.full table hh.aaS hh.band (hh.toAtom.short g.seed) h₇ htop hmix hφ hf
  ρ h₀ hroof p.toBasics (hs n hn) (h1007.trans Dp) he
  (fun z hz i j h₁ h₂=>τ.a5E hh hu hμ hφ hallow hy hz h₁ h₂)
end aaa.aap
end
end SeventhHalt
end
section
section
namespace aaa.adH
open aap
private def os7:List Node:=hWO 1 0 10 19 64 1 9190796 0x70f3991383d1c8ab28e8e7863dcaeeecc9912c0afba0584e474da8a922ec4f2914aa3f8e5573add1d44e522bee6656d50539d39dcda44cc10b22002ca003254bc8b8b42e444deac73ba342576f96a48b29fedd0250863a5a81f912c0d048a44ef4738826ae8d22169117e26ab87ccc8e896c1122c75ce910dba89d06b0b8e833ddc73994ea3a0c45e1d05ea64e72debe74162203a0a98c9ce51a90e8270b0741287239c8d631d042dcce81f582738ebe83a06dd19d0328f8e7174a0740a9353a04ba01ce21974e80a272740000039c00001d000000e80000073800003a0c9b09d062cece6 (hWO 115 93945 11 21 42 20941 20745624 0x8c48bd028c2cad018c2c6d018c2c25018c2bdd018c2b8d018c2b2d018c2add018c463d028c2a05018c2995018c290d018c288d018c27ed018c2755018918550188ccc502887b45018840050187ff150187b7bd0187693d018712750186b25d0186476d0185eacd02854a750184b42d01840a6d018349cd01826e1d01817255013aacca482eb3c9d300000000230259602e3cb9d316ea40e90b8000762db579d32d51c9d2 ([]))
private theorem osq:osl 17 6 153000 69806 681254 1879 6846419909207872083276:=by
 have hp:aa1 17 6 153000 69806 681254 1879 0 9190360 os7=true:=by decide+kernel
 refine os4 hp Dp Dp Dp ?_
 intro q hq ht
 change 5≤q at hq
 interval_cases q<;>decide+kernel
private theorem osA:Coverage 17 6 153000 69806 69806 69806 6 6 681254 1879 6846419909207872083276 2228207 2390000 0 6:=
 agreeS (xs:=[⟨148772,2654,2389999,17808355214019333239,0⟩]) Kq
theorem osS:osk 17 6 2390000:=
 ⟨_,_,_,_,_,osq,osA⟩
private def otg:List Node:=hWO 1 0 10 19 64 1 10856222 0x64ea689d3fc69b6f02b54bc61bb13ce6716e09d040dd83bee27bf89b1392f021b65caab7374bfa276e668a5248f4372d1dbc4f61c0626005160056d8789ea7c144e85400db634bca5d0cf089df74b3703e6006e9815113c968089c71588d8e1b1dba872df13a6e47524cbfe9baf3f7e27729171315eb5370aa5a1b8529e8dc280146e1340236c95489b847df0dc228646e1078636c7e871b83c49cdc1c81c6d801030006bea1b633184dc17f7a6e0b2ee37052fb1b8260b0db117446e07e3a37038599b818a8cdb09a646e0000037000001b800000db000006e00000370be7a1b85d7c0da (hWO 110 86144 11 21 42 19870 20707066 0x85651cbf85649cbf856424bf8547d4be85630cbf85627cbf8561d4bf854554be856064bf855f94bf8542f4be83372cbf815b24bf812354bf80cc1cbe80a5b4bf805ec4bf7ff6e4be7fbd94bf7f61acbf7efd04bf7e73f4be7e14bcbf7d8e34bf7cdf1cbe7c53bcbf7b9b1cbf7acc7cbf79caecbe78df04bf77b6e4bf766644bf355802282a6d79ba000000001f9df94c29d201ba14b590dd0a43886f292301ba28c349ba ([]))
private theorem osz:osl 9 7 153000 56774 951963 1979 4271499615048400911850:=by
 have hp:aa1 9 7 153000 56774 951963 1979 0 10855787 otg=true:=by decide+kernel
 refine os4 hp Dp Dp Dp ?_
 intro q hq ht
 change 5≤q at hq
 interval_cases q<;>decide+kernel
private theorem osK:Coverage 9 7 153000 56774 56774 56774 7 7 951963 1979 4271499615048400911850 1179639 1762938 0 7:=
 agreeS (xs:=hWN 152991 1979 64 0 0 10 0x9738e4e72c60a95e1c46b99e65a6b95f5c1f9dd28919a9df695f5a8f780f866d92466955d25546163bde25a268911a0cf1940af94f07ed6db224465efb24b11c229a54f75f08e98eae791af22581ffe907423661b94e417661e973b9139caf17d5988e0e0baab69086c72b65b41be2f2283ebceeecd6cce95c6dd) Kq
private theorem osL:Coverage 9 7 153000 56774 56774 56774 7 7 951963 1979 4271499615048400911850 1762938 1930000 0 7:=
 agreeS (xs:=hWN 152991 1979 64 0 0 9 0x273d236b29f2aa55c761d730f9c50a3e0958da1421d874aa366eab43c7e5e6f380749ce20a9b075380b3172c0a1d2726622698ca59874c98078739c510599c0bcd40965c6941ce70220e6477bc5c40246ab0729bc000987c2939522d5a561ca6dddfa5f680d344786bfb8711b2efb) Kq
theorem os1:osk 9 7 1930000:=
 ⟨_,_,_,_,_,osz,(osK.join osL)⟩
private def os8:List Node:=hWO 111 0 9 19 64 1 9626239 0xd3edbbad2f3dbbd17ffbb532526e7ccccdece481bba34e34b2931601ca38bbac888fbb27eb4009e6894cc3f3fbb74378dd4d2dc6fbea3bbbbb54fbab8773bbb500bbb472d46e6a156dead379bb876234c2176a00a3d51ba9f07fbb1f36e007a4eb4c93941bb55670dd37c5c6f86495bb7eaafba30a926f2f5aa6f2dcf46e2ca506f2b0ae6e29cba6f282306e26cea6f251806e23ae86f21ea46e206c46f1e9b06e1d08c6f1b2bc6e198646f17b906f15cc86e140c26f121746e1046c6f0e4b46e08e3a6f000006e000006f000006e000006f000006e2fefa6f2eff26d (hWO 110 88390 11 21 40 21045 21020745 0x85ad3cc4859124c38590ccc385906cc385abdcc4858fa4c3858f3cc3858ebcc385aa04c4858dacc3858d1cc3858c6cc385a794c4840254c3820344c381cf24c381b17cc48158bcc381156cc380cbbcc38095acc48021dcc37fbfc4c37f531cc37eda94c37e6e8cc47dbddcc37d1534c37c572cc37b99d4c47a8b3cc37973c4c336ebf22b2bb289bc0000000020a8e14e2b2f91bc156c60de0ab13070 ([]))
private theorem osr:osl 10 7 153000 56968 921777 1871 4158993012356002361347:=by
 have hp:aa1 10 7 153000 56968 921777 1871 0 9625803 os8=true:=by decide+kernel
 refine os4 hp Dp Dp Dp ?_
 intro q hq ht
 change 5≤q at hq
 interval_cases q<;>decide+kernel
private theorem osB:Coverage 10 7 153000 56968 56968 56968 7 7 921777 1871 4158993012356002361347 1310710 1838125 0 7:=
 agreeS (xs:=hWN 152990 1871 64 0 0 10 0x9ad30c5fe42f2a6c2b27030b268315a00493d59b4aa9bb4c59947881ff2f278592aa6d757a60f5a7e2111a23ecca1ae3aa96cb9d04cf56c5b5326690b5a570360ce82bc1ba4c899cdc3947de609809a93d931e64ff6e4ca1a2e16e26dbf8c698a87c91f4e3796b6e86023a260730a389bd9c9d074b66cf8966c5a) Kq
private theorem osC:Coverage 10 7 153000 56968 56968 56968 7 7 921777 1871 4158993012356002361347 1838125 1950000 0 7:=
 agreeS (xs:=hWN 152990 1871 64 0 0 5 0x27ae80dd31c03d81caf1dc12f9df20cd1169464052bc75a72274a07317f0ce6b8cad9d12619c6081c21f2c310d2b672ebea6e634aee29df0fd8ac9c6393) Kq
theorem osT:osk 10 7 1950000:=
 ⟨_,_,_,_,_,osr,(osB.join osC)⟩
private def os9:List Node:=hWO 113 0 9 19 64 1 10808520 0xd4039c5d2717c5d1233c652de0717c1dae3cd145c5a2adb54285e800c93a7c6c68c7c52758e009cb7354c1669c572d18e34c10672bb7c1c5b8345c5b5005c6b0e6dc54584e7167540e3a87f3c58382754209aa019ed03c599725c51df5a0075bdb548dcc9c651a8ee23551a727ffb3c578899c52e262722ca76712b8687229fba7128c8a722731e7125eca72244aa7122f387221464711fdda721e264711cac6721aeb8711961672179807115fe472142d871128547210aea710ef92720d1de7109712720000071000007200000710000072000007130eac723003470 (hWO 113 89090 11 21 40 21517 21945064 0x88d324df88b6bcde88b614de88b56cde88b4acde88b3ecde88b30cde88b22cde88b13cde88b024de88af0cde88add4de88ac84de88ab0cde88a984de88a7ccde88a5e4de88a3e4de872a94de82e7b4de8285ccde821a44de81a3ccde8120d4de808facde800854df7f39f4de7e703cde7d8d6cde7c8d6cde7b6b5cde7a212cde3709da362bdd99c600000000209a81542b2bd9c5156f68e30aa10072 ([]))
private theorem oss:osl 11 7 153000 58245 925562 1665 4747242055135249582276:=by
 have hp:aa1 11 7 153000 58245 925562 1665 0 10808085 os9=true:=by decide+kernel
 refine os4 hp Dp Dp Dp ?_
 intro q hq ht
 change 5≤q at hq
 interval_cases q<;>decide+kernel
private theorem osD:Coverage 11 7 153000 58245 58245 58245 7 7 925562 1665 4747242055135249582276 1441781 1990000 0 7:=
 agreeS (xs:=hWN 152989 1665 64 0 0 10 0xa74a65688c2fc7df4207975be98a7c956604ca389081de457a50d74a8001c7ccb49e75acfe8e8053903dcef935269cd548a285b85b1c64be7b4967182968587c9b49e82a685249be776a02cd638498286ca48e6d98ca7cd7bc7ba1c37915451afae29d63f4b2fc0068c751068ef026a34ffc8a58743995f990693) Kq
theorem osU:osk 11 7 1990000:=
 ⟨_,_,_,_,_,oss,osD⟩
private def ota:List Node:=hWO 115 0 9 19 64 1 11322470 0xd5295cbd3defccd1bc9cb53854737c568e5ce36bcca314f5828a3000c9ca1ccc700fcb27902009d2e559c19edcb72a00e54c05a73bbca3ccb80dfcbb4b81ccb07efcb4590673670c0e6a7d43cb82c5d582043c009e2e7cc986c1cb1dd880074f99598c51bcb512aee634bba737e991cb771b3cb2d868732c398732ae5673298a07327fbc7226bfa73254f27323d7c73223407220d62731f4aa731db8a731c020721a8407318e02731736673158767313be472121ca73105f4730e9de730ccb6720a0f67300000730000073000007200000730000073318607330a1071 (hWO 115 90015 11 21 40 21828 22437887 0x8ac5f4f08ac554f08aa8dcef8ac3ecf08ac334f08aa68cef8ac17cf08ac084f08aa3b4ef8abe6cf08abd3cf08aa024ef8aba8cf08a9d44ef8ab764f08ab594f08a7784ef85398cf084e1b4f084671cef841894f083a514f0830b84ef829974f081e3acef8150ecf080900cf07f9e8cef7ec604f07db4bcf07c665cef7b2014f037722a3e2c2291cc0000000020be49582b8009cc157218e50aa03073 ([]))
private theorem ost:osl 12 7 153000 59085 925158 1781 5146537370232378243087:=by
 have hp:aa1 12 7 153000 59085 925158 1781 0 11322035 ota=true:=by decide+kernel
 refine os4 hp Dp Dp Dp ?_
 intro q hq ht
 change 5≤q at hq
 interval_cases q<;>decide+kernel
private theorem osE:Coverage 12 7 153000 59085 59085 59085 7 7 925158 1781 5146537370232378243087 1572852 2120000 0 7:=
 agreeS (xs:=hWN 152988 1781 64 0 0 8 0xb121168083f5a5263748164febf1bcd71e30c0a8cdd1fd087ae6e7146546c55f536e7d1f3eb46320541f92c3c0db9ebf17ab27e80ab167d51a36077e0b2a572575a496b91e8f91d3d94a6e9ab876afefd1e3dc711322903a88530b3eeca9189b1a3a) Kq
theorem osV:osk 12 7 2120000:=
 ⟨_,_,_,_,_,ost,osE⟩
private def otb:List Node:=hWO 1 0 10 19 64 1 11638256 0x6b03291b50d0c8ca88c4e87dfe2aee819e91a93603a25251074cba8123649369189ed70e73d88dd2c39ed2339d3e57133a41d37a99646b97d92280286002d845c8d642324645afe73b40d357aa4d9c8d07805d1209183a4f8b691a6604c8c3bb087375b42e94699e919454c2b86a41ce97f495233bbf9914b7431d2589e0e82af8a7414cdd3a0a0dd1d04d984e8258267491efe3a089809d041b44e81f4d8740edd63a071001d23502ce818dce740b9973a0560f9d0279fce8122a074882c13a03a5c1d019a48e80a57474000003a000001d200000e80000074000003a0c8999d062efce7 (hWO 116 90529 11 21 41 21569 22399326 0x8cfb7d048cdef5038cde25038cdd55038cdc6d038cdb7d038cda6d038cd95d038cf3ed048cd6e5038cd57d038cd3fd038cd25d038cd09d038ccead038ccc95038ce60d048cc7c5038b02b503865ea50385f18d038579c50384f5dd0384642d0383c2e50383299d048247c50381684503806d6d037f52b5037e12dd037ca78d033841a2482cad59d300000000214ee95f2c05b1d315d770ea0ac5c0752b4929d3 ([]))
private theorem osu:osl 13 7 153000 59963 922174 1721 5534633171094140520339:=by
 have hp:aa1 13 7 153000 59963 922174 1721 0 11637822 otb=true:=by decide+kernel
 refine os4 hp Dp Dp Dp ?_
 intro q hq ht
 change 5≤q at hq
 interval_cases q<;>decide+kernel
private theorem osF:Coverage 13 7 153000 59963 59963 59963 7 7 922174 1721 5534633171094140520339 1703923 2160000 0 7:=
 agreeS (xs:=hWN 152987 1721 64 0 0 7 0x2e00bd19e9d524908e5a0f57fb5d42208e6f4ce8a418806afecd66f0d96eed6c49041f2901b1c5ede733bc91c64107a366ac10c5d911a48ca09249df233ae5136082d0f924f49274d4b2b1ca073601979b35329c7824) Kq
theorem osW:osk 13 7 2160000:=
 ⟨_,_,_,_,_,osu,osF⟩
private def otc:List Node:=hWO 1 0 10 19 64 1 12793959 0x6b306953516cca8a76d8ec7e250b367f77952903dbb65237477caf072a641989509cec8eb3b739ddc22fd2a39475591314e1df761c653b7525298026f002ce8bca95e3225344ada76b319059a97274a7020e1dc1fed43bcdc2395255ff4a63a4307672814eec493d9513b132c866a5cee7b16b2a39a5594cb0109dc556bcee2935e76940423b89a9d9dc4a330ed23d5477113153b8831e9da3edb0ee1dcaa768e3143b86b511dc324dced17aac770b0703b851601da25934ee112067707b213b437159dc180c4ed0a5e07700d793b800001da00000ee0000077000003b4cd751dc64fb4ec (hWO 118 90464 11 21 42 21479 22947749 0x90743d2290735522907265229071652290705522906f2d22906df522906c9d22906b35229069ad2290680522906635229064452290622d22905fd522905d55228c07f52289b59522894b9d2288d7f52288596d2287ce9d228735fd22868dad2285d3952285052522841f8522831f2d228200252280bd85227f51a5227db5ad2238c1ca572d09b9df0000000021a311692c3579de15dce0ef0afed87a2b7a11df2ad8d9dd ([]))
private theorem osv:osl 14 7 153000 61371 988884 1896 6295718942086830028953:=by
 have hp:aa1 14 7 153000 61371 988884 1896 0 12793525 otc=true:=by decide+kernel
 refine os4 hp Dp Dp Dp ?_
 intro q hq ht
 change 5≤q at hq
 interval_cases q<;>decide+kernel
private theorem osG:Coverage 14 7 153000 61371 61371 61371 7 7 988884 1896 6295718942086830028953 1834994 2280000 0 7:=
 agreeS (xs:=hWN 152986 1896 64 0 0 6 0xc5f12af2c391b0842928b28ff0d1261e587916a64a4a1d427c0ae99ce398676a030683783ef52bdef4b6541d00c19fa8aabafba0e3933731682f67b53e6dd837c3c70c7630cda9d82cb) Kq
theorem osX:osk 14 7 2280000:=
 ⟨_,_,_,_,_,osv,osG⟩
private def otd:List Node:=hWO 1 0 10 19 64 1 12602106 0x2afb73c204be2d7a91ce5ba89def194f411e33fee4b99a8da5c286103bd101b7931bf74b6ec1156a4e02e78e0461972f208cb6009e400b8d612e5a25c96d1bf29e2d22956aab3cd2e4283a788843f8f34137a5c9a8652d8f1cd1e1d971bc71c0365c51a92b49aafc3c9fea34b8ef5e25b2daf478962c63c4abee9e253300f1282d878934a33c000a10004a8a8f123c76789121b3c4825e1e03e554f11d94a788dfc83c4695f9e23162cf117060788aaae3c44e341e00027c0011e7c78880d43c039af1e2194f4f10ae0478806213c400001e200000f10000078800003c4d01d9e266464ef (hWO 121 93452 11 21 43 21167 22611154 0x9244fd339244253392278532924265339225a5329240653392237532923e15339220fd32923b6533921e153292384533921aad32923495339216ad3292302d338d872d328bc975338b48bd328af3d5338a5f4d3289f3cd3389462d3288bdcd3387efdd32874225338663b5338551bd328454cd3383024d3281b98d33800fbd3239b88a5d2dd659e4000000002214796b2d1e19e4163a70f10b17007a2c3809e32bdef1e42b6749e4 ([]))
private theorem osw:osl 15 7 153000 62208 947067 1921 6605831962129666238347:=by
 have hp:aa1 15 7 153000 62208 947067 1921 0 12601672 otd=true:=by decide+kernel
 refine os4 hp Dp Dp Dp ?_
 intro q hq ht
 change 5≤q at hq
 interval_cases q<;>decide+kernel
private theorem osH:Coverage 15 7 153000 62208 62208 62208 7 7 947067 1921 6605831962129666238347 1966065 2320000 0 7:=
 agreeS (xs:=hWN 152985 1921 64 0 0 3 0x3350db8c5aec18d0c9f23667fc97f1276d51f005927c8869df1b4ab623e57bc104bea12296) Kq
theorem osY:osk 15 7 2320000:=
 ⟨_,_,_,_,_,osw,osH⟩
private def ote:List Node:=hWO 1 0 10 19 64 1 12834427 0x2c29c3da144d2ebb587e6bad460f795b4f1f358634d9a5ffa6b298443d5370f7c733bbcd6f2bed73508be7c632c69b307a7cd4009ec00be787365cea29ad24389eed8e2574b08cf36447bc7b888260f94b5426c9f6d9358f9181ede8c23e12522a6c542b6b91b81a3e20f4fcd8f73fe6b2f4e67c16deb3dcb15c1ee55d30f7299f47c13e803d800a20004ced4f724ee07b91c163e087201ee40584f71e8a87b8e7fd3e06cce9ee33014f717c887b8b05a3dc51251ee0028400128107b885b43dc3ba01ee1a450f80b3ec7b803673dc00001ee00000f8000007b800003dcd5489ee6940cf6 (hWO 1 747 11 21 44 21720 23148131 0xa1b47dd1a197cdd0a1b2a5d1a195cdd0a1b08dd1a1938dd0a1ae15d1a190f5d0a1ab45d1a18dedd0a1a80dd1a18a65d0a1a435d1a18645d0a19fb5d1a1815dd0a19a4dd1a17b75d09f2165d19a3535d099d425d199321dd098b72dd197f84dd0975c1dd19677cdd095b045d1949ad5d09399edd19242e5d090f4e5d18f44f5d0471172e93ac6b26c0b86f07a2ecd71f139f3826b2273c172171a70f93921d26b38af7a6b00000000384d0a6c ([]))
private theorem osx:osl 16 7 153000 63836 836970 1841 7281409922803766117018:=by
 have hp:aa1 16 7 153000 63836 836970 1841 0 12833993 ote=true:=by decide+kernel
 refine os4 hp Dp Dp Dp ?_
 intro q hq ht
 change 5≤q at hq
 interval_cases q<;>decide+kernel
private theorem osI:Coverage 16 7 153000 63836 63836 63836 7 7 836970 1841 7281409922803766117018 2097136 2380000 0 7:=
 agreeS (xs:=hWN 152984 1841 64 0 0 2 0xdb4b72b0185ec9ab37291437f60e65bc7327e0934dca356df) Kq
theorem osZ:osk 16 7 2380000:=
 ⟨_,_,_,_,_,osx,osI⟩
private def otf:List Node:=hWO 1 0 10 19 64 1 13741469 0x2c4df3ee139faf7b6d6278ad312fc15a471fb583bcf1a63da782953c3e532bf7eb32b74f0f1be17a5045e7ee28989df04564ee009ac00bd20d3c5c2799dd20ab9f6d73cd7cae6473bc3dd87e486010fd46e8e789d15f3b8f4741f5e12e3f51ffa278528dabc9afd53f60476cf0f1cc6772e3ea7e965813f0ad2a9f853bd8fc286cc7e1366c3ec009b0004aeb8fc23f167e113373f0835b1f83e81cfc1d8887d800e900070149f834becfc18b4e7e0b82c3f055471f827338fc11dde7e080f23f0396c1f81929cfc0acbc7e0123a3f000001f800000fc000007e000003f0d95c9f86b514fb (hWO 1 735 11 21 44 22141 23964139 0xa4cf7deea4b23deda4cc8deea4af2deda4ad6deda4c765eea4a9a5eda4a785eda4c10deea4a2cdeda4a02deda4b90deea49a35eda496d5eda4aef5eea48f25eda48ac5eda4a1bdeea480adeda47ad5eda49015eea46d25eda4651ded9af08dee99369ded98572ded977835ee96495ded951315ed93cf4dee922d55ed9070bded478bbaf73b2cb2780ba9607d2f0981fa3a49d27722b6b97a172558fd397e127838d4427600000000387f2a78 ([]))
private theorem osy:osl 17 7 153000 65072 831650 1645 8095961725377981023271:=by
 have hp:aa1 17 7 153000 65072 831650 1645 0 13741034 otf=true:=by decide+kernel
 refine os4 hp Dp Dp Dp ?_
 intro q hq ht
 change 5≤q at hq
 interval_cases q<;>decide+kernel
private theorem osJ:Coverage 17 7 153000 65072 65072 65072 7 7 831650 1645 8095961725377981023271 2228207 2480000 0 7:=
 agreeS (xs:=[⟨145094,2300,2479999,16802052425314217942,0⟩]) Kq
theorem os0:osk 17 7 2480000:=
 ⟨_,_,_,_,_,osy,osJ⟩
end aaa.adH
end
end
section
noncomputable section
namespace aaa.aap
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module abk.Geometry abk.agR
open aeP Raw aae adI aab aaq
open ProximityPrize.Benchmark abk.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:ahI k}{D:Polynomial k}{S:ajz k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => ajD E ρ fam
open bgm adH
end aaa.aap
end
noncomputable section
namespace m70
open ProximityPrize.Benchmark aaa abk.Protocol abk.a5m abk.a5m.Orbit
open aaa.Raw aaa.aaq aaa.adI aaa.aeP
open scoped Classical
local notation "baseK" => AlgebraicClosure K
local notation "extK" => FractionRing (Polynomial baseK)
local notation "embedK" => algebraMap K baseK
local notation "sitesK" => ajD extK embedK
open aaa.aap aaa.adH
def osM(_b _u _g:ℕ):Prop:=False
theorem oto{f:Family}{D:Polynomial baseK}{S:aab.ajz baseK}
  {R H:ahI baseK}(τ:aap.Trace embedK f D S)(g:bgO embedK f R extK)
  (hh:aTz f (sitesK f) R H)(hi:gaT H D.natDegree):
  ¬ osM H.totalDegree (Raw.index H) (aTw H-H.totalDegree):=by
 exact fun he=>he
def m8c(b u:ℕ):ℕ:=otp b u
theorem otq{b u h:ℕ}(_hp:osn b u h):
  m8c b u= otp b u∨oso b u (m8c b u) (131071*b) (osp b u):=
 .inl rfl
def m79(b u:ℕ):Prop:=
 (u=6∧b=17)∨(u=7∧9≤b∧b≤17)
theorem os2{b u:ℕ}(h:m79 b u):
  osk b u (osp b u):=by
 rcases h with ⟨rfl,rfl⟩ | ⟨rfl,hl,hr⟩
 · exact osS
 interval_cases b
 · exact os1
 · exact osT
 · exact osU
 · exact osV
 · exact osW
 · exact osX
 · exact osY
 · exact osZ
 · exact os0
open MvPolynomial in
def osR(H:ahI baseK):Prop:=
 let P:=MvPolynomial.map (algebraMap (Polynomial baseK) extK) H
 bgm.bgp P≤1∧pderiv 2 (pderiv 3 P)≠0
/-- Restrict the unresolved case by the certified slopes and widths.
When the multiplicity estimate applies, rule out linear mixed forms too. -/
def Restricted(H:ahI baseK)(h:ℕ):Prop:=
 gaT H h ∧
 ¬ osM H.totalDegree (Raw.index H) (aTw H-H.totalDegree) ∧
 m8c H.totalDegree (Raw.index H)<os3 H ∧
 (m79 H.totalDegree (Raw.index H)→ ¬ osR H)
def Residual:Prop:=
 ∀{f:Family} {D:Polynomial baseK} {S:aab.ajz baseK} {R H:ahI baseK},
  aap.Trace embedK f D S→ bgO embedK f R extK→aTz f (sitesK f) R H →
   Restricted H D.natDegree→False
theorem otl{f:Family}{D:Polynomial baseK}{S:aab.ajz baseK}
  {R H:ahI baseK}(τ:aap.Trace embedK f D S)(g:bgO embedK f R extK)
  (hh:aTz f (sitesK f) R H):Restricted H D.natDegree:=by
 let _:CharP baseK 2130706433:=charP_of_injective_ringHom (algebraMap K baseK).injective 2130706433
 let _:CharP extK 2130706433:=
  charP_of_injective_ringHom (afd extK (F:=baseK)).injective 2130706433
 let _:Infinite extK:=Infinite.of_injective (algebraMap (Polynomial baseK) extK)
  (IsFractionRing.injective ..)
 have hu:=(aap.aay hh.band).2.2.2.1
 have hi:=osQ τ g hh
 refine⟨hi,oto τ g hh hi,?_,?_⟩
 · rcases otq hi.1 with he | hp
   · rw[he]
     exact hi.2.2.2
   by_contra! hw
   have hm:=aFu (131071+D.natDegree) hh.prime.ne_zero
   exact τ.osO g hh hu hp hw ((Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hm)
    hi.2.2.1
 · intro hc hm
   have h₇:Raw.index H=6∨Raw.index H=7:=hc.imp And.left And.left
   exact τ.osN g hh hu h₇ hm.1 hm.2 τ.short (os2 hc) hi.2.2.1
theorem m78(done:Residual):osj:=by
 intro f D S R H τ g hh _
 exact done τ g hh (otl τ g hh)
end m70
end
end
end
section
namespace m70
open aaa.bdV aaa.aap
def m7X(b u r t:ℕ):=
 ∀g,g≤u→ ¬osM b u g→f1G b u r t g (oBc b u) (osp b u)
def m71(b u:ℕ):=
 ∀g,g≤u→ ¬osM b u g→pG9 b u g (oBc b u) (osp b u)
theorem pHo:m7X 2 6 2 1:=by
 intro g hg hn
 interval_cases g
 · exact .fixed e6Y
 · exact .fixed fcs
 · exact .fixed e9H
 · exact .fixed e8a
 · exact .fixed eMC
 · exact .fixed eK3
 · exact .fixed eRw
theorem pHT:m7X 2 6 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed eJO
 · exact .fixed eAw
 · exact .fixed eu4
 · exact .fixed frq
 · exact .fixed eEz
 · exact .fixed fql
 · exact .fixed eyM
theorem pHp:m7X 3 6 2 1:=by
 intro g hg hn
 interval_cases g
 · exact .fixed eJL
 · exact .fixed eGm
 · exact .fixed eXR
 · exact .fixed eP2
 · exact .fixed eWg
 · exact .fixed eZx
 · exact .fixed eUF
theorem pHU:m7X 3 6 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed e2Q
 · exact .fixed e65
 · exact .fixed e38
 · exact .fixed elU
 · exact .fixed fbm
 · exact .fixed fcB
 · exact .fixed eWk
theorem pHq:m7X 3 6 3 1:=by
 intro g hg hn
 interval_cases g
 · exact .fixed fkF
 · exact .fixed fjl
 · exact .fixed fqh
 · exact .fixed fct
 · exact .fixed fl7
 · exact .fixed fnv
 · exact .fixed fid
theorem pHV:m7X 3 6 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed ecM
 · exact .fixed e1k
 · exact .fixed fme
 · exact .fixed e8i
 · exact .fixed e9L
 · exact .fixed d83
 · exact .fixed enN
theorem pHr:m7X 4 6 2 1:=by
 intro g hg hn
 interval_cases g
 · exact .fixed ept
 · exact .fixed ets
 · exact .fixed eCy
 · exact .fixed eEt
 · exact .fixed eN6
 · exact .fixed eHV
 · exact .fixed eAq
theorem pHW:m7X 4 6 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed eAx
 · exact .fixed egj
 · exact .fixed eZC
 · exact .fixed eH0
 · exact .fixed eJP
 · exact .fixed eP5
 · exact .fixed eUJ
theorem pHs:m7X 4 6 3 1:=by
 intro g hg hn
 interval_cases g
 · exact .fixed foV
 · exact .fixed fd0
 · exact .fixed frk
 · exact .fixed fbj
 · exact .fixed ffg
 · exact .fixed fgQ
 · exact .fixed frl
theorem pHX:m7X 4 6 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed eTw
 · exact .fixed eJQ
 · exact .fixed erV
 · exact .fixed eOf
 · exact .fixed egk
 · exact .fixed elV
 · exact .fixed fg0
theorem pHt:m7X 5 6 2 1:=by
 intro g hg hn
 interval_cases g
 · exact .fixed e3Z
 · exact .fixed e5i
 · exact .fixed enJ
 · exact .fixed ej2
 · exact .fixed eie
 · exact .fixed egd
 · exact .fixed elP
theorem pHY:m7X 5 6 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed eaS
 · exact .fixed eX0
 · exact .fixed fd4
 · exact .fixed ed8
 · exact .fixed eCD
 · exact .fixed fnB
 · exact .fixed eRE
theorem pHu:m7X 5 6 3 1:=by
 intro g hg hn
 interval_cases g
 · exact .fixed fgR
 · exact .fixed fie
 · exact .fixed e9I
 · exact .fixed fkG
 · exact .fixed fnw
 · exact .fixed fjm
 · exact .fixed fl8
theorem pHZ:m7X 5 6 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed elW
 · exact .fixed ecN
 · exact .fixed e66
 · exact .fixed eEA
 · exact .fixed egl
 · exact .fixed fo6
 · exact .fixed eAy
theorem pHv:m7X 6 6 2 1:=by
 intro g hg hn
 interval_cases g
 · exact .fixed e2L
 · exact .fixed euX
 · exact .fixed ewP
 · exact .fixed d8X
 · exact .both rfl Dp e5j euY eZy eCz
 · exact .pair ed7 eyH
 · exact .fixed d8D
theorem pH0:m7X 6 6 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .pair eMF eK7
 · exact .pair ffn ewV
 · exact .pair eOg e1l
 · exact .pair eK6 eZD
 · exact .fixed erW
 · exact .fixed ffm
 · exact .fixed fmf
theorem pHw:m7X 6 6 3 1:=by
 intro g hg hn
 interval_cases g
 · exact .fixed eWh
 · exact .fixed eTr
 · exact .fixed eXS
 · exact .fixed e2M
 · exact .fixed e1g
 · exact .fixed fqi
 · exact .fixed ffh
theorem pH1:m7X 6 6 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed fjt
 · exact .fixed eCE
 · exact .fixed fkO
 · exact .fixed eMG
 · exact .fixed ffo
 · exact .fixed eZE
 · exact .fixed d8N
theorem pHx:m7X 7 6 2 1:=by
 intro g hg hn
 interval_cases g
 · exact .fixed e1h
 · exact .fixed erQ
 · exact .fixed eaN
 · exact .both rfl Dp ej3 enK eN7 foW
 · exact .both rfl Dp ewQ eUG epu foX
 · exact .both rfl Dp fnx e5k eXT enL
 · exact .both rfl Dp eAr eEu fny eCA
theorem pH2:m7X 7 6 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed eyN
 · exact .fixed fbn
 · exact .pair erX e1m
 · exact .pair fbo e9N
 · exact .fixed ed9
 · exact .fixed e9M
 · exact .fixed eWl
theorem pHy:m7X 7 6 3 1:=by
 intro g hg hn
 interval_cases g
 · exact .fixed epv
 · exact .fixed foY
 · exact .fixed fkH
 · exact .fixed eHW
 · exact .fixed eGn
 · exact .fixed eRx
 · exact .fixed eN8
theorem pH3:m7X 7 6 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed eWm
 · exact .fixed d84
 · exact .pair eK8 fju
 · exact .pair eX2 fbp
 · exact .fixed eX1
 · exact .fixed fkP
 · exact .fixed eea
theorem pHz:m7X 8 6 2 1:=by
 intro g hg hn
 interval_cases g
 · exact .both rfl Dp fqj eCB fcv eif
 · exact .both rfl Dp eGo elQ e8c epw
 · exact .both rfl Dp fkI ecE ege fjn
 · exact .both rfl Dp fqk e8b ej4 eaO
 · exact .both rfl Dp eEv eGp euZ fl9
 · exact .both rfl Dp e5l frm foZ eAs
 · exact .both rfl Dp erR fcu frn eRy
theorem pH4:m7X 8 6 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed fqm
 · exact .fixed eP6
 · exact .fixed egm
 · exact .fixed eik
 · exact .fixed fii
 · exact .fixed eyO
 · exact .fixed eTx
theorem pHA:m7X 8 6 3 1:=by
 intro g hg hn
 interval_cases g
 · exact .fixed fjo
 · exact .fixed ett
 · exact .fixed eK4
 · exact .fixed eMD
 · exact .fixed e31
 · exact .fixed e6Z
 · exact .fixed fo0
theorem pH5:m7X 8 6 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed ewW
 · exact .fixed etx
 · exact .fixed ffp
 · exact .fixed eAz
 · exact .fixed epA
 · exact .fixed e9O
 · exact .fixed eP7
theorem pHB:m7X 9 6 2 1:=by
 intro g hg hn
 interval_cases g
 · exact .both rfl Dp d8E e8d eRz fcx
 · exact .both rfl Dp ewR eaP fcw eXU
 · exact .both rfl Dp ffi fif fgS d8Z
 · exact .both rfl Dp eig eGq eJM ej5
 · exact .both rfl Dp eZz e2N fo1 d80
 · exact .both rfl Dp d8Y etu e61 eK5
 · exact .both rfl Dp ffj eyI fgT epx
theorem pH6:m7X 9 6 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed fd5
 · exact .fixed enO
 · exact .fixed elX
 · exact .fixed ety
 · exact .fixed fjv
 · exact .fixed eil
 · exact .fixed eGu
theorem pHC:m7X 9 6 3 1:=by
 intro g hg hn
 interval_cases g
 · exact .fixed ewS
 · exact .fixed eUH
 · exact .fixed e8e
 · exact .fixed fbk
 · exact .fixed eTs
 · exact .both rfl Dp eCC fnz eN9 fro
 · exact .fixed ecF
theorem pH7:m7X 9 6 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed eK9
 · exact .fixed eJR
 · exact .fixed e8j
 · exact .fixed eGv
 · exact .fixed eRG
 · exact .fixed eUK
 · exact .fixed eGw
theorem pIo:m7X 9 7 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed eAD
 · exact .fixed fg2
 · exact .fixed e8n
 · exact .fixed e9S
 · exact .fixed eJU
 · exact .fixed ekd
 · exact .fixed e5t
 · exact .fixed e2V
theorem pIp:m7X 9 7 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .pair epG eke
 · exact .pair e5u feb
 · exact .pair el1 e9T
 · exact .pair e1r fbu
 · exact .pair fiq eEE
 · exact .pair fmk fqr
 · exact .pair eGz eCJ
 · exact .pair eX6 enU
theorem pHa:m7X 10 6 2 1:=by
 intro g hg hn
 interval_cases g
 · exact .both rfl Dp d8R e6R erM fgK
 · exact .both rfl Dp e3W epo ewL enE
 · exact .both rfl Dp fcn eMu eGh e5e
 · exact .both rfl Dp enD fkz eEo eMv
 · exact .both rfl Dp e9C fgJ ewM eV9
 · exact .both rfl Dp e2D ed0 eEp eHM
 · exact .both rfl Dp fdV euS e2E eN2
theorem pHD:m7X 10 6 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed ecG
 · exact .fixed eih
 · exact .fixed ecH
 · exact .fixed eTt
 · exact .fixed fjp
 · exact .fixed eRA
 · exact .fixed eOa
theorem pHb:m7X 10 6 3 1:=by
 intro g hg hn
 interval_cases g
 · exact .both rfl Dp eMw e2F ejX eKW
 · exact .both rfl Dp eZr eJD d8z ePY
 · exact .both rfl Dp fnm e5f e9D ejY
 · exact .both rfl Dp elL eTl eh9 fqc
 · exact .both rfl Dp eHN fh8 eia e6S
 · exact .both rfl Dp e75 fqb euT eKX
 · exact .both rfl Dp foR fkA ega fji
theorem pHE:m7X 10 6 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed epy
 · exact .fixed eWi
 · exact .fixed e8f
 · exact .fixed eP3
 · exact .fixed eii
 · exact .fixed e9J
 · exact .fixed eP4
theorem pH8:m7X 10 7 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed eMH
 · exact .fixed eAA
 · exact .fixed eim
 · exact .fixed eeb
 · exact .fixed ecO
 · exact .fixed eec
 · exact .fixed e39
 · exact .fixed fij
theorem pH9:m7X 10 7 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .pair d8O ej9
 · exact .pair e4a elY
 · exact .pair eLa e9P
 · exact .pair e5q fd6
 · exact .pair ewX ewY
 · exact .pair e2R fqn
 · exact .pair eed eP8
 · exact .pair fmg fmh
theorem pHc:m7X 11 6 2 1:=by
 intro g hg hn
 interval_cases g
 · exact .both rfl Dp eKY eaH fre e1b
 · exact .both rfl Dp eWa fco fqd eHO
 · exact .both rfl Dp d8S eEr e1a e3X
 · exact .both rfl Dp fnn eAl frf eHP
 · exact .both rfl Dp eEq eaI fl3 ed1
 · exact .both rfl Dp egb eTm eXP fdW
 · exact .both rfl Dp fgL fkB erN eJE
theorem pHF:m7X 11 6 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .pair e5m e35
 · exact .pair ej6 eyJ
 · exact .pair eUI eRB
 · exact .pair e34 e62
 · exact .fixed eu0
 · exact .fixed e32
 · exact .fixed egf
theorem pHd:m7X 11 6 3 1:=by
 intro g hg hn
 interval_cases g
 · exact .both rfl Dp eCs eWb eAm fgM
 · exact .both rfl Dp e76 eN3 fh9 eN4
 · exact .both rfl Dp d8A fno eHQ eEs
 · exact .both rfl Dp egc eZs fjj fl5
 · exact .both rfl Dp eCt fdX enF eyD
 · exact .both rfl Dp fl4 eKZ fdY e6T
 · exact .both rfl Dp eyC e2G ePZ fl6
theorem pHG:m7X 11 6 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed elR
 · exact .fixed eu1
 · exact .fixed e63
 · exact .pair fgU eHX
 · exact .fixed eRC
 · exact .fixed fo2
 · exact .fixed fig
theorem pIa:m7X 11 7 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed eUL
 · exact .fixed egn
 · exact .fixed eGx
 · exact .fixed eMI
 · exact .fixed e4b
 · exact .fixed eka
 · exact .fixed etz
 · exact .fixed eH1
theorem pIb:m7X 11 7 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .pair etA eLb
 · exact .pair eWn eyP
 · exact .pair fkQ e1n
 · exact .pair eu5 eJS
 · exact .pair e67 eMJ
 · exact .pair ewZ elZ
 · exact .pair ein d85
 · exact .pair eZF frr
theorem pHe:m7X 12 6 2 1:=by
 intro g hg hn
 interval_cases g
 · exact .both rfl Dp etp fcq eMx ed4
 · exact .both rfl Dp d8T ed2 eaJ eN5
 · exact .both rfl Dp elM ed3 euU etq
 · exact .both rfl Dp eTn eZt ewN euV
 · exact .both rfl Dp eGi eyE eZu eRr
 · exact .both rfl Dp fjk eHR fnp eUy
 · exact .both rfl Dp fcp fia eHS e1c
theorem pHH:m7X 12 6 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .pair eTu erS
 · exact .pair eXV fgV
 · exact .pair ecI fgW
 · exact .pair ecJ erT
 · exact .fixed eOb
 · exact .fixed fkJ
 · exact .fixed fcy
theorem pHf:m7X 12 6 3 1:=by
 intro g hg hn
 interval_cases g
 · exact .both rfl Dp fbd fnq frg fnr
 · exact .both rfl Dp fkC eUz erP epq
 · exact .both rfl Dp e77 ffe fbe fnt
 · exact .both rfl Dp eaK eaL eyF eCu
 · exact .both rfl Dp e1d erO e5g fqe
 · exact .both rfl Dp e3Y epp d8B eJF
 · exact .both rfl Dp enG fkD d8U fbf
theorem pHI:m7X 12 6 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed d8F
 · exact .fixed fjq
 · exact .fixed eu2
 · exact .fixed d8I
 · exact .fixed ecK
 · exact .fixed ffk
 · exact .fixed eTv
theorem pIc:m7X 12 7 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed ecP
 · exact .fixed eu6
 · exact .fixed ew0
 · exact .pair d86 e1o
 · exact .fixed e8k
 · exact .fixed fbq
 · exact .fixed eaT
 · exact .fixed eX3
theorem pId:m7X 12 7 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .pair eOh epB
 · exact .pair ffq fd7
 · exact .pair eMK e8l
 · exact .pair etB fik
 · exact .pair e4c fkR
 · exact .pair eTy ego
 · exact .pair eWo erY
 · exact .pair etC etD
theorem pHg:m7X 13 6 2 1:=by
 intro g hg hn
 interval_cases g
 · exact .both rfl Dp e1e ewO elN fqg
 · exact .both rfl Dp eMy eWd ecz eib
 · exact .both rfl Dp eWc foS eHT eRs
 · exact .both rfl Dp e6U eP0 fbh eMz
 · exact .both rfl Dp e9E fbg eJG eCw
 · exact .both rfl Dp eCv e5h eUA eXQ
 · exact .both rfl Dp e2H fqf fgN eTo
theorem pHJ:m7X 13 6 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed fd1
 · exact .pair etv frp
 · exact .pair e64 d82
 · exact .pair fcz fo3
 · exact .fixed e36
 · exact .fixed fd2
 · exact .fixed d81
theorem pHh:m7X 13 6 3 1:=by
 intro g hg hn
 interval_cases g
 · exact .both rfl Dp eUB e2I eUD fff
 · exact .both rfl Dp eGj ecA ecB ejZ
 · exact .both rfl Dp e1f eJH fic ed5
 · exact .both rfl Dp eUC eWe eTp fdZ
 · exact .both rfl Dp eic eRt eP1 fbi
 · exact .both rfl Dp frh elO fri eHU
 · exact .both rfl Dp etr e9F eAn eUE
theorem pHK:m7X 13 6 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed ej7
 · exact .fixed fgX
 · exact .fixed enM
 · exact .pair fjr eRD
 · exact .fixed fmb
 · exact .fixed egg
 · exact .fixed eZA
theorem pIe:m7X 13 7 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .pair eEB eUN
 · exact .pair eAB fnC
 · exact .pair eUM eaU
 · exact .pair enP eyQ
 · exact .pair e68 eaV
 · exact .pair e2S eJT
 · exact .pair eP9 e1p
 · exact .pair fqo eRH
theorem pIf:m7X 13 7 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .pair ffr fqp
 · exact .pair e5r enR
 · exact .pair e69 epC
 · exact .pair eyR eQa
 · exact .pair ffs fbr
 · exact .pair enQ fd8
 · exact .pair fil eZG
 · exact .pair fft eML
theorem pHi:m7X 14 6 2 1:=by
 intro g hg hn
 interval_cases g
 · exact .fixed eJI
 · exact .fixed e2J
 · exact .fixed e9G
 · exact .pair enH eyG
 · exact .pair eTq eK0
 · exact .pair d8V foU
 · exact .fixed foT
theorem pHL:m7X 14 6 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed ewT
 · exact .fixed eu3
 · exact .fixed e8g
 · exact .fixed e5n
 · exact .fixed e5o
 · exact .fixed fd3
 · exact .fixed erU
theorem pHj:m7X 14 6 3 1:=by
 intro g hg hn
 interval_cases g
 · exact .fixed eid
 · exact .fixed frj
 · exact .pair ed6 eJJ
 · exact .pair e78 eWf
 · exact .pair euW ej0
 · exact .pair eZv eK1
 · exact .fixed e6V
theorem pHM:m7X 14 6 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed eAt
 · exact .fixed eyK
 · exact .pair eXW eGr
 · exact .pair eEw e1i
 · exact .pair ecL eaQ
 · exact .pair ej8 fmc
 · exact .fixed eyL
theorem pIg:m7X 14 7 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed fnD
 · exact .fixed fjw
 · exact .fixed eCF
 · exact .pair fo7 eio
 · exact .pair eaW eH2
 · exact .pair epD e9Q
 · exact .fixed e2T
 · exact .fixed etE
theorem pIq:m71 14 7:=by
 intro g hg hn
 interval_cases g
 · exact .pair fkS eX7
 · exact .pair er3 eUO
 · exact .pair fec e8o
 · exact .pair eRK fcG
 · exact .pair fcE fml
 · exact .pair fjz ew2
 · exact .pair fcF d8Q
 · exact .pair eEF fed
theorem pIh:m7X 14 7 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .pair ekb fim
 · exact .pair eTz eLc
 · exact .pair eOi eZH
 · exact .pair eQb e7a
 · exact .pair eaX eip
 · exact .pair eu7 frt
 · exact .pair frs eQc
 · exact .pair eee egp
theorem m8r:m71 15 5:=by
 intro g hg hn
 interval_cases g
 · exact .fixed e9B
 · exact .fixed frc
 · exact .fixed eCr
 · exact .pair fqa e5d
 · refine .crest ?_
   intro d hd hb
   have hmin:14≤d:=by omega
   rcases (show d=14∨d=15 by omega) with rfl | rfl
   · exact eh8
   · exact epn
 · refine .crest ?_
   intro d hd hb
   have hmin:15≤d:=by omega
   have hfix:d=15:=by omega
   subst d
   exact frd
theorem pHk:m7X 15 6 2 1:=by
 intro g hg hn
 interval_cases g
 · exact .fixed fnu
 · exact .fixed ecC
 · exact .fixed e6W
 · exact .fixed ecD
 · exact .fixed fgO
 · exact .fixed d8W
 · exact .fixed eAo
theorem pHN:m7X 15 6 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed eOc
 · exact .fixed fmd
 · exact .fixed eHY
 · exact .fixed eGs
 · exact .fixed fnA
 · exact .fixed eij
 · exact .fixed eOd
theorem pHl:m7X 15 6 3 1:=by
 intro g hg hn
 interval_cases g
 · exact .fixed ej1
 · exact .fixed eaM
 · exact .fixed enI
 · exact .fixed eJK
 · exact .fixed eMA
 · exact .fixed eGk
 · exact .fixed eRu
theorem pHO:m7X 15 6 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed eAu
 · exact .fixed eZB
 · exact .pair egh etw
 · exact .pair egi ewU
 · exact .pair fih epz
 · exact .fixed fjs
 · exact .fixed e9K
theorem pIi:m7X 15 7 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed e5s
 · exact .fixed d87
 · exact .fixed epE
 · exact .fixed epF
 · exact .fixed egq
 · exact .fixed eX4
 · exact .fixed eCG
 · exact .fixed e4d
theorem pIr:m71 15 7:=by
 intro g hg hn
 interval_cases g
 · exact .fixed eTC
 · exact .fixed eQf
 · exact .fixed eaY
 · exact .fixed fbv
 · exact .fixed eeg
 · exact .fixed eUP
 · exact .fixed fir
 · exact .fixed fmm
theorem pIj:m7X 15 7 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .pair eGy e9R
 · exact .pair eCH fd9
 · exact .pair fio fru
 · exact .pair el0 ekc
 · exact .pair fjx eTA
 · exact .pair e8m ew1
 · exact .pair eWp eQd
 · exact .pair fcC eu8
theorem pHm:m7X 16 6 2 1:=by
 intro g hg hn
 interval_cases g
 · exact .fixed eMB
 · exact .fixed eK2
 · exact .fixed eCx
 · exact .fixed eRv
 · exact .fixed eZw
 · exact .fixed eGl
 · exact .fixed e2K
theorem pHP:m7X 16 6 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed e1j
 · exact .fixed fcA
 · exact .fixed eGt
 · exact .fixed eME
 · exact .pair ffl d8K
 · exact .fixed elS
 · exact .fixed fkK
theorem pHn:m7X 16 6 3 1:=by
 intro g hg hn
 interval_cases g
 · exact .fixed e6X
 · exact .fixed fkE
 · exact .fixed fgP
 · exact .fixed e79
 · exact .fixed fcr
 · exact .fixed epr
 · exact .fixed eAp
theorem pHQ:m7X 16 6 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed e2O
 · exact .pair e37 d8L
 · exact .pair eEx eXX
 · exact .pair eEy fo4
 · exact .pair fkL eaR
 · exact .pair eJN eXY
 · exact .fixed fgY
theorem pIk:m7X 16 7 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed eEC
 · exact .fixed frv
 · exact .fixed fcD
 · exact .fixed fnE
 · exact .fixed fg1
 · exact .fixed e2U
 · exact .fixed eZI
 · exact .fixed erZ
theorem pIs:m71 16 7:=by
 intro g hg hn
 interval_cases g
 · exact .fixed eu9
 · exact .fixed etG
 · exact .fixed egr
 · exact .fixed fis
 · exact .fixed eLe
 · exact .fixed ecQ
 · exact .fixed fo9
 · exact .fixed fjA
theorem pIl:m7X 16 7 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .pair eLd fjy
 · exact .pair eRI fqq
 · exact .pair er0 ffv
 · exact .pair eRJ fo8
 · exact .pair ffu er2
 · exact .pair d8P eTB
 · exact .pair er1 eWq
 · exact .pair fbs eOj
theorem pHR:m7X 17 6 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed fbl
 · exact .fixed eHZ
 · exact .fixed e2P
 · exact .fixed fkM
 · exact .fixed fkN
 · exact .fixed fo5
 · exact .fixed fgZ
theorem pHS:m7X 17 6 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed eWj
 · exact .fixed eOe
 · exact .fixed e5p
 · exact .fixed e8h
 · exact .fixed d8M
 · exact .fixed eAv
 · exact .fixed elT
theorem pIm:m7X 17 7 2 2:=by
 intro g hg hn
 interval_cases g
 · exact .fixed eyS
 · exact .fixed fbt
 · exact .fixed etF
 · exact .fixed eED
 · exact .fixed eef
 · exact .fixed fip
 · exact .fixed eyT
 · exact .fixed eAC
theorem pIt:m71 17 7:=by
 intro g hg hn
 interval_cases g
 · exact .fixed eeh
 · exact .fixed el2
 · exact .fixed fqs
 · exact .fixed ffw
 · exact .fixed d88
 · exact .fixed fnG
 · exact .fixed eX8
 · exact .fixed ecR
theorem pIn:m7X 17 7 3 2:=by
 intro g hg hn
 interval_cases g
 · exact .pair eMM fnF
 · exact .pair eZJ e7b
 · exact .pair enS fea
 · exact .pair eCI e4f
 · exact .pair e4e enT
 · exact .pair fmi fmj
 · exact .pair eQe e1q
 · exact .pair eX5 eH3
theorem m8f{b r:ℕ}(hl:2≤b)(hr:b≤16)(hlo:2≤r)(hhi:r≤3)(hd:r≤b):
  m7X b 6 r 1:=by
 interval_cases r
 · interval_cases b
   · exact pHo
   · exact pHp
   · exact pHr
   · exact pHt
   · exact pHv
   · exact pHx
   · exact pHz
   · exact pHB
   · exact pHa
   · exact pHc
   · exact pHe
   · exact pHg
   · exact pHi
   · exact pHk
   · exact pHm
 · interval_cases b
   · exact pHq
   · exact pHs
   · exact pHu
   · exact pHw
   · exact pHy
   · exact pHA
   · exact pHC
   · exact pHb
   · exact pHd
   · exact pHf
   · exact pHh
   · exact pHj
   · exact pHl
   · exact pHn
theorem m8g{b r:ℕ}(hl:2≤b)(hr:b≤17)(hlo:2≤r)(hhi:r≤3)(hd:r≤b):
  m7X b 6 r 2:=by
 interval_cases r
 · interval_cases b
   · exact pHT
   · exact pHU
   · exact pHW
   · exact pHY
   · exact pH0
   · exact pH2
   · exact pH4
   · exact pH6
   · exact pHD
   · exact pHF
   · exact pHH
   · exact pHJ
   · exact pHL
   · exact pHN
   · exact pHP
   · exact pHR
 · interval_cases b
   · exact pHV
   · exact pHX
   · exact pHZ
   · exact pH1
   · exact pH3
   · exact pH5
   · exact pH7
   · exact pHE
   · exact pHG
   · exact pHI
   · exact pHK
   · exact pHM
   · exact pHO
   · exact pHQ
   · exact pHS
theorem m8h{b r:ℕ}(hl:9≤b)(hr:b≤17)(hlo:2≤r)(hhi:r≤3)(hd:r≤b):
  m7X b 7 r 2:=by
 interval_cases r
 · interval_cases b
   · exact pIo
   · exact pH8
   · exact pIa
   · exact pIc
   · exact pIe
   · exact pIg
   · exact pIi
   · exact pIk
   · exact pIm
 · interval_cases b
   · exact pIp
   · exact pH9
   · exact pIb
   · exact pId
   · exact pIf
   · exact pIh
   · exact pIj
   · exact pIl
   · exact pIn
theorem m8i{b:ℕ}(hl:14≤b)(hr:b≤17):m71 b 7:=by
 interval_cases b
 · exact pIq
 · exact pIr
 · exact pIs
 · exact pIt
end m70
end
section
noncomputable section
namespace aaa.aaq
open aeP Raw aae
theorem m8k:
  570000000000000*aBn 16 4+discard 17 6≤(aaP 17 6:ℚ):=by
 have h:570000000000000*180*(6*16*4^2)+fee 17 6 17 6 ≤
   720*aaP 17 6+570000000000000*180*(3*4^3):=by decide+kernel
 have hh:=aPs h
 push_cast at hh
 unfold aBn
 norm_num at hh ⊢
 exact hh
end aaa.aaq
end
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR
open aeP Raw aae aaq abk.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][CharP E 2130706433][Infinite E]
 {fam:Family}{y:K→ Coord→E}{R H:ahI k}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
theorem aTz.m75(hh:aTz fam y R H)
  (table:Concrete k fam y)(seed:Seed fam y R)
  (hi:Raw.index H=6)(hb:H.totalDegree=17)
  (ht:bgm.bgp (toE H)≤1)
  (hd:pderiv 2 (pderiv 3 (toE H))=0):False:=by
 obtain hf:=hh.full.m5j table (hh.toAtom.short seed)
  (show Raw.index H=4+2 from hi) (show 16≤17 by decide)
  (by decide) (by decide) ht hd (by omega) (by decide)
  (show aBn 16 4≤aBn 16 4 from le_rfl)
 rw[hi,hb] at hf
 apply hh.aaS.not_ge
 rw[hb,hi]
 exact(Nat.cast_le (α:=ℚ)).mp (hf.trans (by simpa only[Nat.cast_ofNat] using m8k))
end aaa.adI
end
noncomputable section
namespace m70
open ProximityPrize.Benchmark aaa abk.Protocol abk.a5m abk.a5m.Orbit
open aaa.Raw aaa.aaq aaa.adI aaa.aeP
section
open scoped Classical
local notation "baseK" => AlgebraicClosure K
local notation "extK" => FractionRing (Polynomial baseK)
local notation "embedK" => algebraMap K baseK
local notation "sitesK" => ajD extK embedK
open aaa.aap aaa.adH
theorem m8t:m72 560:=m8s
theorem m77{f:Family}{D:Polynomial baseK}{S:aab.ajz baseK}
  {R H:ahI baseK}(τ:aap.Trace embedK f D S)(g:bgO embedK f R extK)
  (hh:aTz f (sitesK f) R H):560<D.natDegree:=
 Nat.lt_of_not_ge (fun hd=>m8t hd τ g hh)
def m7Z:Prop:=
 ∀{f:Family} {D:Polynomial baseK} {S:aab.ajz baseK} {R H:ahI baseK},
  aap.Trace embedK f D S→ bgO embedK f R extK→aTz f (sitesK f) R H →
   560<D.natDegree→Restricted H D.natDegree→False
theorem m8o(done:m7Z):Residual:=by
 intro f D S R H τ g hh ht
 exact done τ g hh (m77 τ g hh) ht
/-- The quadratic case has only two pair weights. In the linear case,
the index and total degree determine whether the mixed derivative vanishes. -/
def m7Y(H:ahI baseK):Prop:=
 (bgm.bgp H=2∧6≤Raw.index H ∧
  (aag.aeA H=2∨aag.aeA H=3)) ∨
 (bgm.bgp H≤1∧(Raw.index H=6→H.totalDegree≤16) ∧
  (Raw.aPC extK H↔Raw.index H=5∨(Raw.index H=6∧H.totalDegree≤16)))
theorem m76{f:Family}{D:Polynomial baseK}
  {R H:ahI baseK}(g:bgO embedK f R extK)(hh:aTz f (sitesK f) R H)
  (hi:Restricted H D.natDegree):m7Y H:=by
 let _:CharP baseK 2130706433:=charP_of_injective_ringHom (algebraMap K baseK).injective 2130706433
 let _:CharP extK 2130706433:=
  charP_of_injective_ringHom (afd extK (F:=baseK)).injective 2130706433
 let _:Infinite extK:=Infinite.of_injective (algebraMap (Polynomial baseK) extK)
  (IsFractionRing.injective ..)
 have hp:=hi.1.1.2.2
 have hu:Raw.index H≤7:=by omega
 have ht:3*bgm.bgp H≤Raw.index H:=by
  have he:bgm.bgp H≤Raw.index H/3:=by
   refine Finset.sup_le fun x hx=> ?_
   have hx':adI.ord x≤Raw.index H:=Finset.le_sup (f:=Finsupp.weight Fin.val) hx
   rw[bgm.aem]
   rw[adI.ad8] at hx'
   omega
  omega
 by_cases h:bgm.bgp H=2
 · have hl:2≤aag.aeA H:=by
    refine h.ge.trans ?_
    refine Finset.sup_le fun x hx=> ?_
    have hx':Finsupp.weight aag.tag x≤aag.aeA H:=
     Finset.le_sup (f:=Finsupp.weight aag.tag) hx
    rw[bgm.aem]
    rw[aag.aem] at hx'
    omega
   have hr:aag.aeA H≤3:=by
    refine Finset.sup_le fun x hx=> ?_
    have hx':adI.ord x≤Raw.index H:=Finset.le_sup (f:=Finsupp.weight Fin.val) hx
    rw[aag.aem]
    rw[adI.ad8] at hx'
    omega
   exact .inl ⟨h,by omega,by omega⟩
 have h₀:bgm.bgp H≤1:=by omega
 have ht':bgm.bgp (MvPolynomial.map (algebraMap (Polynomial baseK) extK) H)≤1:=by
  rw[bgm.bhY]
  exact h₀
 refine .inr ⟨h₀,?_,?_,?_⟩
 · intro h₆
   by_contra! hb
   have he:H.totalDegree=17:=by omega
   obtain⟨table⟩:=g.table
   refine hh.m75 table g.seed h₆ he ht' ?_
   by_contra hm
   exact hi.2.2.2 (.inl ⟨h₆,he⟩) ⟨ht',hm⟩
 · intro hm
   have hlin:¬m79 H.totalDegree (Raw.index H):=
    fun he=>hi.2.2.2 he ⟨ht',hm⟩
   unfold m79 at hlin
   omega
 · rintro (h₅ | ⟨h₆,hb⟩)
   · exact hh.mixed h₅
   intro he
   obtain⟨table⟩:=g.table
   exact hh.bh0 table g.seed h₆ (by omega) hb ht' he
def m73:Prop:=
 ∀{f:Family} {D:Polynomial baseK} {S:aab.ajz baseK} {R H:ahI baseK},
  aap.Trace embedK f D S→ bgO embedK f R extK→aTz f (sitesK f) R H →
   560<D.natDegree→Restricted H D.natDegree→m7Y H→False
theorem m8b(done:m73):m7Z:=by
 intro f D S R H τ g hh ht hi
 exact done τ g hh ht hi (m76 g hh hi)
end
section
open aaa.aap aaa.adH MvPolynomial
open scoped Classical
local notation "baseK" => AlgebraicClosure K
local notation "extK" => FractionRing (Polynomial baseK)
local notation "embedK" => algebraMap K baseK
local notation "sitesK" => ajD extK embedK
theorem m74:m73:=by
 intro f D S R H τ g hh hd hi hc
 let _:CharP baseK 2130706433:=charP_of_injective_ringHom (algebraMap K baseK).injective 2130706433
 let _:CharP extK 2130706433:=
  charP_of_injective_ringHom (afd extK (F:=baseK)).injective 2130706433
 let _:Infinite extK:=Infinite.of_injective (algebraMap (Polynomial baseK) extK)
  (IsFractionRing.injective ..)
 let P:=MvPolynomial.map (algebraMap (Polynomial baseK) extK) H
 obtain⟨⟨hp,hl,hr,_⟩,hs,amP,_⟩:=hi
 have hcases:=hp.2.2
 have hu:Raw.index H≤7:=by clear * - hcases;omega
 have hgate:=m8j hcases
 let v:=aTw H-H.totalDegree
 have hdg:aTw H=H.totalDegree+v:=(Nat.add_sub_of_le (aTr H).1).symm
 have hv:v≤Raw.index H:=by have:=(aTr H).2;omega
 have hdegree:=m8e H
 have hmax:=hWH hu
 rcases hc with ⟨ht,hu',hp'⟩|⟨ht,hb,hm⟩
 · have hmin:2≤adH.aeA H:=by
    change 2≤aag.aeA H
    omega
   have card:m7X H.totalDegree (Raw.index H) (adH.aeA H) 2:=by
    rcases hcases with ⟨he,_⟩|⟨he,h₁,h₂⟩|⟨he,h₁,h₂⟩
    · omega
    · rw[he]
      exact m8g h₁ h₂ hmin hmax hdegree
    rw[he]
    exact m8h h₁ h₂ hmin hmax hdegree
   exact τ.f18 g hh hd hgate hu ht hdg hl hr (card v hv hs)
 change m8c H.totalDegree (Raw.index H)<aab.width P at amP
 have hw:aab.width P≤Raw.index H:=(aab.ahg P).trans hh.full.index.le
 rcases hcases with ⟨he,hb'⟩|⟨he,h₁,h₂⟩|⟨he,h₁,h₂⟩
 · have low:5≤aab.width P:=Plane.aPE (hh.mixed he)
   have card:m71 H.totalDegree (Raw.index H):=by rw[he,hb'];exact m8r
   exact τ.m8q g hh hd hgate (Or.inl ⟨he,hb'⟩) ht
    ⟨le_trans (by decide:3≤5) low,le_trans hw (by omega:Raw.index H≤6)⟩ hdg hl hr (card v hv hs)
 · have hi₆:=hb he
   have hmix:pderiv 2 (pderiv 3 P)≠0:=hm.mpr (Or.inr ⟨he,hi₆⟩)
   have hmin:=(mXe hmix).2
   change 2≤adH.aeA (MvPolynomial.map (algebraMap (Polynomial baseK) extK) H) at hmin
   rw[hNr.bhX] at hmin
   have card:m7X H.totalDegree (Raw.index H) (adH.aeA H) 1:=by
    rw[he]
    exact m8f h₁ hi₆ hmin hmax hdegree
   exact τ.m8p g hh hd hgate he ht hmix hdg hl hr (card v hv hs)
 have hnomix:pderiv 2 (pderiv 3 P)=0:=by
  by_contra hn
  have:=hm.mp hn
  omega
 by_cases hh₁:H.totalDegree≤13
 · exact m8u g hh he h₁ hh₁ ht hnomix
 have h₃:14≤H.totalDegree:=by omega
 have top:bgm.bgp P≤1:=(bgm.bhY _).le.trans ht
 have w₆:aab.width P≤6:=m8d (hh.full.index.trans he) top hnomix
 have card:m71 H.totalDegree (Raw.index H):=by rw[he];exact m8i h₃ h₂
 have hw':3≤aab.width P:=Plane.aPF hh.full.derivative
 exact τ.m8q g hh hd hgate (Or.inr ⟨he,h₃,h₂⟩) ht ⟨hw',w₆⟩ hdg hl hr (card v hv hs)
end
end m70
end
namespace ProximityPrize.Benchmark
open aaa
theorem m8v:m70.Transfer:=by
 let k:=AlgebraicClosure abk.Protocol.K
 let E:=FractionRing (Polynomial k)
 let _:CharP k 2130706433:=charP_of_injective_ringHom (algebraMap abk.Protocol.K k).injective 2130706433
 let _:CharP E 2130706433:=
  charP_of_injective_ringHom (afd E (F:=k)).injective 2130706433
 let _:Infinite E:=Infinite.of_injective (algebraMap (Polynomial k) E)
  (IsFractionRing.injective ..)
 intro f R H D S τ src fit apE band bound
 exact aaa.adI.m8m (ρ:=algebraMap abk.Protocol.K k) (E:=E) aaa.adI.m8l τ src fit apE band bound
theorem m8a:jYK.jYJ 264940000000000000 1 890:=by
 apply m70.lower m8v
 apply m70.finish
 apply m70.m8n
 apply m70.m78
 apply m70.m8o
 exact m70.m8b m70.m74
end ProximityPrize.Benchmark
end
end
