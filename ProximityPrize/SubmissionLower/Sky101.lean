import ProximityPrize.SubmissionLower.Sky057
import ProximityPrize.SubmissionLower.JointSources
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasGatherBase71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable{J P:Ideal R}{L:List System}{U V:System}
variable{n i j G C:ℕ}{N:Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable{axis:Bool}{d:ℕ}
variable{E z s r b a x:ℚ}
variable{μ:ℚ}{rows:Layers μ}
variable{k l:ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable{F H:R}{i₀:Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable{p:Parameters}{c:Phase}{D₁:Catalog}
variable{ρ:Entry}
variable{tab:Layers (val p.mass)}
variable{κ:Type}{U₀:Finset κ}{M:κ→Ideal R}{ax:κ→Bool}
variable{w t count:κ→ℚ}{u:κ→Entry}{B₀:Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable{g:Decoders}{w₀:K}{Γ:Finset K}{h:ℕ}{U₁:Submodule K1_14.L Source2}
variable{J₁:Ideal R}{Γ':Finset K}{τ:ℚ}
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable{J₀ I₀:Finset (Ideal R)}{f:Ideal R→Finset K}
variable{t₀:Ideal R→ℚ}
namespace Gathering
variable(q:Gathering N C p g w₀ Γ P τ Γ' I₀ f)
section
include q
theorem low:start≤τ:=by
 rw[q.age_eq,activeTime];split
 · exact start_lt.le.trans middle_lt.le
 exact le_max_left _ _
theorem reaches(hne:P≠ ⊥)(ha:middle<τ):τ≤age N C P:=by
 have he:=q.age_eq
 rw[activeTime,ite_eq_right hne] at he
 rcases max_choice start (age N C P) with hm|hm
 · exact(ha.not_ge ((he.trans hm).le.trans start_lt.le)).elim
 exact(he.trans hm).le
theorem side_nn(he:0<E)(l:Pane):0≤ratedH l E P:=by
 unfold ratedH;split
 · exact le_rfl
 next hn=>exact l.actual_nn he (q.regular hn)
theorem side_half(he:0<E)(l:Pane):ratedG E P/2≤ratedH l E P:=by
 unfold ratedG ratedH;split
 · norm_num
 next hn=>exact l.half he (q.regular hn)
theorem fee_nn(he:0<E):0≤directFee E P:=
 allowance_nn (q.side_nn he _) (q.side_nn he _)
theorem loss_nn:0≤ ∑i∈I₀,kidLoss τ i:=
 sum_nonneg fun i hi=>q.all.loss_nn hi
theorem take_le(he:0<E):(entryAt P E τ Γ' I₀).N*Census.scale≤Γ'.card:=
 retained_le (Nat.cast_nonneg _) (add_nonneg (q.fee_nn he) q.loss_nn)
theorem stated(he:0<E):Stated N C E (val p.gap) P (isAxis P) (entryAt P E τ Γ' I₀):=by
 refine⟨⟨q.low,q.high,le_max_left _ _,sum_nonneg (fun i hi=>q.all.pay_nn he hi),?_,
  q.side_nn he firstPane,q.side_nn he secondPane⟩,?_,q.regular,q.early,?_,?_,?_,q.side_half he firstPane,
  fun hn=>(hn rfl).elim,Or.inl rfl⟩
 · change 0≤ratedG E P;unfold ratedG;split
   · exact le_rfl
   next hn=>exact baseLens.nn he (q.regular hn)
 · intro hh;simp[entryAt,ratedG,ratedH,hh]
 · intro hh;exact ite_eq_right hh
 · intro hh;exact ite_eq_right hh
 intro hh;exact ite_eq_right hh
theorem active(ss:Survey N G C E p tab)(sd:Schedule p c E)(pk:Packet g w₀ Γ h)
  (ht:Tuning c h):
  Allocation c E (entryAt P E τ Γ' I₀) (sheetPart I₀) (curvePart I₀) (shOf f) (cvOf f τ):=by
 refine Terminals.alloc (ρ:=entryAt P E τ Γ' I₀) q.all ss sd pk ht rfl ?_
 intro ha
 refine or_iff_not_imp_left.mpr fun h₀=>le_trans ?_ (q.covers ha)
 have hx:=retained_pos h₀
 exact(add_le_add (le_refl _) (le_add_of_nonneg_left (q.fee_nn ss.scale.large))).trans hx
end

/- AtlasGatherHost71 -/
section
include q
theorem inside(ss:Survey N G C E p tab)(sd:Schedule p c E)(hne:P≠ ⊥):
  val c.s*(entryAt P E τ Γ' I₀).Q≤(entryAt P E τ Γ' I₀).H:=by
 have hs:=q.stated ss.scale.large
 have hn:=hs.basic.charge
 obtain h₀|⟨i,hi⟩:=I₀.eq_empty_or_nonempty
 · rw[show(entryAt P E τ Γ' I₀).Q=0 by simp[entryAt,h₀],mul_zero]
   exact hs.basic.height
 have ha:=q.reaches hne (q.all.low i hi)
 have hu:=q.regular hne
 have hh:=firstPane.inside (z:=start) (r:=τ-start) (d₀:=rankKid) (M:=id) (U₀:=I₀)
  ss.weights ss.scale ss.recipe.gap.le Dual.gap_pos.le (sub_nonneg.mpr q.low)
  ss.left.clock hu (by linarith only[ha]) q.all.antichain q.all.child q.all.later q.through
 rw[hs.height hne]
 refine le_trans (mul_le_mul_of_nonneg_right sd.frame.side hn) ?_
 rw[mul_comm Dual.V,mul_comm]
 exact(le_div_iff₀ (mul_pos ss.scale.large Dual.V_pos)).mp hh
theorem charged(ss:Survey N G C E p tab)(sd:Schedule p c E)(pk:Packet g w₀ Γ h)
  (hne:P≠ ⊥):Charged c (entryAt P E τ Γ' I₀):=by
 have hs:=q.stated ss.scale.large
 refine⟨hs.basic,q.inside ss sd hne,hs.front,q.side_half ss.scale.large secondPane,?_⟩
 have hh:=(q.take_le ss.scale.large).trans (Nat.cast_le.mpr (card_le_card q.sub))
 obtain⟨_,_,_,_,_,_,_,_,hc,_⟩:=pk
 rw[←hc] at hh
 apply le_of_mul_le_mul_right _ Census.scale_pos
 exact hh.trans (by norm_num[Census.scale])
theorem host(ss:Survey N G C E p tab)(sd:Schedule p c E)(pk:Packet g w₀ Γ h)
  (ht:Tuning c h)(hne:P≠ ⊥)(hg:Grades P (entryAt P E τ Γ' I₀)):
  Host c E P (isAxis P) (entryAt P E τ Γ' I₀) g w₀ Γ Γ' h
   (sheetPart I₀) (curvePart I₀) (shOf f) (cvOf f τ):=by
 have hs:=q.stated ss.scale.large
 refine⟨q.regular hne,pk,ht,sd.frame,sd.price,sd.high,q.ground,q.sub,q.take_le ss.scale.large,
  q.charged ss sd pk hne,hs.degree hne,hs.height hne,hs.reverse hne,hg,q.active ss sd pk ht,?_⟩
 intro i h ha
 have hi:i∈I₀:=(mem_filter.mp h).1
 obtain⟨hj,hl⟩:=q.all.top h
 refine⟨i,f i,hj,ss.panel sd hj hl q.high ha (q.all.samples _ hi) pk ht (q.all.sub _ hi),
  dite_eq_left hj.size.le,q.through i hi,?_⟩
 intro r hr
 rw[hs.degree hne]
 have he:start+r≤age N C P:=(by
  have he':r≤τ-start:=hr.2.2
  linarith only[he',q.reaches hne ha])
 exact ss.surfaceN_bound (q.regular hne) hj hr.2.1.le he hl.1 (q.through i hi)
end

/- AtlasGatherResult71 -/
section
include q
theorem certify(ss:Survey N G C E p tab)(sd:Schedule p c E)(pk:Packet g w₀ Γ h)
  (ht:Tuning c h)(hd:Designed p)(hc:Invoice p.G P (entryAt P E τ Γ' I₀).N)
  (hp:ParentPrices c D₁ E g w₀ Γ h):
  ∃ρ:Entry,Stated N C E (val p.gap) P (isAxis P) ρ∧Dual.Local c D₁ ρ ∧
  ρ.N=(entryAt P E τ Γ' I₀).N∧ρ.Q=(entryAt P E τ Γ' I₀).Q∧ρ.t=τ:=by
 let ρ:=entryAt P E τ Γ' I₀
 have hs:Stated N C E (val p.gap) P (isAxis P) ρ:=q.stated ss.scale.large
 have h₀:c.Plain ρ:=(q.active ss sd pk ht).plain sd.frame
 by_cases he:P= ⊥
 · have hx:ρ.t=stopAt:=q.age_eq.trans (ite_eq_left he)
   exact⟨ρ,hs,.free hx rfl h₀,rfl,rfl,rfl⟩
 by_cases hu:ρ.N≤ smallFront*ρ.H
 · refine⟨ρ,hs,.small (.front rfl ?_) h₀,rfl,rfl,rfl⟩
   intro x _
   exact hu.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hs.basic.height)
 by_cases hv:ρ.N≤ smallBack*ρ.J
 · exact⟨ρ,hs,.small (.back rfl hv) h₀,rfl,rfl,rfl⟩
 have hr:=And.intro (le_of_not_ge hu) (le_of_not_ge hv)
 have hg:=hs.grades ss hd hc he hr
 have hh:=q.host ss sd pk ht he hg
 have hn:ρ.N≠0:=fun h=>hu (h.trans_le (mul_nonneg (Dual.val_nn _) hs.basic.height))
 have ha:ρ.N*Census.scale+(directFee E P + ∑i∈I₀,kidLoss τ i)≤Γ'.card:=retained_pos hn
 have hy:debit ρ≤directFee E P:=direct_limit hh.charged hg.H hg.J
 obtain⟨fam,hfam,hy'⟩:=hp hh (le_trans (add_le_add le_rfl
  (hy.trans (le_add_of_nonneg_right q.loss_nn))) ha)
 exact⟨reclass ρ fam,hs.changed he hr hfam,hy',rfl,rfl,rfl⟩
end
end Gathering
end Iris71.Geo
end
end

/- IrisAxis880 -/
section
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
namespace Iris71.Dual.Data
open Certificate
def a880c:ℕ→ℕ:=entry 3 0x249249249200000000000000022492492240000000
def a880G:ℕ→ℕ:=entry 34 0x3678312b4d9e0c4ad3678312b4d9e0c4ad3678312b4d9e0c4ad3678312b4d9e0c4ad3678312b4d9e0c4ad3678312b4d9e0c4ad3678312b6108503b56d4be178211f3003b3e3326080fa3a94a65dd5f7be9d41b59547d1d4a535b69d82666da760999d6f7526075bdd4981d6f752607c664c105f02b33bc7d1d4a535f19930417c664c10611f3003b8ceeb32ea1360fcc02ebd3c4e8baf4f13a2ebd3c4e8baf4f13a2ebd3c4e8baf4f13a2ebd3c4e8baf4f13a2ebd3c4e8baf4f13a3678312b4d9e0c4adb2277ef8e3528c940842140ed60f17072f75625576a108503b5744fd8121d13f60483e3326080f8cc9820
def a880H:ℕ→ℕ:=entry 34 0x1c42ba9e07525729a1e4ffeaf07d5a82de205d42c00858f9322226a86d12f550674c1c42ba9e07525729a1e4ffeaf07d5a82de205d42c01b49cd76c784e72db6242031446d14caa0c8137d27587b1f15ae26bf9d2369a53a8e5a00b0f06700a14749562d7ca2690965ca1cd2ee87b72080a62d3c9a1509619de9db1a526edb372080a62db1394d8d6f80aaead7c9762171865402fee5da7d9252df54138f55025853832df36ce0cb7cdb372c3d2e4c411c3ee29d602c007619a968bd5419d3089aa1b445a1a6184d1eaeecc16fd04eb053d5e330883b5daa69d98ba09e97b1449e4ecba3846abd4091fc8080d432
def a880J:ℕ→ℕ:=entry 33 0x36a080cf9b504067cda82033e6d41019f36a080cf9b504067cda82033e6d41019f43396432219cb21910ce590c88672c864433964324224c848de83451fb227be62a3e5b75ac9f5b7a67177f91d8aea5e4bf37d4599f7b6e7d81f1b73ec0f904fe0f3d827f079ec13f83cf5f23a6ed31197ffeb89de7d5a4493bf8ba249dfc5d094a1f6699afe63548ccb91b4bb962fca5dcb17e52ee58bf29772c5f94edf9bd545dcb17e52ee58bf29772c5f94bb962fca5dcb17e543396432219cb2192c93f3a751ae503e885008ed4c25287d99d79890f108932123747827b6ba3c13db4f96dd6b27cb6eb59
def a880g:ℕ→ℕ:=entry 30 0x8aa35a423989ad092ea8a4233c2ac09301914266de0b089ebbec0de37db09cd42e42850b0c0a613d2c2ad4a800938aa304f44f0d0c8773a021c818708c0677430217c106796dec266c32f0d73ddc825ff94809ec57e0281e97909431bb024e230f099fb30c28f51a009cff73c26c41190965229826a2f1f0a42364026564d3ccf2f2f80beae580acfa428485901d13708c384e0df6615e5d6e892647aa22288318f11df210378df6c22a464c0b5b40302406adf086c310029c7c4c0781643c21c8187076a0fd02ae538203f70578313dec2
def a880h:ℕ→ℕ:=entry 29 0x8fdc4804c8e44028e133e1445a5c0aeb1b085e3ac4c2b92756776d32b0a2bc87856b477c2e361b618a46300af5493905f06586e5472c22f0b6a1a8df8688aeab685dd29762d117d316b7efa8905e7784dde8021ee57d5108682c099187b04a9ac181c4514510619ff887da824444eb201e16788103b99f07733a73e7bd1467fb102d3d346d4194888f8bafdfc05dda19533b2b5fa661c9593693ed6c7f1eeb3bb69958578db1c2df2ef612464e50f000f28683df78473b1601f8a27314a3bc0071d8f58811585e26bc509
def a880j:ℕ→ℕ:=entry 29 0x8b09f404765e5824d5d1211ab1f20936e5c84d14a2c229474206f6e280c18d5b86382ce8333dda61a6e14b0b6171509eba3fc37f7056128454008c61370669411819efff0133cb260d7833604c197fc284669a163b9770a43f71051c2164268b2a4168fff90acf51088980640296681413570a60b2fe3c053aaa73368ed8405fa9660aeadfc8922507062fa66e2728a4115fc86b125c579c8917e3e78f6f360449035055821142d7748012087aa08f2bdf853a7700200870610e92fe076ca1a055e60040fe65d21ab6ec2
def a880Z:ℕ→ℕ:=entry 28 0x6e82240717e9d0751b5807057e20752db307a871206defc902c485207d02190808a7808461580888fb00759af50fcbdfa09fca8806bb59206f9d3309975cd052922e07a81b80ab91ab079276607e8e8107feabd0762026075997707abd0508296ae07d249607b99e2077d21d07b3045082d5a307a3be7a35d620025ff79089e15e0e6ac590f7ecdd0f8de7411746981d2c1f11b3a3f3300c6e602c485206e73f80000000072dd9306b6b30085365e05fb8a506bb59205e8f1b088c480032912b09d00b3
def a880R:ℕ→ℕ:=entry 36 0x2d8be05de2e27855352ee10d6502debc33a22ee4b49e02ff2211c42d6dd66391ce364bab306d0cfab3119ffa2a31d3413023299ee7692efa6d65843c441e64361fdbc112c9310ce82d5d1cf37350f4c38a2718b50822f7e3cf2b380c6ef4c2f3beee57304282d713083b4ece2ea61c6112e8be1a552f898dbaa3102b85852ffe5e9de2fb399f4a2efa37d252f9f8385d310e581512f70e6de8d996410341ac69f24a32e096abc41b466d1e4419ab04d443a94954483f0d1a15d316bd7d5a101aab3774534f051ce364bab2d88f89cb0000000002e02986912c83e1b7d317e28e012a0e0a94f2c9310ce829cd596c232236f48d1ead884a235a8838d4
def catalog880:Catalog:=
 ⟨56,fun i=>
  let f:=match a880c i with
   | 0=>Family.full
   | 1=>Family.weak
   | 2=>Family.front
   | 3=>Family.back
   | _=>Family.base
  ⟨f,a880G i,a880H i,a880J i,a880g i,a880h i,a880j i,a880Z i,a880R i,true⟩⟩
end Iris71.Dual.Data
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisAxis1080 -/
section
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
namespace Iris71.Dual.Data
open Certificate
def a1080c:ℕ→ℕ:=entry 3 0x112491249249240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def a1080G:ℕ→ℕ:=entry 34 0xb104ceaf2c4133abcb104ceaf2c4133abcb104ceaf2c4133abcce4bda723392f69c8ce4bda723392f69c8ce4bda723392f69c8ce4bda723392f69c8ce4bda723392f69c8ce4bda728b6819e46171e04718570df1461468f430851a3d0c1f87c708e7e1f1c239f721e86e7dc87a1b9f721e86e7d1b360b1f46cd82c76cd59331db3564cc7676b72add880548a75c9731a9bdee59096f7b96425bc93d0e86ece52321b9dec0a767d3314999df23d0560816e58d80ab3143602acc50d7f50a9225fd42a4897f50a922592fab6856364258058d9096016364258058826757d62099d5f58826757d461d19be5187466f944c2919d5130a467544c2919d4a35837ed28d60dfb4a35837ed277b85da49dee1769277b85da49dee1769277b85da49dee17692620fdba49883f6e90b8f023842e3c08e10b8f023842e3c08e10b8f023842e3c08e10a347a18428d1e8610a347a18428d1e8610a347a18428d1e8610a347a18428d1e8610a347a18428d1e86108d9f1f742367c7dd08d9f1f742367c7dd08d9f1f73b3b5b954eced6e553b3b5b954eced6e553b3b5b954eced6e553b3b5b954eced6e553b3b5b954eced6e553b3b5b954eced6e553b3b5b954eced6e553b3b5b954eced6e553b3b5b954eced6e553b3b5b954eced6e553b3b5b954eb92e6353ae4b98d4eb92e6353ae4b98d4eb92e6353ae4b98d4eb92e6353ae4b98d4eb92e6353ae4b98d4eb92e6353ae4b98d4eb92e6353ae4b98d4eb92e6353ae4b98d4eb92e6353ae4b98d4eb92e6353ae4b98d4eb92e6353ae4b98d4eb92e635
def a1080H:ℕ→ℕ:=entry 34 0x5c6517b0af9acf8391ac8d8a846b2362a0aa1ade9d1bf4a25aecd0ec3ef9edd932a63585e66e7dd6b838dc0f53c0a64953df8d6b7a146c522078539296c5e89438e630746b089d9146acb90850f71b2914e60809415024e0535217dfe89597ec0965375abe31685c3de956345f2194d296b7c58c7c15bd15693e8252b6cead5338b18a15a50de5a96896355a5234dba114bc276364939e4b016e0d6544612c10d1d8bc85fe8647b34f8db055129866a65c059c4a9bfd4310e123e8cb50659b31db6d508c38b04e95e221e1e5dce11d6a2e5ddcdc4b977737182b5076052d5ad9c42e328bd86142dfdc4566b3b496b6b1a83f2a89aa600aa26a980a170ccd41d6ea33bb4edfa978523813fbd48e04fef4a348845026e0c8e789b83239e26e0c8e78ae43514925bccbcd69dfa90e58b5325b69dbb41f95618e3dfdd1d505e9d226a8c5d6996a9c7c8553cc2da154f30b6625b990fd6676312145376e7710170482035acad144d6b2b4512afd4820a2fd4bf128bf52fc499c2e91ea670ba47a93345f890a2b1c5a6e06abaad57411817f1a1a5c1d455f4aad0138bd287b476295838f2ccc23f3cb3308fce34200dc3203cb9c0c80f2e702f19c75989d519aa1275466a84958c39f0246a6265c89e428e61f8f05f707a5967831e9659e0edbb249d0a28674a2e05fe66c573e6307b1a0f87dc45e8766935572567304e03f91a91cdd11fe41633bfa8f21f7e2f38a52f330d309fb6a31d87a980a469b742272915a4498c1a638224db93548554347d205c610907d8ed3cb1e6b08dcc79ac2373
def a1080J:ℕ→ℕ:=entry 33 0x1633af608b19d7b0470a9aacc2c675ec11633af608b19d7b04677243633fa6985699dc90d8cfe9a615a677243633fa6985699dc90d8cfe9a615a677243633fa6985699dc90d8e2e3913e70bdb5863918480cec2a03410a44b77b18fc8a8e718a32bdddbef75298603a80b6913b837ab892ed7c53ea0b0901e7bb87c705c1f5da769ce2404119db6e607745352f71e6ff97b8f37fcb7a58fa79c7bf6bc2dd3bb67e67f95c5eb3d15d2b5829e65b8c0a1eecc6050f76635f3e60157fe95576d7cf98055955d67dac7f9a3a96fea487ab1fe68ea58a8926d2c544936962a249b4a35ae30951ad7184a8ab67be55148b496a2ad9ef94a5bae94252dd74a1296eba50abe506614a050c8ba5028645d57ca0cc29a00d46a4a050c8ba4d73541d26b9aa0e8613d7464309eba32184f5d190c27ae8c8613d7464309eba322d753a253a8301008566933645aea744a159a4cd916ba9d128566933645aea744a159a4cd90acd266c9c943c70425ca79327250f1c109729e4c84b94f26474efd4f9f2e7229ced861aaa8e9dfa9f3e5ce4539db0c35551d3bf53e7cb9c8a73b6186aaa3a77ea7cf973914e76c30d55474efd4f9f2e7229ced861aaa8e9dfa9f3b6186aa9f2e7229ced861aaa8e9dfa9f3b6186aa9d8572514ec2b928a8df0b68f3b0ae4a2a37c2da3cec2b928a8df0b68f3b0ae4a2a37c2da3cec2b928a8df0b68f3b0ae4a2a37c2da3cec2b928a7615c94546f85b479d8572514ec2b928a8df0b68f3b0ae4a2a37c2da3d1be16d1e7615c945
def a1080g:ℕ→ℕ:=entry 30 0x30837e4f02d22e20620c56218a0ce84643c61b3083850c0d267e11cc5d8c480948451b649fbc7a5325621b31b1c94f1193287147ccb0a22712e534ef4c29966f08e2f04c221c6e61628e1bc4eaca1b141600ac202891e11f4308020127ae12aa8bd44a1d05c10a142785f54de113a90da8531b9e0078d2d544218e001351f26c4741e0915478afc1c56efb071036301c2ac1d069e4a881a6313309d4ac1418854d917d35a1c60e10041907ead862d8cc70a85cda416a78801844ff88641bfed05a45c4047e77d61906f39c14c9c260ca73df014b3ab718e3080c64173db07a49b442b9232810ded9bc3e46f300f9576f4604b7821902dc04640b701190470cc63b15371913f8641caa4ab091a0aa02e2ecd90e4f19c03aa5d8c1903a3503e784ee13b388dc4fc3123156fe1a85ec8c40203c1a2888fbe7d28779f8ca2d91332d2bb7e45560ab91598532c78922341e8af28ca4882b3102baf885345b6111b17220506afaa191466706ecfac01d2d20b486c5c2f22f0d878920b64b2827fff4a190ed8295a9ac8aff77422c025394c396dd4310b16a0c865fa732314248cf39b323577d1440f0443b1d2d26346b551e21e051ab4891543925d03300a4c4c552ce7aad4bb5dae233f36ab8deb27993b32257cf08e6be3d47a61cfddbdca3edfc9dd169aa78474a701d229e374494d7a3131c26664c7ad6993be1a50
def a1080h:ℕ→ℕ:=entry 29 0x654966d8598d2989ca15ed4eafa5d18148a88f52b1622db5779b142942d81ea1a616b43ff0a3670883723d4c19b129a0334f52fea84ff795cb3c193dbf68240a914114d9f41a07f8e0c6b0360631b59c16060a317c2f6f05be27bc66578ba311376b179a3bf0d3636f06d8176835c90ef0b83ae30c9c44a06bdf37235036bf1bf44f385d56074318dcd6193aab50ccf73e06e3c72c53a73721cdae26184e91e8cd8ac4c682ef06326ce741636738879984086552d2c343e61910a9f2a8f4d16dc6880d9821ec7e51a7cb730b122144684fb7a3470bec21412291147e2d46f833403d705561ebf8568d4d97c4694e91434a748a1a554e60ec42a0c66f65aa47c769425ea82814871030a6f3c603e919b419be4a4a709c0253bc0de89fcb2083f5d5cf1fe881b10c34b26847915e41465d0a0d5b4c8e96d828b477a925b4b0e6aee90f8d7c438ccbee2ac558d543bad92ef6d155dc248dc202a48ca3b9a4912be5194d2e68a1ce7f479d18ca30560ed0f42aca886cc6641c4c381d35d38ce9c651a7b748c63c4da841d2868a8d5f096a6b02d743738c3f8ba9169a8421ca4ec0252b7627bffbca8f499e58c376f0022bc76f85ed38a46a99cd6f8aae4e36cb71df4d0b5e02a399eec5eeb12cadb539d65aad2a30014c32806a47b8a2508e8f3a8bdd2093c02c92a3269a4
def a1080j:ℕ→ℕ:=entry 29 0x615aab780b5273e3e66fd818b60c38c925aa0c2b571e06981cc2382a5d901e7598873adae3d56d6529973ef12abea68c7a67fe58926fc392c4ea98652d6423957ca111314e182a4a289d8662457a2312101926a13ac4b7040386c84c85f9a289d548123c3808bee3e7450b6caa2dc72e9078f9c3091b59a4553437e277cfd81795a9d838c15641d0d38c0e1a3ea06a0b96034d99d027623da0c4784817dccee8da2d06464478c637a6e670a8a4e782d6286c647fc6a322380305a6cb18900cfe86446fa00a69bee0d196488297acdc6762e3c322325b07a889985751370439e1c4243aaf70f9d8448c0fa728746681434247ca19115de8c7ca2586483f320e5d530091f3c305c924f8395d0fe1d63ebc1912580082d16005d1b07227f8687167210f0bdfe408870155644a53bf2a5f0171466cf10b5167f8327993315a4c5f91d1fbe47a72370527381a1377b820af5920c46f363630683641a67c838de2e2788c7ffba46f2c2e23075c695fa47e4a91d99a50fc85031c916f97289518b07abde75bbdd5312ab0f9a5fb984c94668c7cbcf51359a45881e1bfe475003b840abc951e188f594a62f8497a2d2863472d82d04c511c393090d05457c862e84c3b5882ba43c5038f5bd7487f403154bc463b22e9e6e11de2902af1b274497cfbeae0eaae970a6b129e572ea
def a1080Z:ℕ→ℕ:=entry 28 0xa35d620025ff7914a2ad514bbb2f15188ba28d75e202c48521838ef61b0fb07170f93219bea931c5eb9c1f58bdd220be7b252cb8926ffc1128f4b0b0000000072dd9312a7b69108ed8810e8caf06c4a570f1d4ce06bfff50fb6d130f991ba0dfff8e14104e9108d12f117db7b065b71c0de93541043be50eff3ab11ea03005f6e4305f23e005ed97e0592569058db070846a8d052922e140ebcb1463ada151280b14cdb5708dbc6f04c4955146e68f1511bac04bfef20f2215a1511b09046007b0aa6f46045b61914f37341510ba9066f2b1092b8a00e33d290d1b6430d1e8781444351150e3ea150e3ea150f93614fb479151ca6406086f307a98b609b84160c0bc7a0c57d9a150ee670d25c791095e5c10c9726120bf8813f2d221b230761cd479c22113ea2245fb92606e9611f801e122e04a196029519b660b22a0b640d9cfe2118693a0ee51cb10ecc8f151d02e1752541188fe1e1c5d52d1d6a36f1ebca4021ce36c2200eb922d05432508cb9250c8d7292a08d29497f02a2d2332a4124c2b9cf7a2d03157032912b188fe671696e671945b3b1cd9d001fd545922ad77625cd9f8276ef8e2bbc1be2ede8fc31d583232a0c8d3396a42356d80634ee3bb3aa2bcb3c041fc3d2a06f3db5b5b4059d1740626ff427b2d8
def a1080R:ℕ→ℕ:=entry 36 0xd003c84541aa2ffa334d4aee1384d789c5904e21223276bad443fb1cbca572f5392e2fbe58345af245198cac915617328fc5a40b1f845ebb78dc4629a97a7766e3fdbce694d563da6bd2934a40000000002e09c64244993bd1eb4568dc9c5462055d332cb823afb4260df8d12ca8fab4f43a7bb7524368fdbeb3feee87064c3d68db345653a3cc474bc98c92b5bcc4fe3fbbde1eb44ce1b1b542200f9714822492b72a03df04229f3b13ad29e37d2b228a01def8288f5ced331611ce64271dde2b04c3a7f4f14cd769a8a4e16364b94d996b80c330f98b78259dabff34ceb246c94e14d06db258b85ff8426b291034e14be025240cea55837e86c42f23f9f365d4dddfca7d4e13013502b9df813633efdf4d2406289a053de67aad83dedbf09e4c9d6eaec4e0e8326e4e0e8326e4e10eb69a4dec2de044e288c2362a40b17b62f8a49f8b357226a2c3b63857653c1a75d2a4e0fb2a873dfe85f90457751a1f45e09fb6e4865008004c06a131a5852fb64a5af5edb9b62a2155dc62ebf0b9868065f5f9483dd01a448a7a280d557cda7995609b7318636a738103f0fbc7c0475d6f8bc41e78e33946286ea194e29336d8520b8d1f1542470d5a5a3e872085bda3367d5dd56a9ba6243ddda1628b2c7c163ac924d366b3d6eb466b8e14b46c164e2e86c3e2a6316d5cb34736d75ba1186f24ee60470d96def41eb0b15cd54247871c50c796f0055516d01e5afe1b4235f714d7fc637c2e27267ba77fa169de0fe446f4b2f3627311dccfd76849e399776c364217881b84807a8d8372f7a00e96ba8025c53588195b7d4582c43e28d8352f0c4685fc1f7bc8604b520488168c7d6
def catalog1080:Catalog:=
 ⟨135,fun i=>
  let f:=match a1080c i with
   | 0=>Family.full
   | 1=>Family.weak
   | 2=>Family.front
   | 3=>Family.back
   | _=>Family.base
  ⟨f,a1080G i,a1080H i,a1080J i,a1080g i,a1080h i,a1080j i,a1080Z i,a1080R i,false⟩⟩
end Iris71.Dual.Data
end
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000

/- AtlasFifthTotal71 -/
section
noncomputable section
namespace Atlas71.Multi
open Finset Koala73.Geometry
open scoped Classical
variable{σ K τ F ι:Type} [Field K][Field F][Algebra K F][Fintype σ][Fintype τ]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
variable{J P:Ideal (MvPolynomial τ F)}
variable{D E:Submodule F (MvPolynomial τ F)}
variable{n m r j t:ℕ}
variable{U:Finset ι}{T:ι→JetTest τ F}
variable{v:ℕ→ι→ℚ}{c b:ℕ→ℚ}{d:ℕ→ℕ}
variable{Λ W:ℚ}{N:Net K σ}{π:MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable{z:ι→ℚ}{low:ι→ℕ→ℚ}
variable{q:ι→ℚ}{k:ι→ℕ}{a x:ℚ}{y:ℕ→ℚ}{l:ℕ}
variable{L:ι→Ideal (MvPolynomial τ F)}
variable {u S s «Z» B₀ R : ℚ} {κ : Type} [Fintype κ] {e : (Fin 3 ⊕ κ) ≃ τ}
variable{lim:κ→ℕ}{ℓ:ι→ℚ}
variable[Infinite F]
variable{μ:ℚ}{rows:Iris71.Layers μ}
variable{v₀ b₀ x₀:ℚ}
variable{y₀:ι→ℚ→ℕ→ℚ}

/-- Use the common ratio b / a.  The local ceiling z may be different
    at each prime, provided that its height is nonnegative. -/
theorem Balance.commonDrop(ha:b₀<a)(hb:x₀≤b₀)(hz:0≤x₀)
  (hq:∀j<5,l≤j→j<4→y (j+1)≤b₀):
  Balance 5 a x₀ y l (dropScale (b₀/a)) (dropScale (b₀/a)):=by
 have h₀:=hz.trans hb
 have hp:=h₀.trans_lt ha
 refine⟨hb.trans_lt ha,?_,fun _ _ _ _=>le_rfl⟩
 intro j hj hl
 rcases (show j≤4 by omega).eq_or_lt with hh|hh
 · subst j
   simp[dropScale]
 rw[dropScale,dropScale,show 4-j=4-(j+1)+1 by omega,pow_succ,mul_assoc]
 apply mul_le_mul_of_nonneg_left _ (pow_nonneg (div_nonneg h₀ hp.le) _)
 have h₁:=(min_le_right a _).trans (hq j hj hl hh)
 have h₂:=mul_le_mul_of_nonneg_right ((div_le_one hp).mpr ha.le) hz
 rw[mul_sub,div_mul_cancel₀ _ hp.ne']
 linarith only[h₁,h₂]

theorem Focus.sharedFifth(h:Focus N π e lim Λ 5 rows)
  (hn:∀i∈U, ∀j∈U,L i≤L j→i=j)
  (hh:∀a>b₀, ∀i∈U,Site N π (paddedBox e F lim) Λ (spaceMass 5 lim) 5
   (L i) (z i) (q i) (k i) (y₀ i a))
  (hd:∀a>b₀, ∀i∈U, ∀j<5,k i≤j→z i≤y₀ i a (j+1))
  (hy:∀a>b₀, ∀i∈U,y₀ i a 5≤a)
  (hq:∀a>b₀, ∀i∈U, ∀j<5,k i≤j→j<4→y₀ i a (j+1)≤b₀)
  (ha:∀i∈U,0≤z i∧z i≤b₀)(hb:0≤b₀)
  (ho:∀i∈U,0≤ℓ i)
  (hg:∀a>b₀, ∀i∈U,a*ℓ i≤rise a (z i) (y₀ i a) (q i) (k i) 5):
  (μ-b₀) * ∑i∈U,ℓ i≤1673/10000*max 0 (1-b₀*∑i∈U,ℓ i):=by
 apply fifth_integral (rows:=rows) hb (sum_nonneg ho) (le_max_left _ _)
 intro i hi h₀ v hv hw hr
 obtain⟨t,d,ht,he,hs⟩:=h.layer _ hi ((pow_nonneg hv 5).trans_lt hr)
 have hp:=hb.trans_lt h₀
 have hu:=div_nonneg hb hp.le
 have hl:=(div_le_one hp).mpr h₀.le
 have hx:=h.clock.sum (z:=z) (q:=q) (k:=k) (low:=fun j=>y₀ j (rows.level i))
  ht hs.stage he hn (by rw[hs.volume];exact hh _ h₀) (hd _ h₀) (hy _ h₀) (Factors.drop hu)
  (fun j hj=>Balance.commonDrop h₀ (ha _ hj).2 (ha _ hj).1 (hq _ h₀ j hj))
 have ht':=sub_nonneg.mpr ((mul_le_of_le_one_right hu hw).trans hl)
 have hc:=(mul_le_mul_of_nonneg_left ((sum_le_sum (hg _ h₀)).trans hx) ht').trans
  (hs.leak hu hl hv hw hr.le)
 rw[←mul_sum,←mul_assoc] at hc
 have heq:(1-b₀/rows.level i*v)*rows.level i=rows.level i-b₀*v:=by
  rw[sub_mul,one_mul,mul_right_comm,div_mul_cancel₀ _ hp.ne']
 rw[heq] at hc
 refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right 0 _) (sub_nonneg.mpr hw))
 linarith only[hc]
end Atlas71.Multi
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable{J P:Ideal R}{L:List System}{U V:System}
variable{n i j G C:ℕ}{N:Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable{axis:Bool}{d:ℕ}
variable{E z s r b a x:ℚ}
variable{μ:ℚ}{rows:Layers μ}
variable{k l:ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable{F H:R}{i₀:Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable{p:Parameters}{c:Phase}{D₁:Catalog}
variable{ρ:Entry}
variable{tab:Layers (val p.mass)}
variable{κ:Type}{U₀:Finset κ}{M:κ→Ideal R}{ax:κ→Bool}
variable{w t count:κ→ℚ}{u:κ→Entry}{B₀:Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable{g:Decoders}{w₀:K}{Γ:Finset K}{h:ℕ}{U₁:Submodule K1_14.L Source2}
variable{J₁:Ideal R}{Γ':Finset K}{τ:ℚ}
section
variable{b₁ m:ℕ}
local notation "whole" => AlgHom.id Ω R

variable{U:Finset (Ideal R)}{ω:Ideal R→ℚ}

/-- A point pays for the full interval above zero.  The curve starts at
    lastAt; half its available interval suffices to pay its error term. -/
def jointShare(E:ℚ)(P:Ideal R)(d:ℕ)(x:ℚ):=
 (if d=0 then 1 else 1/2:ℚ)*(fiveCost 2 E P d*width5 d x)

theorem joint_nonneg(he:0<E)(ht:middle≤τ):0≤jointShare E P d τ:=by
 have hh:=mul_nonneg (fiveCost_nn (b₁:=2) (P:=P) (d:=d) he) (width5_pos ht d).le
 unfold jointShare
 split<;>exact mul_nonneg (by norm_num) hh

theorem joint_le(he:0<E)(hd:d≤1)(ht:middle≤τ)(hu:τ≤ minCut)
  (ha:minCut<a):a*jointShare E P d τ ≤
   rise a (markAt d) (stair τ a) (fiveCost 2 E P d) d 5:=by
 rw[←stair_eq (by omega) hu ha,jointShare, ←mul_assoc]
 refine mul_le_mul_of_nonneg_right ?_
  (mul_nonneg (fiveCost_nn he) (width5_pos ht _).le)
 have hx:2*lastAt≤ minCut:=by
  norm_num[lastAt,minCut,start,Dual.val,Dual.unit,Certificate.rat]
 interval_cases d<;>simp[markAt]<;>linarith

theorem Survey.common(ss:Survey N G C E p tab)(sd:Schedule p c E)
  (hn:∀i∈U, ∀j∈U,i≤j→i=j)
  (hd:∀i∈U,dim i≤1)
  (hl:∀i∈U,Late N C i (dim i) (ω i))
  (hp:∀i∈U,TwoLight i):
  (∑i∈U,jointShare E i (dim i) (ω i))≤2297/1000:=by
 have hh (i) (hi:i∈U):=joint_nonneg (E:=E) (P:=i) (d:=dim i)
  ss.scale.large (hl i hi).lower
 have hk:=ss.five.sharedFifth (L:=id) (U:=U) (b₀:=minCut) (z:=fun i=>markAt (dim i))
  (q:=fun i=>fiveCost 2 E i (dim i)) (k:=dim) (y₀:=fun i=>stair (ω i))
  (ℓ:=fun i=>jointShare E i (dim i) (ω i)) hn
  (fun a _ i hi=>(hl i hi).site ss.scale (by have:=hd i hi;omega)
   ((hl i hi).both ss.weights (by have:=hd i hi;omega) (hp i hi)) a)
  (fun _ ha i hi=>reach ((hd i hi).trans (by decide)) (hl i hi).lower ha)
  (fun _ _ _ _=>le_rfl)
  (fun _ _ i hi j _ _=>under (hl i hi).upper j)
  (fun i hi=>by
   refine⟨?_,mark_le ((hd i hi).trans (by decide))⟩
   rcases (hd i hi).eq_or_lt with h|h
   · rw[h];exact lastAt_pos.le
   rw[show dim i=0 by omega];exact le_rfl)
  minCut_pos.le hh
  (fun _ ha i hi=>joint_le ss.scale.large (hd i hi) (hl i hi).lower (hl i hi).upper ha)
 have hu:=(mul_le_mul_of_nonneg_right (sub_le_sub sd.minimum (le_refl minCut))
  (sum_nonneg hh)).trans hk
 rcases max_choice (0:ℚ) (1-minCut*∑i∈U,jointShare E i (dim i) (ω i)) with h|h <;>
  rw[h] at hu<;>norm_num[minCut,start,Dual.val,Dual.unit,Certificate.rat] at hu <;>
  linarith only[hu]

def jointPrice:ℚ:=251140095/100000000*Census.scale
theorem joint_point(ss:Survey N G C E p tab)(sd:Schedule p c E)(hP:P.IsPrime):
  1≤jointPrice*jointShare E P 0 middle:=by
 have hh:1≤area5 P 0:=by simpa[area5] using wide_ge hP
 have hn:=house_pos
 have he:=ss.scale.large
 have hp:0<jointPrice:=by norm_num[jointPrice,Census.scale]
 have hd:0<width5 0 middle:=width5_pos le_rfl 0
 rw[jointShare,ite_eq_left rfl,one_mul,fiveCost,div_mul_eq_mul_div,←mul_div_assoc,
  le_div_iff₀ (by positivity),one_mul]
 refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.le sd.high _) hn.le) ?_
 apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh hd.le) hp.le)
 norm_num[width5,house,Dual.A,Dual.B,Dual.E₁,Dual.V,minCut,jointPrice,
  lastAt,middle,start,Dual.val,Dual.unit,Certificate.rat,Census.scale]

theorem joint_line(ss:Survey N G C E p tab)(sd:Schedule p c E)
  (hP:dim P=1)(ht:middle≤τ):
  curveLoss P τ≤jointPrice*jointShare E P 1 τ:=by
 apply(curve_debit hP ht).trans
 have hn:=house_pos
 have he:=ss.scale.large
 rw[jointShare,ite_eq_right (by decide:¬(1:ℕ)=0),fiveCost,div_mul_eq_mul_div (area5 P 1),
  ←mul_div_assoc,←mul_div_assoc,le_div_iff₀ (by positivity),mul_right_comm,
  ←mul_assoc jointPrice]
 apply mul_le_mul_of_nonneg_right _ (mul_nonneg (area5_nn _ _) (width5_pos ht _).le)
 have hh:=last_lt.trans (start_lt.trans (middle_lt.trans stop_lt))
 apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
  (pow_le_pow_left₀ he.le sd.high _) hn.le) (div_nonneg (by norm_num) (sub_pos.mpr hh).le))
 norm_num[house,Dual.A,Dual.B,Dual.E₁,Dual.V,minCut,jointPrice,
  lastAt,start,Dual.val,Dual.unit,Certificate.rat,Census.scale]
end
section
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable{J₀ I₀:Finset (Ideal R)}{f:Ideal R→Finset K}
variable{t₀:Ideal R→ℚ}
variable{O₀:Finset (Ideal R)}{owner:Ideal R→Ideal R}{bag:Ideal R→Finset K}
variable{Q:Motion}{u₀:Ideal R→Entry}{cost extra:ℚ}
def curveBill(I:Finset (Ideal R))(t:Ideal R→ℚ):=
 ∑J∈curvePart I,curveLoss J (t J)

end
end Iris71.Geo
end
end
end
end
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisRadialSmall -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
section
namespace Iris71.Geo.Radial
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
def tinyFee:ℕ→ℕ→ℕ
 | 2,2=>19
 | 3,2=>57
 | 3,3=>40
 | 4,3=>168
 | 4,4=>172
 | 5,3=>6515
 | 5,4=>3275
 | _,_=>0
def TinyPrice:Prop:=
 ∀{P:Ideal R} {c:Phase} {z:Entry} {E:ℚ} {F:R} {H:Raw}
  {g:Decoders}{s:K}{Γ t:Finset K}{h:ℕ}
  {ι κ:Type}{I:Finset ι}{D:Finset κ}{sh:ι→ Sheet}{cv:κ→ Curve}
  {k:ℕ},
  Host c E P true z g s t Γ h I D sh cv →
  ((c=Dual.first∧E=E₁)∨(c=Dual.second∧E=E₂)) →
  dim (planeIdeal P)=3→ PlaneLaw P F 1→InGraph P F H →
  1≤planeA F→1≤planeB F→planeA F≤11000→planeB F≤2000 →
  k∈([1,2,3,4,6,10,16,26,44,70]:List ℕ) →
  planeA F≤500*k→planeB F≤20*k →
  0<tinyFee (planeX F) (planeY F) →
  Γ.card≤tinyFee (planeX F) (planeY F)*k^2*10^12
end Iris71.Geo.Radial
end
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
variable{P:Ideal R}{c:Phase}{z:Entry}{E:ℚ}{F:R}{d:ℕ}{H:Raw}
variable{g:Decoders}{s:K}{Γ t:Finset K}{h:ℕ}{A₀:Catalog}
variable{ι κ:Type}{I:Finset ι}{D:Finset κ}{sh:ι→ Sheet}{cv:κ→ Curve}
namespace Radial

/- IrisAxisVote -/
section
def family(x y b:ℕ):Family:=
 if y≥2∨x≥6 then .full
 else if x=5 then .weak
 else if b≥6 then .front else .base
def floorG(E:ℚ)(x y:ℕ):=E*Plane.fee θ x y
def floorH(E:ℚ)(x y b:ℕ):=
 floorG E x y/2+E*Plane.a θ*b/(2*Dual.B)
def floorJ(E:ℚ)(x y a:ℕ):=
 floorG E x y/2+E*Plane.a θ*a/(2*Dual.A)
structure Vote(row:Axis) (E:ℚ) (x y a b:ℕ) (N:ℚ):Prop where
 cls:row.family=family x y b
 G:val row.G≤floorG E x y
 H:val row.H≤floorH E x y b
 J:val row.J≤floorJ E x y a
 g:val row.g*N≤floorG E x y
 h:val row.h*N≤floorH E x y b
 j:val row.j*N≤floorJ E x y a
 paid:row.z=0∨(Plane.fee θ x y/θ+1≤row.tick∧val row.z*N≤Dual.B*Plane.fee θ x y)
def Voting(D₁:Catalog)(E:ℚ)(lo hi:ℕ):Prop:=
 ∀{P:Ideal R} {F:R} {H:Raw} {g:Decoders} {s:K}
  {t Γ:Finset K}{h:ℕ}{N:ℚ},
  Packet g s t h→lo≤h→h≤hi→Γ⊆t→On g s P Γ →
  PlaneLaw P F 1→InGraph P F H→TwoLight P →
  1≤planeY F→(planeY F≤2→4≤planeX F) →
  1≤planeA F→1≤planeB F→planeA F≤11000→planeB F≤2000 →
  0≤N→N≤251→N*Census.scale≤Γ.card →
  (planeX F=4→planeY F=1→planeB F≤30 →
    Γ.card≤342500*(2130706433*planeB F+30100)) →
  (3≤planeY F→0<tinyFee (planeX F) (planeY F) →
    Γ.card≤402820*(2130706433*planeB F+30100)) →
  ∃i<D₁.size,Vote (D₁.item i) E (planeX F) (planeY F) (planeA F) (planeB F) N
def FirstVote:=Voting Dual.Data.catalog880 E₁ 980 1514
def SecondVote:=Voting Dual.Data.catalog1080 E₂ 1515 5433
end

/- IrisAxisTicket -/
section
structure Ticket where
 x:ℕ
 y:ℕ
 al:ℕ
 ah:ℕ
 bl:ℕ
 bh:ℕ
 rate:ℕ
def Ticket.Valid(r:Ticket)(lo hi:ℕ):Prop:=
 ∀{P:Ideal R} {F:R} {H:Raw} {g:Decoders} {s:K}
  {t Γ:Finset K}{h:ℕ}{N:ℚ},
  Packet g s t h→lo≤h→h≤hi→Γ⊆t→On g s P Γ →
  PlaneLaw P F 1→InGraph P F H→TwoLight P →
  planeX F=r.x→planeY F=r.y →
  r.al≤planeA F→planeA F≤r.ah→ r.bl≤planeB F→planeB F≤r.bh →
  0≤N→N≤251→N*Census.scale≤Γ.card →
  (planeX F=4→planeY F=1→planeB F≤30 →
    Γ.card≤342500*(2130706433*planeB F+30100)) →
  (3≤planeY F→0<tinyFee (planeX F) (planeY F) →
    Γ.card≤402820*(2130706433*planeB F+30100)) →
  N≤val r.rate
structure Book where
 size:ℕ
 row:ℕ→Ticket
def Book.Valid(b:Book)(lo hi:ℕ):Prop:= ∀i<b.size,(b.row i).Valid lo hi
end
end Radial
end Iris71.Geo
end
end
section
set_option maxHeartbeats 1700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Iris71.Dual Iris71.Certificate
variable{u v:Ticket}{b:Book}{x y a k m n d i j:ℕ}
variable{E N:ℚ}{r:Axis}{C:Catalog}

/- AtlasVoteLink71 -/
section
def firstColumn(y:ℕ):ℕ:=if y≤2 then 4 else y
structure Site(x y a k:ℕ):Prop where
 x0:firstColumn y≤x
 x1:x+2*y≤18
 y0:1≤y
 y1:y≤5
 a0:1≤a
 a1:a≤11000
 k0:1≤k
 k1:k≤2000
def Ticket.nextTo(u v:Ticket):Bool:=
 decide ((u.y=v.y∧u.x=v.x∧u.al=v.al∧u.ah=v.ah∧v.bl=u.bh+1) ∨
  (u.bh=2000∧v.bl=1 ∧
   ((u.y=v.y∧u.x=v.x∧v.al=u.ah+1) ∨
    (u.ah=11000∧v.al=1 ∧
     ((u.y=v.y∧v.x=u.x+1) ∨
     (u.x+2*u.y=18∧v.y=u.y+1∧v.x=firstColumn v.y))))))
def Ticket.beginAt(u:Ticket):Bool:=
 decide (u.y=1∧u.x=4∧u.al=1∧u.bl=1)
def Ticket.endAt(u:Ticket):Bool:=
 decide (u.y=5∧u.x+2*u.y=18∧u.ah=11000∧u.bh=2000)
def Ticket.pending(u:Ticket)(x y a k:ℕ):Prop:=
 u.y<y∨(u.y=y∧(u.x<x∨(u.x=x∧u.al≤a∧(u.ah<a∨u.bl≤k))))
def Ticket.covers(u:Ticket)(x y a k:ℕ):Prop:=
 x=u.x∧y=u.y∧u.al≤a∧a≤u.ah∧u.bl≤k∧k≤u.bh
theorem Site.start(p:Site x y a k)(h:u.beginAt=true):u.pending x y a k:=by
 obtain⟨r,s,t,w⟩:=of_decide_eq_true h
 have hx:=p.x0
 have ha:=p.a0
 have hk:=p.k0
 have hy:=p.y0
 unfold firstColumn at hx
 unfold Ticket.pending
 split at hx<;>omega
theorem Site.stop(p:Site x y a k)(h:u.endAt=true)(he:u.pending x y a k):
  u.covers x y a k:=by
 obtain⟨r,s,t,w⟩:=of_decide_eq_true h
 have hx:=p.x1
 have ha:=p.a1
 have hk:=p.k1
 have hy:=p.y1
 unfold Ticket.pending at he
 unfold Ticket.covers
 omega
theorem Site.step(p:Site x y a k)(h:u.nextTo v=true)(he:u.pending x y a k)
  (hn:¬ u.covers x y a k):v.pending x y a k:=by
 have ha:=p.a0
 have ha':=p.a1
 have hk:=p.k0
 have hk':=p.k1
 unfold Ticket.pending at he ⊢
 unfold Ticket.covers at hn
 rcases of_decide_eq_true h with h|⟨h₁,h₂,h|⟨h₃,h₄,h|⟨a₀,b₀,c₀⟩⟩⟩
 · omega
 · omega
 · omega
 have hx:=p.x1
 by_cases h':v.y=y
 · rw[h'] at c₀
   have:=p.x0
   omega
 omega
end

/- AtlasVoteCover71 -/
section
def Book.linked(b:Book):Bool:=
 decide (0<b.size) && (b.row 0).beginAt && (b.row (b.size-1)).endAt &&
  allN (b.size-1) (fun i=>(b.row i).nextTo (b.row (i+1)))
theorem Book.cover(h:b.linked=true)(p:Site x y a k):
  ∃i<b.size,(b.row i).covers x y a k:=by
 simp only[linked,Bool.and_eq_true,decide_eq_true_eq,allN_eq] at h
 obtain⟨⟨⟨hn,h₀⟩,hf⟩,hs⟩:=h
 by_contra! he
 have hu:∀i<b.size,(b.row i).pending x y a k:=by
  intro i hi
  induction i with
  | zero=>exact p.start h₀
  | succ i ih=>
   exact p.step (hs i (by omega)) (ih (by omega)) (he i (by omega))
 exact he _ (by show b.size-1<b.size;omega) (p.stop hf (hu _ (by omega)))
theorem Ticket.covers.cls(hc:u.covers x y a k)
  (hf:family u.x u.y u.bl=family u.x u.y u.bh):
  family x y k=family u.x u.y u.bl:=by
 obtain⟨rfl,rfl,_,_,hk,hk'⟩:=hc
 unfold family at *
 by_cases h:u.y≥2∨u.x≥6
 · simp[h]
 simp only[ite_eq_right h] at *
 by_cases h₅:u.x=5
 · simp[h₅]
 simp only[ite_eq_right h₅] at *
 split_ifs at *<;>first | rfl | contradiction | omega
end

/- AtlasVoteRat71 -/
section
def entryOK(fixed unitCost rate top bottom:ℕ):Bool:=
 decide (max (fixed*Dual.unit) (unitCost*rate)*bottom≤top*Dual.unit^2)
theorem entryOK_spec{f z:ℕ}(hc:entryOK f z n m d=true)(hd:0<d):
  val f≤(m:ℚ)/d∧val z*val n≤(m:ℚ)/d:=by
 have hu:=Dual.unit_pos
 have h₀:=of_decide_eq_true hc
 have h₁:=(Nat.mul_le_mul_right d (le_max_left ..)).trans h₀
 have h₂:=(Nat.mul_le_mul_right d (le_max_right ..)).trans h₀
 have ha:=Nat.cast_le (α:=ℚ) |>.mpr (Nat.le_of_mul_le_mul_right
  (show f*d*Dual.unit≤ m*Dual.unit*Dual.unit by
   rw[mul_right_comm,mul_assoc m,←sq]
   exact h₁) hu)
 have hb:=Nat.cast_le (α:=ℚ) |>.mpr h₂
 push_cast at ha hb
 unfold val rat
 constructor
 · exact(div_le_div_iff₀ (by positivity) (by positivity)).mpr ha
 rw[div_mul_div_comm]
 exact(div_le_div_iff₀ (by positivity) (by positivity)).mpr (by rw[←sq];exact hb)
def numeratorF(x y:ℕ):=28896*x+59128*y
def numeratorSide(x y s b:ℕ):=2*s*numeratorF x y+28896*147152*b
def denominatorSide(s:ℕ):=4*88024*s
theorem fee_num(x y:ℕ):Plane.fee θ x y=(numeratorF x y:ℚ)/88024:=by
 unfold Plane.fee θ numeratorF
 push_cast
 ring
theorem g_num(n d x y:ℕ):
  floorG ((n:ℚ)/d) x y=(↑(n*numeratorF x y):ℚ)/↑(d*88024):=by
 rw[floorG,fee_num,div_mul_div_comm]
 push_cast
 rfl
theorem h_num(n d x y k:ℕ):
  floorH ((n:ℚ)/d) x y k =
   (↑(n*numeratorSide x y 277200 k):ℚ)/↑(d*denominatorSide 277200):=by
 unfold floorH floorG Plane.fee Plane.a θ B numeratorSide numeratorF denominatorSide
 push_cast
 ring
theorem j_num(n d x y a:ℕ):
  floorJ ((n:ℚ)/d) x y a =
   (↑(n*numeratorSide x y 3612000 a):ℚ)/↑(d*denominatorSide 3612000):=by
 unfold floorJ floorG Plane.fee Plane.a θ A numeratorSide numeratorF denominatorSide
 push_cast
 ring
end

/- AtlasVoteVerify71 -/
section
def rowValid(r:Axis)(u:Ticket)(n d:ℕ):Bool:=
 decide (r.family=family u.x u.y u.bl∧family u.x u.y u.bl=family u.x u.y u.bh) &&
 entryOK r.G r.g u.rate (n*numeratorF u.x u.y) (d*88024) &&
 entryOK r.H r.h u.rate (n*numeratorSide u.x u.y 277200 u.bl) (d*denominatorSide 277200) &&
 entryOK r.J r.j u.rate (n*numeratorSide u.x u.y 3612000 u.al) (d*denominatorSide 3612000) &&
 (decide (r.z=0) ||
  (decide (numeratorF u.x u.y+28896≤r.tick*28896) &&
   entryOK 0 r.z u.rate (277200*numeratorF u.x u.y) (88024*88024)))
theorem rowValid_vote(h:rowValid r u n d=true)(hd:0<d):
  Vote r (↑n/d) u.x u.y u.al u.bl (val u.rate) ∧
  family u.x u.y u.bl=family u.x u.y u.bh:=by
 simp only[rowValid,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨⟨⟨hc,hf⟩,hg⟩,hh⟩,hj⟩,hz⟩:=h
 have hg':=entryOK_spec hg (by positivity)
 have hh':=entryOK_spec hh (by unfold denominatorSide;positivity)
 have hj':=entryOK_spec hj (by unfold denominatorSide;positivity)
 rw[←g_num] at hg'
 rw[←h_num] at hh'
 rw[←j_num] at hj'
 refine⟨⟨hc,hg'.1,hh'.1,hj'.1,hg'.2,hh'.2,hj'.2,?_⟩,hf⟩
 rcases hz with hz|⟨hz,hk⟩
 · exact .inl hz
 refine .inr ⟨?_,?_⟩
 · rw[fee_num]
   have h₀:=Nat.cast_le (α:=ℚ) |>.mpr hz
   norm_num[θ] at h₀ ⊢
   linarith only[h₀]
 have he:=(entryOK_spec hk (by decide)).2
 rw[fee_num,B,div_mul_div_comm]
 push_cast at he
 norm_num
 exact he
end

/- AtlasVoteCertified71 -/
section
def Book.certified(b:Book)(C:Catalog)(n d:ℕ)(idx:ℕ→ℕ):Bool:=
 b.linked && allN b.size (fun i=>
  decide (idx i<C.size) && rowValid (C.item (idx i)) (b.row i) n d)
/-- At degree six on both axes, the usual width argument still gives a
payment. On the wider phase this payment extends through weighted degree 22. -/
def smallEdgeRow:Ticket:=⟨6,6,1,1,1,1,25100000000⟩
def smallGuardRow(wide:Bool):Ticket:=⟨if wide then 21 else 17,1,1,1,1,1,25100000000⟩
def edgeRow:Ticket:=⟨6,6,1,1,1,1,26500000000⟩
def guardRow(wide:Bool):Ticket:=⟨if wide then 21 else 17,1,1,1,1,1,26500000000⟩
def Outside(C:Catalog)(n d j e:ℕ):Bool:=
 decide (j<C.size) && rowValid (C.item j) (smallGuardRow (C.item e).wide) n d && decide ((C.item j).z=0) &&
 decide (e<C.size) && rowValid (C.item e) smallEdgeRow n d
theorem Book.gather{idx:ℕ→ℕ}(hc:b.certified C n d idx=true)(hd:0<d)
  (p:Site x y a k):
  ∃i<b.size, ∃j<C.size,(b.row i).covers x y a k ∧
   Vote (C.item j) ((n:ℚ)/d) (b.row i).x (b.row i).y
    (b.row i).al (b.row i).bl (val (b.row i).rate) ∧
   (C.item j).family=family x y k:=by
 simp only[certified,Bool.and_eq_true,allN_eq] at hc
 obtain⟨hl,hu⟩:=hc
 obtain⟨i,hi,hs⟩:=Book.cover hl p
 obtain⟨hq,hr⟩:=hu i hi
 obtain⟨hv,hf⟩:=rowValid_vote hr hd
 exact⟨i,hi,_,of_decide_eq_true hq,hs,hv,hv.cls.trans (hs.cls hf).symm⟩
end

/- AtlasVoteWide71 -/
section
variable{x' y' a' k':ℕ}{N':ℚ}
theorem Vote.relax(h:Vote r E x' y' a' k' N')(he:0≤E)
  (hp:r.family=family x y k)
  (hf:Plane.fee θ x' y'≤Plane.fee θ x y)(ha:a'≤a)(hk:k'≤k)(hn:N≤N')
  (hz:r.z=0∨Plane.fee θ x y≤Plane.fee θ x' y'∨Plane.fee θ x y/θ+1≤r.tick):Vote r E x y a k N:=by
 have hg:floorG E x' y'≤floorG E x y:=mul_le_mul_of_nonneg_left hf he
 have hq:=div_le_div_of_nonneg_right hg (by norm_num:(0:ℚ)≤2)
 have hu:=mul_nonneg he Dual.slope.ap.le
 have hh:floorH E x' y' k'≤floorH E x y k:=
  add_le_add hq (div_le_div_of_nonneg_right
   (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) hu)
   (mul_pos (by norm_num) Dual.B_pos).le)
 have hj:floorJ E x' y' a'≤floorJ E x y a:=
  add_le_add hq (div_le_div_of_nonneg_right
   (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ha) hu)
   (mul_pos (by norm_num) Dual.A_pos).le)
 refine⟨hp,h.G.trans hg,h.H.trans hh,h.J.trans hj,
  (mul_le_mul_of_nonneg_left hn (val_nn _)).trans (h.g.trans hg),
  (mul_le_mul_of_nonneg_left hn (val_nn _)).trans (h.h.trans hh),
  (mul_le_mul_of_nonneg_left hn (val_nn _)).trans (h.j.trans hj),?_⟩
 rcases h.paid with hz'|⟨h₁,h₂⟩
 · exact .inl hz'
 rcases hz with hz'|hz'
 · exact .inl hz'
 have hb:Plane.fee θ x y/θ+1≤r.tick:=by
  rcases hz' with hz'|hz'
  · exact(add_le_add_left (div_le_div_of_nonneg_right hz' Dual.slope.pos.le) _).trans h₁
  exact hz'
 exact .inr ⟨hb,(mul_le_mul_of_nonneg_left hn (val_nn _)).trans
  (h₂.trans (mul_le_mul_of_nonneg_left hf Dual.B_pos.le))⟩
end
end Iris71.Geo.Radial
end
end
