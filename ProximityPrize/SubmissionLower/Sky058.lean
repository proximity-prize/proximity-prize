-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Sky057
set_option linter.all false

set_option autoImplicit false
set_option Elab.async false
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
namespace Gathering
variable (q : Gathering N C p g w₀ Γ P τ Γ' I₀ f)
include q
theorem low : start ≤ τ := by
  rw [q.age_eq,activeTime];split
  · exact start_lt.le.trans middle_lt.le
  exact le_max_left _ _
theorem reaches (hne : P ≠ ⊥) (ha : middle < τ) : τ ≤ age N C P := by
  have he := q.age_eq
  rw [activeTime,ite_eq_right hne] at he
  rcases max_choice start (age N C P) with hm|hm
  · exact (ha.not_ge ((he.trans hm).le.trans start_lt.le)).elim
  exact (he.trans hm).le
theorem side_nn (he : 0 < E) (l : Pane) : 0 ≤ ratedH l E P := by
  unfold ratedH;split
  · exact le_rfl
  next hn => exact l.actual_nn he (q.regular hn)
theorem side_half (he : 0 < E) (l : Pane) : ratedG E P/2 ≤ ratedH l E P := by
  unfold ratedG ratedH;split
  · norm_num
  next hn => exact l.half he (q.regular hn)
theorem fee_nn (he : 0 < E) : 0 ≤ directFee E P :=
  allowance_nn (q.side_nn he _) (q.side_nn he _)
theorem loss_nn : 0 ≤ ∑ i ∈ I₀, kidLoss τ i :=
  sum_nonneg fun i hi => q.all.loss_nn hi
theorem take_le (he : 0 < E) : (entryAt P E τ Γ' I₀).N*Census.scale ≤ Γ'.card :=
  retained_le (Nat.cast_nonneg _) (add_nonneg (q.fee_nn he) q.loss_nn)
theorem stated (he : 0 < E) : Stated N C E (val p.gap) P (isAxis P) (entryAt P E τ Γ' I₀) := by
  refine ⟨⟨q.low,q.high,le_max_left _ _,sum_nonneg (fun i hi => q.all.pay_nn he hi),?_,
    q.side_nn he firstPane,q.side_nn he secondPane⟩,?_,q.regular,q.early,?_,?_,?_,q.side_half he firstPane,
    fun hn => (hn rfl).elim,Or.inl rfl⟩
  · change 0 ≤ ratedG E P;unfold ratedG;split
    · exact le_rfl
    next hn => exact baseLens.nn he (q.regular hn)
  · intro hh;simp [entryAt,ratedG,ratedH,hh]
  · intro hh;exact ite_eq_right hh
  · intro hh;exact ite_eq_right hh
  intro hh;exact ite_eq_right hh
theorem active (ss : Survey N G C E p tab) (sd : Schedule p c E) (pk : Packet g w₀ Γ h)
    (ht : Tuning c h) :
    Allocation c E (entryAt P E τ Γ' I₀) (sheetPart I₀) (curvePart I₀) (shOf f) (cvOf f τ) := by
  refine Terminals.alloc (ρ:=entryAt P E τ Γ' I₀) q.all ss sd pk ht rfl ?_
  intro ha
  refine or_iff_not_imp_left.mpr fun h₀ => le_trans ?_ (q.covers ha)
  have hx := retained_pos h₀
  exact (add_le_add (le_refl _) (le_add_of_nonneg_left (q.fee_nn ss.scale.large))).trans hx
end Gathering
end Iris71.Geo
end
end

/- AtlasGatherHost71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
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
namespace Gathering
variable (q : Gathering N C p g w₀ Γ P τ Γ' I₀ f)
include q
theorem inside (ss : Survey N G C E p tab) (sd : Schedule p c E) (hne : P ≠ ⊥) :
    val c.s * (entryAt P E τ Γ' I₀).Q ≤ (entryAt P E τ Γ' I₀).H := by
  have hs := q.stated ss.scale.large
  have hn := hs.basic.charge
  obtain h₀|⟨i,hi⟩ := I₀.eq_empty_or_nonempty
  · rw [show (entryAt P E τ Γ' I₀).Q = 0 by simp [entryAt,h₀],mul_zero]
    exact hs.basic.height
  have ha := q.reaches hne (q.all.low i hi)
  have hu := q.regular hne
  have hh := firstPane.inside (z:=start) (r:=τ-start) (d₀:=rankKid) (M:=id) (U₀:=I₀)
    ss.weights ss.scale ss.recipe.gap.le Dual.gap_pos.le (sub_nonneg.mpr q.low)
    ss.left.clock hu (by linarith only [ha]) q.all.antichain q.all.child q.all.later q.through
  rw [hs.height hne]
  refine le_trans (mul_le_mul_of_nonneg_right sd.frame.side hn) ?_
  rw [mul_comm Dual.V,mul_comm]
  exact (le_div_iff₀ (mul_pos ss.scale.large Dual.V_pos)).mp hh
theorem charged (ss : Survey N G C E p tab) (sd : Schedule p c E) (pk : Packet g w₀ Γ h)
    (hne : P ≠ ⊥) : Charged c (entryAt P E τ Γ' I₀) := by
  have hs := q.stated ss.scale.large
  refine ⟨hs.basic,q.inside ss sd hne,hs.front,q.side_half ss.scale.large secondPane,?_⟩
  have hh := (q.take_le ss.scale.large).trans (Nat.cast_le.mpr (card_le_card q.sub))
  obtain ⟨_,_,_,_,_,_,_,_,hc,_⟩ := pk
  rw [← hc] at hh
  apply le_of_mul_le_mul_right _ Census.scale_pos
  exact hh.trans (by norm_num [Census.scale])
theorem host (ss : Survey N G C E p tab) (sd : Schedule p c E) (pk : Packet g w₀ Γ h)
    (ht : Tuning c h) (hne : P ≠ ⊥) (hg : Grades P (entryAt P E τ Γ' I₀)) :
    Host c E P (isAxis P) (entryAt P E τ Γ' I₀) g w₀ Γ Γ' h
      (sheetPart I₀) (curvePart I₀) (shOf f) (cvOf f τ) := by
  have hs := q.stated ss.scale.large
  refine ⟨q.regular hne,pk,ht,sd.frame,sd.price,sd.high,q.ground,q.sub,q.take_le ss.scale.large,
    q.charged ss sd pk hne,hs.degree hne,hs.height hne,hs.reverse hne,hg,q.active ss sd pk ht,?_⟩
  intro i h ha
  have hi : i ∈ I₀ := (mem_filter.mp h).1
  obtain ⟨hj,hl⟩ := q.all.top h
  refine ⟨i,f i,hj,ss.panel sd hj hl q.high ha (q.all.samples _ hi) pk ht (q.all.sub _ hi),
    dite_eq_left hj.size.le,q.through i hi,?_⟩
  intro r hr
  rw [hs.degree hne]
  have he : start+r ≤ age N C P := (by
    have he' : r ≤ τ-start := hr.2.2
    linarith only [he',q.reaches hne ha])
  exact ss.surfaceN_bound (q.regular hne) hj hr.2.1.le he hl.1 (q.through i hi)
end Gathering
end Iris71.Geo
end
end

/- AtlasGatherResult71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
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
namespace Gathering
variable (q : Gathering N C p g w₀ Γ P τ Γ' I₀ f)
include q
theorem certify (ss : Survey N G C E p tab) (sd : Schedule p c E) (pk : Packet g w₀ Γ h)
    (ht : Tuning c h) (hd : Designed p) (hc : Invoice p.G P (entryAt P E τ Γ' I₀).N)
    (hp : ParentPrices c D₁ E g w₀ Γ h) :
    ∃ ρ : Entry, Stated N C E (val p.gap) P (isAxis P) ρ ∧ Dual.Local c D₁ ρ ∧
    ρ.N = (entryAt P E τ Γ' I₀).N ∧ ρ.Q = (entryAt P E τ Γ' I₀).Q ∧ ρ.t = τ := by
  let ρ := entryAt P E τ Γ' I₀
  have hs : Stated N C E (val p.gap) P (isAxis P) ρ := q.stated ss.scale.large
  have h₀ : c.Plain ρ := (q.active ss sd pk ht).plain sd.frame
  by_cases he : P = ⊥
  · have hx : ρ.t = stopAt := q.age_eq.trans (ite_eq_left he)
    exact ⟨ρ,hs,.free hx rfl h₀,rfl,rfl,rfl⟩
  by_cases hu : ρ.N ≤ smallFront*ρ.H
  · refine ⟨ρ,hs,.small (.front rfl ?_) h₀,rfl,rfl,rfl⟩
    intro x _
    exact hu.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hs.basic.height)
  by_cases hv : ρ.N ≤ smallBack*ρ.J
  · exact ⟨ρ,hs,.small (.back rfl hv) h₀,rfl,rfl,rfl⟩
  have hr := And.intro (le_of_not_ge hu) (le_of_not_ge hv)
  have hg := hs.grades ss hd hc he hr
  have hh := q.host ss sd pk ht he hg
  have hn : ρ.N ≠ 0 := fun h => hu (h.trans_le (mul_nonneg (Dual.val_nn _) hs.basic.height))
  have ha : ρ.N*Census.scale+(directFee E P + ∑ i ∈ I₀, kidLoss τ i) ≤ Γ'.card := retained_pos hn
  have hy : debit ρ ≤ directFee E P := direct_limit hh.charged hg.H hg.J
  obtain ⟨fam,hfam,hy'⟩ := hp hh (le_trans (add_le_add le_rfl
    (hy.trans (le_add_of_nonneg_right q.loss_nn))) ha)
  exact ⟨reclass ρ fam,hs.changed he hr hfam,hy',rfl,rfl,rfl⟩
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
def a880c : ℕ → ℕ := entry 3 0x249249249200000000000000022492492240000000
def a880G : ℕ → ℕ := entry 34 0x3678312b4d9e0c4ad3678312b4d9e0c4ad3678312b4d9e0c4ad3678312b4d9e0c4ad3678312b4d9e0c4ad3678312b4d9e0c4ad3678312b6108503b56d4be178211f3003b3e3326080fa3a94a65dd5f7be9d41b59547d1d4a535b69d82666da760999d6f7526075bdd4981d6f752607c664c105f02b33bc7d1d4a535f19930417c664c10611f3003b8ceeb32ea1360fcc02ebd3c4e8baf4f13a2ebd3c4e8baf4f13a2ebd3c4e8baf4f13a2ebd3c4e8baf4f13a2ebd3c4e8baf4f13a3678312b4d9e0c4adb2277ef8e3528c940842140ed60f17072f75625576a108503b5744fd8121d13f60483e3326080f8cc9820
def a880H : ℕ → ℕ := entry 34 0x1c42ba9e07525729a1e4ffeaf07d5a82de205d42c00858f9322226a86d12f550674c1c42ba9e07525729a1e4ffeaf07d5a82de205d42c01b49cd76c784e72db6242031446d14caa0c8137d27587b1f15ae26bf9d2369a53a8e5a00b0f06700a14749562d7ca2690965ca1cd2ee87b72080a62d3c9a1509619de9db1a526edb372080a62db1394d8d6f80aaead7c9762171865402fee5da7d9252df54138f55025853832df36ce0cb7cdb372c3d2e4c411c3ee29d602c007619a968bd5419d3089aa1b445a1a6184d1eaeecc16fd04eb053d5e330883b5daa69d98ba09e97b1449e4ecba3846abd4091fc8080d432
def a880J : ℕ → ℕ := entry 33 0x36a080cf9b504067cda82033e6d41019f36a080cf9b504067cda82033e6d41019f43396432219cb21910ce590c88672c864433964324224c848de83451fb227be62a3e5b75ac9f5b7a67177f91d8aea5e4bf37d4599f7b6e7d81f1b73ec0f904fe0f3d827f079ec13f83cf5f23a6ed31197ffeb89de7d5a4493bf8ba249dfc5d094a1f6699afe63548ccb91b4bb962fca5dcb17e52ee58bf29772c5f94edf9bd545dcb17e52ee58bf29772c5f94bb962fca5dcb17e543396432219cb2192c93f3a751ae503e885008ed4c25287d99d79890f108932123747827b6ba3c13db4f96dd6b27cb6eb59
def a880g : ℕ → ℕ := entry 30 0x8aa35a423989ad092ea8a4233c2ac09301914266de0b089ebbec0de37db09cd42e42850b0c0a613d2c2ad4a800938aa304f44f0d0c8773a021c818708c0677430217c106796dec266c32f0d73ddc825ff94809ec57e0281e97909431bb024e230f099fb30c28f51a009cff73c26c41190965229826a2f1f0a42364026564d3ccf2f2f80beae580acfa428485901d13708c384e0df6615e5d6e892647aa22288318f11df210378df6c22a464c0b5b40302406adf086c310029c7c4c0781643c21c8187076a0fd02ae538203f70578313dec2
def a880h : ℕ → ℕ := entry 29 0x8fdc4804c8e44028e133e1445a5c0aeb1b085e3ac4c2b92756776d32b0a2bc87856b477c2e361b618a46300af5493905f06586e5472c22f0b6a1a8df8688aeab685dd29762d117d316b7efa8905e7784dde8021ee57d5108682c099187b04a9ac181c4514510619ff887da824444eb201e16788103b99f07733a73e7bd1467fb102d3d346d4194888f8bafdfc05dda19533b2b5fa661c9593693ed6c7f1eeb3bb69958578db1c2df2ef612464e50f000f28683df78473b1601f8a27314a3bc0071d8f58811585e26bc509
def a880j : ℕ → ℕ := entry 29 0x8b09f404765e5824d5d1211ab1f20936e5c84d14a2c229474206f6e280c18d5b86382ce8333dda61a6e14b0b6171509eba3fc37f7056128454008c61370669411819efff0133cb260d7833604c197fc284669a163b9770a43f71051c2164268b2a4168fff90acf51088980640296681413570a60b2fe3c053aaa73368ed8405fa9660aeadfc8922507062fa66e2728a4115fc86b125c579c8917e3e78f6f360449035055821142d7748012087aa08f2bdf853a7700200870610e92fe076ca1a055e60040fe65d21ab6ec2
def a880Z : ℕ → ℕ := entry 28 0x6e82240717e9d0751b5807057e20752db307a871206defc902c485207d02190808a7808461580888fb00759af50fcbdfa09fca8806bb59206f9d3309975cd052922e07a81b80ab91ab079276607e8e8107feabd0762026075997707abd0508296ae07d249607b99e2077d21d07b3045082d5a307a3be7a35d620025ff79089e15e0e6ac590f7ecdd0f8de7411746981d2c1f11b3a3f3300c6e602c485206e73f80000000072dd9306b6b30085365e05fb8a506bb59205e8f1b088c480032912b09d00b3
def a880R : ℕ → ℕ := entry 36 0x2d8be05de2e27855352ee10d6502debc33a22ee4b49e02ff2211c42d6dd66391ce364bab306d0cfab3119ffa2a31d3413023299ee7692efa6d65843c441e64361fdbc112c9310ce82d5d1cf37350f4c38a2718b50822f7e3cf2b380c6ef4c2f3beee57304282d713083b4ece2ea61c6112e8be1a552f898dbaa3102b85852ffe5e9de2fb399f4a2efa37d252f9f8385d310e581512f70e6de8d996410341ac69f24a32e096abc41b466d1e4419ab04d443a94954483f0d1a15d316bd7d5a101aab3774534f051ce364bab2d88f89cb0000000002e02986912c83e1b7d317e28e012a0e0a94f2c9310ce829cd596c232236f48d1ead884a235a8838d4
def catalog880 : Catalog :=
  ⟨56,fun i =>
    let f := match a880c i with
      | 0 => Family.full
      | 1 => Family.weak
      | 2 => Family.front
      | 3 => Family.back
      | _ => Family.base
    ⟨f,a880G i,a880H i,a880J i,a880g i,a880h i,a880j i,a880Z i,a880R i,true⟩⟩
theorem catalog880_valid : catalog880.valid = true := by decide +kernel
end Iris71.Dual.Data
end
