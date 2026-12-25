-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Sky057

set_option autoImplicit false
set_option Elab.async true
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
  obtain ⟨_,_,_,_,_,_,_,_,hc⟩ := pk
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
def a880c : ℕ → ℕ := entry 3 0x892492492492492492492491240000000000000000000000000000000000000000000000000000000
def a880G : ℕ → ℕ := entry 34 0x32da6e42ccb69b90b32da6e42ccb69b90b32da6e42ccb69b90b32da6e42ccb69b90b32da6e42ccb69b90b32da6e42ccb69b90b32da6e42ccb69b90b32da6e42ccb69b90b32da6e42ccb69b90b32da6e42ccb69b90b32da6e42ccb69b90b32da6e42ccb69b90b32da6e42ccb69b90b32da6e42ccb69b90b32da6e42ccb69b90b32da6e42ced0e4f4e3b4393d38ed0e4f4e99b9f1602006bcf40801af3d02006bcf407fb766f2dfedd9bcb7fb766f2dfedd9bcb7fb766f2dfedd9bcb7fb766f2dfedd9bcb7fb766f2dfedd9bcb7fb766f2dfedd9bcb7fb766f2ddd390587774e4161ddd390587774e4161ddd390587774e4161ddd390587774e4161ddd390587774e4161ddd39058776eab4849dbaad21276eab4849dbaad2126e818ef39ba063bce6e818ef399861a58b66186962d9861a58b66186962d9861a58b66186962d9861a58b54e291639538a458e54e29163951fc12194cdcf8b0131e5af4b4c796bd2d31e5af4b4c15def591041190744104641d1041190744104641d1041190744104641d1041190744104641d1041190743acb96490eb2e59243acb96490eb2e59243acb96490eb2e59243acb96490eb2e59243acb96490eb2e59243acb96490eb2e59243acb96490eb2e592
def a880H : ℕ → ℕ := entry 35 0xd6aa15c8f7a45ec19b436d6a03686dad406d0db5a80c0ca9aa558195354aaa92784a95524f095296993ede92d327dbd216e2cf0842dc59e1077a83fd50ef507faa1abff5dff357febbfe5fbf7ac24bf7ef5849579ca6712af394ce255e7299c49aedc81c135db903826bb72070466eaa1788cdd542f1141a7a0022834f40036f62a93043baf95f3ef63c6280f84eac0c1f09d581899b9f160143b81411270ef6ea64175857f933bd32cc223f83926447f0724c88fe0e498f5db34b91ebb669723d76cd2e46fad3d9f0df5a7b3e1beb4f67c339e7c086673cf810cce79f021a8949bbcb5129377968ea1cca711d43994e1fca534893f94a69127280e4cd0e501c99a1a2a24e9d345449d3a60384e1912af0805da55e100bb424bda8948497b51291476e6e0228edcdc03d6179f5a96e76bc3d2dced787a3f7cc735419b64bc08336c9780fb2d36329cef927cd53cea837696bcc55292d798aa52c50f6c984ce119778b7195ff2546d17b4d28da2f69a698440aece2b6574f992cb0d49b25961a9359726694eb2e4cd29d3e6855bc27cd0ab7811b8175c423702eb8a001b08a538a124383714248706c933c03659267806cacacc1aec5959835d89f02646f53e04c8dea7c0991bd4710eca988e21d95311c43b2a608cf9a127
def a880J : ℕ → ℕ := entry 33 0x330e8ae29987457150d5df39e6e418ec8330e8ae2a1abbe73ccc3a2b8a86aef9cf330e8ae2a1abbe73ccc3a2b8a86aef9cf330e8ae2a1abbe73ccc3a2b8a86aef9cf330e8ae2a1abbe73ccc3a2b8a86aef9cf3720c7641987457150d5df39e6e418ec8330e8ae2a1abbe73ccc3a2b8a86aef9cf330e8ae2998745714cc3a2b8a76ef60e73babcd139dbbd839e66e7c581009e20e084614cf1484c013a5ffae0e4b2068eb2f83fdc0143ff5c1c9640d1d65f07fb80287feb8392c81a3acbe0ff70050ffd7072590347597c1fee00a1ffae0e4b0f96a00d77825e01c3e5a8035de0978070f96a00d77825e01c3e5a8035de0978070f96a00d77825e01c3e5a80361d9f0ca6ee3da2498767c329bb8f68925fbfa7662dd6b57277efe9d98bb4abc03da97b0a10cc990c0576957807b52f614219932180aed2af00f5516ae03ac9475425545ab80ea966424d4d1115502656c439542ff13d0995b10e54c49fb95a2223170d5235539a8888c5c3548d54e6a2223170d5235539a8888c5c348569f6322223170d0f835812a853901343e0d604aa14e404d0f835812a853901343e0d604aa14e404d1fcc4a1687c1ac095429c809a3f98942d0f83581287c1ac09
def a880g : ℕ → ℕ := entry 30 0xe0a0e65c0d3ae8a0c2ec43430f9d720c40a4b0359b0ca0d7857cc3aae5980eb87ad43febfbf101387a045cff3b1183546c4b1241212dd74d4502967b1429177c547bd111531a7b058fe571165b21d459821461731577c5cff8d11743f7385f611b117dd76f46a5f3ff1aad9834898a30b382841640f6b13b09e68a00279ae9a09ff9b242154052085501483c78e39084e87bc23726a50947ecb02543b8b0a46e3502b146d50ac79a5c2f2e64c0c6094d831bc7c20d9380bc38edbf00e3bf0d41f09f3d07d3d0542348622093d5f1428cecad0aae99042e98c510c3389f834b8f6a0dce2b543a342010b8232202fa879a0d54656c3758d180cdf971035aecd00eca4ac42ca8b290b80d354313f2630ce0e454350632c0e292f8c3b025bd05855ec83b9944c0efc152415fb94f07da119413e55010dc521ac378a3ac04f2da7811b52500b0874ac2c9048c0c552b00319f39d0de1e1d838225f10f1360443ca543d0466cfb03398e860cf18570397cce00e6bcf383ed52c60fce7dd04465d0d11317d8844d3d1b12c2b86c4b70fc212dd97d04dd0699
def a880h : ℕ → ℕ := entry 29 0xed0dad8101b5755a201e7ed20e30e6919d2b32ce7a199889050c4804226296791af5338c57cdf03eb7934fd5c1a5712c291835631d562a8aab6954d6b7b27c45ed93f3ca5e9654ae24b87684a5ccce091aa28348da9e3446e15e1a1067cd1086d62e9062723486c5af2529b0852b2dbaa418572d0a5ed61052f846427fe6c8150e0dc0a295b487b999dc500febe26057c813e8f9589fe259c4f220422976f4714c04860a505f3c56952802b7d6ee15f2c4e0b8121c45c0c50c2a3ae8d154c9988a8b97cc585ebe02b7ea8816c55020b2e27d85dae80c2e3ff0418388ea8bbc3c1c73b93803be71a81db9a9f8f6d919880d3ab24326e3d20dc67e1080943c88053e44565e16211a66311096cd08b5af4c42e5c1315cdb309a75662cd4e06622e1e2431f69f620be8acbceb6396676ad4cf1b7393f0ebed9f9052b59083dc85c40d42dfa09b13fd03c5884834cf330fb2df387e4dc00853b10cacb448b56a5bfe2aba8d0d57004a4a5e9ea0537a081282d524d432e61ca1b7c044ecd9a8a79c696d3cf9ec42886320
def a880j : ℕ → ℕ := entry 29 0xe18716701a90eec4087f1a1a8be510c4d32f88df923c361895e26da9360ec79090a94b96440900402e3959a119546b0c6d30c44bc327435139a2143dc050dfc0b60551d7e83aec9be183c3a18b3bb9b07ad9ca832686c9175bce90fc9c1205fd7ae8466e5081ac8eed1142e448e18735c07bc51309f7f3504f7b79c27fe6c810b0c9f089c2ea08882e2c2147ada1402f8e099772f84aa5da42e6a2b01642c7a0acc00586a8b7d0332a8c418e863b0f5432e875ab1683906fea11aa0e907d73b9050516302505a1017394a20ab343786a12be430e37941e0125d0dd43308847ec28346acfc17deae10f2d8b706ee22503b2d4981ae40ee10ff3db067be2e02ff082418ac2490ef557e06e7d1e038c1a7a22450680588c2787d333e83c1520a0b0491d07df645827e5bd83a28b961bd809c04f63e20238567436d2bce165933a0f51ff28638a6fc44fb4321c26acc1005c49079a765011a8cd820159620cfb7cf88efceb039dba8227121c60fdaa9b8aa1ff04491e130228468c1754df48a069d984bb07b027062a7
def a880Z : ℕ → ℕ := entry 28 0x829ba1101ec52107155fd071e7fd071fc4d07cac8007d500d0887a5c088f24c094aaad0958eea0a25dd80a2ec920ae99050af80990ba6fd50bb8dd00c47d140c52b0e0cefa390cffa7f0d02c9e0d7c34b0d84a9e0d8708d0ddd44b0de048f0f765500f82ff413fe26720a6ecd023dbf205c1ae705c1ca9000000004d836b04d836b08ca4cf04d472f05270e6056574f056ab1705f9b3d064317506448ae06dbb6d073256c073acaf07e4cb908467040846bb4048305e048d18c0520f24055f52105ee8b7063600e06c5f70071826407a9ead0806e7f0875e1806b108f06ed75c07c01a3080b940077c2fd07cda700899801067ddb106b03d0072892f077cf1907b524f083bd3a0893dbe0335ca108a9cb908b673503320650490bbc02e45d00801a6b0812c2b02e09940292f00066a402067a4ea072bb3e07368a308125e30828e0308c3fe808d0c04028f2c307800bb07869cd085b3bc0862907092223b0930ca609f139a09ff3370a013720ae87df0af75570af81de0b4fa12
def a880R : ℕ → ℕ := entry 36 0xbb6233df217fd315ab2dbc221ae2dd924d152ddd2c8e32fef76e70300e67f2c321e95ab932344059f344654827346dc15f336974826a36aeda9fb38932837338b7fa07c3a6d7dcc73a996ea883bf41868a3c0e203593d80c8d843da6180913dad613b63ec515fea3ed860c513eddc81033fa1078763fa7d089c431f3d83a433a237b94c1bb278560a01f53a19e1d328129492a44129498ddb200000000025e9e9e0e25e9e9e0e32ddea2cb25db571e52716132dd27fd2ef3f281054d192a0da42242b09868c22b0e7260c2d030e5bc2e17f64d42e329fb89303e0c84d316076b1b316153133249a642ba24c2b638b26ff25eb027e6b289729e6ce9c62add0bea92cbc6f7f92dc4f6c9a2f8b6dbcf30a44ece031eb1411d2c780b5ca2d3c585462fcf0d59330b23eef02efec83892ff829d7432521fa392bcefad212c756ece42df9164fb2f011fafb2fadb309531413d8443241dc6a91eed9ef903280fa35a32a53e5801edba235624d1395ef1d5eb30be30949c9e630c7a40a11d4bba67c1bb8c12272b8d824ca2bc328b052e02fd1842e253807030c678ec13109474af32cbf033732f0466261ba49ece32f0ab77302f1eff74e319d6a85231b2d4abc33d5a614233fe7fd9a360b5202336309fe173635fe20238906d3a038b63064238b82da243994bc625
def catalog880 : Catalog :=
  ⟨108,fun i =>
    let f := match a880c i with
      | 0 => Family.full
      | 1 => Family.weak
      | 2 => Family.front
      | 3 => Family.back
      | _ => Family.base
    ⟨f,a880G i,a880H i,a880J i,a880g i,a880h i,a880j i,a880Z i,a880R i⟩⟩
theorem catalog880_valid : catalog880.valid = true := by decide +kernel
end Iris71.Dual.Data
end
