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
def a880c : ℕ → ℕ := entry 3 0x4492492492492492492491249249200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def a880G : ℕ → ℕ := entry 34 0xd9cc7fa536731fe94d9cc7fa536731fe94d9cc7fa536731fe94d9cc7fa536731fe94d9cc7fa536731fe94d9cc7fa536731fe94d9cc7fa536731fe94d9cc7fa536731fe94d9cc7fa536731fe94d9cc7fa536731fe94d9cc7fa536731fe94d9cc7fa536731fe94d9cc7fa536731fe94d9cc7fa536731fe94fdd2301c3f748c070fdd2301c3f748c070fdd2301c3f748c070fdd2301c3f748c070fdd2301c3f748c072926495809b2d220ba67b5719e922bb5ede48aed7b7922bb5ede48aed7b7922bb5ede48aed7b7922bb5ede47047adc90ebf049e4205644c892a49d0224a92740892a49d0224a92740892a49d0224a92740892a49d0224a92740892a49d0224a92740892a49d0224a92740892a49d0224a92740892a49d0224a92740892a49d0224a92740892a49d0224a92740892a49d0222feca6588551b62a21546d8a88551b62a21546d8a88551b62a21546d8a88551b62a21546d8a88551b62a21546d8a88551b62a1faa10af87ea842be1faa10af877fecf561dffb3d57fbe467b9fef919ee7fbe467b9fef919ee7fbe467b9fef919ee7fbe467b9fef919ee7fbe467b9fef919ee7fbe467b9fef919ee7fbe467b9fef919ee7fbe467b9fef919ee7fbe467b9fef919ee7fbe467b9fef919ee7fbe467b9fef919ee7fbe467b9fd4ebd137f53af44dfd4ebd137f53af44dfd4ebd137f53af44dfd4ebd137f53af44dfd4ebd137f53af44dfd4ebd137ee9180e1f9fa035e765243271d9490c9c765243271d9490c9c765243271d9490c9c765243271d9490c9c765243271d9490c9c765243271d9490c9c765243271d9490c9c765243271d79eafc175e7abf05b5435c256d50d7095b5435c256d50d7095b5435c256d50d7095b5435c256d50d7095b5435c256d50d7095b5435c256d50d7095b5435c256d50d7095b5435c256d50d7095b5435c256d50d7095b5435c256d50d7095b5435c256ce63fd29b398ff4a6ce63fd29b398ff4a6ce63fd29b398ff4a6ce63fd29b398ff4a6ce63fd29b398ff4a6ce63fd29b398ff4a6ce63fd298f934ed363e4d3b4d8f934ed363e4d3b4d8f934ed363e4d3b4d8f934ed363e4d3b4d8f934ed363e4d3b4d8f934ed363e4d3b4d8f934ed363e4d3b4d8f934ed3637a3c7e16b8d9e5c5ae3679716b8d9e5c5ae3679716b8d9e5c5ae3679716b8d9e5c5ae3679716b8d9e5c5ae3679716b8d9e5c5ae3679716b8d9e5c5ae3679716b8d9e5c5ae3679716b8d9e5c5ae3679716b8d9e5c5a78d06054787ede551e1fb7954787ede551e1fb7954787ede551e1fb7954787ede551e1fb7954787ede551e1fb7954787ede551e1fb7954787ede551e1fb7954787ede551e1fb7954787ede551e1fb7954787ede551e1fb7954787ede551e1fb7954787ede551776442923823d6e48e08f5b923823d6e48e08f5b923823d6e48e08f5b923823d6e48e08f5b923823d6e48e08f5b923823d6e48e08f5b923823d6e48e08f5b923823d6e48e08f5b923823d6e48e08f5b923823d6e48e08f5b923823d6e48e08f5b923823d6e48e08f5b923823d6e48e08f5b923823d6e48e08f5b923823d6e48e08f5b921d7e0934875f824d21d7e0934875f824d21d7e0934875f824d21d7e0934875f824d21d7e0934875f824d21d7e0934875f824d21d7e0934875f824d21d7e0934875f824d21d7e0934875f824d21d7e0934875f824d21d7e0934875f824d21d7e0934875f824d21d7e0934875f824d21d7e0934875f824d21d7e0934875f824d21d7e093
def a880H : ℕ → ℕ := entry 35 0x73978d2391ca7eff300722813e00e45027b89513098712a26130c78f16e118f1e2dc22c08a21125811442249c0ea050d381d40a1a2d4d7c1645a9af82c7c44710ecf888e21d9bb8759b13770eb362632b8f1e0c6571e3c164866c912c90cd92250c3fa7e8a187f4fd13c5e9ca9278bd39523e5c65df44a8707dd4a056d03582796f114e6d50234dcdaa0469b303f33bf6607e677eb4a33e53969467ca70859a655f10b34cabe524c92b00a88fbcae13a8c06202a6611228531fcef0ca63f9de1945cdee7127e3942404e1ad4f3c98dd033f1525b5aa72793a2bb049ecffddcb15219b79554198cc2aa83319853a412deca74825bd947defe2a28fbdfc54504b6c360a096d86c13a7c6387274f8c70e4cf2c58d899e58b1b12d19c8e525a3391ca499a1ee4c93343dc991fb72e4223f6e5c844641783c48c82f07897c943a462f77e17b25b971c4d8b07ceb4a153973bf127f06a7fc4e3481ab099105cad92b6f6c0a2497c3d7247833459c8badc20b1819b2abd27d5c4b204aa68f670c3bba4d0930765c803180fc9425dfcff2b4bbf9fe5696a91620b2d522c416574bb1da0ae9763b414fcc2cc629f98598c509a6488ca134c91193bb844d22777089a44d41bde049a837bc092e55aa2f25cab545e49e91737893d22e6f120f30f8d241e61f1a4690708f08d20e11e1ba0bd36c33e8d3c4e67d1a789cc5995b1a18b32b6342ee3d9c805dc7b3900a77b7f2c14ef6fe5828328c76c506518ed8b4738298153fdeecf3859c60ec6a023ecc4d4047d9898d43c5ec31a878bd85e4bf77e0bc97eefc1651bf6042ca37ec085295b02fca52b605f93cf4261d279e84c3a4be462de897c8c5bd156e42cf4242b384d47e9a6aae0e920ed689d241dad136196b0746c32d60e8cb03117a9960622f52f681db605ed03b6c0b39682de9672d05bd2a6323b9254c647724a2db4193145b68326270a7d1084e14fa2109578a6f092af14de123b1d667e4763accfd2efc02072286d9984450db33087e651f12cfcca3e259d16cac633a2d958c66bfd8a734d7fb14e699530f48832a61e9105e9aefd0cbd35dfa1a8830e3ae497ea57a492fd4af490b3560a42166ac1483cf23481e79e46903cdfb4ea141bf69d42833be6a324677cd4648c1970e261832e1c4c2d0d1ce0e5a1a39c1cbdd3d0473096ab06e57236213eae46c427d3b1705b92762e0b72473e4a72e8e7c94e5d0233f486a0467e90d3ab1d97a87563b2f50d6b37df61ad66fbec317e0f2ac62fc1e558b895a2089712b44112accc1d98559983b319bb74f9cb551a12a45eecfb064bdd9f60c9538c1c31aa71838634c856666c990acccd913f7bdada27ef7b5b3e4ca21a27c9944344e1c5f9cc1c38bf398336c8476266d908ec4bcf6d08d179eda11a2be50d7aa57ca1af54a2319b4814463369023876cd52470ed9aa5ed0f7748426a37f3375c581ef8eb8b03df1a18b9d34343173a685cac9ffeeb9593ffdd4a8ab0142951560284a450b5f6948a16bed0af65190215eca3203c0c4712c78188e258d8c48dae9b1891b5d312c296ea625852dd4b3f5646f967eac8df29a4b2734534964e6899302f2a932605e5523c98ecc2428e239b4851c47368d4ae23e3130e4d8112c966a1c212e72863425ce50c675aadc21eeb55b843da12105fdb42420bfb5c91fa312b923f46254a2018dd2944031ba4a2a6591c9454cb2390a8bba592151774b23bf1a145077e3428a0d859f6779b0b3ecef311183a10622307420b38acd39167159a721a7b1eaec2ff143608593139700abb1258e149ffb07a2793a2bb04bce9ecd8979d3d9b
def a880J : ℕ → ℕ := entry 33 0x6d5eb86a36af5c351db209140dabd70d476c8245036af5c351db209140dabd70d476c8245036af5c351db209140dabd70d476c8245036af5c351db209140dabd70d476c8245036af5c351db209140dabd70d476c8245036af5c351db209140dabd70d476c8245036af5c351b57ae1a8dabd70d47f6190a63fb0c8532232bf22cfec3214c88cafc8b3fb0c8532232bf22cfec3214c88cafc8b3fb0c853524c92b026da5795f34533167971ca82ccb8e54166499fc8e72e395059971ca82ccb8e54166499fc8e723fab60691282c95c85ecaafa259a18711c36781d8966861c470d9e076259a18711c36781d8966861c470d9e076259a18711c36781d8966861c470d9e076259a18711c36781d8966861c470d9e076259a18711c36781d8966861c470d9e076259a187111f7ddca889157aec448abd7622455ebb1122af5d889157aec448abd7622455ebb1122af5d889157aec448abd7622455ebb104d80f08826c0784413603c21ef0a5050f7852827ffa82c7c2579c5d1ffea0b1f095e71747ffa82c7c2579c5d1ffea0b1f095e71747ffa82c7c2579c5d1ffea0b1f095e71747ffa82c7c2579c5d1ffea0b1f095e71747ffa82c7c2579c5d1ffea0b1f095e71747ffa82c7c2579c5d1ffea0b1eff1fd7228444a183bfc7f5c8a1112860eff1fd7228444a183bfc7f5c8a1112860eff1fd7228444a183bfc7f5c89fc955168fd757a47768e7f733da19ab2dda39fdccf6866acb768e7f733da19ab2dda39fdccf6866acb768e7f733da19ab2dda39fdccf6866acb768e7f733da19ab2dda39fdccec47d0797623e83cb6c689aa9c9072520db1a26aa7241c94836c689aa9c9072520db1a26aa7241c94836c689aa9c9072520db1a26aa7241c94836c689aa9c9072520db1a26aa7241c94836c689aa9c9072520db1a26aa7241c94836c689aa9b489f07ae3ae64226d227c1eb8eb99089b489f07ae3ae64226d227c1eb8eb99089b489f07ae3ae64226d227c1eb8eb99089b489f07ac842200268d5c5f3b21088009a35717cec842200268d5c5f3b21088009a35717cec842200268d5c5f3b21088009a35717cec842200268d5c5f3b210880098ed9e328b63f47c65fd459d5ad8fd1f197f516756b63f47c65fd459d5ad8fd1f197f516756b63f47c65fd459d5ad8fd1f197f516756b63f47c65fd459d5ad8fd1f197f516756b63f47c65fd459d5ad8fd1f196ad432b2a43c6f8a56d2edb8290f1be295b4bb6e0a43c6f8a56d2edb8290f1be295b4bb6e0a43c6f8a56d2edb8290f1be295b4bb6e0a43c6f8a56d2edb8290f1be295b4bb6e0a43c6f8a56d2edb8290f1be295b4bb6e0a43c6f8a56d2edb8290f1be2946ce823a9239974f4dd1819a248e65d3d374606689239974f4dd1819a248e65d3d374606689239974f4dd1819a248e65d3d374606689239974f4dd1819a248e65d3d374606689239974f4dd1819a248e65d3d374606689239974f4dd1819a248e65d3d374606689239974f4dd1819a26e8c0cd124732e9e9239974f491ccba7a4591a389359ba98e916468e24d66ea63a4591a389359ba98e916468e24d66ea63a4591a389359ba98e916468e24d66ea63a4591a389359ba98e916468e24d66ea63a4591a389359ba98e916468e24d66ea63a4591a389359ba98e916468e248b2347124591a38922c8d1c49acdd4c748b2347126b37531d359ba98e916468e2
def a880g : ℕ → ℕ := entry 31 0x440fe36d01c54e0a08968930113adea8262c3bb04c8a7620a651cac14dc7e982d84da305b599b00c7550fc190089003661c4d06d11ae40e7baa1c1d10fe203d7f99707b6c1a41050765020bc64d84504f6108a78c4c11f39ff0240547404fe68960a04ff7024d11598883b05d8108239304452514097fb9301310201829b9640053bb2540b5e82fc16d1c2502ec56c205e50d3c0ab4a09c181043e0321d6b3059e885a0b82319c17a11e782f26372060d67f80c68df0019bb0dd82e21060062858f40d08068c11d7b65823af6cb050b45260b0800dc16a063482d16aa905c746fe0b84c294179dd6f82f1c0440609038a0c0b69c018ae5050314bb61064fc0140ca255c819e657c8354d5a806cbd88a0da2bd3c1c49a6002393b1904dd4df20a1900d014cc5e782ac8e780651d4a60cf22ab41a88f110366f13406fa86e20e53c9641d717018235c3b506b9d4860e2f6ba011a04018384bed804277d160989c57013798ba0297e1c3054b8fde0ab6d68815df78882c32ddf05a3b1340b5d708c17322de0331e7a50684ef3c0d0f596c1aa6e7a835c335e06daaa680dc01b6c1c09779838455c0072b82800e740bbc1d74f61021202d904f47e1c0a0762b415c9ff282c3fc4505b0f5d40b8cac441a86397835d77a806d593940ddebf781855a28833c324203d90c96099d885c136ac00828d37a1052e45d00b1067c81674f6102e3041205dbb9880cf49b5c1a4873a0356337106c4cf540db47db81bca0d28300ab02071f53ee071c26f40e384de821c05ed04831378092b0290137f220827a54fa051d5e7c0a5ff1fc1663dd982d6e63b05d11af40bccebd0193a7f8833283a6067de0060d29052c1aab0e70360cea106d29cce0dd385f40e2a70582481d6704977f480a0a948814429bc02b7a209057b37980bbdb48817a4aae032dd97b06698a520d4a86701ace948819fd17d0444835a0895ed6c12b3348825b465f050f3a1a0a33ab9415d891d82c1002505dceee40bd37cbc195c04503324432069a61840d5026f819d814c817a54ef0398f77e073c71b00ff4f5002024b4d0454fa0c08bd094012d235f825fb7ea0517ff5c0a45ac8015fb9b482c5462405e884c60bd3b9b8193ed2a032e521806857a4e0d24fca80bc4c9e8154d8610353249606b47edc0ea970601d9127e040eecf4082c5f04118a50c8235cfb004c54eda099e2394149c2370297c2e50584507a0b1f4bfc178b50c02f7583c0640d11a0c9a330019bd74f033dc3f106eed0960df0f65c0a98e57812f5bd302ce847a05a327700c7b1140191bdc003735c9606f3d1c80f3149d01ea371704296a78085f7b781202c278245f94904e026d609cf361c14f9f7d82a2a5d0059b537a0b497f7817853bd82f65191064adea00cac097819b1503833b698006b344000d6824941aeb9a4037c29c10771a11a04b6808410fe92d8221ae8304bef44609863c4414dcedd829df5ce05b178bc0b6d3f30190cb178324016e06d2bea40db1d7781d4e33b83ad2a2a07d62bc20fba93542146683842c90c308c75552119e41fc252267d84a842d80995e44214cc9a9829a3a94853c37cd0a8193ea14f175042a1142505424287
def a880h : ℕ → ℕ := entry 30 0x241f59bd12f6f574a1ca72b28931acc9eabeb127c4f4c098640db263a7e80933edb824f005c08ed353423d437e08b26f6122e2bbfc843722b212b11bc7d3c7f21f6ad88476daa3b1dcfacdc70fb2671c5577fc6a82dc21ab6fc60740fca91d1bb6d0a8a9f9d2e9db4984d07ba4231ebc348a37a7122ac3fc8862d9a221a87d448175562207ad930189e6b20634a18c15694130688e8b8199a29606850f301a2dc1706b800fc1a45eae069b49e41a861c906ba29901ac56ba06b9f0f41aaa8e105c43b1c16320e106464a181ae81c106e60c441af1b7606e7fc601af8a7906e993681b00a8e06eb2ae01b070ee06ec418c1b0d99306ed6c141b1e19c06f2e6c81bf391e0720bc981befcc9073e943c18c0cb906c65cc01b2295206bb27581aa4a710767cca01db47df0772a6f41de39cf077e140c1e0fad9078a9c7c19147fa07e292e81f2a180065d84501f9fc11067084c01c1238c072a14881d711020783b70c1d49791077940081d0bd27076982a01caf29407516d941f95ddf080e66a81f97fcd080f2f381fcf790081c6a5c1fd2be7081c64701fd2112081beb781fef7ca0822c7781cc03fb0814971c20b5830087420c82255cce086230a82206b6c08b8eb90236935f08a1627c2307d9208a671c022c8210075485fc227589d08b2bef42244ba208b27c2c234531f08f2d4b022d9c9108d72eb0242b90d092c20c423c0c680910e2a423297ba08e9804c22edc3708bd509420effa70794d7d823fd4c208ee8ae0244c184090d46f024d038208df52c823fe60a09322114255169b09059b28249ae9b09656f78261b3ff0946158c2599adb091db7e424f3d9508e945c0241e08009da68202e4c75c0ba58c602e9e42d0bc1f0a82e743ec0bb699b82e927670bb9126c2f50a280bede8a82e2fa1e0ba4e5b42a28a4a0c8f2b9432889d80c815a5c326db7b0c58eac831cb3900c3b0fcc31567970c25dc6031019d30c495038318e1ff0be962c430085da0c54469432904e10dcbde90378017b0dd469fc37b790e0d951c9036cc1c50d5dfe0835f3a6c0d286eb43511bac0cfb7518345be030cde83bc3385c4d0cd153b833ae6450c48aadc3184bc90d639eac377c7e10f6ae14c3e2f4e50f3324cc3d4db340f2b96b43d1ae870ec7679c3b9789a0e84dc683a8a4620e34f158393162e0ddbd6e837e13ee0d955eb436c2f6a0d68968c360bb400cbf1b98335cd470c08602c30649c51008d400451d5d91224933848e168c11e07c5847ee035118d4f3c46ba77b113a1054457b5bf10f71828444383d107e8270429efe21011b69c40a91f30f99249c3eb58440f21d6383ced12e0e851e5c3a845f80e61ebac39ed9cf0d8062f43659cbc0d2937d830f9a4f0c4ae27428ae88507c9213c4e339eb1f20e6bc7cf0a061ed3be147bbb2591e066ae478859eb1d17cd9874c88441c87ec2c7277da81bef5cc0702297b1af32dc46c3075a19ee7e0468182b218d680e463b3ef817c7526c5f71c051700b3f45c5150e0e031dd8370bb980cd04100319e4ba0bf6329c2dc14c50b00a5d42c0372f
def a880j : ℕ → ℕ := entry 30 0x222d976301c7438412bc18c04537b8c14d185704cdf22816ad346053ce4a418d329805bbea981b2d7af06470c681da891e06d8a56c1f98412074c4970218a26207bf4a3c2396ef4083826ec25a430f08b11f442729561090b48182b935f10a1014fc49f3a0622346eac0848f28044932c0147a28804c88e24167c91e0540aa0c18824ce05b9daec1934e3e05eaa5b81569413060666c8191883d05cf294417cb93505eab6d0185f1ec0641c85c19a886906716a14171a0b2062ae8281a1aea40477e30c127c421050d7c3416db78005aa94bc175b3ce05c9d09c17ddf8705ea0d7c18673b4060baa0418f4fa6062e49c0198928e065285a01a2db21067c6ddc1b9c74606ced4941c40fa20715848811d1aea04df7428143aede053563bc156de7606549f7419efc6006a52a981b4390106fd9c381cb43bd075f9c9411b5f3906bccf981c6b6a0046a05801c327a20429728c13d070f04e0aea0158c7d8054e0f101641dd9057a723816f444505a659f4179bf5205cf477c1a8c55f068802341b2158406acde381bebca506dde5c81c9088d0705ac001d3948c072ee4001e065510760b6781097ecb0525b81c141842905a89da0162a59a05e98030172446006e36ef81af8799071978fc1bca9e806184bd419ede5203db02101408a8104dd28a41543f830530e8fc170d60c05a01930180f05c05deb5041afe38e0695753c1bcefc106c841781c8e04606f60cb418119da0722f7700e4023d03b7366810e97be04b7496c12601fa05182f3813dd94105588dd414cb52f05d9bcf416c3b6206146a1c17a6d8d06979b7c19a235606c8fe641a608b206f7e9681b1559407218fb41bb648a038c91901314f29049a097c14fe6f60513742816b9929057e3fc0188c2c005ec6fb01a96378066d164c1bc9d2806b75a1c0d0661d047a8dbc113635804e8001c12e5912054f4b6c1473a4d05bb4d0016154a006272d1017b53c906a7490419a18cd06edfea41ab05c20679eebc0bda7d603cb09200e827ac0434c270101d012049144541185a7a04f609f4130a556055ee3dc1498f6905cb63801638e1a063abf6417b720a06a78b6419836e306e03d681a5b65902f327f40aae98f038681440d72db203e2fc200ed3740044d9e8c1064c4704a6521411bb7f5050f01f0134a6d90576a1a814cd59705d98a48164ef51063dc21417cc36b06a16af01946f0906d2c6241a0132c0759ea641bf66f902a82ed80982b4802ff3bf00b4fa080354ecb00c984e703af414c0df321b040e3f440f5e6220471a72410ccce404ced820123ed270534c74c13aea37059983e815269b705fca4c416a5a7706475ef417c622c06b816dc196d05906dbd10c19f0ab1072790441ca1b2206c076981bf85940777c82c0974d6f0489cfac111ba100511cdb0131c4e405924890150115d0614dbc416ed7dc06b07ee81934ee40749db801b7a73a07d3725c1d81c45085ef96c1f8f4d208e2d2702180485096094f02359ce909eaaa3825610f9099ddc2429bbc9b0a7191a02cbcdf90a8a4fb42cbe1fa0b3be83c2a350d3
def a880Z : ℕ → ℕ := entry 28 0x850fc9201bb1b404328970435e8b04aa0c304ad1a205149f20519162058fd610594b7c0616c83061c22706a512006a9d820714201071a65a0783ad0078a54407f940307fff6b086eee70875b4108c61df08cd74909c34b709cb4aa11fe857214a9ac0204649042c8d304a481f04a8956051922b051d8e8058e841059395505b701905c31a0000000005e16b2061f993057e2b4059ff4a05c641d05c2d5405ea8c50610b310649b7105a2eb20604e22065e7c8045c3cc045c3cc04ee38305643c2058784a05825f705a5ff405a135c05c574a05c196405e641305e305906080aa0605f98062b665062cc9006544b406834bb06a4b4106aa1a506e9aea0458d9504c149c04ef6c60515255053a4fb062d6ef0653cd9067c07706a6b2306d25590700a290731f740452128069317d06eedc7044eaf106e0f63040f90004a96b204c25870511e46052d10a053c90b05585fc056689e0583366058dfdf05ab256063f020065f633066210e068359f0691b2406b330906b874e06d9ff706e028c0702371071066e0732d3b040c2c904d7f4504e6d01055320505681d605902ea05a513d067b5d706942c406ae37106c76ea05f25ee065320b03c2e3504b313b04bebae04fd0b005106f40568577057ce7e05a4c7905b9fc00654fee066c44f0685f78069dd3606b2c7706ca80205debfe06f64ea03799a003799a0041fbf7046916f047b1a904c3b6004d81f304ffe95051218b0578ba6058d17705af9aa05c47a9062a4ca064033006587ca066e9cd06845db069ab3b06ab51606c1f2303763690475f28047d0d204e85fc04f37b0054ff73055ba5e05bd0ac05c71fd063714606449c1067efd0068d0c1032ced4042bef204323d50491e04049b67c04f216604fc74f0556b00056247805bb2a705c7b0206327d9063fb6f067459f0681bd00650cf102e3a3f03843f4038962603e643803ed729043c07004455aa049974004a417a04faa920505419055f3ff056aa2505c67d905c7cdf062b5b30638003065feb2066ca4302e0408029a5aa033ffe80346f0703953fb039cdbc03f78d603fea61044952d045229e04a9d4d04b35f905095c00511a8105648a6056f9ea05c0edc05cc85c061ccd60628cf0064a4d6065632006c6e2c06d055a0296f73025111502be5a402c157e030ccbe031167f035f7cf0365e3903b672703be5f804117250417a120466c1d0471c2f04c412404cb5b805204a00526f08057b08e05843ed05bf71505ca8430626a10063186e064755b0651983068cad2068d76c069423b06d02ee0746c1d024dade04272c8042acf704a39ee04a7b0c0519315051dc670590ae90595b7c061f1b10623d5b06ab72706b17bf07295ae072ffb407a909707affe50821b0d08290cf0894c61089c64d0913223091ae04095eaf50a2a6810a2cf600a3c21f0a451190a3c6b20a47be80a47f1c
def a880R : ℕ → ℕ := entry 36 0xbd065d9b716c4514de235190d5f235f970a425359b62e2541a53aa26d0bbd8626e192f7d28971a92e28a8ae9282a722c9722a8492dae2c50c17102c6072f002db8280c52dcc1c6312f15eead42f2a75da7307b7a292308f9122431d6df51031ea9010332d1fe05232e6e5d2c358ff8c4d35a58806d484a9c1aa6189be676189071f6623389e196251fbb58a252fd4b6426e1c24f126f267b852892581cb28a49970929234afa9294e3157700000000029b8ef10b2a9076abe285739f0328d1080d329595ade7294d3e00d29d8dc8c42a5d39dab2b1ff774b28dba49292a346914b2b6607c2c23fd7250e23fd7250e263ea6a9527f8b5b572879146ea2866767e028e6a82aa28d5867d829568557b2948d49d829c9dbe7c29be8c42c2a3f55d2f2a382fd1f2ab8df04c2abd9add82b43b538a2be11369d2c4f8c6692c614c59d2d302c80023ef9a9bc2590d003d264343c9826d2b65c4275df98e32abfd1a152b420d4232bc8e582e2c561a39c2ce4a79ea2d79eaecf2e16c8be323d3dadf02c15747202d40db0fd23c5f288d2d140714322bec346e2533201772594f0dcc26c66c985272c91c9427665b38b27cd2e12d2801246bf286980cd428907471328f90d0502afbab2332b690f3b92b720eebf2be142c6b2c10d57e62c7f1aebe2c90582782cfd7fe432d116f1672d7ef9ef32dac4b09c2e1980c4722b0682cb25e8e91f026223710027b9dbcfd2806e8538289859bd128e35e3042bc6af2682c1906a8c2c6ecc29d2cc136d1029f423b852b3fc60492173d5d2625592612f2586d13cb26774e55f26c0ea19a2807bca242852a4b9928e24d714292ddf7a72b46130232b9444e652be9f34972c38e5a592c7dc289e2ccb3347d29af94d792d58cbdb1202ab64fa202ab64fa2303021e62431c1de3247a916b4259a44f7d25e98efa226823ae4726c732487284378b1d288d350502908f3180295310de62ab51c3312affb6ad22b51d73112b9c1c46b2be4a1f712c2e97ea12c6549e7f2caf562ec201b2aa302465c94992482678ce2628375df2652cc12827ae3412727d936f532938b9342295c6b9db2ae0b60712b0eaca3e2bd2bff1b2c017043e1ec3356ca23360a392235053f5e24d5c75ea24fbad689264d777ff26751271227c6f985027f18bc76293211152295e699e82ad1136062afe118192baf4a4262bdbe5f742b37f24fb1d5b0f6f4205b5b5402072b9ed0220e2085a222d1de5d2378fa9ed239f8a5f824f3ed257251e17073266e393e026968d31927e6700ab28101d903295a2e1a3295ed2f702ab8b8ffd2ae3d8bd52b6ad817e2b9583bc31d49fa8811be03f1711f1e2b5641f3f094d820a87111620cab50922258841e22276dcfec23afe6cb823d43abc32534c0fc1255a5025326a61f9cd26c588a7d27f9d43d728225002329467fdc3296f7b5382a86dde042ab0033d82b21f41a42b4a1e7ac2cbf6f5712cde2997e1bce3b3931a4f96cb11c9cd57b71cac472991e276ffb11e3dfbb901fb21d5a31fcfd8648213ce3642215fefcc822c6bc0fb22e0d81fc2428494a02454e1a0a259bacd3c25b80d5f326fcadbd82715a334b284bd9e7f286d3e07b29413c027296866f7d2aa88e07c2acdca24e2b17e865d2b3a995932c0035a4f2c02d1c852c18ea58b2cddabbff2e58401431a3c78d112322242d8233158b10251c3989d252c4e4e826e1f96bc26f33a23e289a26bbe28ac476df2a8ec5f382a9efc9662c65b676c2c79844a02dfb8f46a2e10841ca2f88bcafe2f9dfd1e230f3fe25c3109cbbe832447fe4a325a74e5b33ababfc033c15900f347d9ec9836a3498e336aa091df36d20ba3736e98e19a36d2cc59936f09607536f11cab4
def catalog880 : Catalog :=
  ⟨297,fun i =>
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
