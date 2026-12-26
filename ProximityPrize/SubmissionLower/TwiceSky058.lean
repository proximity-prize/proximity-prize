-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.TwiceSky057
set_option linter.all false

namespace Twice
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
def a880c : ℕ → ℕ := entry 3 0x9200000000000000022492492240000000
def a880G : ℕ → ℕ := entry 34 0x3aaf56968eabd5a5a3aaf569690c0dc9a1651909651d3f065494366064350c0dc9a17623d4e35d88f538d7623d4e365c46c13c7e155cda1fb6a12407d5035241fb6a12407eda84901fb6a12407eda84901d70504218606e4d0a19a5e2ae8f20285861b30321a325b3ac50c96ceb14325b3ac50c96ceb14325b3ac50c96ceb14325b3ac50c96ceb14325b3ac50c96ceb143aaf56968eabd5a5abff113b1660e5af808606e4d0a169143d67e77f0b52181b934274fc19525d3f06549430372685d3f06549
def a880H : ℕ → ℕ := entry 35 0x1987757a0d36f67cf1661dd5e82229d172e946e7ece69bf43d61f1167308e06e6477950e06712c59f1824c9345efdb6ae7246b1621179b2d859c085a53f3b62ce970713cc74a0b8699b6a9d6a8fcce4322606f870f95d4990e3969b1a1c72d36338d003aae668e5b8e43491f6b9b2046779d2cb0740da42223291c7932b95c0f26572b81dbeff59c34d9cad585a3471f987f474502ae10b27981e7309458c227cfa6134e04fa938c06ebda554d2fd691c08a56f1c78dc5594929506343b996aa3972b09c3a1216948b7
def a880J : ℕ → ℕ := entry 33 0xeb86788e75c33c474a97fa37219adcfa9952d43c8ea5cc1be43984dd0219adcfa9d95871c0ecac38e076561c704ba1fbee1f91e919d05f4c6437d827cb14761941863b0ca0c31d8650618ec32830c2d4f254a57be21c50d3780719f08cbf94b5a58138ca360948651b04a4328d82521946c1291090f7996651b04a4328d82521946c1290ca360948651b04a44a97fa371d70cf11f008d6cf930d766da8eefdc0a4777ee051fc3330750c7258bb752e60df3a97306f90cd6e7d4ea5cc1be
def a880g : ℕ → ℕ := entry 30 0x78fd3b80ef6a6e077f806437913e506f9b2d02bcdf82130e8274251a3340bee7f202c47db40a0f388c358caf2097b1d982cff4cb09d9594426794aa0a75c31827117ae0978c2742c9067d09a1414824655ff09fe416428c817bde6f07300cd701b0b861b90501c51215a7a15055b7c111806f9109ee1af9251286ed05afee703bda9b8298bbaa0c3c3e7026d06d109130f542a96ce4081616b824655ff07750ac82cc74e8044593043d938f6
def a880h : ℕ → ℕ := entry 30 0x239d37ac80d819f235a08942f94b860e05b80437fea3b0a0296c438fe40e0b54f40c2e9e5720be8fa5828dd2dd0b21466827c6544095c82742258177080f37b4251b6170a5b205c253e34608c42b44238340f07c93ecc1ee3d8a87a9f29887e1319218e0a0870b0a901a0f3a8c672735b1c62e69ca6c07182a2b18ccd9209952036067c16228c706302f6813b077407d9777c1b3f4fa0984aa982200da80ae511341e03ea311032d582d53308
def a880j : ℕ → ℕ := entry 29 0x1f8d9bc0781bc70987dab86f59c201bf39d41858f4b131cb9d84a6c13432e07de16f94f70a2219586b3cec425fb8a2173aeaf09dd4ce85698fd02f1653015fbe260aa8d9705941f602a9376412523ba0b0c59185b2971f7d347d20671e9d0ba3ef68a0d89c471fbf782b06aba189831813f00a6494de2bc835a9c104c14600535ea6030fdcbc136e9f809a475c8577437c21cc3fc123918f0781a9e859b21c011231e02091279
def a880Z : ℕ → ℕ := entry 28 0x59624202c37f6058a1480a4350805273ad08172690e141f406da42408d0962082da99076e82709e3e8c070117c084f8b10746b5c071b1a707ba43b073736206ff5a3083b0fd071d44f06b8dc80761f9d0788387a45419d025f16f08837770ecbc260fff7f30fd4e0311c02fc1d582da1b635dd3054fed02c37f607ac5a70000000072b32406b438107ddae405f954906b8dc805825a6084533a0327e7d0b5f6e9
def a880R : ℕ → ℕ := entry 36 0x28fc032421cde12c9b28cfe360136daae3142711927e830cc9be00400dde1f52cf77dfb932e6fdfb5310f4271b2eccf356d35ddc9e8f2d746111d3172e0b722e50d37f12dc73fff72fb59151a2e201f0692d6ecfd8f3136c18302dce1f99c2c8af22fb2ea601bab2f1c6d1d9da36746201ac1afe8c32922fc54428e7325445302df4744d4705fe48da054785d76ffeec5a535e45e779e006171cde12c9b2ffe4c7f30000000002dfa37d0e2c7bc5b993020be37e2a065fe3b2c8af22fb2860e1ce031548ef1d1ea7eb34e39b0d1fd2
def catalog880 : Catalog :=
  ⟨46,fun i =>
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
end Twice
