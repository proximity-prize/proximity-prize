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
def a880c : ℕ → ℕ := entry 3 0x22492492492492492492489249000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def a880G : ℕ → ℕ := entry 34 0x32ea54b24cba952c932ea54b24cba952c932ea54b24cba952c932ea54b24cba952c932ea54b24cba952c932ea54b24cba952c932ea54b24cba952c932ea54b24cba952c932ea54b24cba952c932ea54b24cba952c932ea54b24cba952c932ea54b24cba952c932ea54b24cba952c932ea54b24cba952c93b561b7b4ed586ded3b561b7b4ed586ded3b561b7b4ed586ded99ea0210266195849911a8f49a446a3d26911a8f49a446a3d26911a8f49a446a3d26911a8f49a446a3d2688aec880e22bb220388aec880e22bb220388aec880e22bb220388aec880e22bb220388aec880e22bb220388aec880e22bb220388aec880e22bb220388aec880e212c720d804301b82010c06e0804301b82010c06e0804301b82010c06e0804301b82010c06e0804301b82010c06e0804301b82010c06e0804301b82010c06e0804301b82010c06e0804301b82010c06e0804301b82010c06e0804301b81ff7d56e97fdf55ba5ff7d56e97fdf55ba5ff7d56e97fdf55ba5ff7d56e97fdf55ba5ff7d56e97fdf55ba5ff7d56e97f17fdbf5fad1470777738ef19ddce3bc677738ef19ddce3bc677738ef19ddce3bc677738ef19ddce3bc677738ef19ddce3bc677738ef19ddce3bc677738ef19ddce3bc677738ef19ddce3bc677738ef19ddce3bc677738ef19dc3f8bd0770fe2f41dc3f8bd0770fe2f41dc3f8bd0770fe2f41dc3f8bd0770fe2f41dc3f8bd0770fe2f41dc3f8bd0770fe2f41dc3f8bd06ea41c2b5ba9070ad6ea41c2b5ba9070ad6ea41c2b5ba9070ad6ea41c2b5ba9070ad6ea41c2b5ba9070ad6ea41c2b5ba9070ad6ea41c2b5ba9070ad6ea41c2b598e1558966385562598e1558966385562598e1558966385562598e1558966385562598e1558966385562598e1558966385562598e1558966385562598e1558966385562598e1558966385562598e1558966385562598e1558965d4a964d9752a59365d4a964d9752a59365d4a964d9752a59365d4a964d9752a59365d4a964d9752a59365d4a964d9752a5935d68e29c175a38a705d68e29c175a38a705d68e29c175a38a705d68e29c175a38a705d68e29c175a38a705d68e29c175a38a705d68e29c175a38a7054fd1bd3553f46f4d54fd1bd3553f46f4d54fd1bd3553f46f4d54fd1bd3553f46f4d54fd1bd3553f46f4d54fd1bd3553f46f4d54fd1bd3553f46f4d54fd1bd3553f46f4d54fd1bd3553f46f4d54fd1bd3553f46f4d54996fd5d33d404204c91550a5324554294c91550a5324554294c91550a5324554294c91550a5324554294c91550a5324554294c91550a5324554294c91550a5324554294c91550a5324554294c91550a5324554294c91550a5324554294c2da90cd1096390644258e4191096390644258e4191096390644258e4191096390644258e4191096390644258e4191096390644258e4191096390644258e4191096390644258e4191096390644258e4191096390644258e4191096390644258e4191096390644258e4191096390644258e4191096390644258e4191096390644258e4191096390644258e4190f07891043c1e24410f07891043c1e24410f07891043c1e24410f07891043c1e24410f07891043c1e24410f07891043c1e24410f07891043c1e24410f07891043c1e24410f07891043c1e24410f07891043c1e24410f07891043c1e24410f078910
def a880H : ℕ → ℕ := entry 35 0x360b6056c429f07ee77e663e04efccc7c09a746bdf834e8d7bf05d4d80edaba9b01db5496760bda92cec17b48f6b543291ed6a865049060a3a0920c1473a19bdf7c74337bef8cf5e9abe19ebd357c2e5dd25065cbba4a0ca6b1036914d6206d225c2f24d44b85e49a893eabd90927d57b211d28124a022d84d45629bb4abfbd00aac946beca1302d7d9426043e77271f07cee4e3e267a808404e53b0db49d9ebdd993b3d7bb3269f6c8d64d3ed91ac975ca69192eb94d23250ee6bb64a1dcd76c9e9619fd136ea1cb226dd439644c2a015a8985402b512a65ee22254cbdc444908f5b689211eb6d11de1bf9123bc37f2247786fe448bcfd4249179fa84922f3f50924f1936ffca5cf8d6893f1aec4127e35d8824e36353e49c6c6a7c93296bdb12652d7b624b15299a4962a5334926128f2024c251e4047f41df608fe83bec1198e60902331cc12044d3125208685190010d0a320020d90357041b206ae083640d5c163e01ff72aeb7e2ce55d6fc59ca56be16b14ad7c2d627ca7288c4f94e511895c6a73712b8d4e6e24a966e4a47c247f74b449c3a496e0e46962e4a60d9c57e3303d8afc6607b1530892652a61124ca51a118f54a34231ea93a003545274006a8a4b5f01ad096be035a12739ef6c24e73ded8483df6090907bec1211ab5c0dc2356b81b8451cea6508718c92619d5a51cc308a3e95861147d2b0b8c5d7699718baed32bd8ad1f657b15a3eca2de85ed145bd0bda27271ba944e4e37528965a575c92cb4aeb934b1642b66320b10ecc641621d9737a671a2e6f4ce34582d08504b05a10a094deddb6929bdbb6d24d395f9209a72bf24128614fb8250c29f7046f7484a08dee90941d98a93e3367fc10646cff820c8ca59c9e5194b393ca2f7566d525eeacdaa4b1516cc4162a2d98829fb9276053f724ec09e8b26eb93d164dd7261243e8e4c2487d1c9206f85b9240df0b722f13844c45e2708988582c9cb10b05939646d453246812477b850248ef709d8c33be83b18677d06ccdac0dcd99b581b993ec3bcf327d8779e5eb8f7ab8bd71ef57161db818d4bc3bba368972c2e4512e585c89f3ba51503e774a2a071faeb95ce3f5d72b9a25f22a6344be454c60c52b8f4c18a571e96a0c511c2d418a2385440fcff16b7a27de28bdb385a517b670b4935193e2526a327c4a14f37dff429e6fbfe78b8b0ef8f17161df1b71420c536e28418a6461e5450c8c3ca8a1723d20ab2e47a41565c8f482acac9a61c595934c38b28058ccd4500b199a980fdcd5d29b15772d63b74103ab187308ad630e6115a7b03aac94f60755928f1bb07dd1e3760fba041bf06e40837e0dc7482cd8b0e9059b161a63c933334c792666602c01e08c05803c116165931a2c2cb263452174d7e497aa6c6c12f54d8d873439038af86a64885b881f78737103ef0e619c4f516c3389ea2d5aa29a4cab54534994d4583a6e9a8b074dd35160e9ba2b9734664572e68cc7cd118b70f9a2316e1f34462dc382675136704cea26ccab282d11956505a22dfb0f3e25bf61e7c4a84702c41508e058826f0b50ce4de16a19c8f3ea5a391e7d4b472176e0adc3e3c2fe58637002aa08e8d33cb11d1a6797191388c45f0711d133e0e23a266e0792e26dc0f25c4d860d914830c1b2290568fbb93cad1f7727934b2629e26964c53c4559fb8d68ab3f71acf93e85709f27d0ae1380d8a140701b14280ca4ed6d39949dada72de2243ec5bc4487d8630c56ac88dc5dbd0
def a880J : ℕ → ℕ := entry 33 0xcc8aa03a6645501d44bcb4dd99915407512f2d3766645501d44bcb4dd99915407512f2d3766645501d44bcb4dd99915407512f2d3766645501d44bcb4dd99915407512f2d3766645501d44bcb4dd99915407512f2d3766645501d44bcb4dd99915407512f2d3766645501d3322a80e999154074ee39bb5c771cddae4d287ba69dc7376b8ffd3c82c771cddae99ea021055ac5b1ee8bb3bdd522a5c54ba2ecef7548a97152e8bb3bdd522a5c54ba2ecef7548a97152e6a04a2b13502515888e71bdd4d4094562239c6f753502515888e71bdd4d4094562239c6f75350251588d4d9f10c4738deea6a04a2b11a9b3e2188e71bdd4441b7efa01ed545109c3b08f807b5514490ab0f1a01ed5451242ac3c6807b5514490ab0f1a01ed5451242ac3c6807b5514490ab0f1a01ed5451242ac3c6807b5514490ab0f1a4855878d00f6aa28921561e34270ec23e01ed5451002f522d91b1b5e5c00bd48b646c6d797002f522d91b1b5e5c00bd48b646c6d797002f522d91b1b5e5c8d8daf2dfd41446efdd94a3c77abe24dc4a2f78e9deaf8937128bde3a77abe24dc4a2f78e9deaf8937128bde3a77abe24dc4a2f78e9deaf8937128bde3a77abe24dc4a2f78e9deaf8937128bde3a77abe24dc4a2f78ea2517bc74ee906ca088e2431fbba41b28223890c7eee906ca088e2431fbba41b28223890c7eee906ca088e2431fbba41b28223890c7eee906ca06edc6f87403b3e2b5bb71be1d00ecf8ad6edc6f87403b3e2b5bb71be1d00ecf8ad6edc6f87403b3e2b5bb71be1d00ecf8ad6edc6f87403b3e2b5bb71be1ccce1517d6ad72bf23338545f5e02ad636cce1517d780ab58db338545f5e02ad636cce1517d780ab58db338545f5e02ad636cce1517d780ab58db338545f5e02ad636cce1517d780ab58db338545f5e02ad636cce1517d660cfcc13bd384c819833f304ef4e1320660cfcc13bd384c819833f304ef4e1320660cfcc13bd384c819833f304ef4e13205da135f8379da163d7684d7e0de76858f5da135f8379da163d7684d7e0de76858f5da135f8379da163d7684d7e0de76858f5da135f8379da163d54d5bcbccd9ef7fd55356f2f3367bdff554d5bcbccd9ef7fd55356f2f3367bdff554d5bcbccd9ef7fd55356f2f3367bdff554d5bcbccd9ef7fd599bf2632a9ab79799b3deffaaa6ade5e66cf7bfeaa9ab797953470cc69a5aa8c84cc9a866af31da9ad3326a19abcc76a6b4cc9a866af31da9ad3326a19abcc76a6b4cc9a866af31da9ad3326a19abcc76a6b4cc9a866af31da9ad3326a19abcc76a6b4cc9a866af31da9ad798ed4d6999350cd4c65fc69222ef0ced57dfb9b488bbc33b55f7ee6d222ef0ced57dfb9b488bbc33b55f7ee6d24623268d11778676abefdcda445de19daafbf73692311934688bbc33b55f7ee6d222ef0ced57dfb9b488bbc33b55f7ee6d222ef0ced57dfb9b488bbc33b55f7ee6d222ef0ced57dfb9b488bbc33b445de19da22ef0ced117786769188c9a3445de19da1fd1ad01565109be87f46b405594426fa1fd1ad01565109be87f46b405594426fa1fd1ad01565109be87f46b405594426fa1fd1ad01565109be87f46b405594426fa1fd1ad01565109be87f46b405594426fa1fd1ad010fe8d68087f46b40
def a880g : ℕ → ℕ := entry 30 0xeef5946c0d3f0ba092743cc24ccb4d0a18768c28903f00b144ad02c781d80c20fd3030ae8950d4744a0354bc2c0e5b3ee839b0e5b0f688d983df5a97105b5eec41a76a0114ab374456508f1204f644484dba112a419984aacd5a14eff1b453db830226d4c70eef5b5a03dbf97424f82a20a3da6f42942b710a7281f42a0b5b60a02bb70313aee10baadab834f5a070bfdd93436595700c572c0437669150cb3ea3c38e3a980b67388c2ec26c90cfcbc702fe9af30d4a293c3141ab90d903c58329ce030de7289032ce7a40e13d9a83874bd60d0d150839c20020e724d44323f35a08579c34215e70d0b1984702d02b960c6f41c42dfd0b70cb36ab82f050350cfa8b2830350f40d3def40316491e0d89c5f43289d700dd9237034010c60d05c48438abf950d596d8c3a5a42d0eb6f84c21448280ae9ccac2e9bbdc0b461a983027d800ba476e8319c55a0dd699f03a728a90e2d4bc03a6ef2d0844297820f6b7907c4ea1027e6aa20a9f191c2b64df10b8d9e602cd36640be789ec2e3d5770c46f20c2f8f24a0c9981a4357ac210e2a226c36a6ed20e733438383ebd50edd56b839a6a510ebece841ef9ba00a69273c2bffa080b4af7842fb48480bcc74d031ce6920d49842c37ff2cc0db8a0f039b6f3b0e2445483b5b0fe073237f028575490aa17e602a64d220b3154d02df4afe0c1afda02fe08f90c957a1c35b77610e1638ac3756e6e0e7bb0f038d30f50ed689301a9805906a6016424c4c98097bf35427f94010a4633ac2b279f40ac30e402d42fde0b9ffc9430cb4d80c1493703298e360d19412836bafde0d7b626c38516080dd89c2c39b86510e3238743af21dc069f85d0276e6430a10c1f42acf33f0af156782e6dd370bd790ac32272160cc51ad03602d960dbf3d3c3873c0206134f4024ab124095d342827ca2290a2992e02b0fd940affa7582ea892c0be041e4322e2e00cc659cc35daf7b0dadafec37fd4d0058718b41f1143807eddb58222493e08b6b25c25022e40974f5b82832b3e0a3cbc702b6eb6d0b1310402ec653b0bed0f74321925c0cbd4e803300d1b0d6106b0363ed5a0dd30390380a03205809d201f7218404fae2241c9cf0c07501f601f7e8ec080bc64c22cd42d08dcdc24257662d098ccd3028ada690a5e71802beeee10b2926d42ef46520bf20fc031d05b20c9f711434ebc7a0d9d6d9436dcadc04f4669011baae606062b70186681306ad1ed81b11e7a075b06b41ded3580814e40020d29200835e8d0234a03d08f104802609a8009ac07c826c48f10a46fa8029aa0500b035d0c2c8688b0bb5d8c42f6873a0c7ccb30326c4d10d17c6e034a270e0d56f180359a9c20e0521203853a840e305be83b360490ee90a9c11a0c01093b2630251facf0a4fc2a829782ba0b4a06142d6786e0c529a58318ff340d80c6ec362cd570ea816483af2d930fad1cf83f0dd5510b4791c432fddd11b354b4470d67c12a49dfc4ab1fc612bc2f4c4ed2426
def a880h : ℕ → ℕ := entry 29 0x3f69465846ef4955638818ab545ac14fb6048a89bda151361a4a8bebc7139e098e9d7a09d4c1d239263005cd25e19f4939e96f4654d77a35a08a90a79c9485b2dd53efcd921f98f030ebf9638765b705374cf689bb106a0f34ddb479cf3744edba3828e25bf0900f6ce9807ba34a81a3aa58608782bfe30016217ac0a02bb70647798832b1f9c1cc38a00cc4728073bae1c337db1c1ce51f80cfa0a70743b70434ec1e81a975490ec56a806acb5b43b3e5c41ae22ec0ece32206c2d7c43b6e64a1a90ff20eb8db387614f2c35664761d8a3fa0ec6f79874a4e342b2344014c13b10dcebc786dc96a83ca8c041b7b6300f2dfdd06e193583cc7c581ba1c010f2e24286ed5eb43cc21e61bbc2f60f3316a06f9ed0436a1b7a1db7ecb0dacccc0778d6443c4b7a0172578b0ea6e9d87d26c143a565e21f25ec30e7dcb787b804e040d5b08223ac1a10422830832a67c2ee77ba17cefa20c0b0670756e2143e84cf21eca73810653cc07a87b104114ba61e632d91022ea887808f443f99c52210b3d5118107508435d5045e9b0c214781511971de8856c9a442b4e1e1ae27e010fa30b08f803f8461a01825045301161505092bc3e048b438a264ccc5120c6b1897d5284476edf6257a3f40db56f609092a804c3259e23959b212ca2f68927fb0c4d2e0ac241ff9812fd6b3095f86b04ea844c250f68f1365fed891ca5804c234281ecca7c0e2db9809cd3ba44b191862790aac13149668a0496944aac7342741cdd13190f10a05254c4af25f6273cfb413839c90a3129784d0a016283a06b12eeab609dd89084a2acdc267eb1e126d5a50c807200661ee7431afe3c1966cab8c66ec1865392c831bbf541953a210c8f6b98664ca92310ace913b60b58d7d2a7c6e3b0a635379201b2f0350d22df886b5dadc343e9a01a987c78cff153069e008a342f4781a821f18ca018205e902ba3b9237e1e686ab0ecbb5b878d55bc3a04c8a1da6bbe8e4655907454cf63818b391c9b6b38dcfcc6470b066e368fa411bbfa9a0de2fcd46caf75e37155841a0a2b70d31cf8464290de442515219f13c99095dbdc87a546c414cb52215d5f19042f16c8484bbe3f21242202faa28f798a707e398ac3c917251ec5f4d8ebe84407808518397a9051d215428e2f44606bdfd163655e331dfcc3b1028387c9bc30284edd0af26404d093630ed895a8d264c1cc3024a7a8e129bd64094f5ae047ed44e247305b116ad8e88db89204701b7c21df4b7912a312c8307f3442380bf1f9af648ffe6bc07b57e263e417e31ded1088f09c5287028e9e38567f71b89f6a0cdc31e452d0e641ef70360f984ed924808e50e88e6487ff92642fa947a1abacd103f302c82b01523ef84981fa88fe8f61323e7b689e83c017391e2af248e6a8a8873f8b8b37470121bca5f64d3661166a12b36327f866994a6f0c6d8c63e293b0d9
def a880j : ℕ → ℕ := entry 29 0x3bff7b9406a6d980c5b78e049ead50368462e145e8f50ef512a059529e8417f48a187232111ed1b106b0d7084d86bba1cf85bf14cd41707c74690585443c20f805b17582b288b639b4614e810244edb5192a777895fee3871104a62a1c23d22936239dffc1f40f7e8d2128da100d5111e852d3c382d0b1341519a250a02bb706de3dc03466cf81a851790d76e3e06cdcdf8376cbcc1bbe0950e43517871f37d8338f6881a6d9c80d0216886c51f68353e8ce1bd6e8d0d95d338726c97837b38d01cb72ec0e8dad0071180243b02e021ddaea50e78414864a7f30216d182114915e0b1e6448668794431d2dea1a307220cb8fe906b1b1383400f8e1b73ea70d43bfe87083074363edfc1cc7c440ddf38487675c0c3b53f581c626e30f34464078e8c8c3af5ba210a994f0c6f2d005d608ac3361610181e8720d43db4063645fc3f115b61d4624a10271de085279a0211f4d41082af707c893e85bb55242a906d018ef23f0b9311006706fcc2fb49bc1a91b7d0c4cbc106d4f460327dca41ebab040e30d0407d9ca8839e812220517e50ee4591084812d843c7fc00f8430b0bf816105828e2433eecd617e58b00d90929863cbf203d1aafa1c0cd530fc66a7073a482c4108ae21dbb9220735e1c85dada942a9b9f6189c7b90b3707806ab76d030849d21bcb6880c9be2187cbd060387592220206f70e83107883f486c3b785be0d5356706f2f02049b21842c8d0701407a360c10c528567ecd8328d91416adf740da6d77061cc61038bf080195a6260f61e2906db24c83f547ea1c3834610429a5073b066442af58c1d894c606a32fa85caa19428594ce19269b70af763f86d1c04c2f787601d7713e0ccc2b107eed7a0371b5f6212a80d0616f9185754170258b66a17b0c810a2fb398668e3602c1924a1bc7bf90be76b2877823e433383722010b3b0db5ef688557f20162b0a212ca83d07f31c98529ae1822f1e2e1662704097b3a3061413d8290e1541a452190b1a6728712a9642fd3db61e4d4390d6e9c0866453e040bcf5a1b3164810b92168705e4d816111be0fc48e104fe8bf8468bc381d56024136997d0811b18855cdeec238d84a17175090993d3a8644b080299848c1b145fc0b315ca073c47cc2feb6561eb44980ca8ba38827a4784322c381b8284c04f810682392ab81e65eaa0c3d561086c175036508ec251de820f02f8e0a31f2d046188ec20f2c8616424c808f868705ff8830294fa3413724d00cf708c05398e9c3792be21655aaf0ec5d8905f1f4583f03498194afd210845610699be40435016a1ae37520e10b7a871046d438f058a1f9ce0e0ef55d88235ecec2ea2da2129f44a0d06145853354943908ac016c6a2b0f90567063724d04437f681b2cef31282f9687647b404f32a021fa11fe1519494086cf6f8596cb5c23a43c3178bed8095e02844b2f0922789e42
def a880Z : ℕ → ℕ := entry 27 0x3e730e601bb1b409918c4133c0002a36be854ce7c0b94f00173e3b432b749065c7980de172c1bdb4cc3c07c60789d89101b77420628c8446530089437e12137b824456684b58c40972a8a137c8c22707f50578c380af526c23fd0ae7ce62e010232484d4adc0ab48fe1590e742baf42857e719000000019bb47830c95086eb91e0c891641c6833c3399d9073d3b00d476961dbc1cc2fae82861c2bb0d93892190b0243791e3866fb360e2db9c1a744783a225d06a38d20eb74f41d8222c36927e078c14b0f1a0b81a4352822e1e6045c3cc0b9a6641786ae033fe8e86026110d46e4218937cc3644f9864c99f0dd7b1019d10b4389be1069a9520e79ef41b2e7183673e88767c050df46e81e7fe843d874f8458d950b68848185c76c2f2408864adfe0c2ba6219ee30c39dd2187a32640ed1e8c1e8ab84229094044eaf1081f20014dafc02c69b605ab9780c13c46176df1831c710060ac7e0cd57fe18dbaf434af3886fcf750ece9ac1c90c183c6bf407597a40f89efe1e220683da814840c2c90ae209416ff4142f385e063bce10c557461a085d4378f3187512bf0e57f361e2a8c83b21e607c18860785c6a1515df82c73ba858a2240bb34b21805260329e3486418f60d2797c1c139783ae727073b2f00f23dc41db36f43e0b4d83799a006f33401337dc427a84c85392cc0abd7fe168e5a82d001085ea1150c26f7c1980ef4328361869c8c80db15901c9b3e4385fb6875be9c0e7961e1e2b4d83b5c3a87b3d1d06ec6d2149c1ec2a1686859808e0b7065c1844770318445068daf20d596181c3aff0397b7187606790659da8132a6b82727bb853304b0a9f92a1681ed82dfd738618caf0c6a2761a3a6bc356abc070989a0e4c8341d43b50171d1f840f3ff0849ecc11d8830246f7f04d5fcd09e2c461502ba82ace6b05ace0c0b93a721872b9031de26868bdb60d513aa1aa884837f17f87169650e738861d4a5a0170204041be710534b540ef49681e9425041d88008693301230adc250f1284e52c009fbb0a1542fd82b5b5c85bda1c0baabe4188acd031f31006825860d320281ba921c38ee10872b367052dee6094445419307883303a706faa400e261c81ec1bc83e91650872baa1127d782254fb049c78a0958d7213e1a9c2871578510d690abe4fc15c6e602e0cf685d17120c3dd1e18c77603437290696b900dafcd81b82ccc37c756870120c0ea7ebc1d70d803b547207bcb130f962ba0936b7826995604d9d770ac77de15acd7c2f346c85eed780ce1af819e7b7c38764307143c30f524521ecfa94418c8a883d3f4117670c231dffc4a036e8948cd7137d16a270aa644e56e60a4caf7
def a880R : ℕ → ℕ := entry 36 0xb77efcbd816c4514de25ae000fa25c634e2d278c7c23627a2e7abf29683bf17297a2f3032b4c87b2a2b5f43c212d46d9c102d5a759502f0d942612f28f88b530b8ab27230d91e303322d0b31e3242e5cb0339153a6733a6ac6e8349fc7d2a34b48d81e35826ab56358c72ed438a76d91838b0a4920484a9c1aa5e8dafda0189071f6625dc3af4027d43112927f8ad3d9283937128285838f670000000002b9ccdc512a7a5e1282d3641d5c2b0e7339b2dcb027372bab8c6352e3a4ce932c4c4414c2ed5fe1bd2a001f9022a84b29fc2cc8d10e72b08605382d4bb6a342b9fbff022dc0dee7a2c3667a012e5084d2e2c4bc1e072e99ac8c92ea8e529b2ce494c132f2fdbe752f32c292c2c0df805723fd7250e23fd7250e2971dee1c29b9d088a2bd5841fe2a2bbd7152c4b68ced2aa289ffc2cc5164fd2b29bad752d37255c92baefd0a72db61df202c2e330e42e3978cf32ccecfd212cd82a87b2ebf5f9642d6557cf02f6d004482fa0cc31023ef9a9bc2919860232a7352bdb29c3bc6d82b23e3c1b2a6ee117e2bc74ae942e354bff82f76b89592ec31df342f75487e823d3dadf023c5f288d22bec346e2750b3ccd288da5fb128faa450b2a45b3afc29a42224d2ae6d93012a48cd31f2b8f2e64f2ae02bed82c1ebe7832d6e29a5a2ebdf9f192deb31e922f34368322e92e011d2fddd53db2f24d710b2fad4a42222b0682cb28276925429428ca6729cca02272af0c95042ab692bab2bdd1244a2d4aa148e2e78e6d602e03d9ee22f2b68fca2eb46f4fe2fd3661de2173d5d26278764bbc28922a235288287e9a299dad39b2a27f4e522b41f5a512b0454ff92c17c7f812d878f6d22e9d8abe52e33dae8f2f41de3a12ecf40fc72fd308e13202ab64fa202ab64fa25c22ff2e2658c03452759bef4d27e49a66128de0a64928d13833b29d72f07b2a66d21d52b6be73b92b36a46d82c34afc452cf9361992df380d522d9e232812e9a7af702e389a4352f2bfdb552ecb1ed062fa9a9317201b2aa302715fa1d5277d8fe4c28b49bb0e292787eaa2a5ea9a122aca66d922c038c9142c69cb66c2da705dcf2e0ec66062ea87de461ec3356ca25b5202ee261b1d2412742ce1c127ad8acbe28d2eadc02942149dc2a791706d2ad9e400a2c0699bcf2c6beea482d9663b772df1bf2da2e78229321d5b0f6f422bd705472318e1b91246683e4624c61133d25e14c8b5264ac5bf42775a5b1127d26e8c128ff3b0062965f75e82a8672ff92af0a9de82bfd7e6912c5c689b22c6162ba52d72139f92dbffe5d92e2f63ea62e7d55aee1d49fa88122f2d7f341be03f171215a8657821b85b5f522f9b1a2d235a25b2a24bf0247925155abd6261be7630267a5c92527b1169dd2812fcae1293ad0b66298ea6def2a9b1967c2af98bbef2bddea9702c28fde492d321c45f2dd6ca4542e017042c1bce3b3931a4f96cb11ea22df981ed309232203bbd0fc207360daf21d133ac5221a5210f236df031e23b2862b323b53fd6324ffe8270253ef593a2665a843126b856c6d26c270b9b27e617c2d2829fc4b62948f2efb2980d257d2a8e19f582acef19332bed0853a2c21743152cf6b56812d132e8be2d612d1a62d7b7efa82e81a11792e9b68f7f2ec8188f92fc4aed072ff062bd91a3c78d1125d65f59a25f0355c027f6eb3c9281238d2629cae6f6229e7d7d422ba39174e2bc1e669d2da7215f02db8819c42f890982d2fa9f3e513122fa54e31456c9e132b2e27c232d5ef2e03429f553e34412ad60358325c05358e43f6335a46008636fd8fa34
def catalog880 : Catalog :=
  ⟨286,fun i =>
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
