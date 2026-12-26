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
def a880c : ℕ → ℕ := entry 3 0x892492492492492492492489240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def a880G : ℕ → ℕ := entry 34 0x31c9db59cc7276d6731c9db59cc7276d6731c9db59cc7276d6731c9db59cc7276d6731c9db59cc7276d6731c9db59cc7276d6731c9db59cc7276d6731c9db59cc7276d6731c9db59cc7276d6731c9db59cc7276d6731c9db59cc7276d6731c9db59cc7276d6731c9db59cc7276d6731c9db59cc7276d6731c9db59cc7276d673a05ec07ce817b01f3a05ec07ce817b01f9cd6b42f65a07df8096208099e56fc254e95bf0953a56fc254e95bf0953a56fc254e955d920da53f06b1d8de46febe3791bfaf8d82f8a5e360be2978d82f8a5e360be29785a85f3de16a17cf785a85f3de151b9fdf8546e7f7e151b9fdf8546e7f7e151b9fdf8483f96b9f5b13a407d6c4e901f5b13a407d6c4e901f5b13a407d6c4e901f5b13a407d6c4e901f5b13a407d6c4e901f5b13a407d6c4e901f5b13a407d6c4e901f5b13a407d6c4e901f5b13a407d6c4e901f42b5d277d0ad749df42b5d277d0ad749df42b5d277d0ad749df42b5d277d0ad749df42b5d277d0ad749df42b5d277d0ad749df42b5d2774cec69bdd33b1a6f74cec69bdd33b1a6f74cec69bdd33b1a6f74cec69bdd33b1a6f74cec69bdd33b1a6f74cec69bdd33b1a6f74cec69bdd33b1a6f74cec69bdd1b53d57746d4f55dd1b53d57746d4f55dd1b53d57746d4f55dd1b53d57746d4f55dd1b53d576c313ea7db0c4fa9f6c313ea7db0c4fa9f6c313ea7db0c4fa9f6c313ea7db0c4fa9f6c313ea7db0c4fa9f6c313ea7db0c4fa9f63f52df9d8fd4b7e763f52df9d8fd4b7e763f52df9d8fd4b7e763f52df9d8fd4b7e763f52df9d8fd4b7e763f52df9d8fd4b7e763f52df9d8fd4b7e76393b6b398e4edace5b57a605d6d5e98175b57a605d6d5e9817537d0c9dd4c6e555f531b9557d4c6e555f531b9557d4c6e555f531b9557d4c6e555f531b9557d4ae8784652ba1e1192d03efc04b40fbf012b7e12a74adf84a9d2b7e12a74adf84a9d2b7e12a74adf84a9d2b7e12a74adf84a9d2b7e12a74adf84a9d2b7e12a74adf84a9d2b7e12a74adf84a9d2b7e12a74adf84a9d2b7e12a74adf84a9d29f8358e4a7e0d63929f8358e4a7e0d6390a8dcfef42a373fbd0a8dcfef42a373fbd0a8dcfef42a373fbd0a8dcfef42a373fbd0a8dcfef42a373fbd0a8dcfef42a373fbd0a8dcfef42a373fbd0a8dcfef42a373fbd0a8dcfef42a373fbd0a8dcfef42a373fbd0a8dcfef4241fcb5d0907f2d74241fcb5d0907f2d74241fcb5d0907f2d74241fcb5d0907f2d74241fcb5d0907f2d74241fcb5d0907f2d74241fcb5d0907f2d74241fcb5d0907f2d74241fcb5d0907f2d74241fcb5d0907f2d74241fcb5d0907f2d7
def a880H : ℕ → ℕ := entry 35 0xd04e5f7d16ddab8c59b4c35ba336986b745acfefb1eb59fdf63d42107d6528420faca475d2d4368eba5a86cfd6c65c09fad8cb81387de3dfc70fbc7bf8cb1632489962c64912d9fa465c5b3f48cb8a430ad6b148615ad6250b217144a1642e2886721aa410ce435481ec05b0223d80b604478b7af838f16f5f071875949321fc2233d5a38846682e6f79eeb5cdef3dd61e27d44689f2070b49319768ca28644bcd4552b55024aa56aa0495019daff2a033b5fe52e1987d0a9f532be9532776f12ae8c0acc5387c4d40ab418b6c9568316d929ab84986510d4cab8b1215d25954884f2b2a9109e5662abc3488b9e6d7f5973cdafeb2c2ff977e5182bd5f4d24f03259b676ffe034852376866c08a67cc45a22b9988b445732ff1aa6ba5c74ba0f0b8e9741e168abf6262bf0a08205472a63bca69b8ff214d371fe427ef969884fdf2d31098e124d1931c249a325136af1a6e91e297ccad5e103995abc20732b57840e5e8dbaf18bd1b75e317a36ebc62c6ab1d1e58d563a3ca1a69fa11434d3f422744c9a584c3fd6c5cfbcd395e9c5443f4538a887e8a67053f788ce0a7ef117c0cae962f8195d2c5825f6150b04bec2a149b67b1d2936cf63a4eff03ff09dfe07fe132d51de6265aa3bcc836e385a106dc70b41d6cf34e43ad9e69c86a431e9dcd4863d3b98470b21f308e1643e5a3ef6f79133800b722670016e44ce002dc7997d8b54f32fb16a9e65f62d5368125eb86d024bd70c56cf6fd18ad9edfa2d5a33d5a5ab467ab5066876fe20cd0edfc3ebdf218c733013d8ce66027b19ba726b37334d437d6669a86facc657d8651713ada882e275b5105c4eb6a20ad2cbea895a597d513a121b3c4742436788f4a3fcf41e947f9e838031710c70062e2192169538a2069292fa40d2525f47633f6230ec67ec461d8cfd88c35f412e546be825ca8c58267691bc9813bf37930277e836faf5844d8ab87526d14bcbb45a083c428b410788516820f109f61a719e3ec34e33c7215edcc4e42bdb989c857b73133e50eb9c67ca1d738bd4656bb17a8cad762b508bc544fc3e1fa09f87c3f41282e2ab12505c5562b1f5d0c24d60ff9319ac1ff26320ec5d9b2be0cabb4d52ea16072a5d42c0e4b93936be972726d7d0e45fe62a1c8bfcc53cb44a084796894108f2d128211b7df95d536fbf2baa63ac151c8c7582a3918eb054722d429183652830f338a5061e6712e97668c25d2ecd18227698409abc457162f76fc0465eedf808ca9444f60552889ec0a5bd9acd24b7b359a486f2438e50de4871c9e4df61b63c9bec36c6dc729d20db8e53a418ded65e631bdacbcc5a5467638b4a8cec7149494e421648d67b2248f9923046d575c0889177276
def a880J : ℕ → ℕ := entry 36 0x63f8b133063f8b13308386f939063f8b13308386f939063f8b13308386f939063f8b13308386f939063f8b13308386f939063f8b13308386f939063f8b13308386f939063f8b13308386f939063f8b13308386f939063f8b13308386f939063f8b13308386f939063f8b13308386f939063f8b13308386f939063f8b133063f8b133063f8b13307470d28f093ff1a9507470d28f07470d28f13a1262de12d68ea4012ca5fbb314b71552d12be30d2714b71552d12be30d2714b71552d14aae66a1eb98022b211c2dda5711c2dda5713af933d111b6aebcb13af933d113af933d110bb5b8fbe9ad8ab9f12b44010210af2ca6f12a81127510af2ca6f12a81127512a8112751096ced5711acbdfa61032129a10fb3d97a011acbdfa61032129a10fb3d97a011acbdfa61032129a10fb3d97a011acbdfa60fb3d97a011acbdfa61032129a111acbdfa60fb3d97a011acbdfa60fb3d97a011acbdfa60fa7aa91311a08f1191025e3b150fa7aa91311a08f1191025e3b150fa7aa91311a08f1190fa7aa91311a08f1190fa7aa91311a08f11911a08f1190ea0287b710990cfbe0ea0287b710990cfbe0ea0287b710990cfbe0ea0287b710990cfbe0ea0287b710990cfbe0ea0287b710990cfbe0ea0287b710990cfbe0ea0287b7108cde1310e93f992b108cde1310e93f992b108cde1310e93f992b108cde1310e93f992b108cde1310f855bfd50e0ab09d10d8c777cf0f855bfd50e0ab09d10d8c777cf0f855bfd50d8c777cf0f855bfd50d8c777cf0f855bfd50d8c777cf0e7dd9e790d032e8750c84f56730e7dd9e790d032e8750c84f56730e7dd9e790d032e8750c84f56730e7dd9e790d032e8750c84f56730e7dd9e790c84f56730e71aafed0c78c67e70d6a28e910b714468b0d6a28e910b714468b0a75f13bb0c62a6d350a69c252f0c62a6d350ae7fb7310a69c252f0c62a6d350a69c252f0c62a6d350c5677ea90a5d936a3096e6f260096e6f2600962403d30b5b24bd909e0795d50962403d30b5b24bd90962403d30b5b24bd909e0795d50962403d30b5b24bd90962403d30b5b24bd90962403d30b5b24bd90b5b24bd90962403d30b5b24bd90962403d30956115470b4ef5d4d095611547095611547085abe2770a53a2a7e085abe2770a53a2a7e085abe2770a53a2a7e085abe2770a53a2a7e08d8f7479085abe2770a53a2a7e085abe2770a53a2a7e08d8f7479085abe277085abe2770a53a2a7e085abe2770a53a2a7e085abe277085abe277084e8f3eb0a4773bf1084e8f3eb0a4773bf1084e8f3eb0a4773bf1084e8f3eb0a4773bf1084e8f3eb0a4773bf1084e8f3eb0a4773bf1084e8f3eb0a4773bf1084e8f3eb0a4773bf1084e8f3eb0a4773bf1084e8f3eb084e8f3eb084e8f3eb084e8f3eb
def a880g : ℕ → ℕ := entry 30 0xdbece3900cf3fec08e00c9823b05e20bfb5008303118c0d3b7eb03535d760e7f785c3a4ac470fd8f9683fb630d114326c8456245812b5dc1c4b30c1813f88a54503bcec152f64585516124163833c0592b42d1704b4745c50f821793a1685e6ae421a8a46886a41e2621aa3e70dbed02203c61bd431859c20c78c2e0321d4c60a336d8827280e809c3acc826f557c0c98b19436bb2e30ee6dda83aaa9bc0e065cfc33e0214093a90a43be7ed00c1e1de03457ae40e1fbb1c3d237d908b174802e8f29a0c7a98fc22ac76a08ab1da82d0abc00bc80f0c38530c9089e6ff42754f800a48db6c29e7a3909da91cc2b2afa10af7082c29607050b5002e82dd334c0b85aee82ff2b890d534f3039ffb710e63e98c3abb9150ebab98c3f808d010398fb820880600a889bb82c48a880b1e65482fe0aa10c8d31ec32368ca0d5131fc3752f790fdde8ec427ce9510f7c03c44bb9df0798e55c1e63957098bf31029478f70acf42e42e59fa80c21660432b4bf30d4c2d9436f5ff20e69ad5c3cf91450ff3c7b041b2903113a3ad428c83200a9a74e42f363ee0c40b5b435f5c420ddfd65c3c7d9520fb61844441b61509dd5084294da9d0a5414c82d8e88f0bebf7c02ffe4740d02d1f836941a70e8858f43d0bbcb1019d3944360fa609efab3c28ec93b0aeabaa82d6e7960bad3d0831f11490cf45ff035596270e38086c3a076580eec18dc407fe54107962f043e53770fd1017040847870e6160d03aa316310bd40a04436ed6056e1df437649e70e37fb103be88200f5612483d6eb2410073790417f947114c5e683f182bf0fc936081ebfee5116df534137aabe0c9cad8832901a00cb461c43685c970df4d5e03c087470f2c89b83ce20fc100bfcbc410f05b110a4bd04571c5211e833e44b66a941333aa004dbac4513cc1f0c13615070f88dc0c3e2e25b14efb72411563b50a2edc2c29218560b5502c82d71db50c8a413432d72d60d88df2837141e00dc6f7cc3a55e8c0ecf4b643d890e30f9f05bc3ea9a24107701f04565fa61198106047b50cd12280b3055bea20044f37f832f9fd50cd0222438507220e27c9c83dba72f0f84606843844bf10f8f700499a837127f68fc4fdf42a14114f245567a1515734e245ad07d116cda9385ffbb83180f18c86727ca019cbabb06753785
def a880h : ℕ → ℕ := entry 29 0xe60832e12233b052544a8a93694bf576aa01abf32fe55662140ac1976b531f3aea9c6b7a942a7fa8a2256d44e587d2a75cd80931471f29959b8d493377a24c2cea9177402e8c4befd4220786212bee94f8a125c7ca47c73a3f6559d2875750165c6480d0ee4422754ca3121ccc6d2588e9e872a04fd921f8682e650296619213e038c0a82288858a1a5439508b61eb5eb810b92d4081e1df03fd56581d85d670b29d2608d105103aa89c81fac15b10a2cd508c121602e152ae1da7e570fe5971866ae950305d5b81f69d650f9fd83089ca1d436b6e5c225ffe51139f71089523843db483421ca40810c40b687a00fb042b66c020f1af210257ee0812278c46cddc426859861253f848959bbc047d0b3426b3a35132f4690731087c44590aa23eaca512093c5090d0a104bedd9025f843012ebf9409d370f0520c71e2afa0db15508088a7a669441826641d7b12a1285d01091a0f044c450e225b3e3113bbea28990f63c50478ce26c8d5c14576bb0a4f1328564ea162b24d2516a06ee0b8265a85fc21382fbaa3e18c623b8c4fef38654deae32744c61a358a88d32aaf8645f7d834889851a45fd70cccc4306b2fe5035f010f1a37ebb0dbf63e86a130a637b27971aff3100e1f3c4c685675835b780f1b68d6c8d16a35c6ba58d63743c781a9851a8db0b96070db3c035967091b8f73d0ee40a24722a2703ad04e524e519b12cffd189a0f10a4e85f4c290f0a714ea38d04b4b4585668ebd2c5c4e7954d3980ae7ff7a575fdba299f3509542be20a470e3c54c55f32a6b32f8d6d395447d67ae28654042ee9d2317829378bd07f9a5b686c82ecbd1116de4e18b8f79505cc4cad2c7d06f968bd1e8ac4e7e857c691c296ff9d1414f6c0a3a6be84cdeb41272824f0b931c24b28fd7459574ea25034e20c5c66bccf288f66897dd5336873a99c521cccb70cd86719944315148a19163e28c8ce330604446830e0f5d97028560baeb2fe5db9b702cbb1f7957b785cae478ce5166e112938e568b1609d86f49f989212417496e32c23f75269214cb788ca483046b56eaa260ad49148aada86a841943aecde21156b4109fd442803adb24069b1b9ef3b5a4f8b43707740ff0205df978e3af1b86e4f0083572733
def a880j : ℕ → ℕ := entry 29 0xdccbe8e01a0242c2ee43b411ea4790fd37d3860c3ef045e99ea1ab5e67132654b0750bc2453bac5c1ffb66416cd14188b5143862daeda25be8091a60f2a0a11a5746fee2802ab62d71d5950f0b30b5e8799dbe02e574ad1f243860bd954648c392283556d1821cc61f9b9980f00f259201f940670c839d106491cfc28dad8c139a98909c6f570563a9f83273c341e48f490eebe3e081d99fc3e1974d4820f4e093dd94877fa7c035f13f41a352d80fb7e8508814bf022d2f4b459a9050df86c98457332826d46ea168de610d3193607e26bfc2286e28162bb9d0a9fcc8053f10402c6f79a164bf330afb72205d4b3102ebe92416f2d390cfd6248600c0b83c173aa1df501c103921b075a66bc426c0181fcd0e8124a9990412a5142f847b816e013d0b22e2986bfd18033de7e819256980f04bef86ed29c84793664214be0f1322b2c09b072ec1e70b821145c6b099013705dd9a602b4fbc01a5868f0c26a448734818c3547b401f3d2260e6fe8308a9faf83feab3825575ee1141ad205cc16b42a7c3821ad84ef0c4605f07aba58837976a8226530e0fbce8789ae76d82d48c1c15713750a58e6a86891208318332e180a5660eeea1b06d5b25442b6b2a1e941cc127a6f088700d782e18c76154f5590af03e4869627bc30a462419052730f0664b86f1e8ac38fcdc021a6c890f8a61808140f304c6d9d62203c16125a9630814a5dc4394e5c1d61bfc13aab64088b944015c59a821053890e409e688ed90944066e9c1eca024131bf1d0834ebe0527e63e25a3a130fd2d8683da91f845e69b409c3e740f4d8e806ab83d832f3cbc2113ed80dfe3f2091af038400da9c1e858ef13787a488275c9452b42fc22d04c915ba4cb8b6fa4044d027322f2835713d978a026dce644b76d601f2c25514fde7d822c6bbc327f30c14a05790e0c76f05b289383e2f5f2197ed9410c77fb07500ed43745a022428fe40eda83e0989302c425e4621f6c8e210837b78ac11f6c469593a2c72e001235ccd0abff324114a0281fa23520cd9e5a08bc8a9c38ca4ca264e4100f903368a797464441797a2dacc64128d8170c6426b0508267634ff8961583a698e16ba885b7c2643b900c918216e18ceecca0677d4f033d11a5
def a880Z : ℕ → ℕ := entry 28 0x9d3456d025093306581450660b0108908a5089caa2097568c09824040a5cfd40a6abab0b53f560b62aa20c56d880c662780d5fd4c0d6fcad0e467c60e568180f24af60f348040fe1f940fef4741074276107f42a10da51810df63512f89aa12fd0861810644274d1b202b295108d983d08ea36408f49f3000000006ff51d06fac9c06f641c090109a09c7d3a0aa6e5c0a7bdb30a066bd09452fc0698c7e0ab48fc08a96b2095a8cf0a188de0aecf410636c600851fa908eb86506323e006323e0080c90e086be750a10b6b06292df07075870759fce077d0d1070b27407b6d5107d67d50764e3f081617c0830640083c753089184909866e90a5d5130a494a70a7ee300a875850b591440b98fff05d03c207878ec07e9e2507f2a08088e4a808f8d1708f92260984ebb09e2f390b577c90be1ac00c20f2e0c485f7056e3a4056e3a406d2f48076071d07ba0fa084879808abc3b090fafa098155a09d25650a4d6960ae55fe0b671ea0bbd8300c5077f0749af3079450e086fd6408c225609a48c609eae1f0acf4e30b3b06c0c2bbd0070d1d90761891076202d08241e708859250893955094ce5d09c0d7f0a6355c0ae8b570b8250c0c0a6d8071a3c407502f907cdb20081e63c0858bb708ecb85094292609889a40a29ece0a5eb0a0aaaa300b86b5b0bc69f60c220f20b4e4330b8786f0a477ab0a7a8310bf72230c30a9303e1aac09e61b10a29e360ab4aa60af66360afa6490b750360bb466a0c5d6f30b466d20b48b0e057ebaf0c7571b037b20e0903e2b09092330914d4509be49009f9e460aba5fe0ad8b320ae142e0b786c50ba04960c2e3480c68ec90cccd360d796ce0db9c1d0de3f350e26bc2037698d0b1ab120b1c9b10ef72b303191f0074767b0759a5a0819aa9081efe808f6b760915d6c09acb8009d7b8509d91b10a6cb860a960c60aff1a70b2a88b0b32ac40bc4ec10c66d120c938ac0cd07150cfa75c0f529f9031496f091c0f50928aa90a103fa0a1e5040b07ee20b177cc0c10bd40c21d110d273220d38e900e45f7b0e5830e0f431360f553af103a8d8104ccee1127045113292b126f20512705bb1276eea
def a880R : ℕ → ℕ := entry 36 0xcc5442bf81a4cd01872b5077cd22b6d6dd3f323848c4d325b3c6f134bc194cd34df45b74372848e90374c2f38e399f8e67239c44041a3c180f4e13c3c9a92a3e842eea43ea8b9e2f408bf2a9a40af67d134270bfe0b4292b2e1744027168a441e4e8bf4532068a84548dd60b4602f2205460d3ec3d4a2ef08024a3765b94534ea5b9969b2155f01c5fb99e433092d41233387b8e33355e2b6d0000000002d75b45f02d672dc332d58a28103378dd3de359c31c6837e84689e3778ccc263643dafdd3437266d02c2840734380b7975d327fe56e53472387b83674078ec389bc9f452adfab2f3318253d72333c31be72ad03aa572ad03aa5730b530c8a31ce0ee67365f3891d2ab147efb2d8f62acb2e94780e92f0174c302d9b8c90f2fb2d7e0f3012e5fb72eb677f5030d18dd2b311f8043331431976d323b1b22134eab3fda37292481e36f4a61203780adce63796a537a39ac581c03a4b00f67297c91e232f21e9e8c304d5c52830679ee9f3231ca03c3361b7f6833629c14b34e6928f235e51c98839a85e4b33afd4013d3b96a9a273bf56d15c281d3c20c281d3c20c2ce6ab6b02ea89dd912fbcad1a33166720463286a0ab533a20213534dcc3e5335b87f45936ff779ef38887b51839cf593303aa4d67533c08cf2ef2e616febb2f49348d831d981d0532c6aa4a0353cbecab35fa5b22438501afe039611fd713bb0a8beb2da1cfcee2eac045142ead7fc0730fb30cb0321893de1324110dc8344c80b1935895b30a3738e06ed3890faa0b3a12e717f3b603fb0a2dcb98dc22e75d09f82ff84b28130ea33674319619d58333f92b03342fe6d0b34f0a23d636a20405d372cbbc8f37f1eac093a1dc9a943abb2a6be3b99571073991514943a1fcfc1136efe3de437754dafb3b317797e3bbc8117421fa3cf1a35ed909be36a1eaeac380bbdf5238b3c94bb38bdf5a0039f1e688c3a8e798183c27cc91d397db489739836040b2859431143c610303c2031b50fd3380dfb2f338fa1a0733b06c2f2358272a49362277768381a6bda0386821bed387dfde2e39fa5e22d3a5cfa56b3bb6989cb3c4334b6b3d2f5e35c3ebebcfba3f50ed9613fb00e2d840456ec2e201cedc84390fbcc3d3914915c7420ea49eb1e639162e2e5a48d352e93678d230dc2cf8630ebfe992335bcb0d633b33ffa83552e9de735c6f7e5c35cab0f2b375160e4b37bcbef7a38c9ea8153937ac020394c24d5b3ab7004773c3e2ef713ca86ac4c3d37d90103d9a0030b42d328a721e4d83dcb33c4a89fd33e7dd062365dfc51e36834b2a338e04b2723907a52ed3b6f84dfb3b98c16b83e01cc61d3e2ab3a47408acca2b40b32165042b1eb8da42d8b9b0444bb1160b44e0dc898469e18eda46b559da74926596c34928bcf2449357ad01
def catalog880 : Catalog :=
  ⟨224,fun i =>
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
