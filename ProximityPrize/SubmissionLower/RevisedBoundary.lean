import ProximityPrize.SubmissionLower.UniformQuinticBooks
import ProximityPrize.SubmissionLower.QuinticSmall
import ProximityPrize.SubmissionLower.WideBooks
import ProximityPrize.SubmissionLower.QuinticContact
import ProximityPrize.SubmissionLower.QuinticBooks3
import ProximityPrize.SubmissionLower.QuinticBase
import ProximityPrize.SubmissionLower.QuinticFlight
import ProximityPrize.SubmissionLower.LiftGate
import ProximityPrize.SubmissionLower.Iris7112
import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.TwoPane7112
import ProximityPrize.SubmissionLower.JointSources
import ProximityPrize.SubmissionLower.JointAlign

section PackJointPrices7114
set_option linter.all false
set_option Elab.async false
namespace Iris71.Geo.Radial.Quintic.Catalog
theorem schedule : Schedule :=
  ⟨⟨col0_3,col1_3,col2_3,col3_3⟩,
   ⟨col0_4,col1_4,col2_4,col3_4⟩⟩
end Iris71.Geo.Radial.Quintic.Catalog

section
set_option maxHeartbeats 4500000
set_option maxRecDepth 16000
noncomputable section
namespace Iris71.Geo.Radial.Quintic
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Catalog Atlas71.Physical.Mixed
open scoped Classical
variable {g : Decoders} {s : K} {U₀ : Finset K} {h : ℕ}
variable {r : I → K} {B₀ V : Polynomial K} {f : Decoders} {a : ℕ}


theorem joint_prices (hl : 1209 ≤ h) (hu : h ≤ 5526)
    (ch : Chord r g U₀ B₀ V f a s) (agree : ∀ z ∈ U₀, 178305 ≤ (marks r (g z)).card)
    (he : (a+1004 ≤ B₀.natDegree ∧ 1004 ≤ B₀.natDegree+a) ∧ h ≤ B₀.natDegree+a ∧ B₀.natDegree ≤ a+h) :
    ∃ m ≤ h, Tight5 g s U₀ h m ∧
      (h ≤ 1208 → 0 ≤ m → Sextic.Catalog.Price6 g s U₀ h m) ∧
      ∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47275+h ≤ τ+2*m → HasMixedLift g s U₀ h τ C := by
  obtain ⟨m,hm,h5,lift⟩ := schedule.refined hl hu ch agree he
  have off : tightBand h m = priorBand h m := by
    unfold tightBand priorBand
    rw [decide_eq_false (show ¬ (h ≤ 1208 ∧ 0 ≤ m) by omega),
        decide_eq_false (show ¬ (h ≤ 1208 ∧ 883 ≤ m) by omega)]
  refine ⟨m,hm,?_,fun ht _ => False.elim (by omega),lift⟩
  unfold Tight5
  rw [off]
  exact h5

/-- Price every light quintic in one chord, with the same motion index and price schedule. -/
theorem quintic_prices (hl : 1209 ≤ h) (hu : h ≤ 5526)
    (ch : Chord r g U₀ B₀ V f a s) (agree : ∀ z ∈ U₀, 178305 ≤ (marks r (g z)).card)
    (he : (a+1004 ≤ B₀.natDegree ∧ 1004 ≤ B₀.natDegree+a) ∧ h ≤ B₀.natDegree+a ∧ B₀.natDegree ≤ a+h) :
    ∃ m ≤ h, Price5 g s U₀ h m ∧
      ∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47275+h ≤ τ+2*m → HasMixedLift g s U₀ h τ C := by
  obtain ⟨m,hm,h5,_,lift⟩ := joint_prices hl hu ch agree he
  exact ⟨m,hm,h5.relax,lift⟩
end Iris71.Geo.Radial.Quintic
end
end
end PackJointPrices7114

section PackQuinticScene
set_option linter.all false
set_option Elab.async false
section
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
local instance crossInf1Other : Infinite (Generic 1) := Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
local instance crossInf2Other : Infinite (Generic 2) := Infinite.of_injective _ (algebraMap Ω (Generic 2)).injective
variable {U V : System} {c f : R} {r : ℚ} {d e : ℕ → ℕ}

theorem transverse_widthOther (hc : c ≠ 0) (hpr : Primitive V)
    (hf : f ∈ V) (ht : Attains slots V f)
    (q : LayerData threeSlots (rest orderBoth limits)
      (liftSystem (Generic 2) (generic slots Ω) (multiple c V)) 3 r d)
    (p : LayerData fourSlots (rest orderT limits)
      (liftSystem (Generic 1) (generic slotsT Ω) (multiple c V)) 4 r e) :
    4*ratio e 1 - 3*ratio d 1 = ((wt (seedF slots 0) f : ℚ)+1)/3612000 := by
  obtain ⟨a,ha,ha',haj,hai,_⟩ := LayerData.first_width (n:=1) alignBoth hc hpr hf ht q
  obtain ⟨b,hb,hb',hbj,hbi,hbs⟩ := LayerData.first_width (n:=2) alignT hc hpr hf ht p
  have ht₃ := unit3 (E:=threeSlots) (rest orderBoth limits) ha
  have ht₄ := unit4 (E:=fourSlots) (rest orderT limits) hb
  have hd : d 0 = spaceMass 3 (rest orderBoth limits) := q.volume
  have he : e 0 = spaceMass 4 (rest orderT limits) := p.volume
  have hi : orderT (.inl 0) = 0 := rfl
  have hl : rest orderT limits 0 = 3611999 := rfl
  rw [ha',haj,hai,← hd] at ht₃
  rw [hb',hbj,hbi,hbs 0,hi,hl,← he] at ht₄
  unfold Atlas71.Multi.normalized at ht₃ ht₄
  unfold ratio
  push_cast at ht₄
  rw [mul_div_right_comm] at ht₃ ht₄
  linarith only [ht₃,ht₄]
end Iris71.Geo
end

noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
local instance crossInf3Other : Infinite (Generic 2) := Infinite.of_injective _ (algebraMap Ω (Generic 2)).injective
variable {U V : System} {c f : R} {r : ℚ} {d e : ℕ → ℕ}

theorem transverse_countOther (hc : c ≠ 0) [Module.Finite Ω V]
    (hf : f ∈ V) (ht : Attains slots V f)
    (hv : V ≤ boxSpace slots Ω 88021 28892 limits) :
    finrank Ω (multiple c V) ≤ 277200*(wt (seedF slots 0) f+1) *
      finrank (Generic 2) (liftSystem (Generic 2) (generic slots Ω) (multiple c V)) := by
  have h := alignBoth.rank MonomialOrder.lex ht.2
  rw [rank_multiple_eq hc,lift_multiple,
    rank_multiple_eq ((map_ne_zero_iff _ (generic_injective slots Ω)).mpr hc)]
  refine h.trans (Nat.mul_le_mul_right _ ?_)
  rw [Fin.prod_univ_two]
  change (wt (seedF slots 0) f+1)*(wt (seedF slots 1) f+1) ≤ _
  have hs : wt (seedF slots 1) f ≤ 277199 := ((box_mem slots).mp (hv hf)).2.2 1
  rw [mul_comm (wt (seedF slots 0) f+1)]
  exact Nat.mul_le_mul_right _ (Nat.succ_le_succ hs)

theorem transverse_rankOther
    (hv : U ≤ boxSpace slots Ω 88021 28892 limits)
    (hr : r ≤ 6 * (finrank Ω U:ℚ) / (92151602049024 * ∏ u, ((limits u:ℚ)+1)))
    (q : LayerData threeSlots (rest orderBoth limits)
      (liftSystem (Generic 2) (generic slots Ω) U) 3 r d)
    (p : LayerData fourSlots (rest orderT limits)
      (liftSystem (Generic 1) (generic slotsT Ω) U) 4 r e) :
    r ≤ min 1 (4*p.four.r₁-3*q.three.r₁)*q.three.r₃ := by
  have hn : U ≠ ⊥ := by
    intro hz
    have hh : liftSystem (Generic 2) (generic slots Ω) U = ⊥ := by simp [liftSystem,hz]
    apply q.pos
    rw [hh]
    exact bot_unique (enlarge_le (by intro f hf _ _;rw [Submodule.mem_bot] at hf;simp [hf]))
  obtain ⟨c,hc,hdiv,hpr⟩ := split_content hn
  let V := discount U c
  have hV : V ≤ boxSpace slots Ω 88021 28892 limits :=
    fun _ h => divide_box slots hc (hv h)
  have := (box_good slots Ω 88021 28892 limits).2
  have : Module.Finite Ω V := Submodule.finiteDimensional_of_le hV
  obtain ⟨⟨f,hf⟩,ht⟩ := (general_attain slots (show V ≠ ⊥ from discount_ne hn hdiv)).choose
  have he : multiple c V = U := multiple_discount U hdiv
  have hw := transverse_widthOther (d:=d) (e:=e) (r:=r) hc hpr hf ht
    (by rw [he];exact q) (by rw [he];exact p)
  have hc' := transverse_countOther hc hf ht hV
  rw [he] at hc'
  have hm := q.full_rank MonomialOrder.lex (alignBoth.box_le hv)
  have ht' : wt (seedF slots 0) f ≤ 3611999 := ((box_mem slots).mp (hV hf)).2.2 0
  have hl : ((wt (seedF slots 0) f:ℚ)+1)/3612000 ≤ 1 := by
    have : (wt (seedF slots 0) f:ℚ) ≤ 3611999 := by exact_mod_cast ht'
    linarith
  change r ≤ min 1 (4*ratio e 1 - 3*ratio d 1)*ratio d 3
  rw [hw,min_eq_right hl]
  refine hr.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hm (by positivity)))
  have hh := Nat.cast_le (α:=ℚ) |>.mpr hc'
  norm_num [Fin.prod_univ_two,limits] at hh ⊢
  linarith only [hh]
end Iris71.Geo
end

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
open Iris71.Dual (val)
open Iris71.Certificate (Parameters)
variable {G C : ℕ} {N : Net Ω (Fin 5)} {E : ℚ}
variable {p : Parameters} {tab : Layers (val p.mass)}
local notation "unitC" => Atlas71.Physical.factor

theorem Survey.crossOther (ss : Survey N G C E p tab) {i t j : ℕ} {d f : ℕ → ℕ}
    (hi : i < tab.n) (ht : (t:ℚ)/unitC C = tab.level i)
    (hj : (j:ℚ)/unitC C = tab.level i)
    (q : LayerData threeSlots (rest orderBoth limits)
      (liftSystem (Generic 2) (generic slots Ω) (N.V t)) 3 (tab.R i) d)
    (u : LayerData fourSlots (rest orderT limits)
      (liftSystem (Generic 1) (generic slotsT Ω) (N.V j)) 4 (tab.R i) f) :
    tab.R i ≤ min 1 (4*u.four.r₁-3*q.three.r₁)*q.three.r₃ := by
  obtain ⟨k,hk,hr⟩ := ss.raw i hi
  have hu (a b : ℕ) (he : (a:ℚ)/unitC C = b/unitC C) : a = b := by
    have h := congrArg (fun x : ℚ => x*unitC C) he
    simp only [div_mul_cancel₀ _ ss.scale.fac.ne'] at h
    exact_mod_cast h
  have h₁ := hu j t (hj.trans ht.symm)
  have h₂ := hu k t (hk.trans ht.symm)
  subst j k
  exact transverse_rankOther (ss.box t) hr q u

theorem Survey.synchronizedOther (ss : Survey N G C E p tab) {i : ℕ}
    (hi : i < tab.n) (hr : 0 < tab.R i) :
    ∃ (t : ℕ) (d f : ℕ → ℕ), t ≤ N.T ∧ (t:ℚ)/unitC C = tab.level i ∧
      ∃ (q : LayerData threeSlots (rest orderBoth limits)
        (liftSystem (Generic 2) (generic slots Ω) (N.V t)) 3 (tab.R i) d)
        (u : LayerData fourSlots (rest orderT limits)
        (liftSystem (Generic 1) (generic slotsT Ω) (N.V t)) 4 (tab.R i) f),
        tab.R i ≤ min 1 (4*u.four.r₁-3*q.three.r₁)*q.three.r₃ := by
  obtain ⟨t,d,ht,he,q⟩ := ss.base.layer i hi hr
  obtain ⟨j,f,_,hj,u⟩ := ss.right.layer i hi hr
  have hh : j = t := by
    have h := congrArg (fun x : ℚ => x*unitC C) (hj.trans he.symm)
    simp only [div_mul_cancel₀ _ ss.scale.fac.ne'] at h
    exact_mod_cast h
  subst j
  exact ⟨t,d,f,ht,he,q,u,ss.crossOther hi he he q u⟩
end Iris71.Geo
end

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
local instance revInf1Other : Infinite (Generic 1) := Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
variable {U V : System} {c f : R} {r : ℚ} {d e : ℕ → ℕ}

theorem reverse_widthOther (hc : c ≠ 0) (hpr : Primitive V)
    (hf : f ∈ V) (ht : Attains slots V f)
    (hv : V ≤ boxSpace slots Ω 88021 28892 limits)
    (q : LayerData fourSlots (rest orderS limits)
      (liftSystem (Generic 1) (generic slotsS Ω) (multiple c V)) 4 r d)
    (p : LayerData fourSlots (rest orderT limits)
      (liftSystem (Generic 1) (generic slotsT Ω) (multiple c V)) 4 r e) :
    ((wt (seedF slots 0) f : ℚ)+1)/3612000 ≤ min 1 (1+4*ratio e 1-4*ratio d 1) := by
  obtain ⟨a,ha,ha',haj,hai,has⟩ := LayerData.first_width (n:=2) alignS hc hpr hf ht q
  obtain ⟨b,hb,hb',hbj,hbi,hbs⟩ := LayerData.first_width (n:=2) alignT hc hpr hf ht p
  have ht₃ := unit4 (E:=fourSlots) (rest orderS limits) ha
  have ht₄ := unit4 (E:=fourSlots) (rest orderT limits) hb
  have hd : d 0 = spaceMass 4 (rest orderS limits) := q.volume
  have he : e 0 = spaceMass 4 (rest orderT limits) := p.volume
  have hi : orderT (.inl 0) = 0 := rfl
  have hl : rest orderT limits 0 = 3611999 := rfl
  have hi' : orderS (.inl 0) = 1 := rfl
  have hl' : rest orderS limits 0 = 277199 := rfl
  rw [ha',haj,hai,has 0,hi',hl',← hd] at ht₃
  rw [hb',hbj,hbi,hbs 0,hi,hl,← he] at ht₄
  unfold Atlas71.Multi.normalized at ht₃ ht₄
  unfold ratio
  push_cast at ht₃ ht₄
  rw [mul_div_right_comm] at ht₃ ht₄
  have h₀ : (wt (seedF slots 1) f:ℚ) ≤ 277199 := by
    exact_mod_cast (show wt (seedF slots 1) f ≤ 277199 from ((box_mem slots).mp (hv hf)).2.2 1)
  have h₁ : (wt (seedF slots 0) f:ℚ) ≤ 3611999 := by
    exact_mod_cast (show wt (seedF slots 0) f ≤ 3611999 from ((box_mem slots).mp (hv hf)).2.2 0)
  exact le_min (by linarith only [h₁]) (by linarith only [ht₃,ht₄,h₀])

theorem reverse_rankOther
    (hv : U ≤ boxSpace slots Ω 88021 28892 limits)
    (hr : r ≤ 6 * (finrank Ω U:ℚ) / (92151602049024 * ∏ u, ((limits u:ℚ)+1)))
    (q : LayerData fourSlots (rest orderS limits)
      (liftSystem (Generic 1) (generic slotsS Ω) U) 4 r d)
    (p : LayerData fourSlots (rest orderT limits)
      (liftSystem (Generic 1) (generic slotsT Ω) U) 4 r e) :
    r ≤ min 1 (1+4*p.four.r₁-4*q.four.r₁)*q.four.r₄ := by
  have hn : U ≠ ⊥ := by
    intro hz
    have hh : liftSystem (Generic 1) (generic slotsS Ω) U = ⊥ := by simp [liftSystem,hz]
    apply q.pos
    rw [hh]
    exact bot_unique (enlarge_le (by intro f hf _ _;rw [Submodule.mem_bot] at hf;simp [hf]))
  obtain ⟨c,hc,hdiv,hpr⟩ := split_content hn
  let V := discount U c
  have hV : V ≤ boxSpace slots Ω 88021 28892 limits :=
    fun _ h => divide_box slots hc (hv h)
  have := (box_good slots Ω 88021 28892 limits).2
  have : Module.Finite Ω V := Submodule.finiteDimensional_of_le hV
  obtain ⟨⟨f,hf⟩,ht⟩ := (general_attain slots (show V ≠ ⊥ from discount_ne hn hdiv)).choose
  have he : multiple c V = U := multiple_discount U hdiv
  have hw := reverse_widthOther (d:=d) (e:=e) (r:=r) hc hpr hf ht hV
    (by rw [he];exact q) (by rw [he];exact p)
  have hc' : finrank Ω (multiple c V) ≤ (wt (seedF slots 0) f+1) *
      finrank (Generic 1) (liftSystem (Generic 1) (generic slotsS Ω) (multiple c V)) := by
    rw [rank_multiple_eq hc,lift_multiple,
      rank_multiple_eq ((map_ne_zero_iff _ (generic_injective slotsS Ω)).mpr hc)]
    have hh := alignS.rank MonomialOrder.lex ht.2
    rw [Fin.prod_univ_one] at hh
    exact hh
  rw [he] at hc'
  have hm := q.full_rank MonomialOrder.lex (alignS.box_le hv)
  change r ≤ min 1 (1+4*ratio e 1 - 4*ratio d 1)*ratio d 4
  refine hr.trans (le_trans ?_ (mul_le_mul hw hm (by positivity) (le_trans (by positivity) hw)))
  have hh := Nat.cast_le (α:=ℚ) |>.mpr hc'
  have hl' : rest orderS limits 0 = 277199 := rfl
  rw [Fin.prod_univ_one,hl']
  norm_num [Fin.prod_univ_two,limits] at hh ⊢
  linarith only [hh]
end Iris71.Geo
end

noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
open Iris71.Dual (val)
open Iris71.Certificate (Parameters)
variable {G C : ℕ} {N : Net Ω (Fin 5)} {E : ℚ}
variable {p : Parameters} {tab : Layers (val p.mass)}
local notation "unitC" => Atlas71.Physical.factor

theorem Survey.reverseSynchronizedOther (ss : Survey N G C E p tab) {i : ℕ}
    (hi : i < tab.n) (hr : 0 < tab.R i) :
    ∃ (t : ℕ) (d f : ℕ → ℕ), t ≤ N.T ∧ (t:ℚ)/unitC C = tab.level i ∧
      ∃ (q : LayerData fourSlots (rest orderS limits)
        (liftSystem (Generic 1) (generic slotsS Ω) (N.V t)) 4 (tab.R i) d)
        (u : LayerData fourSlots (rest orderT limits)
        (liftSystem (Generic 1) (generic slotsT Ω) (N.V t)) 4 (tab.R i) f),
        tab.R i ≤ min 1 (1+4*u.four.r₁-4*q.four.r₁)*q.four.r₄ := by
  obtain ⟨t,d,ht,he,q⟩ := ss.left.layer i hi hr
  obtain ⟨j,f,_,hj,u⟩ := ss.right.layer i hi hr
  obtain ⟨k,hk,hm⟩ := ss.raw i hi
  have hu (a : ℕ) (he' : (a:ℚ)/unitC C = tab.level i) : a = t := by
    have h := congrArg (fun x : ℚ => x*unitC C) (he'.trans he.symm)
    simp only [div_mul_cancel₀ _ ss.scale.fac.ne'] at h
    exact_mod_cast h
  have h₁ := hu j hj
  have h₂ := hu k hk
  subst j k
  exact ⟨t,d,f,ht,he,q,u,reverse_rankOther (ss.box t) hm q u⟩
end Iris71.Geo
end
namespace Iris71.Motion
open Finset

structure Coupled (κ : Type*) (F : Motion) (mode : ℕ) {m : ℚ}
    (L : Layers m) {ι : Type*} (I : Finset ι) (weight t N : ι → ℚ) (t₀ s b Q : ℚ) : Prop where
  nonneg : ∀ i ∈ I, 0 ≤ weight i
  time : ∀ i ∈ I, 0 ≤ t i
  price : ∀ i ∈ I, F.f*weight i ≤ N i
  layer : ∀ J ⊆ I, 0 < (∑ i ∈ J, weight i) → ∀ i < L.n, 0 < L.R i →
    ∃ (P : Residual4 (L.R i)) (U : Residual3 (L.R i)),
      (t₀ < L.level i → P.pressureAt (L.level i-t₀) s b Q) ∧
      Alignment P mode U ∧
      F.FixedLayer κ J weight t N (L.R i) (L.level i) U.r₁ U.r₂

variable {ι κ : Type*} {F : Motion} {mode : ℕ} {m t₀ s b Q : ℚ}
variable {L : Layers m} {I : Finset ι} {weight t N : ι → ℚ}
theorem Coupled.source (h : F.Coupled κ mode L I weight t N t₀ s b Q) :
    F.Source κ L I weight t N := by
  refine ⟨h.nonneg,h.time,h.price,?_⟩
  intro J hJ hp i hi hR
  obtain ⟨_,_,_,_,h⟩ := h.layer J hJ hp i hi hR
  exact h.layer

end Iris71.Motion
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

variable {Q : Motion} {t₀ b₀ : ℚ}

theorem Survey.coupleG (ss : Survey N G C E p tab)
    (hp : firstPane.FixedPressure N C tab t₀ s b₀ x)
    (h : baseLens.FixedSource N C Q tab U₀ w t count) :
    Q.Coupled ℕ 3 tab U₀ w t count t₀ s b₀ x := by
  refine ⟨h.nonneg,h.time,h.price,?_⟩
  intro I hI hpos i hi hR
  obtain ⟨j,d,f,hj,he,q,u,hc⟩ := ss.synchronized hi hR
  exact ⟨u.four,q.three,hp i hi hR j f hj he u,
    .base q.three hc,
    h.layer I hI hpos i hi hR j d hj he q⟩

theorem Survey.coupleH (ss : Survey N G C E p tab)
    (hp : firstPane.FixedPressure N C tab t₀ s b₀ x)
    (h : firstPane.lens.FixedSource N C Q tab U₀ w t count) :
    Q.Coupled ℕ 5 tab U₀ w t count t₀ s b₀ x := by
  refine ⟨h.nonneg,h.time,h.price,?_⟩
  intro I hI hpos i hi hR
  obtain ⟨j,d,hj,he,u⟩ := ss.left.layer i hi hR
  exact ⟨u.four,u.four.toResidual3,hp i hi hR j d hj he u,
    .right u.four (by simpa using u.four.rank₄),
    h.layer I hI hpos i hi hR j d hj he u⟩

theorem Survey.coupleJ (ss : Survey N G C E p tab)
    (hp : firstPane.FixedPressure N C tab t₀ s b₀ x)
    (h : secondPane.lens.FixedSource N C Q tab U₀ w t count) :
    Q.Coupled ℕ 5 tab U₀ w t count t₀ s b₀ x := by
  refine ⟨h.nonneg,h.time,h.price,?_⟩
  intro I hI hpos i hi hR
  obtain ⟨j,d,f,hj,he,q,u,hc⟩ := ss.reverseSynchronized hi hR
  exact ⟨u.four,q.four.toResidual3,hp i hi hR j f hj he u,
    .right q.four hc,
    h.layer I hI hpos i hi hR j d hj he q⟩

theorem Survey.otherG (ss : Survey N G C E p tab)
    (hp : secondPane.FixedPressure N C tab t₀ s b₀ x)
    (h : baseLens.FixedSource N C Q tab U₀ w t count) :
    Q.Coupled ℕ 3 tab U₀ w t count t₀ s b₀ x := by
  refine ⟨h.nonneg,h.time,h.price,?_⟩
  intro I hI hpos i hi hR
  obtain ⟨j,d,f,hj,he,q,u,hc⟩ := ss.synchronizedOther hi hR
  exact ⟨u.four,q.three,hp i hi hR j f hj he u,
    .base q.three hc,
    h.layer I hI hpos i hi hR j d hj he q⟩

theorem Survey.otherH (ss : Survey N G C E p tab)
    (hp : secondPane.FixedPressure N C tab t₀ s b₀ x)
    (h : secondPane.lens.FixedSource N C Q tab U₀ w t count) :
    Q.Coupled ℕ 5 tab U₀ w t count t₀ s b₀ x := by
  refine ⟨h.nonneg,h.time,h.price,?_⟩
  intro I hI hpos i hi hR
  obtain ⟨j,d,hj,he,u⟩ := ss.right.layer i hi hR
  exact ⟨u.four,u.four.toResidual3,hp i hi hR j d hj he u,
    .right u.four (by simpa using u.four.rank₄),
    h.layer I hI hpos i hi hR j d hj he u⟩

theorem Survey.otherJ (ss : Survey N G C E p tab)
    (hp : secondPane.FixedPressure N C tab t₀ s b₀ x)
    (h : firstPane.lens.FixedSource N C Q tab U₀ w t count) :
    Q.Coupled ℕ 5 tab U₀ w t count t₀ s b₀ x := by
  refine ⟨h.nonneg,h.time,h.price,?_⟩
  intro I hI hpos i hi hR
  obtain ⟨j,d,f,hj,he,q,u,hc⟩ := ss.reverseSynchronizedOther hi hR
  exact ⟨u.four,q.four.toResidual3,hp i hi hR j f hj he u,
    .right q.four hc,
    h.layer I hI hpos i hi hR j d hj he q⟩

/-- Either pane can witness pressure. All three directions of motion use that witness. -/
def LocalPressure (N : Net Ω (Fin 5)) (C : ℕ) {μ : ℚ} (tab : Layers μ)
    (t₀ s b₀ x : ℚ) : Prop :=
  firstPane.FixedPressure N C tab t₀ s b₀ x ∨ secondPane.FixedPressure N C tab t₀ s b₀ x

theorem Survey.all_directions (ss : Survey N G C E p tab)
    (hp : LocalPressure N C tab t₀ s b₀ x) :
    (baseLens.FixedSource N C Q tab U₀ w t count → Q.Coupled ℕ 3 tab U₀ w t count t₀ s b₀ x) ∧
    (firstPane.lens.FixedSource N C Q tab U₀ w t count → Q.Coupled ℕ 5 tab U₀ w t count t₀ s b₀ x) ∧
    (secondPane.lens.FixedSource N C Q tab U₀ w t count → Q.Coupled ℕ 5 tab U₀ w t count t₀ s b₀ x) := by
  rcases hp with hp|hp
  · exact ⟨ss.coupleG hp,ss.coupleH hp,ss.coupleJ hp⟩
  exact ⟨ss.otherG hp,ss.otherJ hp,ss.otherH hp⟩

theorem Survey.local_pressure (ss : Survey N G C E p tab)
    (hp : LocalPressure N C tab t₀ s b₀ x) : Pressure tab t₀ s b₀ x := by
  rcases hp with hp|hp
  · exact hp.pressure ss.left
  exact hp.pressure ss.right
end Iris71.Geo
end
end
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000
namespace Iris71.Certificate.Tangent

def terminal (n S α β g u : ℕ) : Prop :=
  if n=2 then α+β ≤ u ∨ 4*g*β+S*(α-3*β) ≤ S*u ∨
    4*g*α+S*(3*β-α) ≤ 3*S*u
  else β*S+α*g+(α-4*β)*min (S-g) (S/4) ≤ S*u

instance (n S α β g u : ℕ) : Decidable (terminal n S α β g u) := by
  unfold terminal
  infer_instance

variable {n S α β g u : ℕ}

theorem diff (x y : ℕ) : ((x-y:ℕ):ℚ) = max 0 ((x:ℚ)-y) := by
  rcases le_total x y with h|h
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,max_eq_left (sub_nonpos.mpr (by exact_mod_cast h))]
  rw [Nat.cast_sub h,max_eq_right (sub_nonneg.mpr (by exact_mod_cast h))]

theorem terminal.sound (hs : 0 < S) (hs' : 4 ∣ S) (hg : g ≤ S)
    (h : terminal n S α β g u) :
    (if n=2 then capThree (rat S α) (rat S β) (rat S g) else capFour (rat S α) (rat S β) (rat S g)) ≤ rat S u := by
  have hp : (0:ℚ) < S := by exact_mod_cast hs
  have step (a b : ℕ) (c : ℚ) (hc : 0 ≤ c) :
      max 0 ((a:ℚ)/S-c*(b/S)) = max 0 ((a:ℚ)-c*b)/S := by
    rw [← mul_div_assoc,← sub_div,← max_div_div_right hp.le,zero_div]
  unfold terminal at h
  unfold rat
  split at h
  · rename_i hn
    rw [if_pos hn,capThree]
    rcases h with h|h|h
    · apply min_le_of_left_le
      rw [← add_div,div_le_div_iff_of_pos_right hp]
      exact_mod_cast h
    · apply min_le_of_right_le
      apply min_le_of_left_le
      rw [step _ _ 3 (by norm_num)]
      have hc : 4*(g:ℚ)*β+S*((α-3*β:ℕ):ℚ) ≤ S*(u:ℚ) := by exact_mod_cast h
      rw [diff] at hc
      push_cast at hc
      generalize max 0 ((α:ℚ)-3*β) = term at hc ⊢
      field_simp
      linarith only [hc]
    · apply min_le_of_right_le
      apply min_le_of_right_le
      rw [← mul_div_assoc 3 (β:ℚ) (S:ℚ),← sub_div,show max 0 ((3*(β:ℚ)-α)/S) = max 0 (3*(β:ℚ)-α)/S by
        rw [← max_div_div_right hp.le,zero_div]]
      have hc : 4*(g:ℚ)*α+S*((3*β-α:ℕ):ℚ) ≤ 3*S*(u:ℚ) := by exact_mod_cast h
      rw [diff] at hc
      push_cast at hc
      generalize max 0 (3*(β:ℚ)-α) = term at hc ⊢
      field_simp
      linarith only [hc]
  · rename_i hn
    rw [if_neg hn,capFour,step _ _ 4 (by norm_num)]
    have he : ((S/4:ℕ):ℚ) = (S:ℚ)/4 := by
      apply (eq_div_iff (by norm_num : (4:ℚ) ≠ 0)).mpr
      exact_mod_cast Nat.div_mul_cancel hs'
    have hm : min (1-(g:ℚ)/S) (1/4) = min ((S:ℚ)-g) ((S:ℚ)/4)/S := by
      rw [← min_div_div_right hp.le,sub_div,div_self hp.ne']
      field_simp
    rw [hm]
    have hc : (β:ℚ)*S+α*g+((α-4*β:ℕ):ℚ)*((min (S-g) (S/4):ℕ):ℚ) ≤ S*(u:ℚ) := by
      exact_mod_cast h
    rw [diff,Nat.cast_min,Nat.cast_sub hg,he] at hc
    push_cast at hc
    generalize max 0 ((α:ℚ)-4*β) = term at hc ⊢
    field_simp
    linarith only [hc]

variable {N i a T z X₀ U m k : ℕ}
structure Proof (n N i S a T g z X₀ U m k α β u : ℕ) : Prop where
  low : 0 < X₀
  high : 0 < U
  radius : X₀*U*m^n*N ≤ i*S^(n+2)
  scale : 0 < k
  range : g ≤ S
  tilt : n*T*(S^2+k^2)*X₀+T*m*S^2 ≤ 2*n*k*(α+a)*S*X₀
  price : T*m*S ≤ 2*n*k*β*U
  cap : terminal n S α β g u
  pay : 2*n*k*(a+u) ≤ (n+2)*T*m + 2*n*k*z

def test (n N i S a T g z X₀ U m k α β u : ℕ) :=
  decide (0 < X₀ ∧ 0 < U ∧ X₀*U*m^n*N ≤ i*S^(n+2) ∧ 0 < k ∧ g ≤ S ∧
    n*T*(S^2+k^2)*X₀+T*m*S^2 ≤ 2*n*k*(α+a)*S*X₀ ∧ T*m*S ≤ 2*n*k*β*U ∧
    terminal n S α β g u ∧ 2*n*k*(a+u) ≤ (n+2)*T*m+2*n*k*z)

theorem of_test (h : test n N i S a T g z X₀ U m k α β u = true) :
    Proof n N i S a T g z X₀ U m k α β u := by
  unfold test at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := of_decide_eq_true h
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩

theorem Proof.sound (h : Proof n N i S a T g z X₀ U m k α β u)
    (hn : n=2 ∨ n=3) (hN : 0 < N) (hs : 0 < S) (hd : 4 ∣ S) :
    Face n (strip N i) (rat S a) (rat S T) (rat S g) (rat S z)
      (rat S X₀) (rat S U) (rat S m) (rat S k) (rat S α) (rat S β) := by
  have hx : (0:ℚ) < X₀ := by exact_mod_cast h.low
  have hu : (0:ℚ) < U := by exact_mod_cast h.high
  have hk : (0:ℚ) < k := by exact_mod_cast h.scale
  have hp : (0:ℚ) < S := by exact_mod_cast hs
  refine ⟨hn,by unfold rat;positivity,by unfold rat;positivity,rat_nonneg _ _,?_,
    by unfold rat;positivity,rat_nonneg _ _,rat_nonneg _ _,?_,?_,?_⟩
  · have hr : (X₀:ℚ)*U*(m:ℚ)^n*N ≤ (i:ℚ)*S^(n+2) := by exact_mod_cast h.radius
    rw [pow_add] at hr
    unfold rat strip
    rw [div_pow]
    field_simp
    linarith only [hr]
  · have ht : (n:ℚ)*T*((S:ℚ)^2+(k:ℚ)^2)*X₀+T*m*(S:ℚ)^2 ≤
        2*(n:ℚ)*k*((α:ℚ)+a)*S*X₀ := by exact_mod_cast h.tilt
    unfold motionSlope rat
    field_simp
    linarith only [ht]
  · have ht : (T:ℚ)*m*S ≤ 2*(n:ℚ)*k*β*U := by exact_mod_cast h.price
    unfold rat
    field_simp
    linarith only [ht]
  · have ht : 2*(n:ℚ)*k*((a:ℚ)+u) ≤ (n+2:ℚ)*T*m + 2*n*k*(z:ℚ) := by exact_mod_cast h.pay
    have hc := terminal.sound hs hd h.range h.cap
    refine le_trans (mul_le_mul_of_nonneg_left (sub_le_sub (add_le_add le_rfl hc) le_rfl)
      (by unfold rat;positivity)) ?_
    unfold rat
    field_simp
    linarith only [ht]

end Iris71.Certificate.Tangent
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
namespace Iris71.Motion
open Finset Iris71.Certificate Iris71.Certificate.Tangent
variable {ι κ : Type*} {F : Motion} {mode n : ℕ} {m t₀ s b Q : ℚ}
variable {L : Layers m} {I : Finset ι} {weight t N : ι → ℚ}
variable {W a T g ρ z X₀ U m₀ k α β : ℚ}

/-- Bound one level by a pressure cap and a supporting plane. The cap is needed only
after the proposed stopping time. Both projections may use the same four-variable test. -/
theorem Coupled.stop (h : F.Coupled κ mode L I weight t N t₀ s b Q)
    (rate : MotionRate F W a T) {J : Finset ι} (hJ : J ⊆ I) (hw : W ≤ ∑ i ∈ J, weight i)
    {i : ℕ} (hi : i < L.n) (hR : 0 < L.R i) (hρ : ρ ≤ L.R i)
    (hn : n = if mode = 3 then 2 else 3)
    (hg : g ≤ 1) (cap : ∀ P : Residual4 (L.R i),
      (t₀ < L.level i → P.pressureAt (L.level i-t₀) s b Q) →
      z < L.level i-mean J weight t → P.r₁ ≤ g)
    (f : Face n ρ a T g z X₀ U m₀ k α β) :
    L.level i ≤ mean J weight t+z := by
  obtain ⟨P,V,hp,hlink,hfix⟩ := h.layer J hJ (rate.weight.trans_le hw) i hi hR
  have hc := hfix.moving rate (fun j hj => h.nonneg j (hJ hj)) hw
    (fun j hj => h.price j (hJ hj))
  by_contra! hz
  have h₀ := cap P hp (by linarith only [hz])
  suffices L.level i-mean J weight t ≤ z by linarith only [this,hz]
  subst n
  cases hlink with
  | base V hv => exact Face.base f hR hρ rate.scale h₀ hv hc
  | left => exact Face.other (V:=P) f hR hρ rate.scale h₀ hg (by simpa using P.rank₄) hc
  | right V hv => exact Face.other f hR hρ rate.scale h₀ hg hv hc
end Iris71.Motion
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
namespace Iris71.Motion
open Finset Iris71.Certificate Iris71.Certificate.Tangent
variable {ι κ : Type*} {F : Motion} {mode n : ℕ} {m t₀ s b Q : ℚ}
variable {L : Layers m} {I : Finset ι} {weight t N : ι → ℚ}
variable {W a T g ρ z X₀ U m₀ k α β v : ℚ}

def CanCap (t₀ s b Q ρ v g : ℚ) : Prop :=
  ∀ {R w : ℚ}, ρ < R → v < w → ∀ P : Residual4 R,
    (t₀ < w → P.pressureAt (w-t₀) s b Q) → P.r₁ ≤ g

theorem cap_one : CanCap t₀ s b Q ρ v 1 := fun _ _ P _ => P.bound

theorem Coupled.width (h : F.Coupled κ mode L I weight t N t₀ s b Q)
    (rate : MotionRate F W a T) {J : Finset ι} (hJ : J ⊆ I) (hw : W ≤ ∑ i ∈ J, weight i)
    (ht : mean J weight t ≤ z) (hρ : 0 ≤ ρ)
    (hn : n = if mode = 3 then 2 else 3)
    (hg : g ≤ 1) (hv : 0 ≤ v) (cap : CanCap t₀ s b Q ρ v g)
    (f : Face n ρ a T g (v-z) X₀ U m₀ k α β) :
    L.Width ρ v := by
  refine ⟨hv,?_⟩
  intro i hi hr
  by_contra! hh
  have hc := h.stop rate hJ hw hi (hρ.trans_lt hr) hr.le hn hg
    (fun P hp _ => cap hr hh P hp) f
  linarith

def Route (n : ℕ) (t₀ s b Q ρ a T z v : ℚ) : Prop :=
  0 ≤ v ∧ ∃ g X₀ U m₀ k α β, g ≤ (1:ℚ) ∧ CanCap t₀ s b Q ρ v g ∧
    Face n ρ a T g (v-z) X₀ U m₀ k α β

theorem Coupled.average (h : F.Coupled κ mode L I weight t N t₀ s b Q)
    (rate : MotionRate F W a T) (hn : n = if mode = 3 then 2 else 3)
    {D : ℕ} (hd : 0 < D) (x : ℕ → ℚ)
    (paths : ∀ j < D, L.Width (strip D j) (x j) ∨ Route n t₀ s b Q (strip D j) a T z (x j))
    (budget : ∑ j ∈ range D, x j < (D:ℚ)*m) :
    AtMass I weight t W z := by
  intro J hJ _ hw
  by_contra! hh
  apply not_le_of_gt budget
  apply L.integrate hd
  intro j hj
  rcases paths j hj with hw'|⟨hv,g,X₀,U,m₀,k,α,β,hg,hc,hf⟩
  · exact hw'
  exact h.width rate hJ hw hh.le (strip_nonneg _ _) hn hg hv hc hf
end Iris71.Motion
end
section
set_option maxHeartbeats 1700000
set_option maxRecDepth 18000
namespace Iris71.Certificate.Tangent
open Iris71.Motion
variable {n N i S a T g t s b v r z Z₀ X₀ U m k α β u p₂ p₃ : ℕ} {Q : ℚ}

def checkCap (N i S t s b v r Z₀ g p₂ p₃ : ℕ) : Bool :=
  decide (S ≤ g ∨ t ≤ Z₀ ∧ 0 < v ∧ capTest N S s b v r (Z₀-t) g p₂ p₃ i)

theorem checkCap.sound (hn : 0 < N) (hS : S=100000000) (hs : 0 < s)
    (hb : 0 < b) (hr : 0 < r) (hQ : rat r v ≤ Q)
    (h : checkCap N i S t s b v r Z₀ g p₂ p₃ = true) :
    CanCap (rat S t) (rat S s) (rat S b) Q (strip N i) (rat S Z₀) (rat S g) := by
  intro R w hR hw P hP
  have hS₀ : 0 < S := by omega
  unfold checkCap at h
  rcases of_decide_eq_true h with hp|⟨ht,hv,hc⟩
  · exact P.bound.trans ((one_le_div (by exact_mod_cast hS₀ : 0 < (S:ℚ))).mpr
      (by exact_mod_cast hp))
  have htw : rat S t < w := ((rat_le hS₀).mpr ht).trans_lt hw
  exact (capTest.sound hn hS hs hb hr hv hc (hP htw) hQ hR
    (by rw [rat_sub ht];linarith only [hw])).le

def line (n N i S t s b v r a T z Z₀ g p₂ p₃ X₀ U m k α β u : ℕ) :=
  decide (z ≤ Z₀) && checkCap N i S t s b v r Z₀ g p₂ p₃ &&
    test n N i S a T g (Z₀-z) X₀ U m k α β u

theorem line.sound (hn : n=2 ∨ n=3) (hN : 0 < N) (hS : S=100000000)
    (hs : 0 < s) (hb : 0 < b) (hr : 0 < r) (hQ : rat r v ≤ Q)
    (h : line n N i S t s b v r a T z Z₀ g p₂ p₃ X₀ U m k α β u = true) :
    Route n (rat S t) (rat S s) (rat S b) Q (strip N i) (rat S a) (rat S T) (rat S z) (rat S Z₀) := by
  simp only [line,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hz,hc⟩,hf⟩ := h
  have hp : 0 < S := by omega
  have f := of_test hf
  refine ⟨rat_nonneg _ _,rat S g,rat S X₀,rat S U,rat S m,rat S k,rat S α,rat S β,
    (div_le_one (show 0 < (S:ℚ) by exact_mod_cast hp)).mpr (by exact_mod_cast f.range),
    checkCap.sound hN hS hs hb hr hQ hc,?_⟩
  rw [← rat_sub hz]
  exact f.sound hn hN hp (by rw [hS];decide)
end Iris71.Certificate.Tangent
end
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
namespace Iris71.Motion
open Finset Iris71.Certificate Iris71.Certificate.Tangent
variable {ι : Type} {F : Motion} {mode n : ℕ} {m t₀ s δ b Q : ℚ}
variable {L : Layers m} {I : Finset ι} {weight t N : ι → ℚ}
variable {W a T g ρ z X₀ U m₀ k α β : ℚ}

/-- Bound one level by a pressure cap and a supporting plane. The cap is needed only
after the proposed stopping time. Both projections may use the same four-variable test. -/
theorem Together.stop (h : F.Together mode L I weight t N t₀ s δ b Q)
    (rate : MotionRate F W a T) {J : Finset ι} (hJ : J ⊆ I) (hw : W ≤ ∑ i ∈ J, weight i)
    {i : ℕ} (hi : i < L.n) (hR : 0 < L.R i) (hρ : ρ ≤ L.R i)
    (hn : n = if mode = 3 then 2 else 3)
    (hg : g ≤ 1) (cap : ∀ P : Residual4 (L.R i),
      (t₀ < L.level i → P.atClock (L.level i-t₀) s δ b Q) →
      z < L.level i-mean J weight t → P.r₁ ≤ g)
    (f : Face n ρ a T g z X₀ U m₀ k α β) :
    L.level i ≤ mean J weight t+z := by
  obtain ⟨P,V,hp,hlink,hfix⟩ := h.layer J hJ (rate.weight.trans_le hw) i hi hR
  have hc := hfix.moving rate (fun j hj => h.nonneg j (hJ hj)) hw
    (fun j hj => h.price j (hJ hj))
  by_contra! hz
  have h₀ := cap P hp (by linarith only [hz])
  suffices L.level i-mean J weight t ≤ z by linarith only [this,hz]
  subst n
  cases hlink with
  | base V hv => exact Face.base f hR hρ rate.scale h₀ hv hc
  | left => exact Face.other (V:=P) f hR hρ rate.scale h₀ hg (by simpa using P.rank₄) hc
  | right V hv => exact Face.other f hR hρ rate.scale h₀ hg hv hc
end Iris71.Motion
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
namespace Iris71.Motion
open Finset Iris71.Certificate Iris71.Certificate.Tangent
variable {ι : Type} {F : Motion} {mode n : ℕ} {m t₀ s δ b Q : ℚ}
variable {L : Layers m} {I : Finset ι} {weight t N : ι → ℚ}
variable {W a T g ρ z X₀ U m₀ k α β v : ℚ}

def ClockCap (t₀ s δ b Q ρ v g : ℚ) : Prop :=
  ∀ {R w : ℚ}, ρ < R → v < w → ∀ P : Residual4 R,
    (t₀ < w → P.atClock (w-t₀) s δ b Q) → P.r₁ ≤ g

theorem cap_clock_one : ClockCap t₀ s δ b Q ρ v 1 := fun _ _ P _ => P.bound

theorem Together.width (h : F.Together mode L I weight t N t₀ s δ b Q)
    (rate : MotionRate F W a T) {J : Finset ι} (hJ : J ⊆ I) (hw : W ≤ ∑ i ∈ J, weight i)
    (ht : mean J weight t ≤ z) (hρ : 0 ≤ ρ)
    (hn : n = if mode = 3 then 2 else 3)
    (hg : g ≤ 1) (hv : 0 ≤ v) (cap : ClockCap t₀ s δ b Q ρ v g)
    (f : Face n ρ a T g (v-z) X₀ U m₀ k α β) :
    L.Width ρ v := by
  refine ⟨hv,?_⟩
  intro i hi hr
  by_contra! hh
  have hc := h.stop rate hJ hw hi (hρ.trans_lt hr) hr.le hn hg
    (fun P hp _ => cap hr hh P hp) f
  linarith

def ClockRoute (n : ℕ) (t₀ s δ b Q ρ a T z v : ℚ) : Prop :=
  0 ≤ v ∧ ∃ g X₀ U m₀ k α β, g ≤ (1:ℚ) ∧ ClockCap t₀ s δ b Q ρ v g ∧
    Face n ρ a T g (v-z) X₀ U m₀ k α β

theorem Together.average (h : F.Together mode L I weight t N t₀ s δ b Q)
    (rate : MotionRate F W a T) (hn : n = if mode = 3 then 2 else 3)
    {D : ℕ} (hd : 0 < D) (x : ℕ → ℚ)
    (paths : ∀ j < D, L.Width (strip D j) (x j) ∨ ClockRoute n t₀ s δ b Q (strip D j) a T z (x j))
    (budget : ∑ j ∈ range D, x j < (D:ℚ)*m) :
    AtMass I weight t W z := by
  intro J hJ _ hw
  by_contra! hh
  apply not_le_of_gt budget
  apply L.integrate hd
  intro j hj
  rcases paths j hj with hw'|⟨hv,g,X₀,U,m₀,k,α,β,hg,hc,hf⟩
  · exact hw'
  exact h.width rate hJ hw hh.le (strip_nonneg _ _) hn hg hv hc hf
end Iris71.Motion
end
section
set_option maxHeartbeats 1700000
set_option maxRecDepth 18000
namespace Iris71.Certificate.Tangent
open Iris71.Motion
variable {n N i S a T g t s δ b v r z Z₀ X₀ U m k α β u p₂ p₃ : ℕ} {Q : ℚ}

def clockLine (n N i S t s δ b v r a T z Z₀ g p₂ p₃ X₀ U m k α β u : ℕ) :=
  decide (z ≤ Z₀) && timedLimit N S t s δ b v r Z₀ g p₂ p₃ i &&
    test n N i S a T g (Z₀-z) X₀ U m k α β u

theorem clockLine.sound (hn : n=2 ∨ n=3) (hN : 0 < N) (hS : S=100000000)
    (hs : 0 < s) (hδ : 0 < δ) (hδs : δ ≤ s) (hb : 0 < b) (hr : 0 < r) (hQ : rat r v ≤ Q)
    (h : clockLine n N i S t s δ b v r a T z Z₀ g p₂ p₃ X₀ U m k α β u = true) :
    ClockRoute n (rat S t) (rat S s) (rat S δ) (rat S b) Q (strip N i) (rat S a) (rat S T) (rat S z) (rat S Z₀) := by
  simp only [clockLine,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hz,hc⟩,hf⟩ := h
  have hp : 0 < S := by omega
  have f := of_test hf
  refine ⟨rat_nonneg _ _,rat S g,rat S X₀,rat S U,rat S m,rat S k,rat S α,rat S β,
    (div_le_one (show 0 < (S:ℚ) by exact_mod_cast hp)).mpr (by exact_mod_cast f.range),
    fun hR hw P hP => timedLimit.sound hN hS hs hδ hδs hb hr hc hP hQ hR hw,?_⟩
  rw [← rat_sub hz]
  exact f.sound hn hN hp (by rw [hS];decide)
end Iris71.Certificate.Tangent
end
section
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 17000
set_option backward.isDefEq.respectTransparency false
namespace Atlas71.Physical.Mixed.Numeric
open Koala7054.Columns Koala7000.TriNodeRank Koala7000.Plucker
open Atlas71.Crop
open K1 (I)

/-- The layer weights and the denominator in the pressure table are both normalized by six. -/
def denominator : ℕ := 3120000*276800*92151602049024

structure Panel where
  x : Stock
  J : ℕ
  lo : ℕ
  top : ℕ
  simple : ℕ
  save : ℕ
  mass : ℕ
  slope : ℕ

namespace Panel
def profit (p : Panel) (h : ℤ) :=
  100000000*gross p.x p.J 3120000 276800 h -
    (p.mass:ℤ)*denominator*3*(h-p.save)*88024*6
def cost (p : Panel) (h : ℕ) := 3*(h-p.save)
def Conditions (p : Panel) : Prop :=
  p.x.D = 88021 ∧ p.x.W = 28892 ∧
  970 ≤ p.lo ∧ p.lo < p.top ∧ p.top ≤ 5526 ∧
  2*p.J ≤ p.x.W ∧ p.x.W+2*p.J ≤ p.x.D ∧ 2*p.x.S+8*p.J ≤ p.x.W+2*p.x.D ∧
  p.x.D*(131071+p.lo-2*p.lo) ≤ p.x.S*178305+p.x.W ∧
  altitude p.x.S p.x.D p.x.W p.top ≤ 6*K1.p ∧
  1000 ≤ p.slope ∧ 1000*(47275+p.lo-2*p.simple) ≤ p.slope*p.cost p.lo ∧
  p.simple ≤ p.lo ∧ 3*p.save ≤ p.lo ∧ 0 ≤ p.profit p.lo ∧ 0 ≤ p.profit p.top

instance (p : Panel) : Decidable p.Conditions := by unfold Conditions;infer_instance
structure Ready (p : Panel) : Prop where
  stock : p.x.Verified
  data : p.Conditions
variable {p : Panel} {h m : ℕ}

theorem fits (ok : p.Ready) (lo : p.lo ≤ h) (hi : h ≤ p.top) :
    Fits p.x.S p.x.D p.x.W p.J h := by
  obtain ⟨_,_,hl,_,hu,hw,hd,hs,hb,ht,_⟩ := ok.data
  refine ⟨by omega,?_,hw,hd,hs,?_,by omega⟩
  · apply le_trans _ ht
    unfold altitude
    gcongr
  exact le_trans (Nat.mul_le_mul_left _ (by omega)) hb

theorem interpolate (p : Panel) (l t h : ℤ) :
    (t-l)*p.profit h=(t-h)*p.profit l+(h-l)*p.profit t := by
  unfold profit gross Stock.bank
  ring

theorem earn (ok : p.Ready) (lo : p.lo ≤ h) (hi : h ≤ p.top) :
    (p.mass:ℤ)*denominator*p.cost h*88024*6 ≤
      100000000*principal p.x.S p.x.D p.x.W p.J 3119999 276799 h := by
  obtain ⟨_,_,_,h₂,_,_,_,_,_,_,_,_,_,hh,hl,hu⟩ := ok.data
  have h₀ : (p.lo:ℤ) ≤ h := by exact_mod_cast lo
  have h₁ : (h:ℤ) ≤ p.top := by exact_mod_cast hi
  have hp : 0 < (p.top:ℤ)-p.lo := sub_pos.mpr (by exact_mod_cast h₂)
  have hpr : 0 ≤ p.profit h := by
    apply nonneg_of_mul_nonneg_right _ hp
    rw [interpolate]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr h₁) hl) (mul_nonneg (sub_nonneg.mpr h₀) hu)
  have he := gross_le ok.stock p.J 3120000 276800 h (by decide) (by decide) (fits ok lo hi).stop
  apply le_trans _ (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℤ) ≤ 100000000))
  unfold profit at hpr
  unfold cost
  push_cast [Nat.cast_sub (show p.save ≤ h by omega)]
  linarith only [hpr]

theorem covers (ok : p.Ready) (lo : p.lo ≤ h) (hm : p.simple ≤ m) :
    1000*(47275+h-2*m) ≤ p.slope*p.cost h := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hs,hc,ht,hk,_⟩ := ok.data
  have he : p.cost h = p.cost p.lo + 3*(h-p.lo) := by unfold cost; omega
  have hτ : 47275+h-2*m ≤ (47275+p.lo-2*p.simple)+(h-p.lo) := by omega
  rw [he,Nat.mul_add]
  have hw := Nat.mul_le_mul_right (h-p.lo) hs
  linarith only [Nat.mul_le_mul_left 1000 hτ,hc,hw,Nat.zero_le (h-p.lo)]
end Panel
end Atlas71.Physical.Mixed.Numeric
end
section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 17000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Multi Koala73.Geometry Koala6971.Order2 Koala7000.TriNodeRank
open Koala7054.Columns
open Koala73.Slices Koala73.Slices.Orbit K1 K1_14 Module Finset
variable {h i H : ℕ} {U : Submodule L Source2}

def levelRank (H : ℕ) (U : Submodule L Source2) (h i : ℕ) : ℚ :=
  6*(Mixed.drop 88021 28892 H 3119999 276799 U h i:ℚ)/denominator

theorem drop_cap (hi : i < H) :
    6*Mixed.drop 88021 28892 H 3119999 276799 U h i ≤ denominator := by
  let W := H - (i+1)
  let T := Amb 88021 28892 3119999 276799 (131071+h)
  have le : Mixed.layer 88021 28892 H 3119999 276799 U h i ≤ T (W+1) := by
    rw [show W+1 = H-i by unfold W; omega]
    exact inf_le_left
  obtain ⟨n,f,hn,hf,ht⟩ := split_basis (E:=L) (M:=Source2)
    (Mixed.layer 88021 28892 H 3119999 276799 U h i) (T W)
  have li := raw_bound (fun a => le (hf a)) ht
  have eq : Mixed.layer 88021 28892 H 3119999 276799 U h i ⊓ T W =
      Mixed.layer 88021 28892 H 3119999 276799 U h (i+1) := by
    apply le_antisymm
    · exact fun _ h => ⟨h.2,h.1.2⟩
    · exact le_inf (Mixed.layer_le (Nat.le_succ _)) inf_le_left
  rw [eq] at hn
  rw [show Mixed.drop 88021 28892 H 3119999 276799 U h i = n by unfold Mixed.drop; omega]
  have he : triCount 88021 28892 28892 (28892/2) = 15356474362984 := by
    exact_mod_cast Atlas71.Physical.count
  rw [he] at li
  unfold denominator
  omega

variable {p : Panel} {g : Decoders} {t : Finset K} {w : K} {τ : ℕ}
namespace Panel

def height (p : Panel) (h : ℕ) := altitude p.x.S 88021 28892 h

def Works (p : Panel) (g : Decoders) (w : K) (t : Finset K) (h τ nh : ℕ) (U : Submodule L Source2) :=
  Donor 88021 28892 (p.height nh) 3119999 276799 g w t (2*nh-h) τ (p.cost h) (p.cost h)
    (principal p.x.S 88021 28892 p.J 3119999 276799 h) U

variable {nh : ℕ}
theorem funded (ok : p.Ready) (lo : p.lo ≤ h) (hi : h ≤ p.top)
    (u : p.Works g w t h τ nh U) :
    p.mass * denominator * (p.cost h * 88024) ≤
    100000000 * 6 * finrank L (Mixed.layer 88021 28892 (p.height nh) 3119999 276799 U (2*nh-h) 0) := by
  have he := earn ok lo hi
  rw [ok.data.1,ok.data.2.1] at he
  apply Int.ofNat_le.mp
  push_cast
  linarith only [he,u.rank]

def layers (ok : p.Ready) (lo : p.lo ≤ h) (hi : h ≤ p.top)
    (u : p.Works g w t h τ nh U) : Iris71.Layers (p.mass/100000000 : ℚ) where
  n := p.height nh
  scale := (p.cost h * 88024 : ℕ)
  R := levelRank (p.height nh) U (2*nh-h)
  pos := by
    exact_mod_cast (show 0 < p.cost h*88024 by have := u.lo; omega)
  lower := fun i _ => by unfold levelRank; positivity
  upper := by
    intro i hi
    have hd : 0 < (denominator : ℚ) := by exact_mod_cast (show 0 < denominator by decide)
    apply (div_le_iff₀ hd).mpr
    rw [one_mul]
    exact_mod_cast drop_cap (U:=U) (h:=2*nh-h) hi
  total := by
    have hd : 0 < (denominator : ℚ) := by exact_mod_cast (show 0 < denominator by decide)
    unfold levelRank
    rw [← Finset.sum_div,← Finset.mul_sum,← Nat.cast_sum,Mixed.full_sum]
    apply (le_div_iff₀ hd).mpr
    have hq := (Nat.cast_le (α:=ℚ)).mpr (funded ok lo hi u)
    push_cast at hq ⊢
    linarith only [hq]
end Panel
end Atlas71.Physical.Mixed.Numeric
end
end
section
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical.Mixed.Numeric
open Koala73.Geometry Koala6971.Order2 Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 Atlas71.Lift Iris71.Geo.Radial.Quintic

def panel0 : Panel := ⟨x88021_64474,4704,1171,1208,908,0,11912438,15959⟩
theorem valid0 : panel0.Ready := ⟨valid88021_64474,by decide +kernel⟩
def peak7114 : Panel := ⟨x88021_64474,4790,1082,1208,719,0,11431922,15480⟩
theorem peak_valid : peak7114.Ready := ⟨valid88021_64474,by decide +kernel⟩
def peakShift16 : Panel := ⟨x88021_64474,4809,1070,1081,719,12,11431922,15480⟩
theorem peak_shift_valid : peakShift16.Ready := ⟨valid88021_64474,by decide +kernel⟩
def panel1 : Panel := ⟨x88021_64474,4744,1132,1208,793,43,12176043,16374⟩
theorem valid1 : panel1.Ready := ⟨valid88021_64474,by decide +kernel⟩
def panel2 : Panel := ⟨x88021_64474,4807,1070,1208,0,106,12559854,17555⟩
theorem valid2 : panel2.Ready := ⟨valid88021_64474,by decide +kernel⟩
def panel3 : Panel := ⟨x88021_64474,4667,1209,1686,0,0,12096628,16095⟩
theorem valid3 : panel3.Ready := ⟨valid88021_64474,by decide +kernel⟩
def panel4 : Panel := ⟨x88021_64450,4199,1687,5526,0,0,13706000,10751⟩
theorem valid4 : panel4.Ready := ⟨valid88021_64450,by decide +kernel⟩

variable {r : I → K} {g f : Decoders} {t : Finset K} {w : K} {B V : Polynomial K}
variable {h a m : ℕ} {p : Panel}

def Panel.matches (p : Panel) (h m : ℕ) : Prop :=
  p.lo ≤ h ∧ h ≤ p.top ∧ p.simple ≤ m ∧ 3*p.save+m ≤ h

def bill (h m : ℕ) := 47275+h-2*m

def panel (h m : ℕ) := if h ≤ 1208 then
  if 908 ≤ m then panel0 else if 793 ≤ m then panel1 else panel2
  else if h ≤ 1686 then panel3 else panel4

theorem selection (hl : 1004 ≤ h) (hu : h ≤ 5526) (hm : m ≤ h) (clear : 1209 ≤ h ∨ 1070 ≤ h ∧ m < 719) :
    (panel h m).Ready ∧ (panel h m).matches h m := by
  unfold panel
  split_ifs
  · exact ⟨valid0,by simp [Panel.matches,panel0];omega⟩
  · exact ⟨valid1,by simp [Panel.matches,panel1];omega⟩
  · exact ⟨valid2,by simp [Panel.matches,panel2];omega⟩
  · exact ⟨valid3,by simp [Panel.matches,panel3];omega⟩
  · exact ⟨valid4,by simp [Panel.matches,panel4];omega⟩

theorem Panel.obtain_layer (ok : p.Ready) (hh : p.matches h m) (hm : m ≤ h)
    (ch : Chord r g t B V f a w) (agree : ∀ z ∈ t, 178305 ≤ (marks r (g z)).card)
    (he : (a+1004 ≤ B.natDegree ∧ 1004 ≤ B.natDegree+a) ∧ h ≤ B.natDegree+a ∧ B.natDegree ≤ a+h)
    (lif : ∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47275+h ≤ τ+2*m → HasMixedLift g w t h τ C) :
    ∃ nh U, p.Works g w t h (bill h m) nh U := by
  obtain ⟨hl,hu,_,hk⟩ := hh
  have fit := Panel.fits ok hl hu
  have stop := ok.data.2.2.2.2.1
  rw [ok.data.1,ok.data.2.1] at fit
  have hc : 2*h+m ≤ p.cost h := by unfold cost;omega
  have he' : p.cost h ≤ bill h m := by unfold cost bill;omega
  have hx := lif (p.cost h) (bill h m) hc he' (by unfold bill;omega)
  exact obtain_uniform 3119999 276799 ch agree he hx fit (by omega)

def CommonLift (g : Decoders) (w : K) (t : Finset K) (h m : ℕ) : Prop :=
  (1209 ≤ h ∨ 1070 ≤ h ∧ m < 719) ∧
  ∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47275+h ≤ τ+2*m → Atlas71.Lift.HasMixedLift g w t h τ C

theorem supply72 (hl : 1209 ≤ h) (hu : h ≤ 5526)
    (ch : Chord r g t B V f a w) (agree : ∀ z ∈ t, 178305 ≤ (marks r (g z)).card)
    (he : (a+1004 ≤ B.natDegree ∧ 1004 ≤ B.natDegree+a) ∧ h ≤ B.natDegree+a ∧ B.natDegree ≤ a+h) :
    ∃ m ≤ h, (Catalog.Price5 g w t h m ∧ CommonLift g w t h m) ∧ (panel h m).Ready ∧ (panel h m).matches h m ∧
      ∃ nh U, (panel h m).Works g w t h (bill h m) nh U := by
  obtain ⟨m,hm,pr,lf⟩ := quintic_prices (by omega) hu ch agree he
  obtain ⟨ok,hh⟩ := selection (by omega) hu hm (.inl hl)
  exact ⟨m,hm,⟨pr,.inl hl,lf⟩,ok,hh,Panel.obtain_layer ok hh hm ch agree he lf⟩
end Atlas71.Physical.Mixed.Numeric
end
end
section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 17000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Multi Koala73.Geometry MvPolynomial
open Koala7000.IsolatedJet22J (BaseField p7000)
open Koala6971.Order2 (Source2)
open K1_14 (L)
open K1 (K)
open Iris71.Geo (physicalPoint slots point Ω slotsT slotsS System R Generic)
open Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {h i m nh : ℕ} {U : Submodule L Source2} {p : Panel}
variable {g : Decoders} {t : Finset K} {w z : K}
open Module
def limits : Fin 2 → ℕ := ![3119999,276799]
def weights (p : Panel) (h : ℕ) := loadWeights (p.cost h*p.slope) (p.cost h*1000)
structure View (p : Panel) (h m nh : ℕ) : Prop where
  ok : p.Ready
  place : p.matches h m
  cap : p.height nh ≤ 6*K1.p
namespace View
theorem dominates (s : View p h m nh) (j : Fin 5) :
    1000 * windowWeights (bill h m) (p.cost h) (p.cost h) j ≤ weights p h j := by
  have hc := Panel.covers s.ok s.place.1 s.place.2.2.1
  rw [mul_comm p.slope] at hc
  fin_cases j <;> simp [weights,windowWeights,loadWeights,bill] <;> first | exact hc | exact (mul_comm _ _).le
theorem le (s : View p h m nh) (j : Fin 5) : p.cost h*1000 ≤ weights p h j := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hf,_⟩ := s.ok.data
  fin_cases j <;> simp [weights,loadWeights] <;> exact Nat.mul_le_mul_left _ hf
theorem low (s : View p h m nh) : 6 ≤ p.cost h := by
  have := s.place.1
  have := s.place.2.2.2
  have := s.ok.data.2.2.1
  unfold Panel.cost
  omega
theorem positive (s : View p h m nh) (j : Fin 5) : 0 < weights p h j := by
  have := s.low
  exact lt_of_lt_of_le (by omega) (s.le j)
def net (s : View p h m nh) (g : Decoders) (w : K) (t : Finset K) : Net Ω (Fin 5) :=
  filtration slots limits (marks5 g w t) (1000*p.height nh) s.positive
theorem valid (s : View p h m nh) : (s.net g w t).Valid p7000 := by
  intro j
  have hq : p.height nh ≤ p7000*p.cost h := by
    have := s.cap
    rw [mul_comm 6] at this
    exact this.trans (Nat.mul_le_mul_left K1.p s.low)
  refine le_trans ?_ (Nat.mul_le_mul_left p7000 (s.le j))
  change 1000*p.height nh ≤ _
  rw [mul_comm 1000,mul_assoc p7000 _ 1000 |>.symm]
  exact Nat.mul_le_mul_right 1000 hq
theorem sample (s : View p h m nh) (hz : z ∈ t) :
    (s.net g w t).top (RingHom.ker (aeval (R:=Ω) (point g w z))) = 0 :=
  sample_top slots limits (marks5 g w t) ⟨z,hz,rfl⟩ (1000*p.height nh) s.positive
theorem rank_at (r : View p h m nh) (s : p.Works g w t h (bill h m) nh U)
    (hi : i < p.height nh) :
    Mixed.drop 88021 28892 (p.height nh) 3119999 276799 U (2*nh-h) i ≤
      finrank Ω ((r.net g w t).V (1000*(i+1))) := by
  obtain ⟨f,hf,li⟩ := Mixed.choose_layer (U:=U) (D₀:=88021) (W₀:=28892)
    (A₀:=3119999) (B₀:=276799) (h:=2*nh-h) hi
  refine sections_rank slots limits (marks5 g w t) MonomialOrder.lex _ (entry ∘ f)
    (entry_independent li) (fun j => Mixed.entry_box (hf j)) ?_
  rintro j _ ⟨z,hz,rfl⟩
  exact ⟨physicalPoint g w z,rfl,(Donor.level_order s hi (hf j) hz).raise 1000 r.dominates⟩
end View
end Atlas71.Physical.Mixed.Numeric
end
end
section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 17000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Multi Koala73.Geometry MvPolynomial
open Koala7000.IsolatedJet22J (BaseField p7000)
open Koala6971.Order2 (Source2)
open K1_14 (L)
open K1 (K)
open Iris71.Geo (physicalPoint slots point Ω slotsT slotsS System R Generic)
open Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {h i m nh : ℕ} {U : Submodule L Source2} {p : Panel}
variable {g : Decoders} {t : Finset K} {w z : K}
open Module
namespace View
abbrev full (r : View p h m nh) (g : Decoders) (w : K) (t : Finset K) (i : ℕ) :=
  sections slots limits (marks5 g w t) (weights p h) (1000*(i+1))
theorem bound_at (r : View p h m nh) (s : p.Works g w t h (bill h m) nh U) (hi : i < p.height nh) :
    levelRank (p.height nh) U (2*nh-h) i ≤ 6 * (finrank Ω (full r g w t i):ℚ) /
      (92151602049024 * ∏ j, ((limits j:ℚ)+1)) := by
  have hx : (92151602049024 * ∏ j, ((limits j:ℚ)+1)) = (denominator:ℚ) := by
    norm_num [limits,Fin.prod_univ_two,denominator]
  rw [hx,levelRank]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (r.rank_at s hi)) (by norm_num)
theorem five (r : View p h m nh) (s : p.Works g w t h (bill h m) nh U) (hi : i < p.height nh)
    (hr : 0 < levelRank (p.height nh) U (2*nh-h) i) :
    ∃ d, LayerData slots limits (full r g w t i) 5 (levelRank (p.height nh) U (2*nh-h) i) d := by
  have hv := r.bound_at s hi
  refine data_exists MonomialOrder.lex (by simp) (sections_le _ _ _ _ _) ?_ hv
  intro hz
  rw [hz,finrank_bot,Nat.cast_zero,mul_zero,zero_div] at hv
  exact not_lt_of_ge hv hr
theorem three (r : View p h m nh) (s : p.Works g w t h (bill h m) nh U) (hi : i < p.height nh)
    (hr : 0 < levelRank (p.height nh) U (2*nh-h) i) :
    ∃ d, LayerData threeSlots (rest orderBoth limits)
      (liftSystem (Generic 2) (generic slots Ω) (full r g w t i)) 3 (levelRank (p.height nh) U (2*nh-h) i) d :=
  alignBoth.data MonomialOrder.lex (by simp) (sections_le _ _ _ _ _) hr (r.bound_at s hi)
theorem fourS (r : View p h m nh) (s : p.Works g w t h (bill h m) nh U) (hi : i < p.height nh)
    (hr : 0 < levelRank (p.height nh) U (2*nh-h) i) :
    ∃ d, LayerData fourSlots (rest orderS limits)
      (liftSystem (Generic 1) (generic slotsS Ω) (full r g w t i)) 4 (levelRank (p.height nh) U (2*nh-h) i) d :=
  alignS.data MonomialOrder.lex (by simp) (sections_le _ _ _ _ _) hr (r.bound_at s hi)
theorem fourT (r : View p h m nh) (s : p.Works g w t h (bill h m) nh U) (hi : i < p.height nh)
    (hr : 0 < levelRank (p.height nh) U (2*nh-h) i) :
    ∃ d, LayerData fourSlots (rest orderT limits)
      (liftSystem (Generic 1) (generic slotsT Ω) (full r g w t i)) 4 (levelRank (p.height nh) U (2*nh-h) i) d :=
  alignT.data MonomialOrder.lex (by simp) (sections_le _ _ _ _ _) hr (r.bound_at s hi)

end View
end Atlas71.Physical.Mixed.Numeric
end
end
section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 17000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Multi Koala73.Geometry MvPolynomial
open Koala7000.IsolatedJet22J (BaseField p7000)
open Koala6971.Order2 (Source2)
open K1_14 (L)
open K1 (K)
open Iris71.Geo (physicalPoint slots point Ω slotsT slotsS System R Generic)
open Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {h i m nh : ℕ} {U : Submodule L Source2} {p : Panel}
variable {g : Decoders} {t : Finset K} {w z : K}
open Module
namespace View

variable {μ : ℚ} {rows : Iris71.Layers μ}
structure Pattern (p : Panel) (U : Submodule L Source2) (h nh : ℕ) {μ : ℚ} (rows : Iris71.Layers μ) : Prop where
  num : rows.n = p.height nh
  weight : rows.scale = (p.cost h*88024:ℕ)
  rank : rows.R = levelRank (p.height nh) U (2*nh-h)

def rowsOf (r : View p h m nh) (u : p.Works g w t h (bill h m) nh U) :=
  Panel.layers r.ok r.place.1 r.place.2.1 u

theorem pattern (r : View p h m nh) (u : p.Works g w t h (bill h m) nh U) :
    Pattern p U h nh (r.rowsOf u) := ⟨rfl,rfl,rfl⟩

theorem factor_pos (r : View p h m nh) : 0 < factor (p.cost h*1000) := by
  have hh : 0 < p.cost h := by have := r.low;omega
  unfold factor; positivity
theorem level (r : View p h m nh) (link : Pattern p U h nh rows) (i : ℕ) :
    ((1000*(i+1):ℕ):ℚ)/factor (p.cost h*1000) = rows.level i := by
  rw [Iris71.Layers.level,link.weight,factor]
  have hh : 0 < p.cost h := by have := r.low;omega
  push_cast
  field_simp
  <;> ring
theorem box (r : View p h m nh) (g w t j) :
    (r.net g w t).V j ≤ boxSpace slots Ω 88021 28892 limits := sections_le _ _ _ _ _
variable {τ κ F : Type} [Fintype τ] [Fintype κ] [Field F] [Algebra Ω F]
variable {E : (Fin 3 ⊕ κ) ≃ τ} {lim : κ → ℕ} {n : ℕ}
variable {π : R →ₐ[Ω] MvPolynomial τ F}
theorem focus (r : View p h m nh) (link : Pattern p U h nh rows)
    (hc : ∀ j, liftSystem F π ((r.net g w t).V j) ≤ boxSpace E F 88021 28892 lim)
    (hd : ∀ i < p.height nh, 0 < levelRank (p.height nh) U (2*nh-h) i →
      ∃ d, LayerData E lim (liftSystem F π (full r g w t i)) n (levelRank (p.height nh) U (2*nh-h) i) d) :
    Focus (r.net g w t) π E lim (factor (p.cost h*1000)) n rows := by
  refine ⟨⟨r.factor_pos,fun j _ => box_enlarge E (hc j) (by decide) (by decide) (fun _ => le_rfl)⟩,?_⟩
  intro i hi hr
  rw [link.num] at hi
  rw [link.rank] at hr ⊢
  obtain ⟨d,hd'⟩ := hd _ hi hr
  exact ⟨1000*(i+1),d,Nat.mul_le_mul_left 1000 hi,r.level link i,hd'⟩
theorem eyesS (r : View p h m nh) (s : p.Works g w t h (bill h m) nh U) (link : Pattern p U h nh rows) :
    Focus (r.net g w t) (generic slotsS Ω) fourSlots (rest orderS limits) (factor (p.cost h*1000)) 4 rows :=
  r.focus link (fun j => alignS.box_le (r.box g w t j)) (fun _ hi => r.fourS s hi)
theorem eyesT (r : View p h m nh) (s : p.Works g w t h (bill h m) nh U) (link : Pattern p U h nh rows) :
    Focus (r.net g w t) (generic slotsT Ω) fourSlots (rest orderT limits) (factor (p.cost h*1000)) 4 rows :=
  r.focus link (fun j => alignT.box_le (r.box g w t j)) (fun _ hi => r.fourT s hi)
theorem eyesBoth (r : View p h m nh) (s : p.Works g w t h (bill h m) nh U) (link : Pattern p U h nh rows) :
    Focus (r.net g w t) (generic slots Ω) threeSlots (rest orderBoth limits) (factor (p.cost h*1000)) 3 rows :=
  r.focus link (fun j => alignBoth.box_le (r.box g w t j)) (fun _ hi => r.three s hi)
theorem eyesAll (r : View p h m nh) (s : p.Works g w t h (bill h m) nh U) (link : Pattern p U h nh rows) :
    Focus (r.net g w t) (AlgHom.id Ω R) slots limits (factor (p.cost h*1000)) 5 rows :=
  r.focus link (fun j => by rw [sameSystem];exact r.box g w t j) (fun _ hi => by rw [sameSystem];exact r.five s hi)

end View
end Atlas71.Physical.Mixed.Numeric
end
end
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Multi Koala73.Geometry
open Koala6971.Order2 (Source2)
open K1_14 (L)
open K1 (K)
open Iris71 Iris71.Geo Iris71.Certificate.Corridor
open Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {h i m nh : ℕ} {U : Submodule L Source2} {p : Panel}
variable {g : Decoders} {t : Finset K} {w z : K}
open Module
namespace View
theorem weigh (r : View p h m nh) (g w t) : Weigh (r.net g w t) (p.cost h*p.slope) (p.cost h*1000) := by
  refine ⟨r.valid,?_,r.le,?_,rfl,rfl⟩
  · intro i
    change weights p h i ≤ _
    obtain ⟨_,_,_,_,_,_,_,_,_,_,hf,_⟩ := r.ok.data
    fin_cases i <;> simp [weights,loadWeights] <;> exact Nat.mul_le_mul_left _ hf
  · intro i;fin_cases i <;> rfl
theorem read (r : View p h m nh) (u : p.Works g w t h (bill h m) nh U) :
    WindowSurvey (r.net g w t) (p.cost h*p.slope) (p.cost h*1000)
      (p.slope/1000) (M:=p.mass) (r.rowsOf u) := by
  have hh : 0 < p.cost h := by have := r.low;omega
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hf,_⟩ := r.ok.data
  have ha : 0 < p.slope := by omega
  refine ⟨r.weigh g w t,⟨by positivity,by positivity,?_⟩,r.box g w t,
    r.eyesAll u (r.pattern u),r.eyesBoth u (r.pattern u),
    r.eyesS u (r.pattern u),r.eyesT u (r.pattern u),?_⟩
  · push_cast;field_simp
  intro i hi
  exact ⟨1000*(i+1),r.level (r.pattern u) i,r.bound_at u hi⟩

theorem meter (r : View p h m nh) (u : p.Works g w t h (bill h m) nh U) :
    Meter (r.net g w t) (h-p.save) 1000 (M:=p.mass) (r.rowsOf u) := by
  have hh := r.low
  unfold Panel.cost at hh
  refine ⟨by omega,by decide,rfl,r.box g w t,fun i hi => Nat.mul_le_mul_left 1000 hi,?_⟩
  intro i hi
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (r.rank_at u hi)) (by norm_num)) (Nat.cast_nonneg _)

def Picked (g : Decoders) (w : K) (t : Finset K) (h : ℕ) (p : Panel) (f k : ℕ) :=
  ∃ (N : Net Ω (Fin 5)) (rows : Layers (Dual.val p.mass)) (i j : Bin),
    Selection N (p.cost h*p.slope) (p.cost h*1000) (p.slope/1000:ℚ) rows f (Settlement.lane k) i j ∧
    (Settlement.mkFrame p.mass p.slope i j).safe (Settlement.price k i) ∧
    ∀ z ∈ t, N.top (RingHom.ker (MvPolynomial.aeval (R:=Ω) (point g w z))) = 0

theorem select1 (r : View panel1 h m nh) (u : panel1.Works g w t h (bill h m) nh U) :
    Picked g w t h panel1 6292167 1 := by
  have hx := r.read u
  obtain ⟨i,j,hl,hb⟩ := bounds1 (r.meter u) (G:=(panel1.cost h*panel1.slope))
    (by change 3*(h-43)*16374 ≤ 1000*(52*(h-43));omega)
    hx.weights hx.left hx.right
  exact ⟨_,_,i,j,⟨hx,hl,hb⟩,
    Settlement.audit.safe Settlement.audited1 hl.row hl.chosen hl.adjacent,fun _ hz => r.sample hz⟩

theorem select2 (r : View panel2 h m nh) (u : panel2.Works g w t h (bill h m) nh U) :
    Picked g w t h panel2 6413170 2 := by
  have hx := r.read u
  obtain ⟨i,j,hl,hb⟩ := bounds2 (r.meter u) (G:=(panel2.cost h*panel2.slope))
    (by change 3*(h-106)*17555 ≤ 1000*(53*(h-106));omega)
    hx.weights hx.left hx.right
  exact ⟨_,_,i,j,⟨hx,hl,hb⟩,
    Settlement.audit.safe Settlement.audited2 hl.row hl.chosen hl.adjacent,fun _ hz => r.sample hz⟩

theorem select3 (r : View panel3 h m nh) (u : panel3.Works g w t h (bill h m) nh U) :
    Picked g w t h panel3 6199157 3 := by
  have hx := r.read u
  obtain ⟨i,j,hl,hb⟩ := bounds3 (r.meter u) (G:=(panel3.cost h*panel3.slope))
    (by change 3*(h-0)*16095 ≤ 1000*(49*(h-0));omega)
    hx.weights hx.left hx.right
  exact ⟨_,_,i,j,⟨hx,hl,hb⟩,
    Settlement.audit.safe Settlement.audited3 hl.row hl.chosen hl.adjacent,fun _ hz => r.sample hz⟩

theorem select4 (r : View panel4 h m nh) (u : panel4.Works g w t h (bill h m) nh U) :
    Picked g w t h panel4 6199157 4 := by
  have hx := r.read u
  obtain ⟨i,j,hl,hb⟩ := bounds4 (r.meter u) (G:=(panel4.cost h*panel4.slope))
    (by change 3*(h-0)*10751 ≤ 1000*(34*(h-0));omega)
    hx.weights hx.left hx.right
  exact ⟨_,_,i,j,⟨hx,hl,hb⟩,
    Settlement.audit.safe Settlement.audited4 hl.row hl.chosen hl.adjacent,fun _ hz => r.sample hz⟩

end View
open View
def Five (g : Decoders) (w : K) (t : Finset K) (h m : ℕ) :=
  if h ≤ 1208 then
    if 908 ≤ m then Picked g w t h panel0 6199157 0 else
    if 793 ≤ m then Picked g w t h panel1 6292167 1 else
    Picked g w t h panel2 6413170 2
  else if h ≤ 1686 then Picked g w t h panel3 6199157 3 else
    Picked g w t h panel4 6199157 4

open Iris71.Geo.Radial.Quintic
variable {r : Koala73.Protocol.I → K1.K} {f : Decoders} {B V : Polynomial K1.K} {a : ℕ}

/-- One lift determines both the divisor prices and the pressure window. -/
theorem passage_at (hl : 1004 ≤ h) (hu : h ≤ 5526)
    (ch : Chord r g t B V f a w) (agree : ∀ z ∈ t, 178305 ≤ (marks r (g z)).card)
    (he : (a+1004 ≤ B.natDegree ∧ 1004 ≤ B.natDegree+a) ∧ h ≤ B.natDegree+a ∧ B.natDegree ≤ a+h) (hm : m ≤ h)
    (lift : CommonLift g w t h m) : Five g w t h m := by
  obtain ⟨ok,hh⟩ := selection hl hu hm lift.1
  obtain ⟨nh,U,u⟩ := Panel.obtain_layer ok hh hm ch agree he lift.2
  have v : View (panel h m) h m nh := ⟨ok,hh,Donor.hi u⟩
  clear ok hh
  unfold Five
  unfold panel at v u
  split_ifs at v u ⊢
  · have := lift.1; omega
  · exact v.select1 u
  · exact v.select2 u
  · exact v.select3 u
  · exact v.select4 u

theorem passage (hl : 1209 ≤ h) (hu : h ≤ 5526)
    (ch : Chord r g t B V f a w) (agree : ∀ z ∈ t, 178305 ≤ (marks r (g z)).card)
    (he : (a+1004 ≤ B.natDegree ∧ 1004 ≤ B.natDegree+a) ∧ h ≤ B.natDegree+a ∧ B.natDegree ≤ a+h) :
    ∃ m ≤ h, (Catalog.Price5 g w t h m ∧ CommonLift g w t h m) ∧ Five g w t h m := by
  obtain ⟨m,hm,pr,ok,hh,nh,U,u⟩ := supply72 hl hu ch agree he
  refine ⟨m,hm,pr,?_⟩
  have v : View (panel h m) h m nh := ⟨ok,hh,Donor.hi u⟩
  clear ok hh
  unfold Five
  unfold panel at v u
  split_ifs at v u ⊢
  · omega
  · exact v.select1 u
  · exact v.select2 u
  · exact v.select3 u
  · exact v.select4 u
end Atlas71.Physical.Mixed.Numeric
end
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Multi Iris71 Iris71.Geo Iris71.Geo.Radial.Quintic
open Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Auction
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical

def band (h m : ℕ) := if h ≤ 1208 then
    if 908 ≤ m then 0 else if 793 ≤ m then 1 else 2
  else if h ≤ 1686 then 3 else 4

def advance (k : ℕ) := if k = 1 then 6292167 else if k = 2 then 6413170 else 6199157

variable {g f : Decoders} {w : K} {t : Finset K} {r : I → K}
variable {B V : Polynomial K} {a h m : ℕ}

theorem open_five (d : Five g w t h m) :
    band h m ≤ 4 ∧ View.Picked g w t h (panel h m) (advance (band h m)) (band h m) := by
  unfold band panel
  unfold Five at d
  split_ifs at d ⊢ <;> exact ⟨by decide,d⟩

/-- Geometric information used in forming a list of components. All the pricing and
    motion assertions here refer to a single chord and a single selected window. -/
structure Scene (g : Decoders) (w : K) (t : Finset K) (h m : ℕ)
    (N : Net Ω (Fin 5)) (rows : Layers (Dual.val (panel h m).mass)) (i j : Bin) : Prop where
  data : ∃ (r : I → K) (B V : Polynomial K) (f : Decoders) (a : ℕ),
    Chord r g t B V f a w ∧ (∀ z ∈ t, 178305 ≤ (marks r (g z)).card) ∧ (a+1070 ≤ B.natDegree ∧ 1070 ≤ B.natDegree+a) ∧ h ≤ B.natDegree+a ∧ B.natDegree ≤ a+h
  count : 264940000000000000 = t.card
  low : 1004 ≤ h
  high : h ≤ 5526
  simple : m ≤ h
  five : Catalog.Price5 g w t h m ∧ CommonLift g w t h m
  sel : Selection N ((panel h m).cost h*(panel h m).slope) ((panel h m).cost h*1000)
    ((panel h m).slope/1000) rows (advance (band h m)) (Settlement.lane (band h m)) i j
  hits : ∀ z ∈ t, N.top (RingHom.ker (MvPolynomial.aeval (R:=Ω) (point g w z))) = 0

def Collected : Prop :=
  ∀ {g w t h m N rows i j}, Scene g w t h m N rows i j →
    Nonempty (Ledger N ((panel h m).cost h*1000) (panel h m).mass (panel h m).slope (band h m)
      ((panel h m).slope/1000) i j t.card)

theorem exclude72 (hcol : Collected) (c : Chord r g t B V f a w)
    (hn : 264940000000000000 = t.card)
    (agree : ∀ z ∈ t, 178305 ≤ (marks r (g z)).card)
    (lo : a + 1209 ≤ B.natDegree) (hi : B.natDegree ≤ a + 5526) : False := by
  let h := B.natDegree-a
  have hl : 1209 ≤ h := by unfold h;omega
  have hu : h ≤ 5526 := by unfold h;omega
  have he : (a+1004 ≤ B.natDegree ∧ 1004 ≤ B.natDegree+a) ∧ h ≤ B.natDegree+a ∧ B.natDegree ≤ a+h := by unfold h;omega
  obtain ⟨m,hm,pr,hd⟩ := passage hl hu c agree he
  obtain ⟨hk,N,L,i,j,hw,hf,hz⟩ := open_five hd
  have scene : Scene g w t h m N L i j :=
    ⟨⟨r,B,V,f,a,c,agree,by omega⟩,hn,by omega,hu,hm,pr,hw,hz⟩
  obtain ⟨ledger⟩ := hcol scene
  exact (ledger.bound hk hw hf).not_ge hn.le
end Atlas71.Physical.Mixed.Numeric
end
end
end PackQuinticScene

section PackRevisedBoundary
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 22000
namespace Iris71.Certificate.Tangent
open Iris71.Motion
variable {n : ℕ} {a T g ρ X₀ k L : ℚ}

def force (n : ℕ) (a T k : ℚ) : ℚ :=
  T*((n:ℚ)+1+((n:ℚ)-1)*k^2)-2*n*k*a

theorem boundary (hn : n=2 ∨ n=3) (hx : 0 < X₀) (hk : 0 < k) (hu : k ≤ 1)
    (ht : 0 ≤ T) (hρ : X₀*(X₀*(1-k^2))^n ≤ ρ)
    (h₁ : 0 ≤ force n a T k) (h₂ : force n a T k ≤ ((n:ℚ)+1)*(T*(X₀*(1-k^2))))
    (hg : if n=2 then 4*g ≤ 3*X₀+1 else g ≤ X₀)
    (hp : a*(1-X₀)+T*X₀*k ≤ L) :
    ∃ α β, Face n ρ a T g L X₀ 1 (X₀*(1-k^2)) k α β := by
  let m := X₀*(1-k^2)
  let w : ℚ := 2*n*k
  have hn' : 0 < (n:ℚ) := by rcases hn with rfl|rfl <;> norm_num
  have hw : 0 < w := by unfold w;positivity
  have hm : 0 ≤ m := mul_nonneg hx.le (sub_nonneg.mpr (pow_le_one₀ hk.le hu))
  let α := force n a T k / w
  let β := T*m / w
  have ha : 0 ≤ α := div_nonneg h₁ hw.le
  have hb : 0 ≤ β := div_nonneg (mul_nonneg ht hm) hw.le
  have hα : w*α = force n a T k := mul_div_cancel₀ _ hw.ne'
  have hβ : w*β = T*m := mul_div_cancel₀ _ hw.ne'
  have hab : α ≤ ((n:ℚ)+1)*β := by
    apply le_of_mul_le_mul_left _ hw
    rw [hα,mul_left_comm w,hβ]
    exact h₂
  have hc : (if n=2 then capThree α β g else capFour α β g) ≤ α*X₀+β := by
    rcases hn with rfl|rfl
    · rw [if_pos rfl] at hg ⊢
      norm_num at hab
      unfold capThree
      apply le_trans (min_le_right ..)
      apply le_trans (min_le_right ..)
      rw [max_eq_right (by linarith only [hab] : 0 ≤ 3*β-α)]
      linarith only [mul_le_mul_of_nonneg_left hg ha]
    rw [if_neg (by decide : ¬(3:ℕ)=2)] at hg ⊢
    norm_num at hab
    unfold capFour
    rw [max_eq_left (by linarith only [hab] : α-4*β ≤ 0),zero_mul]
    linarith only [mul_le_mul_of_nonneg_left hg ha]
  refine ⟨α,β,hn,hx,by norm_num,hm,by rw [mul_one];exact hρ,hk,ha,hb,?_,?_,?_⟩
  · change _ ≤ w*α
    rw [hα,force,motionSlope]
    field_simp
    exact le_of_eq (by ring)
  · rw [div_one]
    exact hβ.ge
  have hy : w*(a+ (α*X₀+β) - L) ≤ ((n:ℚ)+2)*T*m := by
    rw [mul_sub,mul_add,mul_add,← mul_assoc w α,hα,hβ]
    unfold w force m
    linarith only [mul_le_mul_of_nonneg_left hp hw.le]
  exact (mul_le_mul_of_nonneg_left (sub_le_sub (add_le_add le_rfl hc) le_rfl) hw.le).trans hy
end Iris71.Certificate.Tangent
end
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
namespace Iris71.Certificate.Tangent
open Iris71.Motion
variable {n N i S a T g z x k : ℕ}

def boundaryTest (n N i S a T g z x k : ℕ) : Bool :=
  let h := S^2-k^2
  let d := T*((n+1)*S^2+(n-1)*k^2)
  let b := 2*n*k*a*S
  decide (0 < x ∧ x ≤ S ∧ 0 < k ∧ k ≤ S ∧ g ≤ S ∧
    N*x*(x*h)^n ≤ i*S*(S^3)^n ∧ b ≤ d ∧ d*S ≤ b*S+(n+1)*T*x*h ∧
    (if n=2 then 4*g ≤ 3*x+S else g ≤ x) ∧ a*(S-x)*S+T*x*k ≤ z*S*S)

theorem boundaryTest.sound (hn : n=2 ∨ n=3) (hN : 0 < N) (hs : 0 < S)
    (h : boundaryTest n N i S a T g z x k = true) :
    rat S g ≤ 1 ∧ ∃ X₀ U m k α β, Face n (strip N i) (rat S a) (rat S T) (rat S g)
      (rat S z) X₀ U m k α β := by
  simp only [boundaryTest,decide_eq_true_eq] at h
  obtain ⟨hx,hx',hk,hk',hg,hr,hd,hu,hb,hp⟩ := h
  have h₀ : (0:ℚ) < S := by exact_mod_cast hs
  have h₁ : (0:ℚ) < x := by exact_mod_cast hx
  have h₂ : (0:ℚ) < k := by exact_mod_cast hk
  have h₃ : (0:ℚ) < N := by exact_mod_cast hN
  have hw : k^2 ≤ S^2 := Nat.pow_le_pow_left hk' _
  have h₄ : 1 ≤ n := by omega
  refine ⟨(div_le_one h₀).mpr (by exact_mod_cast hg),rat S x,1,rat S x*(1-(rat S k)^2),rat S k,?_⟩
  apply boundary hn (div_pos h₁ h₀) (div_pos h₂ h₀)
    ((div_le_one h₀).mpr (by exact_mod_cast hk')) (rat_nonneg _ _)
  · have u : (N:ℚ)*x*(x*((S:ℚ)^2-(k:ℚ)^2))^n ≤ i*(S:ℚ)*((S:ℚ)^3)^n := by
      exact_mod_cast show N*x*(x*(S^2-k^2))^n ≤ i*S*(S^3)^n from hr
    unfold strip
    rw [show (x:ℚ)/S*(1-((k:ℚ)/S)^2)=x*((S:ℚ)^2-(k:ℚ)^2)/(S:ℚ)^3 by field_simp,div_pow]
    field_simp
    linarith only [u]
  · have u : 2*(n:ℚ)*k*a*S ≤ T*(((n:ℚ)+1)*S^2+((n:ℚ)-1)*k^2) := by
      exact_mod_cast hd
    unfold force rat
    field_simp
    linarith only [u]
  · have u : T*(((n:ℚ)+1)*S^2+((n:ℚ)-1)*k^2)*S ≤
        2*(n:ℚ)*k*a*S*S+((n:ℚ)+1)*T*x*((S:ℚ)^2-(k:ℚ)^2) := by
      exact_mod_cast hu
    unfold force rat
    field_simp
    linarith only [u]
  · split <;> rename_i he
    · rw [if_pos he] at hb
      have u : 4*(g:ℚ) ≤ 3*x+S := by exact_mod_cast hb
      unfold rat
      field_simp
      linarith only [u]
    rw [if_neg he] at hb
    exact (rat_le hs).mpr hb
  have u : (a:ℚ)*((S:ℚ)-x)*S+T*x*k ≤ (z:ℚ)*S*S := by exact_mod_cast hp
  unfold rat
  field_simp
  linarith only [u]
end Iris71.Certificate.Tangent
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 22000
namespace Iris71.Certificate.Tangent
open Iris71.Motion
variable {n N i S a T g t s δ b v r z Z₀ X₀ U m k α β u p₂ p₃ : ℕ} {Q : ℚ}

/-- A zero U selects the analytic boundary, all other values use the full plane. -/
def boundaryLine (n N i S t s δ b v r a T z Z₀ g p₂ p₃ X₀ U m k α β u : ℕ) : Bool :=
  if U = 0 then decide (z ≤ Z₀) && timedLimit N S t s δ b v r Z₀ g p₂ p₃ i &&
    boundaryTest n N i S a T g (Z₀-z) X₀ k
  else clockLine n N i S t s δ b v r a T z Z₀ g p₂ p₃ X₀ U m k α β u

theorem boundaryLine.sound (hn : n=2 ∨ n=3) (hN : 0 < N) (hS : S=100000000)
    (hs : 0 < s) (hδ : 0 < δ) (hδs : δ ≤ s) (hb : 0 < b) (hr : 0 < r) (hQ : rat r v ≤ Q)
    (h : boundaryLine n N i S t s δ b v r a T z Z₀ g p₂ p₃ X₀ U m k α β u = true) :
    ClockRoute n (rat S t) (rat S s) (rat S δ) (rat S b) Q (strip N i) (rat S a) (rat S T) (rat S z) (rat S Z₀) := by
  unfold boundaryLine at h
  by_cases hu : U = 0
  · rw [if_pos hu] at h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨hz,hc⟩,hf⟩ := h
    have hp : 0 < S := by omega
    obtain ⟨hg,X₁,Y₁,m',k',α',β',f⟩ := boundaryTest.sound hn hN hp hf
    refine ⟨rat_nonneg _ _,rat S g,X₁,Y₁,m',k',α',β',hg,
      fun hR hw P hP => timedLimit.sound hN hS hs hδ hδs hb hr hc hP hQ hR hw,?_⟩
    rwa [← rat_sub hz]
  rw [if_neg hu] at h
  exact clockLine.sound hn hN hS hs hδ hδs hb hr hQ h

end Iris71.Certificate.Tangent
end
end PackRevisedBoundary
