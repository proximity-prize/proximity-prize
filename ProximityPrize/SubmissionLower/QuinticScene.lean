import ProximityPrize.SubmissionLower.QuinticKinetics
import ProximityPrize.SubmissionLower.LegacyPart175
import ProximityPrize.SubmissionLower.Iris7112
import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.TwoPane7112
import ProximityPrize.SubmissionLower.Cross
import ProximityPrize.SubmissionLower.Sky031
import ProximityPrize.SubmissionLower.QuinticBooks0
import ProximityPrize.SubmissionLower.QuinticGrid6
import ProximityPrize.SubmissionLower.RevisedCeiling

set_option linter.all false
set_option Elab.async false

section UnitQuinticScene
namespace Iris71.Geo.Radial.Quintic.Catalog
theorem schedule : Schedule :=
  ⟨⟨col0_1,col1_1,col2_1,col3_1⟩,
   ⟨col0_2,col1_2,col2_2,col3_2⟩,
   ⟨col0_3,col1_3,col2_3,col3_3⟩,
   ⟨col0_4,col1_4,col2_4,col3_4⟩⟩
end Iris71.Geo.Radial.Quintic.Catalog

section
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
noncomputable section
namespace Iris71.Geo.Radial.Quintic
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Catalog
open scoped Classical
variable {g : Decoders} {s : K} {U₀ : Finset K} {h : ℕ}
variable {r : I → K} {B₀ V : Polynomial K} {f : Decoders} {a : ℕ}

/-- Price every light quintic in one chord, with the same motion index and price schedule. -/
theorem quintic_prices (hl : 1033 ≤ h) (hu : h ≤ 5516)
    (ch : Chord r g U₀ B₀ V f a s) (agree : ∀ z ∈ U₀, 178315 ≤ (marks r (g z)).card)
    (he : a+h = B₀.natDegree) :
    ∃ m ≤ h, ((1166 ≤ h ∨ m < 827) → Price5 g s U₀ h m) ∧
      ∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47284+h ≤ τ+2*m → HasMixedLift g s U₀ h τ C :=
  schedule.chord (by omega) hu ch agree he
end Iris71.Geo.Radial.Quintic
end
end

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

section
set_option maxHeartbeats 1300000
namespace Atlas71.Lift
noncomputable section
open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv polyCoeffDeriv_coeff)
open K1 (I K p)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift nodeL seedPair MarkResidues residueAt)
open Koala6971.Order2 (Source2 RawSource2 hasse2 hasse2_add hasse2_mul hasse2_C hasse2_map evalSeedAt)
open Koala7000.Plucker Koala7054.Contact
open scoped Classical

open Koala6971.Order2 (physical2)
open K1 (node)
open K1_13 (OrderAt)
open P0_9_4 (line eval_line coeff_contact order_of_locator_lines)
open FrobeniusLocator (locator locator_natDegree locator_monic locator_eval_zero)
variable {D w t u A₀ A₁ k W m τ C q : ℕ} {P : Source2}
variable {word : I → L} {S T : ℕ} {z : K} {f : Polynomial K}
variable {h a b n v j : ℕ} {Dpole : PoleData h} {Crt : CRTLift Dpole}
variable {U : Polynomial L}

theorem order_motion7 (m₀ : Motion (Dpole.block 0) C q) (m₁ : Motion (Dpole.block 1) C q)
    (hP : P ∈ TriWeightedAmbient D w t u A₀ A₁ k W) (hk : 2 ≤ k)
    (hW : 0 < W) (hp : P ∈ physical2 word S) (hdeg : (liftPoly f).natDegree ≤ k)
    (hits : Finset I) (hcard : T ≤ hits.card)
    (hhits : ∀ j ∈ hits, (liftPoly f).eval (nodeL j) = word j)
    (hres : MarkResidues Dpole z f) (hnode : ∀ i j, (Dpole.block i).eval (nodeL j) ≠ 0)
    (h0 : P ∈ singleBlockPoleSliceSpace Crt 0 n 0)
    (h1 : P ∈ singleBlockPoleSliceSpace Crt 1 n 0)
    (hsize : T+2*q+2 ≤ k+τ) (hl : 7 ≤ C) (hc : C ≤ τ) (hv : v < 7*p)
    (hbase : W+v ≤ S*T + 2*h*n)
    (hcost : τ*m + C*(a+b) ≤ v) :
    OrderAt (specialize (mixed a b P) z) (liftPoly f) (m+1) := by
  let H := m₀.M*m₁.M
  let B := Dpole.block 0^n*Dpole.block 1^n
  have hn₀ := (Dpole.monic 0).ne_zero
  have hn₁ := (Dpole.monic 1).ne_zero
  have hH : H ≠ 0 := mul_ne_zero m₀.ne m₁.ne
  have hB : B ≠ 0 := mul_ne_zero (pow_ne_zero _ hn₀) (pow_ne_zero _ hn₁)
  have hd : B.natDegree = 2*h*n := by
    rw [show B = _ from rfl,Polynomial.natDegree_mul (pow_ne_zero _ hn₀) (pow_ne_zero _ hn₁),
      Polynomial.natDegree_pow,Polynomial.natDegree_pow,Dpole.degree,Dpole.degree]
    ring
  have hn (i : I) : B.eval (nodeL i) ≠ 0 := by
    rw [show B = _ from rfl,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_pow]
    exact mul_ne_zero (pow_ne_zero _ (hnode 0 i)) (pow_ne_zero _ (hnode 1 i))
  obtain ⟨A,hsub,hcardA⟩ := Finset.exists_subset_card_eq hcard
  let R := locator nodeL A
  have hR : R ≠ 0 := (locator_monic nodeL A).ne_zero
  apply order_of_locator_lines _ _ (R*H) (mul_ne_zero hR hH)
  intro V hV j hj
  let U := R * H * V
  have hU : U.natDegree ≤ k+τ := by
    have hlen : R.natDegree = T := (locator_natDegree _ _).trans hcardA
    have hlen' : H.natDegree ≤ 2*q :=
      Polynomial.natDegree_mul_le.trans (by have := m₀.size; have := m₁.size;omega)
    exact Polynomial.natDegree_mul_le.trans (by
      rw [Polynomial.natDegree_mul hR hH,hlen]
      omega)
  have hr : R ∣ U := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hh : H ∣ U := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hz (s : ℕ) : ∀ l d, τ*s+C*(l+d) ≤ v →
      atL ((tangent U)^[s] (mixed l d P)) z (liftPoly f) = 0 := by
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      intro l d hs
      apply zero_order (mixed_amb hP l d) hk hW (mixed_phys hp l d) hdeg A hcardA
        (fun i hi => hhits i (hsub hi)) hB (mul_ne_zero (m₀.weight_ne l) (m₁.weight_ne d))
        hn hr hU (pole_order m₀ m₁ hres h0 h1 hh hc hs ih)
      rw [hd,Polynomial.natDegree_mul (m₀.weight_ne l) (m₁.weight_ne d)]
      have := m₀.weight_cost l
      have := m₁.weight_cost d
      rw [Nat.mul_add] at hs
      omega
  have hjm : j ≤ m := Nat.le_of_lt_succ hj
  have hjt := Nat.mul_le_mul_left τ hjm
  have hjp : j < p := by
    have := Nat.mul_le_mul_right j (hl.trans hc)
    omega
  have he := hz j a b (by omega)
  rw [tangent_value] at he
  exact (mul_eq_zero.mp he).resolve_left (factorial_regular hjp).ne_zero

end
end Atlas71.Lift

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
set_option maxRecDepth 18000
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical.Mixed
open Atlas71.Physical
open Atlas71.Lift
open Koala6971.Order2 (Source2)
open K1_14 (L liftPoly)
open K1_14_1 (PoleData CRTLift nodeL)
open K1_13 (OrderAt)
open Koala7054.Contact (specialize mixed)
open Module Finset
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {r : I → K} {g F : Decoders} {t : Finset K} {B V : Polynomial K}
variable {a h τ C : ℕ} {w : K} {U : Submodule L Source2}
variable {A₀ B₀ : ℕ}
open Atlas71.Crop Atlas71.Crop.Diag Koala7000.Plucker
def principal (S D w P A B h : ℕ) : ℤ :=
  36 * balance h S 178315 (131071+h) D w w (w/2) 0 0 A B +
    ((A:ℤ)+1)*(B+1)*rebate S D w P (131071+h-2*h) (S*178315) 0
theorem obtain_uniform (A₀ B₀ : ℕ) (c : Chord r g t B V F a w)
    (agree : ∀ z ∈ t, 178315 ≤ (marks r (g z)).card)
    (he : a+h = B.natDegree) (hlift : HasMixedLift g w t h τ C)
    {S D W P : ℕ} (fit : Fits S D W P h) (hsplitC : 2*h ≤ C) :
    ∃ U, Donor D W (altitude S D W h) A₀ B₀ g w t h τ C C (principal S D W P A₀ B₀ h) U := by
  obtain ⟨_,hcap,Dpole,⟨Crt⟩,hnode,hres,q,hsize,hsplit⟩ := hlift
  obtain ⟨m₀⟩ := (hsplit 0).motion
  obtain ⟨m₁⟩ := (hsplit 1).motion
  let word : I → L := fun i => algebraMap K L (r i)
  have low := fit.low
  have hi := fit.high
  refine ⟨impose Crt word S D W 0 0,low.trans hsplitC,le_rfl,hcap,hi,?_,?_⟩
  · have hk := fit.stop
    have hp : h < K1.p := by change h < 2130706433; omega
    exact Diag.physical_rank_up (by omega : 0 < h) hp Dpole Crt word S 178315 (131071+h)
      D W 0 0 A₀ B₀ P fit.width fit.diameter fit.size fit.start fit.stop
  intro i ih P hP z hz u v m hm
  have hdeg : (liftPoly (g z)).natDegree ≤ 131071+h := by
    rw [liftPoly,Polynomial.natDegree_map]
    have hh := c.degree z hz
    omega
  have hit : ∀ j ∈ marks r (g z), (liftPoly (g z)).eval (nodeL j) = word j := by
    intro j hj
    have hj' := (Finset.mem_filter.mp hj).2
    dsimp only [liftPoly,nodeL,word]
    rw [Polynomial.eval_map_apply,hj']
  obtain ⟨ha,⟨hp,h₀⟩,h₁⟩ := hP
  exact order_motion7 m₀ m₁ ha (by omega) (by omega) hp hdeg (marks r (g z)) (agree z hz)
    hit (hres z hz) hnode h₀ h₁ hsize (low.trans hsplitC) hcap (ih.trans_le hi)
    (Nat.sub_add_cancel ih.le).le (by rw [mul_add,← add_assoc]; exact hm)


end Atlas71.Physical.Mixed
end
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

def gross (x : Stock) (J A B : ℕ) (h : ℤ) :=
  x.bank J A B h + 36*B*h*((A:ℤ)+x.D)*x.z

theorem gross_le {x : Stock} (hx : x.Verified) (J A B h : ℕ) (ha : 0 < A) (hb : 0 < B)
    (hh : 2*h ≤ 131071+h) :
    gross x J A B h ≤ Mixed.principal x.S x.D x.W J (A-1) (B-1) h := by
  have hc : Fintype.card I = 262144 := Fintype.card_fin _
  unfold gross Stock.bank Mixed.principal balance rebate locBase ambBase
  rw [units,hx.count,hx.degree,hx.index,hx.rank,hc]
  push_cast [Nat.cast_sub hh,Nat.cast_sub ha,Nat.cast_sub hb]
  have hl := mul_le_mul_of_nonneg_left hx.loss (show 0 ≤ 36*((A:ℤ)+B)*h by positivity)
  linarith only [hl]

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
  970 ≤ p.lo ∧ p.lo < p.top ∧ p.top ≤ 5516 ∧
  2*p.J ≤ p.x.W ∧ p.x.W+2*p.J ≤ p.x.D ∧ 2*p.x.S+8*p.J ≤ p.x.W+2*p.x.D ∧
  p.x.D*(131071+p.lo-2*p.lo) ≤ p.x.S*178315+p.x.W ∧
  altitude p.x.S p.x.D p.x.W p.top ≤ 7*K1.p ∧
  1000 ≤ p.slope ∧ 1000*(47284+p.lo-2*p.simple) ≤ p.slope*p.cost p.lo ∧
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
    1000*(47284+h-2*m) ≤ p.slope*p.cost h := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hs,hc,ht,hk,_⟩ := ok.data
  have he : p.cost h = p.cost p.lo + 3*(h-p.lo) := by unfold cost; omega
  have hτ : 47284+h-2*m ≤ (47284+p.lo-2*p.simple)+(h-p.lo) := by omega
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

def Works (p : Panel) (g : Decoders) (w : K) (t : Finset K) (h τ : ℕ) (U : Submodule L Source2) :=
  Donor 88021 28892 (p.height h) 3119999 276799 g w t h τ (p.cost h) (p.cost h)
    (principal p.x.S 88021 28892 p.J 3119999 276799 h) U

theorem funded (ok : p.Ready) (lo : p.lo ≤ h) (hi : h ≤ p.top)
    (u : p.Works g w t h τ U) :
    p.mass * denominator * (p.cost h * 88024) ≤
    100000000 * 6 * finrank L (Mixed.layer 88021 28892 (p.height h) 3119999 276799 U h 0) := by
  have he := earn ok lo hi
  rw [ok.data.1,ok.data.2.1] at he
  apply Int.ofNat_le.mp
  push_cast
  linarith only [he,u.rank]

def layers (ok : p.Ready) (lo : p.lo ≤ h) (hi : h ≤ p.top)
    (u : p.Works g w t h τ U) : Iris71.Layers (p.mass/100000000 : ℚ) where
  n := p.height h
  scale := (p.cost h * 88024 : ℕ)
  R := levelRank (p.height h) U h
  pos := by
    exact_mod_cast (show 0 < p.cost h*88024 by have := u.lo; omega)
  lower := fun i _ => by unfold levelRank; positivity
  upper := by
    intro i hi
    have hd : 0 < (denominator : ℚ) := by exact_mod_cast (show 0 < denominator by decide)
    apply (div_le_iff₀ hd).mpr
    rw [one_mul]
    exact_mod_cast drop_cap (U:=U) hi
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

def panel0 : Panel := ⟨x88021_64486,4817,1135,1165,827,0,11912438,15959⟩
theorem valid0 : panel0.Ready := ⟨valid88021_64486,by decide +kernel⟩
def panel1 : Panel := ⟨x88021_64486,4817,1033,1165,737,69,12176043,16374⟩
theorem valid1 : panel1.Ready := ⟨valid88021_64486,by decide +kernel⟩
def panel2 : Panel := ⟨x88021_64486,4817,1033,1165,0,99,12559854,17484⟩
theorem valid2 : panel2.Ready := ⟨valid88021_64486,by decide +kernel⟩
def panel3 : Panel := ⟨x88021_64487,4786,1166,1643,0,0,12087628,16095⟩
theorem valid3 : panel3.Ready := ⟨valid88021_64487,by decide +kernel⟩
def panel4 : Panel := ⟨x88021_64504,4309,1644,5516,0,0,13747660,11070⟩
theorem valid4 : panel4.Ready := ⟨valid88021_64504,by decide +kernel⟩

variable {r : I → K} {g f : Decoders} {t : Finset K} {w : K} {B V : Polynomial K}
variable {h a m : ℕ} {p : Panel}

def Panel.matches (p : Panel) (h m : ℕ) : Prop :=
  p.lo ≤ h ∧ h ≤ p.top ∧ p.simple ≤ m ∧ 3*p.save+m ≤ h

def bill (h m : ℕ) := 47284+h-2*m

def panel (h m : ℕ) := if h ≤ 1165 then
  if 827 ≤ m then panel0 else if 737 ≤ m then panel1 else panel2
  else if h ≤ 1643 then panel3 else panel4

theorem selection (hl : 1033 ≤ h) (hu : h ≤ 5516) (hm : m ≤ h) (hc : (1166 ≤ h ∨ m < 827)) :
    (panel h m).Ready ∧ (panel h m).matches h m := by
  unfold panel
  split_ifs
  · exact ⟨valid0,by simp [Panel.matches,panel0];omega⟩
  · exact ⟨valid1,by simp [Panel.matches,panel1];omega⟩
  · exact ⟨valid2,by simp [Panel.matches,panel2];omega⟩
  · exact ⟨valid3,by simp [Panel.matches,panel3];omega⟩
  · exact ⟨valid4,by simp [Panel.matches,panel4];omega⟩

theorem Panel.obtain_layer (ok : p.Ready) (hh : p.matches h m) (hm : m ≤ h)
    (ch : Chord r g t B V f a w) (agree : ∀ z ∈ t, 178315 ≤ (marks r (g z)).card)
    (he : a+h = B.natDegree)
    (lif : ∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47284+h ≤ τ+2*m → HasMixedLift g w t h τ C) :
    ∃ U, p.Works g w t h (bill h m) U := by
  obtain ⟨hl,hu,_,hk⟩ := hh
  have fit := Panel.fits ok hl hu
  have stop := ok.data.2.2.2.2.1
  rw [ok.data.1,ok.data.2.1] at fit
  have hc : 2*h+m ≤ p.cost h := by unfold cost;omega
  have he' : p.cost h ≤ bill h m := by unfold cost bill;omega
  have hx := lif (p.cost h) (bill h m) hc he' (by unfold bill;omega)
  exact obtain_uniform 3119999 276799 ch agree he hx fit (by omega)

def CommonLift (g : Decoders) (w : K) (t : Finset K) (h m : ℕ) : Prop :=
  ∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47284+h ≤ τ+2*m → Atlas71.Lift.HasMixedLift g w t h τ C

theorem supply72 (hl : 1166 ≤ h) (hu : h ≤ 5516)
    (ch : Chord r g t B V f a w) (agree : ∀ z ∈ t, 178315 ≤ (marks r (g z)).card)
    (he : a+h = B.natDegree) :
    ∃ m ≤ h, (Catalog.Price5 g w t h m ∧ (1166 ≤ h ∨ m < 827) ∧ CommonLift g w t h m) ∧ (panel h m).Ready ∧ (panel h m).matches h m ∧
      ∃ U, (panel h m).Works g w t h (bill h m) U := by
  obtain ⟨m,hm,pr,lf⟩ := quintic_prices (by omega) hu ch agree he
  obtain ⟨ok,hh⟩ := selection (by omega) hu hm (.inl hl)
  exact ⟨m,hm,⟨pr (.inl hl),.inl hl,lf⟩,ok,hh,Panel.obtain_layer ok hh hm ch agree he lf⟩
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
variable {h i m : ℕ} {U : Submodule L Source2} {p : Panel}
variable {g : Decoders} {t : Finset K} {w z : K}
open Module
def limits : Fin 2 → ℕ := ![3119999,276799]
def weights (p : Panel) (h : ℕ) := loadWeights (p.cost h*p.slope) (p.cost h*1000)
structure View (p : Panel) (h m : ℕ) : Prop where
  ok : p.Ready
  place : p.matches h m
  cap : p.height h ≤ 7*K1.p
namespace View
theorem dominates (s : View p h m) (j : Fin 5) :
    1000 * windowWeights (bill h m) (p.cost h) (p.cost h) j ≤ weights p h j := by
  have hc := Panel.covers s.ok s.place.1 s.place.2.2.1
  rw [mul_comm p.slope] at hc
  fin_cases j <;> simp [weights,windowWeights,loadWeights,bill] <;> first | exact hc | exact (mul_comm _ _).le
theorem le (s : View p h m) (j : Fin 5) : p.cost h*1000 ≤ weights p h j := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hf,_⟩ := s.ok.data
  fin_cases j <;> simp [weights,loadWeights] <;> exact Nat.mul_le_mul_left _ hf
theorem low (s : View p h m) : 7 ≤ p.cost h := by
  have := s.place.1
  have := s.place.2.2.2
  have := s.ok.data.2.2.1
  unfold Panel.cost
  omega
theorem positive (s : View p h m) (j : Fin 5) : 0 < weights p h j := by
  have := s.low
  exact lt_of_lt_of_le (by omega) (s.le j)
def net (s : View p h m) (g : Decoders) (w : K) (t : Finset K) : Net Ω (Fin 5) :=
  filtration slots limits (marks5 g w t) (1000*p.height h) s.positive
theorem valid (s : View p h m) : (s.net g w t).Valid p7000 := by
  intro j
  have hq : p.height h ≤ p7000*p.cost h := by
    have := s.cap
    rw [mul_comm 7] at this
    exact this.trans (Nat.mul_le_mul_left K1.p s.low)
  refine le_trans ?_ (Nat.mul_le_mul_left p7000 (s.le j))
  change 1000*p.height h ≤ _
  rw [mul_comm 1000,mul_assoc p7000 _ 1000 |>.symm]
  exact Nat.mul_le_mul_right 1000 hq
theorem sample (s : View p h m) (hz : z ∈ t) :
    (s.net g w t).top (RingHom.ker (aeval (R:=Ω) (point g w z))) = 0 :=
  sample_top slots limits (marks5 g w t) ⟨z,hz,rfl⟩ (1000*p.height h) s.positive
theorem rank_at (r : View p h m) (s : p.Works g w t h (bill h m) U)
    (hi : i < p.height h) :
    Mixed.drop 88021 28892 (p.height h) 3119999 276799 U h i ≤
      finrank Ω ((r.net g w t).V (1000*(i+1))) := by
  obtain ⟨f,hf,li⟩ := Mixed.choose_layer (U:=U) (D₀:=88021) (W₀:=28892)
    (A₀:=3119999) (B₀:=276799) (h:=h) hi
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
variable {h i m : ℕ} {U : Submodule L Source2} {p : Panel}
variable {g : Decoders} {t : Finset K} {w z : K}
open Module
namespace View
abbrev full (r : View p h m) (g : Decoders) (w : K) (t : Finset K) (i : ℕ) :=
  sections slots limits (marks5 g w t) (weights p h) (1000*(i+1))
theorem bound_at (r : View p h m) (s : p.Works g w t h (bill h m) U) (hi : i < p.height h) :
    levelRank (p.height h) U h i ≤ 6 * (finrank Ω (full r g w t i):ℚ) /
      (92151602049024 * ∏ j, ((limits j:ℚ)+1)) := by
  have hx : (92151602049024 * ∏ j, ((limits j:ℚ)+1)) = (denominator:ℚ) := by
    norm_num [limits,Fin.prod_univ_two,denominator]
  rw [hx,levelRank]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (r.rank_at s hi)) (by norm_num)
theorem five (r : View p h m) (s : p.Works g w t h (bill h m) U) (hi : i < p.height h)
    (hr : 0 < levelRank (p.height h) U h i) :
    ∃ d, LayerData slots limits (full r g w t i) 5 (levelRank (p.height h) U h i) d := by
  have hv := r.bound_at s hi
  refine data_exists MonomialOrder.lex (by simp) (sections_le _ _ _ _ _) ?_ hv
  intro hz
  rw [hz,finrank_bot,Nat.cast_zero,mul_zero,zero_div] at hv
  exact not_lt_of_ge hv hr
theorem three (r : View p h m) (s : p.Works g w t h (bill h m) U) (hi : i < p.height h)
    (hr : 0 < levelRank (p.height h) U h i) :
    ∃ d, LayerData threeSlots (rest orderBoth limits)
      (liftSystem (Generic 2) (generic slots Ω) (full r g w t i)) 3 (levelRank (p.height h) U h i) d :=
  alignBoth.data MonomialOrder.lex (by simp) (sections_le _ _ _ _ _) hr (r.bound_at s hi)
theorem fourS (r : View p h m) (s : p.Works g w t h (bill h m) U) (hi : i < p.height h)
    (hr : 0 < levelRank (p.height h) U h i) :
    ∃ d, LayerData fourSlots (rest orderS limits)
      (liftSystem (Generic 1) (generic slotsS Ω) (full r g w t i)) 4 (levelRank (p.height h) U h i) d :=
  alignS.data MonomialOrder.lex (by simp) (sections_le _ _ _ _ _) hr (r.bound_at s hi)
theorem fourT (r : View p h m) (s : p.Works g w t h (bill h m) U) (hi : i < p.height h)
    (hr : 0 < levelRank (p.height h) U h i) :
    ∃ d, LayerData fourSlots (rest orderT limits)
      (liftSystem (Generic 1) (generic slotsT Ω) (full r g w t i)) 4 (levelRank (p.height h) U h i) d :=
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
variable {h i m : ℕ} {U : Submodule L Source2} {p : Panel}
variable {g : Decoders} {t : Finset K} {w z : K}
open Module
namespace View

variable {μ : ℚ} {rows : Iris71.Layers μ}
structure Pattern (p : Panel) (U : Submodule L Source2) (h : ℕ) {μ : ℚ} (rows : Iris71.Layers μ) : Prop where
  num : rows.n = p.height h
  weight : rows.scale = (p.cost h*88024:ℕ)
  rank : rows.R = levelRank (p.height h) U h

def rowsOf (r : View p h m) (u : p.Works g w t h (bill h m) U) :=
  Panel.layers r.ok r.place.1 r.place.2.1 u

theorem pattern (r : View p h m) (u : p.Works g w t h (bill h m) U) :
    Pattern p U h (r.rowsOf u) := ⟨rfl,rfl,rfl⟩

theorem factor_pos (r : View p h m) : 0 < factor (p.cost h*1000) := by
  have hh : 0 < p.cost h := by have := r.low;omega
  unfold factor; positivity
theorem level (r : View p h m) (link : Pattern p U h rows) (i : ℕ) :
    ((1000*(i+1):ℕ):ℚ)/factor (p.cost h*1000) = rows.level i := by
  rw [Iris71.Layers.level,link.weight,factor]
  have hh : 0 < p.cost h := by have := r.low;omega
  push_cast
  field_simp
  <;> ring
theorem box (r : View p h m) (g w t j) :
    (r.net g w t).V j ≤ boxSpace slots Ω 88021 28892 limits := sections_le _ _ _ _ _
variable {τ κ F : Type} [Fintype τ] [Fintype κ] [Field F] [Algebra Ω F]
variable {E : (Fin 3 ⊕ κ) ≃ τ} {lim : κ → ℕ} {n : ℕ}
variable {π : R →ₐ[Ω] MvPolynomial τ F}
theorem focus (r : View p h m) (link : Pattern p U h rows)
    (hc : ∀ j, liftSystem F π ((r.net g w t).V j) ≤ boxSpace E F 88021 28892 lim)
    (hd : ∀ i < p.height h, 0 < levelRank (p.height h) U h i →
      ∃ d, LayerData E lim (liftSystem F π (full r g w t i)) n (levelRank (p.height h) U h i) d) :
    Focus (r.net g w t) π E lim (factor (p.cost h*1000)) n rows := by
  refine ⟨⟨r.factor_pos,fun j _ => box_enlarge E (hc j) (by decide) (by decide) (fun _ => le_rfl)⟩,?_⟩
  intro i hi hr
  rw [link.num] at hi
  rw [link.rank] at hr ⊢
  obtain ⟨d,hd'⟩ := hd _ hi hr
  exact ⟨1000*(i+1),d,Nat.mul_le_mul_left 1000 hi,r.level link i,hd'⟩
theorem eyesS (r : View p h m) (s : p.Works g w t h (bill h m) U) (link : Pattern p U h rows) :
    Focus (r.net g w t) (generic slotsS Ω) fourSlots (rest orderS limits) (factor (p.cost h*1000)) 4 rows :=
  r.focus link (fun j => alignS.box_le (r.box g w t j)) (fun _ hi => r.fourS s hi)
theorem eyesT (r : View p h m) (s : p.Works g w t h (bill h m) U) (link : Pattern p U h rows) :
    Focus (r.net g w t) (generic slotsT Ω) fourSlots (rest orderT limits) (factor (p.cost h*1000)) 4 rows :=
  r.focus link (fun j => alignT.box_le (r.box g w t j)) (fun _ hi => r.fourT s hi)
theorem eyesBoth (r : View p h m) (s : p.Works g w t h (bill h m) U) (link : Pattern p U h rows) :
    Focus (r.net g w t) (generic slots Ω) threeSlots (rest orderBoth limits) (factor (p.cost h*1000)) 3 rows :=
  r.focus link (fun j => alignBoth.box_le (r.box g w t j)) (fun _ hi => r.three s hi)
theorem eyesAll (r : View p h m) (s : p.Works g w t h (bill h m) U) (link : Pattern p U h rows) :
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
variable {h i m : ℕ} {U : Submodule L Source2} {p : Panel}
variable {g : Decoders} {t : Finset K} {w z : K}
open Module
namespace View
theorem weigh (r : View p h m) (g w t) : Weigh (r.net g w t) (p.cost h*p.slope) (p.cost h*1000) := by
  refine ⟨r.valid,?_,r.le,?_,rfl,rfl⟩
  · intro i
    change weights p h i ≤ _
    obtain ⟨_,_,_,_,_,_,_,_,_,_,hf,_⟩ := r.ok.data
    fin_cases i <;> simp [weights,loadWeights] <;> exact Nat.mul_le_mul_left _ hf
  · intro i;fin_cases i <;> rfl
theorem read (r : View p h m) (u : p.Works g w t h (bill h m) U) :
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

theorem meter (r : View p h m) (u : p.Works g w t h (bill h m) U) :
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

theorem select1 (r : View panel1 h m) (u : panel1.Works g w t h (bill h m) U) :
    Picked g w t h panel1 6292167 1 := by
  have hx := r.read u
  obtain ⟨i,j,hl,hb⟩ := bounds1 (r.meter u) (G:=(panel1.cost h*panel1.slope))
    (by change 3*(h-69)*16374 ≤ 1000*(52*(h-69));omega)
    hx.weights hx.left hx.right
  exact ⟨_,_,i,j,⟨hx,hl,hb⟩,
    Settlement.audit.safe Settlement.audited1 hl.row hl.chosen hl.adjacent,fun _ hz => r.sample hz⟩

theorem select2 (r : View panel2 h m) (u : panel2.Works g w t h (bill h m) U) :
    Picked g w t h panel2 6413170 2 := by
  have hx := r.read u
  obtain ⟨i,j,hl,hb⟩ := bounds2 (r.meter u) (G:=(panel2.cost h*panel2.slope))
    (by change 3*(h-99)*17484 ≤ 1000*(53*(h-99));omega)
    hx.weights hx.left hx.right
  exact ⟨_,_,i,j,⟨hx,hl,hb⟩,
    Settlement.audit.safe Settlement.audited2 hl.row hl.chosen hl.adjacent,fun _ hz => r.sample hz⟩

theorem select3 (r : View panel3 h m) (u : panel3.Works g w t h (bill h m) U) :
    Picked g w t h panel3 6199157 3 := by
  have hx := r.read u
  obtain ⟨i,j,hl,hb⟩ := bounds3 (r.meter u) (G:=(panel3.cost h*panel3.slope))
    (by change 3*(h-0)*16095 ≤ 1000*(49*(h-0));omega)
    hx.weights hx.left hx.right
  exact ⟨_,_,i,j,⟨hx,hl,hb⟩,
    Settlement.audit.safe Settlement.audited3 hl.row hl.chosen hl.adjacent,fun _ hz => r.sample hz⟩

theorem select4 (r : View panel4 h m) (u : panel4.Works g w t h (bill h m) U) :
    Picked g w t h panel4 6199157 4 := by
  have hx := r.read u
  obtain ⟨i,j,hl,hb⟩ := bounds4 (r.meter u) (G:=(panel4.cost h*panel4.slope))
    (by change 3*(h-0)*11070 ≤ 1000*(34*(h-0));omega)
    hx.weights hx.left hx.right
  exact ⟨_,_,i,j,⟨hx,hl,hb⟩,
    Settlement.audit.safe Settlement.audited4 hl.row hl.chosen hl.adjacent,fun _ hz => r.sample hz⟩

end View
open View
def Five (g : Decoders) (w : K) (t : Finset K) (h m : ℕ) :=
  if h ≤ 1165 then
    if 827 ≤ m then Picked g w t h panel0 6199157 0 else
    if 737 ≤ m then Picked g w t h panel1 6292167 1 else
    Picked g w t h panel2 6413170 2
  else if h ≤ 1643 then Picked g w t h panel3 6199157 3 else
    Picked g w t h panel4 6199157 4

open Iris71.Geo.Radial.Quintic
variable {r : Koala73.Protocol.I → K1.K} {f : Decoders} {B V : Polynomial K1.K} {a : ℕ}

/-- One lift determines both the divisor prices and the pressure window. -/
theorem passage (hl : 1166 ≤ h) (hu : h ≤ 5516)
    (ch : Chord r g t B V f a w) (agree : ∀ z ∈ t, 178315 ≤ (marks r (g z)).card)
    (he : a+h = B.natDegree) :
    ∃ m ≤ h, (Catalog.Price5 g w t h m ∧ (1166 ≤ h ∨ m < 827) ∧ CommonLift g w t h m) ∧ Five g w t h m := by
  obtain ⟨m,hm,pr,ok,hh,U,u⟩ := supply72 hl hu ch agree he
  refine ⟨m,hm,pr,?_⟩
  have v : View (panel h m) h m := ⟨ok,hh,Donor.hi u⟩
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

def band (h m : ℕ) := if h ≤ 1165 then
    if 827 ≤ m then 0 else if 737 ≤ m then 1 else 2
  else if h ≤ 1643 then 3 else 4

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
    Chord r g t B V f a w ∧ (∀ z ∈ t, 178315 ≤ (marks r (g z)).card) ∧ a+h=B.natDegree
  count : 264940000000000000 = t.card
  low : 1033 ≤ h
  high : h ≤ 5516
  simple : m ≤ h
  five : Catalog.Price5 g w t h m ∧ (1166 ≤ h ∨ m < 827) ∧ CommonLift g w t h m
  sel : Selection N ((panel h m).cost h*(panel h m).slope) ((panel h m).cost h*1000)
    ((panel h m).slope/1000) rows (advance (band h m)) (Settlement.lane (band h m)) i j
  hits : ∀ z ∈ t, N.top (RingHom.ker (MvPolynomial.aeval (R:=Ω) (point g w z))) = 0

def Collected : Prop :=
  ∀ {g w t h m N rows i j}, Scene g w t h m N rows i j →
    Nonempty (Ledger N ((panel h m).cost h*1000) (panel h m).mass (panel h m).slope (band h m)
      ((panel h m).slope/1000) i j t.card)

theorem exclude72 (hcol : Collected) (c : Chord r g t B V f a w)
    (hn : 264940000000000000 = t.card)
    (agree : ∀ z ∈ t, 178315 ≤ (marks r (g z)).card)
    (lo : a + 1166 ≤ B.natDegree) (hi : B.natDegree ≤ a + 5516) : False := by
  let h := B.natDegree-a
  have hl : 1166 ≤ h := by unfold h;omega
  have hu : h ≤ 5516 := by unfold h;omega
  have he : a+h=B.natDegree := by unfold h;omega
  obtain ⟨m,hm,pr,hd⟩ := passage hl hu c agree he
  obtain ⟨hk,N,L,i,j,hw,hf,hz⟩ := open_five hd
  have scene : Scene g w t h m N L i j :=
    ⟨⟨r,B,V,f,a,c,agree,he⟩,hn,by omega,hu,hm,pr,hw,hz⟩
  obtain ⟨ledger⟩ := hcol scene
  exact (ledger.bound hk hw hf).not_ge hn.le
end Atlas71.Physical.Mixed.Numeric
end
end
end UnitQuinticScene

section UnitRevisedBoundary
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
end UnitRevisedBoundary

section UnitRevisedWave
set_option autoImplicit false
section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 23000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Certificate.Corridor.Auction
open Iris71.Geo Iris71.Motion Finset
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry

/-- A strip uses a clock width directly, or a supporting plane. The clock is
    tested after the proposed exit time only. -/
structure Ray72 where
  x : ℕ
  g : ℕ
  y : ℕ
  v : ℕ
  «X» : ℕ
  U : ℕ
  m : ℕ
  k : ℕ
  α : ℕ
  β : ℕ
  u : ℕ

def Ray72.test (r : Ray72) (d : ℕ) (i : Bin) (a T z j cap : ℕ) : Bool :=
  if cap ≤ r.x then true else
    Tangent.boundaryLine d 1024 j 100000000 215000 i.gap (i.stop-215000) 170000 i.lo 200
      a T z r.x r.g r.y r.v r.«X» r.U r.m r.k r.α r.β r.u

def pass72 (r : ℕ → Ray72) (d M : ℕ) (i : Bin) (a T z : ℕ) («X» : ℕ → ℕ) : Bool :=
  decide (sumN 1024 (fun j => (r j).x) < 1024*M) &&
  allN 1024 (fun j => (r j).test d i a T z j (cell «X» j))

def Witnesses (r : Sequence72) (d M limit : ℕ) (i : Bin) («X» : ℕ → ℕ) : Prop :=
  ∀ j ≤ r.last, r.w j ≤ limit → ∃ f : ℕ → Ray72,
    pass72 f d M i (r.a j) (r.T j) (r.z (j+1)) «X» = true

variable {M G C k : ℕ} {E : ℚ} {D : Interval.Terms E} {L : Layers (value M)} {i j : Bin}
variable {F : Motion} {mode d limit : ℕ} {«X» : ℕ → ℕ} {cut : ℚ} {r : Sequence72} {cfg : DualRate}
variable {ι : Type} {I : Finset ι} {w t N' : ι → ℚ}

theorem Witnesses.ready
    (H : F.Timed cut mode L I w t N' (value 215000) (value i.gap) (value (i.stop-215000))
      (value 170000) (rat 200 i.lo))
    (hD : d = if mode = 3 then 2 else 3)
    (hX : PayTable L 1024 100000000 «X»)
    (hi : i.check = true) (hC : cfg.Valid F 100000000 cut)
    (ok : r.checked i cfg = true) (cap : (∑ l ∈ I, w l) ≤ value limit)
    (paths : Witnesses r d M limit i «X») : r.toRows.Ready 100000000 215000 i.stop I w t := by
  have hs₀ : 0 < 100000000 := by decide
  apply Rows.ready hs₀ ok
  intro b hb hrate
  by_cases hh : r.w b ≤ limit
  · obtain ⟨f,hf⟩ := paths b hb hh
    simp only [pass72,Bool.and_eq_true,decide_eq_true_eq,allN_eq] at hf
    have rate := DualRate.check.sound hs₀ hC hrate
    obtain ⟨hs,hδ,ht,hu⟩ := clock_range hi
    have hδ' : 0 < i.stop - 215000 := by
      by_contra! h
      rw [show i.stop - 215000 = 0 by omega] at hδ
      norm_num [value,rat] at hδ
    have hs' : 0 < i.gap := by
      by_contra! h
      rw [show i.gap = 0 by omega] at hs
      norm_num [value,rat] at hs
    intro J hJ hp hw
    by_contra! hz
    have hl : (1024:ℚ)*value M ≤ ∑ u ∈ range 1024, value (f u).x := by
      have main (u : ℕ) (hu' : u < 1024) :
          L.RelaxedWidth 1024 (strip 1024 u) (value (f u).x) := by
        have hit := hf.2 u hu'
        unfold Ray72.test at hit
        by_cases hu₀ : cell «X» u ≤ (f u).x
        · have v := hX.width.bound u hu'
          have he : value (cell «X» u) ≤ value (f u).x := (rat_le hs₀).mpr hu₀
          exact ⟨rat_nonneg _ _,v.2.imp (fun z => z.trans he) (fun z => Layers.Width.mono L z he)⟩
        rw [if_neg hu₀] at hit
        have hd : d=2 ∨ d=3 := by rw [hD];split <;> simp
        obtain ⟨hv,g,x,y,m,v,α,β,hg,hc,hface⟩ := Tangent.boundaryLine.sound hd (by decide) rfl
          hs' hδ' (Dual.val_le.mp (ht.trans hu)) (by decide) (by decide) le_rfl hit
        exact (H.width rate hJ hw hz.le (strip_nonneg _ _) hD hg hv hc hface).relax
      exact_mod_cast L.integrate_relaxed (by decide : 0<1024) main
    have hsum := rat_lt hs₀ hf.1
    rw [rat_sum] at hsum
    apply hsum.not_ge
    refine le_trans ?_ hl
    unfold value rat
    push_cast
    exact le_of_eq (by ring)
  intro J hJ _ hw
  have hu : (∑ l ∈ J, w l) ≤ ∑ l ∈ I, w l :=
    sum_le_sum_of_subset_of_nonneg hJ (fun l hl _ => H.nonneg l hl)
  exact (hh ((rat_le hs₀).mp (hw.trans (hu.trans cap)))).elim
end Iris71.Certificate.Corridor.Auction
end
section
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Certificate.Corridor.Auction
open Iris71.Geo Iris71.Motion Finset
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry
variable {N : Net Ω (Fin 5)} {M G C k : ℕ} {E : ℚ} {D : Interval.Terms E} {L : Layers (value M)} {i j : Bin}
variable {pool : Finset (Ideal R)} {row : Ideal R → Dual.Entry} {b : Ideal R → Bool}
variable {cost : ℕ → ℕ → Prop} {l : List Bin} {d : Docket}

theorem first_half (A : Ideal R) (axis : Bool) (he : 0 < E) (hp : Parent A axis) :
    (multiplier axis E * degreeG A) / 2 ≤ firstProjection.actual E axis A := by
  change multiplier axis E * degreeG A / 2 ≤
    multiplier axis E * (degreeG A / 2 + firstProjection.I A / (4*firstProjection.β))
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (mult_pos he _).le
  have hi : 0 ≤ firstProjection.I A := div_nonneg
    (mixed_nonneg ((repeat_pair jet_good firstProjection.gu).cons jet_good) hp.size.le) (by norm_num)
  exact le_add_of_nonneg_right (div_nonneg hi (mul_pos (by norm_num) firstProjection.β_pos).le)

theorem total_gh (cert : Limits M k D) (hi : i ∈ Settlement.lane k)
    (sv : WindowSurvey N G C E L) (src : FourSources D N C L i pool row)
    (reg : Register N C E i pool b row) :
    (∑ P ∈ pool, (row P).g) ≤ value 292000000000 ∧
    (∑ P ∈ pool, (row P).h) ≤ value 146000000000 := by
  have base := cert.bound hi src.B reg.stop
  constructor
  · have hg : ∀ P ∈ pool, (row P).g ≤ 2 * (row P).H := by
      intro P hp
      have h₀ : 0 ≤ (row P).H := src.B.nonneg P hp
      unfold Dual.Entry.g
      split
      · rename_i h
        by_cases he : P = ⊥
        · rw [(reg.idle P hp he).1] at h
          contradiction
        have hhalf := first_half P _ sv.scale.large (reg.parent P hp he)
        rw [reg.jet P hp he,reg.first P hp he]
        linarith only [hhalf]
      exact mul_nonneg (by norm_num) h₀
    apply le_trans (sum_le_sum hg)
    rw [← mul_sum]
    norm_num [value,rat]
    linarith only [base]
  have hh : ∀ P ∈ pool, (row P).h ≤ (row P).H := by
    intro P hp
    unfold Dual.Entry.h
    split
    · exact le_rfl
    exact src.B.nonneg P hp
  exact (sum_le_sum hh).trans (base.trans_eq (by norm_num [value,rat]))

def Docket.Complete (d : Docket) (k M : ℕ) (i : Bin) : Prop :=
  (Docket.needed k i 0 = true → Witnesses d.jet 2 M 292000000000 i (d.parcel.cap i)) ∧
  (Docket.needed k i 1 = true → Witnesses d.front 3 M 146000000000 i (d.parcel.cap i))

theorem Docket.Complete.receipt (h : d.Complete k M i) (ok : d.ok k M i D = true)
    (cert : Limits M k D) (hi : i ∈ Settlement.lane k)
    (sv : WindowSurvey N G C E L) (loc : Located N C L cost l i j)
    (src : FourSources D N C L i pool row) (reg : Register N C E i pool b row)
    (a : Lot) (ha : a ∈ (fees k i).lots) (hs : WindowRows.serves k i a.slot = false) :
    GridBound pool row a := by
  simp only [Docket.ok,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨hc,hg⟩,hh⟩,hfees⟩ := ok
  have cap := total_gh cert hi sv src reg
  have paid := WindowRows.pay (p:=d.parcel) sv loc hc
  have good : a.affords (d.get a.slot).toRows = true := by
    have he := List.all_eq_true.mp hfees a ha
    simpa only [hs,Bool.false_eq_true,if_false] using he
  have need : Docket.needed k i a.slot = true := by
    unfold Docket.needed
    rw [hs,Bool.and_eq_true,List.any_eq_true]
    exact ⟨rfl,a,ha,by simp⟩
  refine ⟨(d.get a.slot).last,fun j => value ((d.get a.slot).w j),
    fun j => value ((d.get a.slot).z j),value 215000,value i.stop,?_,?_,Lot.cost good⟩
  · match he : a.slot with
    | 0 =>
      rw [he] at need
      rw [ite_eq_left need] at hg
      exact Witnesses.ready src.jet rfl paid loc.valid D.gv hg cap.1 (h.1 need)
    | 1 =>
      rw [he] at need
      rw [ite_eq_left need] at hh
      exact Witnesses.ready src.plane rfl paid loc.valid D.hv hh cap.2 (h.2 need)
    | s+2 =>
      rw [he] at hs
      contradiction
  refine ⟨?_,reg.time,reg.stop⟩
  match a.slot with
  | 0 => exact src.jet.nonneg
  | 1 => exact src.plane.nonneg
  | 2 => exact src.B.nonneg
  | _+3 => exact src.J.nonneg
end Iris71.Certificate.Corridor.Auction
end
end UnitRevisedWave

section UnitRevisedRegister
set_option autoImplicit false
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo
open scoped Classical
variable {N : Net Ω (Fin 5)} {G C M : ℕ} {E : ℚ} {rows : Layers (value M)}
variable {g : Decoders} {w : K} {Γ Δ : Finset K} {cut : K → Ideal R} {i j : Bin}
namespace Regular
variable (q : Regular N C i j g w Γ Δ cut)
include q

def children : Auction.Children N C i j where
  nodes := kids Δ cut
  dim := rankKid
  hours := fun a => closeTime i N C (seating N C i a) - value 215000
  separate := fun a ha b hb => (q.kid ha).1.antichain (q.kid hb).1
  valid := fun _ ha => (q.kid ha).2.2.2
  later := by
    intro a ha
    obtain ⟨h,h₁,h₂,_⟩ := q.kid ha
    exact (seated N C i a).later h h₁ h₂
  nonneg := by
    intro a ha
    obtain ⟨h,_,h₂,_⟩ := q.kid ha
    have ht := (seated N C i a).low q.time h h₂
    exact sub_nonneg.mpr ((show value 215000 ≤ value 900000 by norm_num [value,rat]).trans ht.le)
  stop := by
    intro a _
    have hc : 215000 ≤ i.stop := by
      have ht := q.time
      norm_num [value,rat] at ht
      by_contra! hh
      have hm : (i.stop:ℚ) < 215000 := by exact_mod_cast hh
      linarith
    refine (sub_le_sub ((seated N C i a).high q.time) le_rfl).trans ?_
    unfold value rat
    rw [Nat.cast_sub hc,sub_div]

theorem node_paid (E : ℚ) :
    (∑ a ∈ kids Δ cut, firstProjection.payment E (value 170000)
      (closeTime i N C (seating N C i a)-value 215000) a (rankKid a)) =
      q.children.due firstProjection E := rfl

theorem count_bags :
    (∑ a ∈ sponsors N C i Δ cut, ((fiber Δ (home N C i cut) a).card:ℚ)) = Δ.card := by
  exact fiber_sum _ _ fun _ hv => mem_insert_of_mem (mem_image_of_mem _ hv)
end Regular
end Iris71.Certificate.Corridor.Section
end
end

section
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Multi Iris71 Iris71.Geo
open Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Auction
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {g : Decoders} {w : K} {t : Finset K} {h m : ℕ}
variable {N : Net Ω (Fin 5)} {rows : Layers (Dual.val (panel h m).mass)} {i j : Bin}
theorem audit_panel (h m : ℕ) (hl : 1033 ≤ h) :
    Settlement.audit (panel h m).mass (panel h m).slope
      (Settlement.price (band h m)) (Settlement.lane (band h m)) = true := by
  unfold band panel
  split_ifs
  · exact Settlement.audited0
  · exact Settlement.audited1
  · exact Settlement.audited2
  · exact Settlement.audited3
  · exact Settlement.audited4
theorem Scene.safe (s : Scene g w t h m N rows i j) :
    (Settlement.mkFrame (panel h m).mass (panel h m).slope i j).safe (Settlement.price (band h m) i) :=
  Settlement.audit.safe (audit_panel h m s.low) s.sel.located.row s.sel.located.chosen s.sel.located.adjacent
theorem Scene.assignment (s : Scene g w t h m N rows i j) :
    ∃ cut, Section.Assignment N ((panel h m).cost h*1000) (Section.gateTime j) g w t cut :=
  Section.chooseCut _ _ s.hits
end Atlas71.Physical.Mixed.Numeric
end
end
end UnitRevisedRegister

section UnitRevisedCash
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor
namespace Settlement.Frame
variable {d : Frame} {cost : ℕ}
theorem start_pos : 0 < Settlement.last := by norm_num [Settlement.last]
theorem mid_pos : Settlement.last < Settlement.mid := by norm_num [Settlement.last,Settlement.mid]
theorem scale_pos : 0 < Settlement.scale := by norm_num [Settlement.scale]
theorem house_pos : 0 < Settlement.H := by norm_num [Settlement.H,Settlement.A,Settlement.B,Settlement.V]
theorem ordered (s : d.safe cost) :
    Settlement.last < d.cut ∧ d.cut < d.gate ∧ d.stop < d.gate ∧ 0 < d.stop ∧ 0 < d.gate := by
  obtain ⟨_,_,hm,hs,_⟩ := s
  unfold cut at *
  exact ⟨mid_pos.trans (hm.trans hs),by linarith,by linarith, start_pos.trans (mid_pos.trans hm),
    by linarith only [hm,hs,start_pos,mid_pos]⟩
theorem points_allow (s : d.safe cost) :
    H*d.slope^3/(Settlement.last*Settlement.start*Settlement.mid*d.gate) ≤ d.j*scale := by
  obtain ⟨h₁,h₂,_,_,_⟩ := ordered s
  have hc := start_pos.trans h₁
  have he := s.1
  have hh := house_pos
  have ht : 0 < Settlement.last*Settlement.start*Settlement.mid :=
    by norm_num [Settlement.last,Settlement.start,Settlement.mid]
  have hm := mul_le_mul_of_nonneg_right (le_max_left d.points (2*d.curves)) scale_pos.le
  rw [points,div_mul_cancel₀ _ scale_pos.ne'] at hm
  exact le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_left h₂.le ht.le)) hm
theorem curves_allow (s : d.safe cost) :
    2*(H*d.slope^2*710000000/(d.gate-Settlement.last)) ≤ d.j*scale := by
  obtain ⟨h₁,h₂,_,_,_⟩ := ordered s
  have hh := house_pos
  have hm := mul_le_mul_of_nonneg_right (le_max_right d.points (2*d.curves)) scale_pos.le
  rw [curves,mul_assoc,div_mul_cancel₀ _ scale_pos.ne'] at hm
  exact le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity)
    (sub_pos.mpr h₁) (by linarith only [h₂])) (by norm_num)) hm
theorem reserve_allow (s : d.safe cost) :
    0 ≤ d.reserve ∧
    371882391*(H*d.slope) ≤ d.reserve*scale*(d.gate-d.stop) ∧
    6700000*(H*d.slope^2) ≤ d.reserve*scale*(d.gate-d.stop) := by
  have hg := sub_pos.mpr (ordered s).2.2.1
  have he := s.1
  have hs := scale_pos
  have hh := house_pos
  have hu : d.coeff*H*d.slope/scale/(d.gate-d.stop) ≤ d.reserve := le_max_left _ _
  have hc : 371882391 ≤ d.coeff := le_max_left _ _
  have hc' : 6700000*d.slope ≤ d.coeff := le_max_right _ _
  have hv : 0 < d.coeff := by linarith only [hc]
  refine ⟨le_trans (by positivity) hu,?_⟩
  have hw := (div_le_iff₀ hs).mp ((div_le_iff₀ hg).mp hu)
  constructor
  · linarith only [hw,mul_le_mul_of_nonneg_right hc (mul_pos hh he).le]
  linarith only [hw,mul_le_mul_of_nonneg_right hc' (mul_pos hh he).le]
theorem blend_first (s : d.safe cost) :
    d.j*scale*(1673/10000) ≤ d.j*d.blend 0*scale*(d.mass-d.gate+1673/10000*d.gate) := by
  have hm := sub_pos.mpr s.2.2.2.2.1
  have hg := (ordered s).2.2.2.2
  have hb : 0 < d.mass-d.gate+1673/10000*d.gate := by positivity
  unfold blend frac
  rw [sub_zero]
  exact le_of_eq (by field_simp)
theorem blend_second (s : d.safe cost) :
    d.reserve*(1673/10000) ≤ d.reserve*d.blend d.stop*
      (d.mass-d.gate+1673/10000*(d.gate-d.stop)) := by
  have hm := sub_pos.mpr s.2.2.2.2.1
  have hg := sub_pos.mpr (ordered s).2.2.1
  have hb : 0 < d.mass-d.gate+1673/10000*(d.gate-d.stop) := by positivity
  unfold blend frac
  exact le_of_eq (by rw [mul_assoc,div_mul_cancel₀ _ hb.ne'])
theorem mass_upper {M E : ℕ} {i j : Bin} (s : (mkFrame M E i j).safe cost) :
    (mkFrame M E i j).mass < value M := by
  have h := (ordered s).2.2.2.2.trans s.2.2.2.2.1
  cases M with
  | zero => norm_num [mkFrame,value,rat] at h
  | succ m => norm_num [mkFrame,value,rat];linarith
end Settlement.Frame
end Iris71.Certificate.Corridor
end
end UnitRevisedCash

section UnitRevisedPayment
set_option autoImplicit false
section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000
namespace Iris71.Certificate.Corridor.Auction
open Finset
def ceiling (n d : ℕ) := (n + d - 1) / d

/-- Upper bounds on the jet moments in the three exceptional ranges. -/
def quota (group horizon : ℕ) :=
  match group with
  | 4 | 5 => if horizon = 5200000 then 13000000000000000 else 0
  | 1 => if horizon = 5400000 then 12175514329490000 else
         if horizon = 5000000 then 10270927734375000 else 0
  | 2 => if horizon = 5600000 then 15759884622465000 else 0
  | 3 => if horizon = 5400000 then 10941160156250000 else 0
  | _ => 0

variable {ι : Type*} {I : Finset ι} {r : ι → Dual.Entry}
variable {a : Lot} {n k : ℕ}

theorem ceil_ge (x d : ℕ) (hd : 0 < d) : x ≤ ceiling x d * d := by
  have h := Nat.mod_add_div (x+d-1) d
  have h' := Nat.mod_lt (x+d-1) hd
  rw [ceiling,Nat.mul_comm]
  omega

theorem sum_steps (h : a.Full I r) (hd : 0 < a.denom)
    (hi : (∑ i ∈ I, a.pay (r i)) ≤ budget n) :
    (∑ i ∈ I, a.units (r i))*a.denom ≤ (a.steps+1)*n := by
  have bound (i : ι) (h' : i ∈ I) :
      (a.units (r i):ℚ)*budget a.denom ≤ ((a.steps:ℚ)+1)*a.pay (r i) := by
    by_cases hu : a.units (r i) = 0
    · rw [hu,Nat.cast_zero,zero_mul]
      exact mul_nonneg (by positivity) (h.1 i h')
    have hlt : a.units (r i) < ⌈(((a.steps:ℚ)+1)*a.pay (r i)/budget a.denom)⌉₊ := by
      unfold Lot.units at *
      omega
    exact ((lt_div_iff₀ (by unfold budget;positivity : 0 < budget a.denom)).mp
      (Nat.lt_ceil.mp hlt)).le
  have hq := sum_le_sum bound
  rw [← sum_mul,← Nat.cast_sum,← mul_sum] at hq
  have hx := hq.trans (mul_le_mul_of_nonneg_left hi (by positivity))
  apply (Nat.cast_le (α:=ℚ)).mp
  unfold budget at hx
  push_cast at hx ⊢
  linarith only [hx]

def squeeze (a : Lot) (n : ℕ) :=
  if a.steps = 0 then a.weight*ceiling n 100000000
  else ceiling (a.weight*100000000*n*(a.steps+1)) (a.denom*a.steps)

theorem shrink (h : a.Full I r) (hd : 0 < a.denom)
    (hi : (∑ i ∈ I, a.pay (r i)) ≤ budget n) :
    (∑ i ∈ I, a.collect (r i)) ≤ budget (squeeze a n) := by
  unfold Lot.collect squeeze
  by_cases hs : a.steps=0
  · simp only [hs,ite_true,← mul_sum]
    refine le_trans (mul_le_mul_of_nonneg_left hi (Dual.val_nn _)) ?_
    have hu := Nat.cast_le (α:=ℚ) |>.mpr (Nat.mul_le_mul_left a.weight (ceil_ge n 100000000 (by decide)))
    unfold value rat budget
    push_cast at hu ⊢
    linarith only [hu]
  simp only [hs,ite_false,← sum_div,← mul_sum,← Nat.cast_sum]
  apply (div_le_iff₀ (by positivity : (0:ℚ) < a.steps)).mpr
  have hh := Nat.mul_le_mul_left (a.weight*100000000) (sum_steps h hd hi)
  have hc := ceil_ge (a.weight*100000000*n*(a.steps+1)) (a.denom*a.steps)
    (Nat.mul_pos hd (Nat.pos_of_ne_zero hs))
  have hl : a.weight*100000000*(∑ i ∈ I, a.units (r i)) ≤
      ceiling (a.weight*100000000*n*(a.steps+1)) (a.denom*a.steps)*a.steps := by
    apply Nat.le_of_mul_le_mul_right _ hd
    rw [mul_assoc,show ceiling _ _ * a.steps * a.denom =
      ceiling (a.weight*100000000*n*(a.steps+1)) (a.denom*a.steps)*(a.denom*a.steps) by ring]
    exact hh.trans (by rw [show a.weight*100000000*((a.steps+1)*n) =
      a.weight*100000000*n*(a.steps+1) by ring];exact hc)
  have hu := (Nat.cast_le (α:=ℚ)).mpr hl
  unfold value rat budget
  push_cast at hu ⊢
  linarith only [hu]

def group (lane : ℕ) (i : Bin) := if lane = 0 then
  if i.lo = 4830 ∨ i.lo = 5380 ∨ i.lo = 5570 then 4 else
  if i.lo = 6600 ∨ i.lo = 6630 ∨ i.lo = 6760 then 5 else
  if 5650 ≤ i.lo ∧ i.lo ≤ 6190 then 1 else
  if 6220 ≤ i.lo ∧ i.lo ≤ 6570 then 2 else
  if 6820 ≤ i.lo ∧ i.lo ≤ 6960 then 3 else 0
  else 0

def Lot.trimmed (g : ℕ) (a : Lot) :=
  if a.slot=0 ∧ 0 < quota g a.stop then min a.price (squeeze a (quota g a.stop)) else a.price

def Lot.Trim (a : Lot) (g : ℕ) (I : Finset ι) (r : ι → Dual.Entry) : Prop :=
  a.slot=0 → 0 < quota g a.stop → (∑ i ∈ I, a.pay (r i)) ≤ budget (quota g a.stop)

theorem Lot.trim_bound {g : ℕ} (ha : a.Full I r) (hd : 0 < a.denom) (hr : a.Trim g I r) :
    ∑ i ∈ I, a.collect (r i) ≤ budget (a.trimmed g) := by
  unfold trimmed
  split
  · rename_i h
    rcases le_total a.price (squeeze a (quota g a.stop)) with hy|hy
    · rw [min_eq_left hy]
      exact total ha hd
    rw [min_eq_right hy]
    exact shrink ha hd (hr h.1 h.2)
  exact total ha hd

theorem lots_trim {g : ℕ} {l : List Lot}
    (h : ∀ a ∈ l, a.Full I r) (hd : ∀ a ∈ l, 0 < a.denom) (he : ∀ a ∈ l, a.Trim g I r) :
    ∑ i ∈ I, (l.map (fun a => a.collect (r i))).sum ≤ budget (l.map (Lot.trimmed g)).sum := by
  induction l with
  | nil => simp [budget]
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,sum_add_distrib]
    rw [show budget (a.trimmed g+(l.map (Lot.trimmed g)).sum) =
      budget (a.trimmed g)+budget (l.map (Lot.trimmed g)).sum by unfold budget;push_cast;ring]
    exact add_le_add (Lot.trim_bound (h a (by simp)) (hd a (by simp)) (he a (by simp)))
      (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) (fun x hx => hd x (List.mem_cons_of_mem _ hx))
        (fun x hx => he x (List.mem_cons_of_mem _ hx)))

def Scheme.thin (s : Scheme) (g upper : ℕ) :=
  s.main * upper * 500000 + (s.lots.map (Lot.trimmed g)).sum

theorem Scheme.thin_bound {s : Scheme} {upper limit g : ℕ} (hs : s.valid upper limit = true)
    (hc : s.Covers I r) (hq : (∑ i ∈ I, (r i).Q) ≤ rat 200 upper)
    (hr : ∀ a ∈ s.lots, a.Trim g I r) :
    ∑ i ∈ I, (r i).N ≤ budget (s.thin g upper) := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hs
  apply le_trans (sum_le_sum hc.2)
  unfold charge
  rw [sum_add_distrib,← mul_sum]
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left hq (Dual.val_nn s.main))
    (lots_trim hc.1 hs.2 hr)) ?_
  unfold budget value rat thin
  push_cast
  exact le_of_eq (by ring)

open Settlement
def wide (d : Frame) := d.bill - d.trim +
  max d.trim (max (Frame.four 6-2435/1000*d.pay) (Frame.four 7-2499/1000*d.pay))

def adjust (k M E : ℕ) (i j : Bin) :=
  budget ((fees k i).thin (group k i) i.hi) + wide (mkFrame M E i j) < 26494/100
instance (k M E : ℕ) (i j : Bin) : Decidable (adjust k M E i j) := by unfold adjust;infer_instance

def testWindow (k M E : ℕ) := (lane k).all fun i => (lane k).all fun j =>
  if i.lo = j.lo ∨ i.hi = j.lo then decide (adjust k M E i j) else true

theorem adjust_of_test {k M E : ℕ} {i j : Bin}
    (ok : testWindow k M E = true) (hi : i ∈ lane k) (hj : j ∈ lane k)
    (adjacent : i = j ∨ i.hi = j.lo) :
    adjust k M E i j := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp ok i hi) j hj
  have he : i.lo = j.lo ∨ i.hi = j.lo := adjacent.imp (fun h => congrArg Bin.lo h) id
  simpa only [ite_eq_left he,decide_eq_true_eq] using h

set_option maxRecDepth 36000
set_option maxHeartbeats 4000000
theorem tight0 : testWindow 0 11912438 15959 = true := by decide +kernel
theorem tight1 : testWindow 1 12176043 16374 = true := by decide +kernel
theorem tight2 : testWindow 2 12559854 17484 = true := by decide +kernel
theorem tight3 : testWindow 3 12087628 16095 = true := by decide +kernel
theorem tight4 : testWindow 4 13747660 11070 = true := by decide +kernel

end Iris71.Certificate.Corridor.Auction
end

section
set_option maxHeartbeats 2100000
set_option maxRecDepth 22000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Auction
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open Iris71.Geo Iris71.Dual
open scoped Classical
variable {M C G : ℕ} {N : Net Ω (Fin 5)} {E : ℚ} {L : Layers (value M)}
variable {k f : ℕ} {i j : Bin}
structure Statement (N : Net Ω (Fin 5)) (C M slope k : ℕ) (E : ℚ) (i j : Bin) (card : ℕ) where
  children : Children N C i j
  roots : Finset (Ideal R)
  row : Ideal R → Entry
  credit : (∑ a ∈ roots, (row a).Q) ≤ children.due firstProjection E
  grid : ∀ a ∈ (fees k i).lots, GridBound roots row a
  quotes : ∀ a ∈ roots, ∃ x : Quote, x.Applies (row a) ∧ 10000000000000000 ≤ x.score (fees k i)
  loss : (card:ℚ)/Settlement.scale ≤ (∑ a ∈ roots, (row a).N)+(Settlement.mkFrame M slope i j).bill ∨
    ((card:ℚ)/Settlement.scale ≤ (∑ a ∈ roots, (row a).N)+wide (Settlement.mkFrame M slope i j)) ∧
    (∀ b ∈ (fees k i).lots, b.Trim (group k i) roots row)

theorem Statement.bound {slope card : ℕ} (a : Statement N C M slope k E i j card) (hk : k ≤ 4)
    (s : Selection N G C E L f (Settlement.lane k) i j)
    (hf : (Settlement.mkFrame M slope i j).safe (Settlement.price k i)) :
    (ok : testWindow k M slope = true) → card < 264940000000000000 := by
  intro ok
  have hq := (max_lt_iff.mp (a.children.both s)).1
  have hv := verified k hk i s.located.row
  have cover : (fees k i).Covers a.roots a.row := by
    constructor
    · intro b hb
      obtain ⟨n,w,ℓ,lo,hi,hg,hm,hc⟩ := a.grid b hb
      exact Lot.of_grid hg hm hc
    intro b hb
    obtain ⟨x,hx,hc⟩ := a.quotes b hb
    exact Quote.charge hx hv hc
  have hu := a.credit.trans hq.le
  rcases a.loss with he|⟨he,ht⟩
  · exact Scheme.below hv cover hu hf he
  have hw := adjust_of_test ok s.located.row s.located.chosen s.located.adjacent
  have ht' := Scheme.thin_bound hv cover hu ht
  apply (Nat.cast_lt (α:=ℚ)).mp
  unfold adjust at hw
  unfold Settlement.scale at he
  push_cast
  linarith only [ht',he,hw]
end Iris71.Certificate.Corridor.Auction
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

variable {g f : Decoders} {w : K} {t : Finset K} {r : I → K}
variable {B V : Polynomial K} {a h m : ℕ}

theorem adjusted (h m : ℕ) (hl : 1033 ≤ h) :
    testWindow (band h m) (panel h m).mass (panel h m).slope = true := by
  unfold band panel
  split_ifs
  · exact tight0
  · exact tight1
  · exact tight2
  · exact tight3
  · exact tight4
def Accounted72 : Prop :=
  ∀ {g w t h m N rows i j}, Scene g w t h m N rows i j →
    Nonempty (Statement N ((panel h m).cost h*1000) (panel h m).mass (panel h m).slope (band h m)
      ((panel h m).slope/1000) i j t.card)

theorem exclude_accounted (hcol : Accounted72) (c : Chord r g t B V f a w)
    (hn : 264940000000000000 = t.card)
    (agree : ∀ z ∈ t, 178315 ≤ (marks r (g z)).card)
    (lo : a + 1166 ≤ B.natDegree) (hi : B.natDegree ≤ a + 5516) : False := by
  let h := B.natDegree-a
  have hl : 1166 ≤ h := by unfold h;omega
  have hu : h ≤ 5516 := by unfold h;omega
  have he : a+h=B.natDegree := by unfold h;omega
  obtain ⟨m,hm,pr,hd⟩ := passage hl hu c agree he
  obtain ⟨hk,N,L,i,j,hw,hf,hz⟩ := open_five hd
  have scene : Scene g w t h m N L i j :=
    ⟨⟨r,B,V,f,a,c,agree,he⟩,hn,by omega,hu,hm,pr,hw,hz⟩
  obtain ⟨ledger⟩ := hcol scene
  exact (ledger.bound hk hw hf (adjusted h m (by omega))).not_ge hn.le
end Atlas71.Physical.Mixed.Numeric
end
end
end UnitRevisedPayment

section UnitRevisedCredit
set_option autoImplicit false
section
set_option maxHeartbeats 3400000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Auction
open Finset Settlement Iris71.Dual
open scoped Classical
variable {ι : Type} {I : Finset ι} {r : ι → Dual.Entry} {s : Scheme}

def spare (k : ℕ) := (lane k).all fun i => decide (100000000 ≤ (fees k i).main)
theorem spare_value {k : ℕ} (hk : k ≤ 4) {i : Bin} (hi : i ∈ lane k) : 1 ≤ value (fees k i).main := by
  have h : spare k = true := by interval_cases k <;> decide +kernel
  have hv : 100000000 ≤ (fees k i).main := of_decide_eq_true (List.all_eq_true.mp h i hi)
  exact (show (1:ℚ) ≤ value 100000000 by norm_num [value,rat]).trans (Dual.val_le.mpr hv)

theorem combined {upper : ℕ} {x : ℚ} {y : ℕ} (hc : s.Covers I r)
    (h₀ : 1 ≤ value s.main) (hx : 0 ≤ x)
    (hq : (∑ i ∈ I, (r i).Q)+x ≤ rat 200 upper)
    (hl : (∑ i ∈ I, (s.lots.map (fun a => a.collect (r i))).sum) ≤ budget y) :
    (∑ i ∈ I, (r i).N) + x ≤ budget (s.main * upper * 500000 + y) := by
  have hu := sum_le_sum hc.2
  unfold Scheme.charge at hu
  rw [sum_add_distrib,←mul_sum] at hu
  have hh := mul_le_mul_of_nonneg_left hq (show 0 ≤ value s.main from Dual.val_nn s.main)
  have he := mul_le_mul_of_nonneg_right h₀ hx
  have hy : value s.main * rat 200 upper + budget y = budget (s.main * upper * 500000 + y) := by
    unfold budget value rat;push_cast;ring
  rw [←hy]
  linarith only [hu,hh,he,hl]

theorem weighted {k M e : ℕ} {i j : Bin} {card : ℕ} {x : ℚ}
    (hk : k ≤ 4) (hi : i ∈ lane k) (hj : j ∈ lane k) (hadj : i=j ∨ i.hi=j.lo)
    (hs : (mkFrame M e i j).safe (price k i)) (ok : testWindow k M e = true)
    (hc : (fees k i).Covers I r)
    (hx : 0 ≤ x) (hq : (∑ a ∈ I, (r a).Q)+x ≤ rat 200 i.hi)
    (loss : (card:ℚ)/scale ≤ (∑ a ∈ I, (r a).N) + x + (mkFrame M e i j).bill ∨
      ((card:ℚ)/scale ≤ (∑ a ∈ I, (r a).N) + x + wide (mkFrame M e i j)) ∧
      (∀ b ∈ (fees k i).lots, b.Trim (group k i) I r)) :
    card < 264940000000000000 := by
  have hv := verified k hk i hi
  simp only [Scheme.valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hv
  have hu (y : ℕ) := combined (y:=y) hc (spare_value hk hi) hx hq
  apply (Nat.cast_lt (α:=ℚ)).mp
  push_cast
  rcases loss with he|⟨he,ht⟩
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,hb⟩ := hs
    have hr : (∑ a ∈ I, (r a).N) + x ≤ budget (price k i) := by
      rw [← hv.1]
      exact hu _ (Scheme.total_lots hc.1 hv.2)
    unfold budget at hr
    unfold Settlement.scale at he
    linarith only [hr,hb,he]
  have hw := adjust_of_test ok hi hj hadj
  have hr : (∑ a ∈ I, (r a).N) + x ≤ budget ((fees k i).thin (group k i) i.hi) :=
    hu _ (lots_trim hc.1 hv.2 ht)
  unfold adjust at hw
  unfold Settlement.scale at he
  linarith only [hr,he,hw]
end Iris71.Certificate.Corridor.Auction
end
end
end UnitRevisedCredit
