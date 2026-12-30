import ProximityPrize.SubmissionLower.Sky031
import ProximityPrize.SubmissionLower.Sky040
import ProximityPrize.SubmissionLower.Sky046
import ProximityPrize.SubmissionLower.North055

set_option linter.all false
set_option Elab.async false

section UnitCross
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

/- Removing the common divisor before restricting seed variables keeps the
   first mixed degree and allows the surviving seed width to be counted. -/
noncomputable section
namespace Atlas71.Multi
open Module Finset MvPolynomial Koala73.Geometry
open scoped Classical Pointwise

variable {σ τ ι κ ν K : Type} [Field K] [Fintype σ] [Fintype τ]
  [Fintype ι] [Fintype κ] [Fintype ν]
variable {V : Submodule K (MvPolynomial σ K)} {c f : MvPolynomial σ K}
variable {E : (Fin 3 ⊕ ι) ≃ σ} {F : (Fin 3 ⊕ κ) ≃ τ}
variable {e : (τ ⊕ ν) ≃ σ} {j : (κ ⊕ ν) ≃ ι}

theorem Primitive.projected [Infinite K] (h : Primitive V) (e : (τ ⊕ ν) ≃ σ) :
    Primitive (enlarge (liftSystem (Param K ν) (generic e K) V)) := by
  intro x hx
  letI : Infinite (Param K ν) := Infinite.of_injective (algebraMap K (Param K ν))
    (algebraMap K _).injective
  let π := generic e K
  obtain ⟨a,y,ha,he,hd⟩ := (restricted e K).clear hx.ne_zero
  have aux (g : MvPolynomial σ K) (hg : g ≠ 0) (hu : x ∣ π g) :
      ∃ p : MvPolynomial σ K, Prime p ∧ x ∣ π p ∧ p ∣ g := by
    induction g using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => exact (hg rfl).elim
    | h₂ u hh => exact (hx.not_isUnit (isUnit_of_dvd_unit hu (hh.map π))).elim
    | h₃ u p h0 hp ih =>
      rw [map_mul] at hu
      rcases hx.dvd_or_dvd hu with he|he
      · exact ⟨p,hp,he,dvd_mul_right _ _⟩
      obtain ⟨b,hb,hb',hb''⟩ := ih h0 he
      exact ⟨b,hb,hb',hb''.trans (dvd_mul_left _ _)⟩
  obtain ⟨p,hp,hx',hp'⟩ := aux a ha (show x ∣ π a from ⟨y,he⟩)
  obtain ⟨g,hg,hn⟩ := h p hp
  refine ⟨π g,change_enlarged _ hg,?_⟩
  intro hd'
  have ht : Ideal.span {x} ≠ ⊤ := (Ideal.isPrime_span_singleton_of_prime hx).ne_top
  exact hn (incident_dvd e hp ht (Ideal.mem_span_singleton.mpr hx')
    (((map_dvd π hp').trans hd).trans hd'))

theorem lift_multiple {L : Type} [Field L] [Algebra K L]
    (π : MvPolynomial σ K →ₐ[K] MvPolynomial τ L) :
    liftSystem L π (multiple c V) = multiple (π c) (liftSystem L π V) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨g,hg,rfl⟩,rfl⟩
    exact ⟨π g,change_mem L π hg,(map_mul π c g).symm⟩
  · rintro _ ⟨x,hx,rfl⟩
    have hm : liftSystem L π V ≤ discount (liftSystem L π (multiple c V)) (π c) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨g,hg,rfl⟩
      change π c * π g ∈ liftSystem L π (multiple c V)
      rw [← map_mul]
      exact change_mem L π (show c*g ∈ multiple c V from ⟨g,hg,rfl⟩)
    exact hm hx

theorem enlarge_multiple :
    enlarge (multiple c V) = multiple c (enlarge V) := by
  apply le_antisymm
  · apply enlarge_le
    rintro _ ⟨g,hg,rfl⟩ u hu
    exact ⟨g*monomial u 1,enlarged hg hu,(mul_assoc c g _).symm⟩
  · rintro _ ⟨x,hx,rfl⟩
    have hm : enlarge V ≤ discount (enlarge (multiple c V)) c := by
      apply enlarge_le
      intro g hg u hu
      change c*(g*monomial u 1) ∈ enlarge (multiple c V)
      rw [← mul_assoc]
      exact enlarged (show c*g ∈ multiple c V from ⟨g,hg,rfl⟩) hu
    exact hm hx

theorem Stage.first_primitive {A : ι → ℕ} {n : ℕ} {d : ℕ → ℕ}
    (p : Stage (paddedBox E K A) (multiple c V) ⊥ (n+2) d)
    (hc : c ≠ 0) [Module.Finite K V] (hpr : Primitive V)
    (hf : f ∈ V) (ht : Attains E V f) [Infinite K] :
    price E (paddedBox E K A) (n+1) f = (d 1:ℚ) := by
  have hn : V ≠ ⊥ := by
    intro hz
    rw [hz,Submodule.mem_bot] at hf
    exact ht.1 hf
  have := p.good.2
  have motion : Motion (paddedBox E K A) V ⊥ (n+2) d := by
    unfold Motion
    rw [← ranks_multiple hc]
    exact p.motion
  have q := Stage.initial p.good p.ample hn p.dim_le motion p.positive
  obtain ⟨⟨g,hg⟩,htg,hz,hu⟩ := ((general_attain E hn).and
    (general_filtered q.ample q.good q.free)).choose
  have hfree := hpr.free htg.1
  have hstep := hu.rank hz hg
  rw [bot_sup_eq] at hstep
  have hcap := box_sharp E (m:=14448) (D:=88024) (by decide) (fun i => A i + 1) htg.1
  have hb := hz.cut_dim q.dim_le
  rw [bot_sup_eq] at hb
  obtain ⟨htd,hval⟩ := (q.advance hfree hb hstep).dim_deg
  rw [deg,htd,mixed] at hval
  rw [price,ht.eq hf htg hg,mixed,hcap.symbol q.ample q.good (envelope_good E _) q.dim_le]
  exact hval
end Atlas71.Multi
end

noncomputable section
namespace Atlas71.Multi
open Module Finset MvPolynomial Koala73.Geometry
open scoped Classical Pointwise
variable {σ τ ι κ ν K : Type} [Field K] [Fintype σ] [Fintype τ]
  [Fintype ι] [Fintype κ] [Fintype ν]
variable {V : Submodule K (MvPolynomial σ K)} {c f : MvPolynomial σ K}
variable {E : (Fin 3 ⊕ ι) ≃ σ} {F : (Fin 3 ⊕ κ) ≃ τ}
variable {e : (τ ⊕ ν) ≃ σ} {j : (κ ⊕ ν) ≃ ι}

def allOnce (τ : Type) [Fintype τ] : τ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun _ => 1)

theorem allOnce_val (i : τ) : allOnce τ i = 1 := rfl

theorem Aligned.padded_witness (h : Aligned E F e j) (hf : f ∈ V)
    (ht : Attains E V f) :
    ∃ g ∈ enlarge (liftSystem (Param K ν) (generic e K) V),
      Attains F (enlarge (liftSystem (Param K ν) (generic e K) V)) g ∧
      wt (jetF F) g = wt (jetF E) f + 3 ∧
      wt (idxF F) g = wt (idxF E) f + 3 ∧
      ∀ i, wt (seedF F i) g = wt (seedF E (j (.inl i))) f + 1 := by
  let a := generic e K f
  let b : MvPolynomial τ (Param K ν) := monomial (allOnce τ) 1
  have ha : a ≠ 0 := (map_ne_zero_iff _ (generic_injective e K)).mpr ht.1
  have hb : b ≠ 0 := by
    apply support_nonempty.mp
    simp [b,support_monomial]
  have hj : wt (jetF F) (a*b) = wt (jetF E) f + 3 := by
    rw [← h.jet_wt f]
    change wt _ (a*b) = wt _ a + _
    unfold wt
    rw [sup_weight_mul_field _ (jetF_add F) ha hb]
    simp [b,support_monomial,jetF,allOnce_val]
  have hi : wt (idxF F) (a*b) = wt (idxF E) f + 3 := by
    rw [← h.idx_wt f]
    change wt _ (a*b) = wt _ a + _
    unfold wt
    rw [sup_weight_mul_field _ (idxF_add F) ha hb]
    simp [b,support_monomial,idxF,allOnce_val]
  have hs (i : κ) : wt (seedF F i) (a*b) = wt (seedF E (j (.inl i))) f + 1 := by
    rw [← h.seed_wt f i]
    change wt _ (a*b) = wt _ a + _
    unfold wt
    rw [sup_weight_mul_field _ (seedF_add F i) ha hb]
    simp [b,support_monomial,seedF,allOnce_val]
  refine ⟨a*b,enlarged (change_mem _ _ hf) (fun i => (allOnce_val i).le),
    ⟨mul_ne_zero ha hb,?_⟩,hj,hi,hs⟩
  unfold envelope
  rw [hj,hi]
  exact box_enlarge F (h.box_le ht.2) le_rfl le_rfl (fun i => (hs i).symm.le)

theorem LayerData.first_width {A : κ → ℕ} {n : ℕ} {d : ℕ → ℕ} {R : ℚ}
    (h : Aligned E F e j) (hc : c ≠ 0) (hpr : Primitive V)
    (hf : f ∈ V) (ht : Attains E V f) [Infinite K]
    (p : LayerData F A (liftSystem (Param K ν) (generic e K) (multiple c V)) (n+2) R d) :
    ∃ g : MvPolynomial τ (Param K ν), g ≠ 0 ∧
      price F (paddedBox F (Param K ν) A) (n+1) g = (d 1:ℚ) ∧
      wt (jetF F) g = wt (jetF E) f + 3 ∧
      wt (idxF F) g = wt (idxF E) f + 3 ∧
      ∀ i, wt (seedF F i) g = wt (seedF E (j (.inl i))) f + 1 := by
  letI : Infinite (Param K ν) := Infinite.of_injective (algebraMap K (Param K ν))
    (algebraMap K _).injective
  obtain ⟨g,hg,hg',hrest⟩ := h.padded_witness hf ht
  have := (envelope_good F g).2
  have : Module.Finite (Param K ν) (enlarge (liftSystem (Param K ν) (generic e K) V)) :=
    Submodule.finiteDimensional_of_le hg'.2
  have hs := p.stage
  rw [lift_multiple,enlarge_multiple] at hs
  exact ⟨g,hg'.1,hs.first_primitive ((map_ne_zero_iff _ (generic_injective e K)).mpr hc)
    (hpr.projected e) hg hg',hrest⟩
end Atlas71.Multi
end

noncomputable section
namespace Atlas71.Multi
open Module MvPolynomial Koala73.Geometry
open scoped Classical
variable {σ ι K : Type} [Field K] [Fintype σ] [Fintype ι]
variable {V : Submodule K (MvPolynomial σ K)} {c : MvPolynomial σ K}
variable {E : (Fin 3 ⊕ ι) ≃ σ} {A : ι → ℕ}

theorem rank_multiple_eq (hc : c ≠ 0) :
    finrank K (multiple c V) = finrank K V := by
  have hi : Function.Injective (LinearMap.mulLeft K c) := fun _ _ h => mul_left_cancel₀ hc h
  exact (Submodule.equivMapOfInjective _ hi V).symm.finrank_eq

theorem LayerData.full_rank {n : ℕ} {d : ℕ → ℕ} {r : ℚ} [Infinite K]
    (h : LayerData E A V n r d) (ord : MonomialOrder σ) (hv : V ≤ boxSpace E K 88021 28892 A) :
    6 * (finrank K V:ℚ) / (92151602049024 * ∏ i, ((A i:ℚ)+1)) ≤ ratio d n := by
  have hn : V ≠ ⊥ := by
    intro hz
    exact h.pos (bot_unique (enlarge_le (by
      intro f hf u _
      rw [hz,Submodule.mem_bot] at hf
      simp [hf])))
  obtain ⟨e,he⟩ := data_exists ord h.size hv hn le_rfl
  obtain ⟨a,ha⟩ := h.stage.motion 0 n (zero_add _)
  obtain ⟨b,hb⟩ := he.stage.motion 0 n (zero_add _)
  have hn' : d n = e n := by
    exact_mod_cast (ha (a+b) (a+b) (by omega) (by omega)).symm.trans
      (hb (a+b) (a+b) (by omega) (by omega))
  rw [ratio,hn',h.volume,← he.volume]
  exact he.bound
end Atlas71.Multi
end

noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
local instance crossInf1 : Infinite (Generic 1) := Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
local instance crossInf2 : Infinite (Generic 2) := Infinite.of_injective _ (algebraMap Ω (Generic 2)).injective
variable {U V : System} {c f : R} {r : ℚ} {d e : ℕ → ℕ}

theorem transverse_width (hc : c ≠ 0) (hpr : Primitive V)
    (hf : f ∈ V) (ht : Attains slots V f)
    (q : LayerData threeSlots (rest orderBoth limits)
      (liftSystem (Generic 2) (generic slots Ω) (multiple c V)) 3 r d)
    (p : LayerData fourSlots (rest orderS limits)
      (liftSystem (Generic 1) (generic slotsS Ω) (multiple c V)) 4 r e) :
    4*ratio e 1 - 3*ratio d 1 = ((wt (seedF slots 1) f : ℚ)+1)/277200 := by
  obtain ⟨a,ha,ha',haj,hai,_⟩ := LayerData.first_width (n:=1) alignBoth hc hpr hf ht q
  obtain ⟨b,hb,hb',hbj,hbi,hbs⟩ := LayerData.first_width (n:=2) alignS hc hpr hf ht p
  have ht₃ := unit3 (E:=threeSlots) (rest orderBoth limits) ha
  have ht₄ := unit4 (E:=fourSlots) (rest orderS limits) hb
  have hd : d 0 = spaceMass 3 (rest orderBoth limits) := q.volume
  have he : e 0 = spaceMass 4 (rest orderS limits) := p.volume
  have hi : orderS (.inl 0) = 1 := rfl
  have hl : rest orderS limits 0 = 277199 := rfl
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
local instance crossInf3 : Infinite (Generic 2) := Infinite.of_injective _ (algebraMap Ω (Generic 2)).injective
variable {U V : System} {c f : R} {r : ℚ} {d e : ℕ → ℕ}

theorem transverse_count (hc : c ≠ 0) [Module.Finite Ω V]
    (hf : f ∈ V) (ht : Attains slots V f)
    (hv : V ≤ boxSpace slots Ω 88021 28892 limits) :
    finrank Ω (multiple c V) ≤ 3612000*(wt (seedF slots 1) f+1) *
      finrank (Generic 2) (liftSystem (Generic 2) (generic slots Ω) (multiple c V)) := by
  have h := alignBoth.rank MonomialOrder.lex ht.2
  rw [rank_multiple_eq hc,lift_multiple,
    rank_multiple_eq ((map_ne_zero_iff _ (generic_injective slots Ω)).mpr hc)]
  refine h.trans (Nat.mul_le_mul_right _ ?_)
  rw [Fin.prod_univ_two]
  change (wt (seedF slots 0) f+1)*(wt (seedF slots 1) f+1) ≤ _
  have hs : wt (seedF slots 0) f ≤ 3611999 := ((box_mem slots).mp (hv hf)).2.2 0
  exact Nat.mul_le_mul_right _ (Nat.succ_le_succ hs)

theorem transverse_rank
    (hv : U ≤ boxSpace slots Ω 88021 28892 limits)
    (hr : r ≤ 6 * (finrank Ω U:ℚ) / (92151602049024 * ∏ u, ((limits u:ℚ)+1)))
    (q : LayerData threeSlots (rest orderBoth limits)
      (liftSystem (Generic 2) (generic slots Ω) U) 3 r d)
    (p : LayerData fourSlots (rest orderS limits)
      (liftSystem (Generic 1) (generic slotsS Ω) U) 4 r e) :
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
  have hw := transverse_width (d:=d) (e:=e) (r:=r) hc hpr hf ht
    (by rw [he];exact q) (by rw [he];exact p)
  have hc' := transverse_count hc hf ht hV
  rw [he] at hc'
  have hm := q.full_rank MonomialOrder.lex (alignBoth.box_le hv)
  have ht' : wt (seedF slots 1) f ≤ 277199 := ((box_mem slots).mp (hV hf)).2.2 1
  have hl : ((wt (seedF slots 1) f:ℚ)+1)/277200 ≤ 1 := by
    have : (wt (seedF slots 1) f:ℚ) ≤ 277199 := by exact_mod_cast ht'
    linarith
  change r ≤ min 1 (4*ratio e 1 - 3*ratio d 1)*ratio d 3
  rw [hw,min_eq_right hl]
  refine hr.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hm (by positivity)))
  have hh := Nat.cast_le (α:=ℚ) |>.mpr hc'
  norm_num [Fin.prod_univ_two,limits] at hh ⊢
  linarith only [hh]
end Iris71.Geo
end
end UnitCross

section UnitCrossReverse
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

theorem Survey.cross (ss : Survey N G C E p tab) {i t j : ℕ} {d f : ℕ → ℕ}
    (hi : i < tab.n) (ht : (t:ℚ)/unitC C = tab.level i)
    (hj : (j:ℚ)/unitC C = tab.level i)
    (q : LayerData threeSlots (rest orderBoth limits)
      (liftSystem (Generic 2) (generic slots Ω) (N.V t)) 3 (tab.R i) d)
    (u : LayerData fourSlots (rest orderS limits)
      (liftSystem (Generic 1) (generic slotsS Ω) (N.V j)) 4 (tab.R i) f) :
    tab.R i ≤ min 1 (4*u.four.r₁-3*q.three.r₁)*q.three.r₃ := by
  obtain ⟨k,hk,hr⟩ := ss.raw i hi
  have hu (a b : ℕ) (he : (a:ℚ)/unitC C = b/unitC C) : a = b := by
    have h := congrArg (fun x : ℚ => x*unitC C) he
    simp only [div_mul_cancel₀ _ ss.scale.fac.ne'] at h
    exact_mod_cast h
  have h₁ := hu j t (hj.trans ht.symm)
  have h₂ := hu k t (hk.trans ht.symm)
  subst j k
  exact transverse_rank (ss.box t) hr q u

theorem Survey.synchronized (ss : Survey N G C E p tab) {i : ℕ}
    (hi : i < tab.n) (hr : 0 < tab.R i) :
    ∃ (t : ℕ) (d f : ℕ → ℕ), t ≤ N.T ∧ (t:ℚ)/unitC C = tab.level i ∧
      ∃ (q : LayerData threeSlots (rest orderBoth limits)
        (liftSystem (Generic 2) (generic slots Ω) (N.V t)) 3 (tab.R i) d)
        (u : LayerData fourSlots (rest orderS limits)
        (liftSystem (Generic 1) (generic slotsS Ω) (N.V t)) 4 (tab.R i) f),
        tab.R i ≤ min 1 (4*u.four.r₁-3*q.three.r₁)*q.three.r₃ := by
  obtain ⟨t,d,ht,he,q⟩ := ss.base.layer i hi hr
  obtain ⟨j,f,_,hj,u⟩ := ss.left.layer i hi hr
  have hh : j = t := by
    have h := congrArg (fun x : ℚ => x*unitC C) (hj.trans he.symm)
    simp only [div_mul_cancel₀ _ ss.scale.fac.ne'] at h
    exact_mod_cast h
  subst j
  exact ⟨t,d,f,ht,he,q,u,ss.cross hi he he q u⟩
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
local instance revInf1 : Infinite (Generic 1) := Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
variable {U V : System} {c f : R} {r : ℚ} {d e : ℕ → ℕ}

theorem reverse_width (hc : c ≠ 0) (hpr : Primitive V)
    (hf : f ∈ V) (ht : Attains slots V f)
    (hv : V ≤ boxSpace slots Ω 88021 28892 limits)
    (q : LayerData fourSlots (rest orderT limits)
      (liftSystem (Generic 1) (generic slotsT Ω) (multiple c V)) 4 r d)
    (p : LayerData fourSlots (rest orderS limits)
      (liftSystem (Generic 1) (generic slotsS Ω) (multiple c V)) 4 r e) :
    ((wt (seedF slots 1) f : ℚ)+1)/277200 ≤ min 1 (1+4*ratio e 1-4*ratio d 1) := by
  obtain ⟨a,ha,ha',haj,hai,has⟩ := LayerData.first_width (n:=2) alignT hc hpr hf ht q
  obtain ⟨b,hb,hb',hbj,hbi,hbs⟩ := LayerData.first_width (n:=2) alignS hc hpr hf ht p
  have ht₃ := unit4 (E:=fourSlots) (rest orderT limits) ha
  have ht₄ := unit4 (E:=fourSlots) (rest orderS limits) hb
  have hd : d 0 = spaceMass 4 (rest orderT limits) := q.volume
  have he : e 0 = spaceMass 4 (rest orderS limits) := p.volume
  have hi : orderS (.inl 0) = 1 := rfl
  have hl : rest orderS limits 0 = 277199 := rfl
  have hi' : orderT (.inl 0) = 0 := rfl
  have hl' : rest orderT limits 0 = 3611999 := rfl
  rw [ha',haj,hai,has 0,hi',hl',← hd] at ht₃
  rw [hb',hbj,hbi,hbs 0,hi,hl,← he] at ht₄
  unfold Atlas71.Multi.normalized at ht₃ ht₄
  unfold ratio
  push_cast at ht₃ ht₄
  rw [mul_div_right_comm] at ht₃ ht₄
  have h₀ : (wt (seedF slots 0) f:ℚ) ≤ 3611999 := by
    exact_mod_cast (show wt (seedF slots 0) f ≤ 3611999 from ((box_mem slots).mp (hv hf)).2.2 0)
  have h₁ : (wt (seedF slots 1) f:ℚ) ≤ 277199 := by
    exact_mod_cast (show wt (seedF slots 1) f ≤ 277199 from ((box_mem slots).mp (hv hf)).2.2 1)
  exact le_min (by linarith only [h₁]) (by linarith only [ht₃,ht₄,h₀])

theorem reverse_rank
    (hv : U ≤ boxSpace slots Ω 88021 28892 limits)
    (hr : r ≤ 6 * (finrank Ω U:ℚ) / (92151602049024 * ∏ u, ((limits u:ℚ)+1)))
    (q : LayerData fourSlots (rest orderT limits)
      (liftSystem (Generic 1) (generic slotsT Ω) U) 4 r d)
    (p : LayerData fourSlots (rest orderS limits)
      (liftSystem (Generic 1) (generic slotsS Ω) U) 4 r e) :
    r ≤ min 1 (1+4*p.four.r₁-4*q.four.r₁)*q.four.r₄ := by
  have hn : U ≠ ⊥ := by
    intro hz
    have hh : liftSystem (Generic 1) (generic slotsT Ω) U = ⊥ := by simp [liftSystem,hz]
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
  have hw := reverse_width (d:=d) (e:=e) (r:=r) hc hpr hf ht hV
    (by rw [he];exact q) (by rw [he];exact p)
  have hc' : finrank Ω (multiple c V) ≤ (wt (seedF slots 1) f+1) *
      finrank (Generic 1) (liftSystem (Generic 1) (generic slotsT Ω) (multiple c V)) := by
    rw [rank_multiple_eq hc,lift_multiple,
      rank_multiple_eq ((map_ne_zero_iff _ (generic_injective slotsT Ω)).mpr hc)]
    have hh := alignT.rank MonomialOrder.lex ht.2
    rw [Fin.prod_univ_one] at hh
    exact hh
  rw [he] at hc'
  have hm := q.full_rank MonomialOrder.lex (alignT.box_le hv)
  change r ≤ min 1 (1+4*ratio e 1 - 4*ratio d 1)*ratio d 4
  refine hr.trans (le_trans ?_ (mul_le_mul hw hm (by positivity) (le_trans (by positivity) hw)))
  have hh := Nat.cast_le (α:=ℚ) |>.mpr hc'
  have hl' : rest orderT limits 0 = 3611999 := rfl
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

theorem Survey.reverseSynchronized (ss : Survey N G C E p tab) {i : ℕ}
    (hi : i < tab.n) (hr : 0 < tab.R i) :
    ∃ (t : ℕ) (d f : ℕ → ℕ), t ≤ N.T ∧ (t:ℚ)/unitC C = tab.level i ∧
      ∃ (q : LayerData fourSlots (rest orderT limits)
        (liftSystem (Generic 1) (generic slotsT Ω) (N.V t)) 4 (tab.R i) d)
        (u : LayerData fourSlots (rest orderS limits)
        (liftSystem (Generic 1) (generic slotsS Ω) (N.V t)) 4 (tab.R i) f),
        tab.R i ≤ min 1 (1+4*u.four.r₁-4*q.four.r₁)*q.four.r₄ := by
  obtain ⟨t,d,ht,he,q⟩ := ss.right.layer i hi hr
  obtain ⟨j,f,_,hj,u⟩ := ss.left.layer i hi hr
  obtain ⟨k,hk,hm⟩ := ss.raw i hi
  have hu (a : ℕ) (he' : (a:ℚ)/unitC C = tab.level i) : a = t := by
    have h := congrArg (fun x : ℚ => x*unitC C) (he'.trans he.symm)
    simp only [div_mul_cancel₀ _ ss.scale.fac.ne'] at h
    exact_mod_cast h
  have h₁ := hu j hj
  have h₂ := hu k hk
  subst j k
  exact ⟨t,d,f,ht,he,q,u,reverse_rank (ss.box t) hm q u⟩
end Iris71.Geo
end
end UnitCrossReverse

section UnitShadowCap
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
local instance shadowInf : Infinite (Generic 1) :=
  Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
variable {U V : System} {c f F : R} {r : ℚ} {d : ℕ → ℕ}

/-- The loss in first mixed degree for a factor that survives restriction of
the first seed. The normalization is chosen so the whole box has cost 88024. -/
def faceLoss (f : R) : ℚ :=
  3/4 * (staticFee slots f / spaceVolume) + (wt (seedF slots 1) f:ℚ)*88024/(4*277200)

theorem faceLoss_nn (f : R) : 0 ≤ faceLoss f :=
  add_nonneg (mul_nonneg (by norm_num) (div_nonneg (area_pos _ _) (by norm_num [spaceVolume])))
    (by positivity)

theorem faceLoss_mul (hc : c ≠ 0) (hf : f ≠ 0) :
    faceLoss (c*f) = faceLoss c + faceLoss f := by
  simp only [faceLoss,staticFee,area_formula,wt,
    sup_weight_mul_field _ (jetF_add slots) hc hf,
    sup_weight_mul_field _ (idxF_add slots) hc hf,
    sup_weight_mul_field _ (seedF_add slots 1) hc hf,Nat.cast_add]
  ring

theorem faceLoss_pow (hc : c ≠ 0) (n : ℕ) : faceLoss (c^n) = n*faceLoss c := by
  unfold faceLoss staticFee
  rw [area_formula,area_formula,wt_pow (jetF_add slots) hc,wt_pow (idxF_add slots) hc,
    wt_pow (seedF_add slots 1) hc]
  push_cast
  ring

theorem faceLoss_max (hf : f ∈ boxSpace slots Ω 88021 28892 limits) :
    faceLoss f ≤ 88024 - (3/4 * (jetArea 3 3 / spaceVolume) + 88024/(4*277200)) := by
  obtain ⟨h₁,h₂,h₃⟩ := (box_mem slots).mp hf
  have h₁' : (wt (jetF slots) f:ℚ) ≤ 88021 := by exact_mod_cast h₁
  have h₂' : (wt (idxF slots) f:ℚ) ≤ 28892 := by exact_mod_cast h₂
  have h₃' : (wt (seedF slots 1) f:ℚ) ≤ 277199 :=
    by exact_mod_cast (show wt (seedF slots 1) f ≤ 277199 from h₃ 1)
  norm_num [faceLoss,staticFee,area_formula,spaceVolume]
  linarith only [h₁',h₂',h₃']

theorem faceLoss_width (hc : c ≠ 0) (hpr : Primitive V)
    (hf : f ∈ V) (ht : Attains slots V f)
    (p : LayerData fourSlots (rest orderS limits)
      (liftSystem (Generic 1) (generic slotsS Ω) (multiple c V)) 4 r d) :
    ratio d 1 * 88024 = faceLoss f +
      (3/4 * (jetArea 3 3 / spaceVolume) + 88024/(4*277200)) := by
  obtain ⟨b,hb,hb',hbj,hbi,hbs⟩ := LayerData.first_width (n:=2) alignS hc hpr hf ht p
  have ht₄ := unit4 (E:=fourSlots) (rest orderS limits) hb
  have he : d 0 = spaceMass 4 (rest orderS limits) := p.volume
  have hi : orderS (.inl 0) = 1 := rfl
  have hl : rest orderS limits 0 = 277199 := rfl
  rw [hb',hbj,hbi,hbs 0,hi,hl,← he] at ht₄
  unfold Atlas71.Multi.normalized at ht₄
  rw [mul_div_right_comm] at ht₄
  unfold ratio
  rw [ht₄]
  simp only [faceLoss,staticFee,area_formula,Nat.cast_add]
  push_cast
  ring

theorem forced_width (hv : U ≤ boxSpace slots Ω 88021 28892 limits) (hF : F ≠ 0)
    (hd : ∀ f ∈ U, F ∣ f)
    (p : LayerData fourSlots (rest orderS limits)
      (liftSystem (Generic 1) (generic slotsS Ω) U) 4 r d) :
    p.four.r₁ * 88024 + faceLoss F ≤ 88024 := by
  have hn : U ≠ ⊥ := by
    intro hz
    have hh : liftSystem (Generic 1) (generic slotsS Ω) U = ⊥ := by simp [liftSystem,hz]
    apply p.pos
    rw [hh]
    exact bot_unique (enlarge_le (by intro f hf _ _;rw [Submodule.mem_bot] at hf;simp [hf]))
  have hV := discount_ne hn hd
  obtain ⟨c,hc,hdiv,hpr⟩ := split_content hV
  let V := discount (discount U F) c
  have hm : multiple (F*c) V = U := by
    rw [show multiple (F*c) V = multiple F (multiple c V) from by
      apply le_antisymm
      · rintro _ ⟨g,hg,rfl⟩
        exact ⟨c*g,⟨g,hg,rfl⟩,(mul_assoc F c g).symm⟩
      rintro _ ⟨_,⟨g,hg,rfl⟩,rfl⟩
      exact ⟨g,hg,mul_assoc F c g⟩]
    rw [show multiple c V = discount U F from multiple_discount _ hdiv,
      multiple_discount _ hd]
  have hsub : V ≤ boxSpace slots Ω 88021 28892 limits :=
    fun _ h => divide_box slots hc (divide_box slots hF (hv h))
  have := (box_good slots Ω 88021 28892 limits).2
  have : Module.Finite Ω V := Submodule.finiteDimensional_of_le hsub
  obtain ⟨⟨f,hf⟩,ht⟩ := (general_attain slots (show V ≠ ⊥ from discount_ne hV hdiv)).choose
  have hh := faceLoss_width (d:=d) (r:=r) (mul_ne_zero hF hc) hpr hf ht
    (by rw [hm];exact p)
  have hcf : F*(c*f) ∈ U := hf
  have hk := faceLoss_max (hv hcf)
  rw [faceLoss_mul hF (mul_ne_zero hc ht.1),faceLoss_mul hc ht.1] at hk
  change ratio d 1 * 88024 + faceLoss F ≤ 88024
  linarith only [hk,hh,faceLoss_nn c]

variable {N : Net Ω (Fin 5)} {C D : ℕ} {z k : ℚ}
local notation "unitC" => Atlas71.Physical.factor

/-- A common factor accumulating after time z forces an affine upper
bound on the first residual of each section. -/
def Shadow (N : Net Ω (Fin 5)) (C : ℕ) (z k : ℚ) : Prop :=
  ∀ {t : ℕ} {r : ℚ} {d : ℕ → ℕ}, t ≤ N.T →
  ∀ p : LayerData fourSlots (rest orderS limits)
    (liftSystem (Generic 1) (generic slotsS Ω) (N.V t)) 4 r d,
    p.four.r₁ ≤ 1 - k*((t:ℚ)/unitC C - z)

theorem shadow_of_force (hc : 0 < C) (hd : 0 < D) (hk : 0 ≤ k)
    (hcost : k*D ≤ faceLoss F*C)
    (hb : ∀ t, N.V t ≤ boxSpace slots Ω 88021 28892 limits)
    (hn : F ≠ 0) (hf : ∀ i ≤ N.T, ∀ j : ℕ,
      z*unitC C + (j:ℚ)*D < i → ∀ f ∈ N.V i, F^(j+1) ∣ f) :
    Shadow N C z k := by
  intro t r d ht p
  have hC : 0 < (C:ℚ) := by exact_mod_cast hc
  have hD : 0 < (D:ℚ) := by exact_mod_cast hd
  have hcu : 0 < unitC C := by unfold Atlas71.Physical.factor; positivity
  rcases le_or_gt ((t:ℚ)/unitC C) z with h|h
  · linarith only [p.four.bound,mul_nonpos_of_nonneg_of_nonpos hk (sub_nonpos.mpr h)]
  let y := ((t:ℚ)-z*unitC C)/D
  have hy : 0 < y := div_pos (sub_pos.mpr ((lt_div_iff₀ hcu).mp h)) hD
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ceil_pos.mpr hy).ne'
  have hj₁ : (j:ℚ) < y := Nat.lt_ceil.mp (by rw [hj]; omega)
  have hj₂ := Nat.le_ceil y
  rw [hj,Nat.cast_succ] at hj₂
  have hlt : z*unitC C + (j:ℚ)*D < t := by
    linarith only [(lt_div_iff₀ hD).mp hj₁]
  have hh := forced_width (hb t) (pow_ne_zero (j+1) hn) (hf t ht j hlt) p
  rw [faceLoss_pow hn,Nat.cast_succ] at hh
  have hs := mul_le_mul_of_nonneg_left ((div_le_iff₀ hD).mp hj₂) hk
  have hs' := mul_le_mul_of_nonneg_left hcost (show 0 ≤ (j:ℚ)+1 by positivity)
  have he : ((t:ℚ)/unitC C)*unitC C = t := div_mul_cancel₀ _ hcu.ne'
  unfold Atlas71.Physical.factor at *
  apply le_of_mul_le_mul_right _ hC
  linarith only [mul_le_mul_of_nonneg_right hh hC.le,hs,hs',congrArg (fun a : ℚ => k*a) he]
end Iris71.Geo
end
end UnitShadowCap

section UnitJointSources
-- Adapted from the Koala 71.00 proof, with the residual coefficients retained.
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false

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
theorem Board.fixed_moment {τ ι ν : Type} [Fintype τ] [Fintype ι] [Fintype ν]
    (h : Board N C E (val p.gap) U₀ M ax u) (ss : Survey N G C E p tab) (l₀ : Lens τ ι ν)
    {Q : Motion} (hc : l₀.Compatible Q E)
    (hz : Lens.Invoices Q U₀ M (fun i => (u i).N))
    (filter : Family → Bool) (f : Entry → ℚ) (hb : filter .base = false)
    (hn : ∀ i ∈ U₀, 0 ≤ f (u i))
    (ha : ∀ i ∈ U₀, M i ≠ ⊥ → f (u i) = l₀.bill E (ax i) (M i))
    (hp : ∀ i ∈ U₀, (u i).family ≠ .base → Q.f * f (u i) ≤ (u i).N)
    (hg : ∀ i ∈ U₀, filter (u i).family → l₀.Screen Q (M i)) :
    l₀.FixedSource N C Q tab U₀ (fun i => if filter (u i).family then f (u i) else 0)
      (fun i => (u i).t) (fun i => (u i).N) := by
  have hne (i : κ) (hi : i ∈ U₀) (he : filter (u i).family) : M i ≠ ⊥ := by
    intro h₀
    rw [((h.has i hi).zero h₀).1,hb] at he
    contradiction
  apply l₀.source_fixed (M:=M) (ax:=ax) ss.weights ss.scale hc ss.box _ _ _ _ _ hz
  · intro i hi; split;exact hn i hi;exact le_rfl
  · exact fun i hi => (Dual.val_nn _).trans (h.has i hi).basic.time
  · intro i hi
    split
    next he => exact hp i hi (by intro he';rw [he',hb] at he;contradiction)
    rw [mul_zero]
    exact (h.has i hi).basic.samples
  · intro i hi hn' j hj hm
    split at hn' <;> [skip;contradiction]
    split at hm <;> [skip;contradiction]
    exact h.inj (mem_filter.mpr ⟨hi,hne i hi (by assumption)⟩)
      (mem_filter.mpr ⟨hj,hne j hj (by assumption)⟩)
  intro i hi hn'
  split at hn' <;> [skip;contradiction]
  have he : filter (u i).family := by assumption
  have hm := hne i hi he
  rw [ite_eq_left he]
  exact ⟨(h.has i hi).parent hm,ha i hi hm,hg i hi he,((h.has i hi).early hm).1⟩
end Iris71.Geo
end
end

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

theorem Survey.linkG (ss : Survey N G C E p tab)
    (hSh : Shadow N C (Certificate.shadowEdge (val p.gap)) (Certificate.shadowRate (val p.gap)))
    (hp : firstPane.FixedPressure N C tab t₀ (val p.gap) b₀ x)
    (h : baseLens.FixedSource N C Q tab U₀ w t count) :
    Q.Linked ℕ 3 tab U₀ w t count t₀ (val p.gap) b₀ x := by
  refine ⟨h.nonneg,h.time,h.price,?_⟩
  intro I hI hpos i hi hR
  obtain ⟨j,d,f,hj,he,q,u,hc⟩ := ss.synchronized hi hR
  exact ⟨u.four,q.three,hp i hi hR j f hj he u,
    by have hu := hSh hj u; rwa [he] at hu,.base q.three hc,
    h.layer I hI hpos i hi hR j d hj he q⟩

theorem Survey.linkH (ss : Survey N G C E p tab)
    (hSh : Shadow N C (Certificate.shadowEdge (val p.gap)) (Certificate.shadowRate (val p.gap)))
    (hp : firstPane.FixedPressure N C tab t₀ (val p.gap) b₀ x)
    (h : firstPane.lens.FixedSource N C Q tab U₀ w t count) :
    Q.Linked ℕ 4 tab U₀ w t count t₀ (val p.gap) b₀ x := by
  refine ⟨h.nonneg,h.time,h.price,?_⟩
  intro I hI hpos i hi hR
  obtain ⟨j,d,hj,he,u⟩ := ss.left.layer i hi hR
  exact ⟨u.four,u.four.toResidual3,hp i hi hR j d hj he u,
    by have hu := hSh hj u; rwa [he] at hu,.left,
    h.layer I hI hpos i hi hR j d hj he u⟩

theorem Survey.linkJ (ss : Survey N G C E p tab)
    (hSh : Shadow N C (Certificate.shadowEdge (val p.gap)) (Certificate.shadowRate (val p.gap)))
    (hp : firstPane.FixedPressure N C tab t₀ (val p.gap) b₀ x)
    (h : secondPane.lens.FixedSource N C Q tab U₀ w t count) :
    Q.Linked ℕ 5 tab U₀ w t count t₀ (val p.gap) b₀ x := by
  refine ⟨h.nonneg,h.time,h.price,?_⟩
  intro I hI hpos i hi hR
  obtain ⟨j,d,f,hj,he,q,u,hc⟩ := ss.reverseSynchronized hi hR
  exact ⟨u.four,q.four.toResidual3,hp i hi hR j f hj he u,
    by have hu := hSh hj u; rwa [he] at hu,.right q.four hc,
    h.layer I hI hpos i hi hR j d hj he q⟩

theorem Board.linked_sources (h : Board N C E (val p.gap) U₀ M ax u)
    (ss : Survey N G C E p tab)
    (hs : Lens.Invoices p.G U₀ M (fun i => (u i).N))
    (hL : ∀ i ∈ U₀, Dual.Local c D₁ (u i))
    (htot : (∑ i ∈ U₀, (u i).Q) ≤ x)
    (hSh : Shadow N C (Certificate.shadowEdge (val p.gap)) (Certificate.shadowRate (val p.gap)))
    (hr : firstPane.FixedPressure N C tab (val 250000) (val p.gap) (val 205000) x) :
    Dual.LinkedSources ℕ p c D₁ U₀ u tab x := by
  have r := ss.recipe
  have hH := invoice_equal (Q':=p.H) hs (r.L.2.1.trans r.L.1.symm) r.A.1
  have hg := invoice_equal (Q':=p.g) hs (r.L.2.2.1.trans r.L.1.symm) r.A.2.1
  have hh := invoice_equal (Q':=p.h) hs (r.L.2.2.2.trans r.L.1.symm) r.A.2.2
  refine ⟨h.sources ss hs hL htot (hr.pressure ss.left),?_,?_,?_,?_,?_⟩
  · apply ss.linkG hSh hr
    exact h.fixed_moment ss baseLens r.G hs Family.strongG Entry.G rfl
      (fun i hi => (h.has i hi).basic.degree) (fun i hi => (h.has i hi).degree)
      (fun i hi => (h.has i hi).priceG r.fg) (fun i hi => (h.has i hi).kind.sG r)
  · apply ss.linkH hSh hr
    exact h.fixed_moment ss firstPane.lens (r.H firstPane) hH Family.strongH Entry.H rfl
      (fun i hi => (h.has i hi).basic.height) (fun i hi => (h.has i hi).height)
      (fun i hi => (h.has i hi).priceH r.fh) (fun i hi => (h.has i hi).kind.sH r)
  · apply ss.linkJ hSh hr
    exact h.fixed_moment ss secondPane.lens (r.H secondPane) hH Family.strongJ Entry.J rfl
      (fun i hi => (h.has i hi).basic.reverse) (fun i hi => (h.has i hi).reverse)
      (fun i hi => (h.has i hi).priceJ r.fh) (fun i hi => (h.has i hi).kind.sJ r)
  · apply ss.linkG hSh hr
    exact h.fixed_moment ss baseLens r.g hg Family.useG Entry.G rfl
      (fun i hi => (h.has i hi).basic.degree) (fun i hi => (h.has i hi).degree)
      (fun i hi => (h.has i hi).priceG r.fg') (fun i hi => (h.has i hi).kind.g r)
  · apply ss.linkH hSh hr
    exact h.fixed_moment ss firstPane.lens r.h hh Family.useH Entry.H rfl
      (fun i hi => (h.has i hi).basic.height) (fun i hi => (h.has i hi).height)
      (fun i hi => (h.has i hi).priceH r.fh') (fun i hi => (h.has i hi).kind.h r)
end Iris71.Geo
end
end
end UnitJointSources

section UnitSky060
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisAxis1080 -/
section
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
namespace Iris71.Dual.Data
open Certificate
def a1080c : ℕ → ℕ := entry 3 0x112491249249240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def a1080G : ℕ → ℕ := entry 34 0xb104ceaf2c4133abcb104ceaf2c4133abcb104ceaf2c4133abcce4bda723392f69c8ce4bda723392f69c8ce4bda723392f69c8ce4bda723392f69c8ce4bda723392f69c8ce4bda728b6819e46171e04718570df1461468f430851a3d0c1f87c708e7e1f1c239f721e86e7dc87a1b9f721e86e7d1b360b1f46cd82c76cd59331db3564cc7676b72add880548a75c9731a9bdee59096f7b96425bc93d0e86ece52321b9dec0a767d3314999df23d0560816e58d80ab3143602acc50d7f50a9225fd42a4897f50a922592fab6856364258058d9096016364258058826757d62099d5f58826757d461d19be5187466f944c2919d5130a467544c2919d4a35837ed28d60dfb4a35837ed277b85da49dee1769277b85da49dee1769277b85da49dee17692620fdba49883f6e90b8f023842e3c08e10b8f023842e3c08e10b8f023842e3c08e10a347a18428d1e8610a347a18428d1e8610a347a18428d1e8610a347a18428d1e8610a347a18428d1e86108d9f1f742367c7dd08d9f1f742367c7dd08d9f1f73b3b5b954eced6e553b3b5b954eced6e553b3b5b954eced6e553b3b5b954eced6e553b3b5b954eced6e553b3b5b954eced6e553b3b5b954eced6e553b3b5b954eced6e553b3b5b954eced6e553b3b5b954eced6e553b3b5b954eb92e6353ae4b98d4eb92e6353ae4b98d4eb92e6353ae4b98d4eb92e6353ae4b98d4eb92e6353ae4b98d4eb92e6353ae4b98d4eb92e6353ae4b98d4eb92e6353ae4b98d4eb92e6353ae4b98d4eb92e6353ae4b98d4eb92e6353ae4b98d4eb92e635
def a1080H : ℕ → ℕ := entry 34 0x5c6517b0af9acf8391ac8d8a846b2362a0aa1ade9d1bf4a25aecd0ec3ef9edd932a63585e66e7dd6b838dc0f53c0a64953df8d6b7a146c522078539296c5e89438e630746b089d9146acb90850f71b2914e60809415024e0535217dfe89597ec0965375abe31685c3de956345f2194d296b7c58c7c15bd15693e8252b6cead5338b18a15a50de5a96896355a5234dba114bc276364939e4b016e0d6544612c10d1d8bc85fe8647b34f8db055129866a65c059c4a9bfd4310e123e8cb50659b31db6d508c38b04e95e221e1e5dce11d6a2e5ddcdc4b977737182b5076052d5ad9c42e328bd86142dfdc4566b3b496b6b1a83f2a89aa600aa26a980a170ccd41d6ea33bb4edfa978523813fbd48e04fef4a348845026e0c8e789b83239e26e0c8e78ae43514925bccbcd69dfa90e58b5325b69dbb41f95618e3dfdd1d505e9d226a8c5d6996a9c7c8553cc2da154f30b6625b990fd6676312145376e7710170482035acad144d6b2b4512afd4820a2fd4bf128bf52fc499c2e91ea670ba47a93345f890a2b1c5a6e06abaad57411817f1a1a5c1d455f4aad0138bd287b476295838f2ccc23f3cb3308fce34200dc3203cb9c0c80f2e702f19c75989d519aa1275466a84958c39f0246a6265c89e428e61f8f05f707a5967831e9659e0edbb249d0a28674a2e05fe66c573e6307b1a0f87dc45e8766935572567304e03f91a91cdd11fe41633bfa8f21f7e2f38a52f330d309fb6a31d87a980a469b742272915a4498c1a638224db93548554347d205c610907d8ed3cb1e6b08dcc79ac2373
def a1080J : ℕ → ℕ := entry 33 0x1633af608b19d7b0470a9aacc2c675ec11633af608b19d7b04677243633fa6985699dc90d8cfe9a615a677243633fa6985699dc90d8cfe9a615a677243633fa6985699dc90d8e2e3913e70bdb5863918480cec2a03410a44b77b18fc8a8e718a32bdddbef75298603a80b6913b837ab892ed7c53ea0b0901e7bb87c705c1f5da769ce2404119db6e607745352f71e6ff97b8f37fcb7a58fa79c7bf6bc2dd3bb67e67f95c5eb3d15d2b5829e65b8c0a1eecc6050f76635f3e60157fe95576d7cf98055955d67dac7f9a3a96fea487ab1fe68ea58a8926d2c544936962a249b4a35ae30951ad7184a8ab67be55148b496a2ad9ef94a5bae94252dd74a1296eba50abe506614a050c8ba5028645d57ca0cc29a00d46a4a050c8ba4d73541d26b9aa0e8613d7464309eba32184f5d190c27ae8c8613d7464309eba322d753a253a8301008566933645aea744a159a4cd916ba9d128566933645aea744a159a4cd90acd266c9c943c70425ca79327250f1c109729e4c84b94f26474efd4f9f2e7229ced861aaa8e9dfa9f3e5ce4539db0c35551d3bf53e7cb9c8a73b6186aaa3a77ea7cf973914e76c30d55474efd4f9f2e7229ced861aaa8e9dfa9f3b6186aa9f2e7229ced861aaa8e9dfa9f3b6186aa9d8572514ec2b928a8df0b68f3b0ae4a2a37c2da3cec2b928a8df0b68f3b0ae4a2a37c2da3cec2b928a8df0b68f3b0ae4a2a37c2da3cec2b928a7615c94546f85b479d8572514ec2b928a8df0b68f3b0ae4a2a37c2da3d1be16d1e7615c945
def a1080g : ℕ → ℕ := entry 30 0x30837e4f02d22e20620c56218a0ce84643c61b3083850c0d267e11cc5d8c480948451b649fbc7a5325621b31b1c94f1193287147ccb0a22712e534ef4c29966f08e2f04c221c6e61628e1bc4eaca1b141600ac202891e11f4308020127ae12aa8bd44a1d05c10a142785f54de113a90da8531b9e0078d2d544218e001351f26c4741e0915478afc1c56efb071036301c2ac1d069e4a881a6313309d4ac1418854d917d35a1c60e10041907ead862d8cc70a85cda416a78801844ff88641bfed05a45c4047e77d61906f39c14c9c260ca73df014b3ab718e3080c64173db07a49b442b9232810ded9bc3e46f300f9576f4604b7821902dc04640b701190470cc63b15371913f8641caa4ab091a0aa02e2ecd90e4f19c03aa5d8c1903a3503e784ee13b388dc4fc3123156fe1a85ec8c40203c1a2888fbe7d28779f8ca2d91332d2bb7e45560ab91598532c78922341e8af28ca4882b3102baf885345b6111b17220506afaa191466706ecfac01d2d20b486c5c2f22f0d878920b64b2827fff4a190ed8295a9ac8aff77422c025394c396dd4310b16a0c865fa732314248cf39b323577d1440f0443b1d2d26346b551e21e051ab4891543925d03300a4c4c552ce7aad4bb5dae233f36ab8deb27993b32257cf08e6be3d47a61cfddbdca3edfc9dd169aa78474a701d229e374494d7a3131c26664c7ad6993be1a50
def a1080h : ℕ → ℕ := entry 29 0x654966d8598d2989ca15ed4eafa5d18148a88f52b1622db5779b142942d81ea1a616b43ff0a3670883723d4c19b129a0334f52fea84ff795cb3c193dbf68240a914114d9f41a07f8e0c6b0360631b59c16060a317c2f6f05be27bc66578ba311376b179a3bf0d3636f06d8176835c90ef0b83ae30c9c44a06bdf37235036bf1bf44f385d56074318dcd6193aab50ccf73e06e3c72c53a73721cdae26184e91e8cd8ac4c682ef06326ce741636738879984086552d2c343e61910a9f2a8f4d16dc6880d9821ec7e51a7cb730b122144684fb7a3470bec21412291147e2d46f833403d705561ebf8568d4d97c4694e91434a748a1a554e60ec42a0c66f65aa47c769425ea82814871030a6f3c603e919b419be4a4a709c0253bc0de89fcb2083f5d5cf1fe881b10c34b26847915e41465d0a0d5b4c8e96d828b477a925b4b0e6aee90f8d7c438ccbee2ac558d543bad92ef6d155dc248dc202a48ca3b9a4912be5194d2e68a1ce7f479d18ca30560ed0f42aca886cc6641c4c381d35d38ce9c651a7b748c63c4da841d2868a8d5f096a6b02d743738c3f8ba9169a8421ca4ec0252b7627bffbca8f499e58c376f0022bc76f85ed38a46a99cd6f8aae4e36cb71df4d0b5e02a399eec5eeb12cadb539d65aad2a30014c32806a47b8a2508e8f3a8bdd2093c02c92a3269a4
def a1080j : ℕ → ℕ := entry 29 0x615aab780b5273e3e66fd818b60c38c925aa0c2b571e06981cc2382a5d901e7598873adae3d56d6529973ef12abea68c7a67fe58926fc392c4ea98652d6423957ca111314e182a4a289d8662457a2312101926a13ac4b7040386c84c85f9a289d548123c3808bee3e7450b6caa2dc72e9078f9c3091b59a4553437e277cfd81795a9d838c15641d0d38c0e1a3ea06a0b96034d99d027623da0c4784817dccee8da2d06464478c637a6e670a8a4e782d6286c647fc6a322380305a6cb18900cfe86446fa00a69bee0d196488297acdc6762e3c322325b07a889985751370439e1c4243aaf70f9d8448c0fa728746681434247ca19115de8c7ca2586483f320e5d530091f3c305c924f8395d0fe1d63ebc1912580082d16005d1b07227f8687167210f0bdfe408870155644a53bf2a5f0171466cf10b5167f8327993315a4c5f91d1fbe47a72370527381a1377b820af5920c46f363630683641a67c838de2e2788c7ffba46f2c2e23075c695fa47e4a91d99a50fc85031c916f97289518b07abde75bbdd5312ab0f9a5fb984c94668c7cbcf51359a45881e1bfe475003b840abc951e188f594a62f8497a2d2863472d82d04c511c393090d05457c862e84c3b5882ba43c5038f5bd7487f403154bc463b22e9e6e11de2902af1b274497cfbeae0eaae970a6b129e572ea
def a1080Z : ℕ → ℕ := entry 28 0xa35d620025ff7914a2ad514bbb2f15188ba28d75e202c48521838ef61b0fb07170f93219bea931c5eb9c1f58bdd220be7b252cb8926ffc1128f4b0b0000000072dd9312a7b69108ed8810e8caf06c4a570f1d4ce06bfff50fb6d130f991ba0dfff8e14104e9108d12f117db7b065b71c0de93541043be50eff3ab11ea03005f6e4305f23e005ed97e0592569058db070846a8d052922e140ebcb1463ada151280b14cdb5708dbc6f04c4955146e68f1511bac04bfef20f2215a1511b09046007b0aa6f46045b61914f37341510ba9066f2b1092b8a00e33d290d1b6430d1e8781444351150e3ea150e3ea150f93614fb479151ca6406086f307a98b609b84160c0bc7a0c57d9a150ee670d25c791095e5c10c9726120bf8813f2d221b230761cd479c22113ea2245fb92606e9611f801e122e04a196029519b660b22a0b640d9cfe2118693a0ee51cb10ecc8f151d02e1752541188fe1e1c5d52d1d6a36f1ebca4021ce36c2200eb922d05432508cb9250c8d7292a08d29497f02a2d2332a4124c2b9cf7a2d03157032912b188fe671696e671945b3b1cd9d001fd545922ad77625cd9f8276ef8e2bbc1be2ede8fc31d583232a0c8d3396a42356d80634ee3bb3aa2bcb3c041fc3d2a06f3db5b5b4059d1740626ff427b2d8
def a1080R : ℕ → ℕ := entry 36 0xd003c84541aa2ffa334d4aee1384d789c5904e21223276bad443fb1cbca572f5392e2fbe58345af245198cac915617328fc5a40b1f845ebb78dc4629a97a7766e3fdbce694d563da6bd2934a40000000002e09c64244993bd1eb4568dc9c5462055d332cb823afb4260df8d12ca8fab4f43a7bb7524368fdbeb3feee87064c3d68db345653a3cc474bc98c92b5bcc4fe3fbbde1eb44ce1b1b542200f9714822492b72a03df04229f3b13ad29e37d2b228a01def8288f5ced331611ce64271dde2b04c3a7f4f14cd769a8a4e16364b94d996b80c330f98b78259dabff34ceb246c94e14d06db258b85ff8426b291034e14be025240cea55837e86c42f23f9f365d4dddfca7d4e13013502b9df813633efdf4d2406289a053de67aad83dedbf09e4c9d6eaec4e0e8326e4e0e8326e4e10eb69a4dec2de044e288c2362a40b17b62f8a49f8b357226a2c3b63857653c1a75d2a4e0fb2a873dfe85f90457751a1f45e09fb6e4865008004c06a131a5852fb64a5af5edb9b62a2155dc62ebf0b9868065f5f9483dd01a448a7a280d557cda7995609b7318636a738103f0fbc7c0475d6f8bc41e78e33946286ea194e29336d8520b8d1f1542470d5a5a3e872085bda3367d5dd56a9ba6243ddda1628b2c7c163ac924d366b3d6eb466b8e14b46c164e2e86c3e2a6316d5cb34736d75ba1186f24ee60470d96def41eb0b15cd54247871c50c796f0055516d01e5afe1b4235f714d7fc637c2e27267ba77fa169de0fe446f4b2f3627311dccfd76849e399776c364217881b84807a8d8372f7a00e96ba8025c53588195b7d4582c43e28d8352f0c4685fc1f7bc8604b520488168c7d6
def catalog1080 : Catalog :=
  ⟨135,fun i =>
    let f := match a1080c i with
      | 0 => Family.full
      | 1 => Family.weak
      | 2 => Family.front
      | 3 => Family.back
      | _ => Family.base
    ⟨f,a1080G i,a1080H i,a1080J i,a1080g i,a1080h i,a1080j i,a1080Z i,a1080R i,false⟩⟩
theorem catalog1080_valid : catalog1080.valid = true := by decide +kernel
end Iris71.Dual.Data
end

/- IrisDualPlan1080_0 -/
section
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
namespace Iris71.Dual.Data.Plan1080_0
open Certificate Certificate.Data
def atRow : ℕ → ℕ := entry 2 0xfffffeaaaaaaa555555555550000000000000000
def wl : ℕ → ℕ := entry 23 0x925bf4e687790db4f83d090
def wt : ℕ → ℕ := entry 23 0xaa0b4124b7e9cd0ef21b69f
def wG : ℕ → ℕ := entry 34 0x9305fc4edbc7c883d53dd6ec44f77dd501
def wH : ℕ → ℕ := entry 33 0xf8fe97f6598a1781209042586b61300ac
def wg : ℕ → ℕ := entry 34 0xa470b9639dc4a1e315723f39a8f77dd501
def wh : ℕ → ℕ := entry 34 0x8746f728978cac5a2430c4cca0b85390e1
def wC : ℕ → ℕ := entry 35 0xd4fb286d920892022d83961fee1e3cc0e87
def wo : ℕ → ℕ := entry 5 0xde1e0
def wm : ℕ → ℕ := entry 4 0x139f
def ag : ℕ → ℕ := entry 36 0xd4fb286d890449011629f91e191166961d5660e587fb8150e4081d14ef7c4a014c1d01d2147c1df6f140d20676134feb7b311e583c800e7e1df513c7981d0e0f7bea5850f2aecbf30ed9c1db20e83382470e20b89350da8018780d06254420c115eae80a54fd8f70616511730356a1b13019aaca0c00a4ba22d0035aa1de
def av : ℕ → ℕ := entry 32 0x9c0a207c000000004579f0c032ee3b0600000000316338b8313f9d4f310a91e430b9308730367bec2f546b382d973222291bd96c000000002a76866a2a091c00299a53b42922ee6228995d6727ee3ed42704335f259774e322db42191b06ab5014694c7a0ec975960a707ec507b5f9b0
def ay : ℕ → ℕ := entry 49 0xe4c5384e67ce80000000000000f36deefe57004b718b764250000000000000064130acf6380322ddeb0f7a019325c0252700caeae797f38066938dec0d40345036843dc01b49aa6f1f000f71ab555d20000000000000016eb246a5ba00b74c1330b7005b9f1215ad002dcb91cec78016e35f0836600b700e1a389005b6cb923da802da46a035c8016893e5ca32005b6aa701eb0013cb54febd0003688e64de800070756120c0000a8249ee1
def plan : Plan :=
  ⟨⟨4, fun i => ⟨wl i,wt i,wG i,wH i,wg i,wh i,wC i⟩⟩, atRow,
    fun i => ⟨wm i, fun j =>
      let k := wo i + j
      ⟨ag k,av k,ay k⟩⟩,
    ⟨383363231, ⟨0,0⟩, ⟨598118708,2888009858⟩, ⟨0,396196035⟩, ⟨118385125,877291⟩⟩⟩
theorem checked : plan.check (bin1080 2).upper second params1080 catalog1080 = true := by decide +kernel
theorem bound0 : Bound second params1080 catalog1080 (bin1080 0) 21000000000 :=
  Plan.sound catalog1080_valid checked (by decide +kernel) (by decide)
theorem bound1 : Bound second params1080 catalog1080 (bin1080 1) 21000000000 :=
  Plan.sound catalog1080_valid checked (by decide +kernel) (by decide)
theorem bound2 : Bound second params1080 catalog1080 (bin1080 2) 21000000000 :=
  Plan.sound catalog1080_valid checked (by decide +kernel) (by decide)
end Iris71.Dual.Data.Plan1080_0
end

/- AtlasTotal71 -/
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
open Iris71.Certificate.Data Iris71.Dual.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
def Accounted (N : Net Ω (Fin 5)) (C : ℕ) (E : ℚ) (p : Parameters) (tab : Layers (val p.mass))
    (c : Phase) (D₁ : Catalog) (Γ : Finset K) (loss : ℚ) : Prop :=
  ∃ (κ : Type) (U : Finset κ) (M : κ → Ideal R) (ax : κ → Bool) (u : κ → Entry) (x : ℚ),
    Board N C E (val p.gap) U M ax u ∧
    Lens.Invoices p.G U M (fun i => (u i).N) ∧
    (∀ i ∈ U, Dual.Local c D₁ (u i)) ∧ (∑ i ∈ U, (u i).Q) ≤ x ∧
    firstPane.FixedPressure N C tab (val 250000) (val p.gap) (val 205000) x ∧
    (Γ.card:ℚ) ≤ (∑ i ∈ U, (u i).N)*Census.scale + loss
def FirstRange : Prop :=
  ∀ {g w Γ h U₁}, Packet g w Γ h → ∀ (d : Supply g w Γ h U₁)
    (lo : 980 ≤ h) (hi : h ≤ 5433), h ≤ 1514 →
    Accounted ((scale_first lo hi).net g w Γ) (3*h*1000) Dual.E₁ params880 d.first
      Dual.first catalog880 Γ (890826954/100000000*Census.scale)
def SecondRange : Prop :=
  ∀ {g w Γ h U₁}, Packet g w Γ h → ∀ (d : Supply g w Γ h U₁)
    (lo : 1515 ≤ h) (hi : h ≤ 5433),
    Accounted ((scale_second lo hi).net g w Γ) (3*h*27) Dual.E₂ params1080 (d.second lo)
      Dual.second catalog1080 Γ (3500/100*Census.scale)
end Iris71.Geo
end
end

set_option autoImplicit false
/- AtlasFifthTotal71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset Koala73.Geometry
open scoped Classical
variable {σ K τ F ι : Type} [Field K] [Field F] [Algebra K F] [Fintype σ] [Fintype τ]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
variable {J P : Ideal (MvPolynomial τ F)}
variable {D E : Submodule F (MvPolynomial τ F)}
variable {n m r j t : ℕ}
variable {U : Finset ι} {T : ι → JetTest τ F}
variable {v : ℕ → ι → ℚ} {c b : ℕ → ℚ} {d : ℕ → ℕ}
variable {Λ W : ℚ} {N : Net K σ} {π : MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable {z : ι → ℚ} {low : ι → ℕ → ℚ}
variable {q : ι → ℚ} {k : ι → ℕ} {a x : ℚ} {y : ℕ → ℚ} {l : ℕ}
variable {L : ι → Ideal (MvPolynomial τ F)}
variable {u S s «Z» B₀ R : ℚ} {κ : Type} [Fintype κ] {e : (Fin 3 ⊕ κ) ≃ τ}
variable {lim : κ → ℕ} {ℓ : ι → ℚ}
variable [Infinite F]
variable {μ : ℚ} {rows : Iris71.Layers μ}
variable {v₀ b₀ x₀ : ℚ}
variable {y₀ : ι → ℚ → ℕ → ℚ}

/-- Use the common ratio b / a.  The local ceiling z may be different
    at each prime, provided that its height is nonnegative. -/
theorem Balance.commonDrop (ha : b₀ < a) (hb : x₀ ≤ b₀) (hz : 0 ≤ x₀)
    (hq : ∀ j < 5, l ≤ j → j < 4 → y (j+1) ≤ b₀) :
    Balance 5 a x₀ y l (dropScale (b₀/a)) (dropScale (b₀/a)) := by
  have h₀ := hz.trans hb
  have hp := h₀.trans_lt ha
  refine ⟨hb.trans_lt ha,?_,fun _ _ _ _ => le_rfl⟩
  intro j hj hl
  rcases (show j ≤ 4 by omega).eq_or_lt with hh|hh
  · subst j
    simp [dropScale]
  rw [dropScale,dropScale,show 4-j=4-(j+1)+1 by omega,pow_succ,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (div_nonneg h₀ hp.le) _)
  have h₁ := (min_le_right a _).trans (hq j hj hl hh)
  have h₂ := mul_le_mul_of_nonneg_right ((div_le_one hp).mpr ha.le) hz
  rw [mul_sub,div_mul_cancel₀ _ hp.ne']
  linarith only [h₁,h₂]

theorem Focus.sharedFifth (h : Focus N π e lim Λ 5 rows)
    (hn : ∀ i ∈ U, ∀ j ∈ U, L i ≤ L j → i = j)
    (hh : ∀ a > b₀, ∀ i ∈ U, Site N π (paddedBox e F lim) Λ (spaceMass 5 lim) 5
      (L i) (z i) (q i) (k i) (y₀ i a))
    (hd : ∀ a > b₀, ∀ i ∈ U, ∀ j < 5, k i ≤ j → z i ≤ y₀ i a (j+1))
    (hy : ∀ a > b₀, ∀ i ∈ U, y₀ i a 5 ≤ a)
    (hq : ∀ a > b₀, ∀ i ∈ U, ∀ j < 5, k i ≤ j → j < 4 → y₀ i a (j+1) ≤ b₀)
    (ha : ∀ i ∈ U, 0 ≤ z i ∧ z i ≤ b₀) (hb : 0 ≤ b₀)
    (ho : ∀ i ∈ U, 0 ≤ ℓ i)
    (hg : ∀ a > b₀, ∀ i ∈ U, a*ℓ i ≤ rise a (z i) (y₀ i a) (q i) (k i) 5) :
    (μ-b₀) * ∑ i ∈ U, ℓ i ≤ 1673/10000 * max 0 (1-b₀*∑ i ∈ U, ℓ i) := by
  apply fifth_integral (rows:=rows) hb (sum_nonneg ho) (le_max_left _ _)
  intro i hi h₀ v hv hw hr
  obtain ⟨t,d,ht,he,hs⟩ := h.layer _ hi ((pow_nonneg hv 5).trans_lt hr)
  have hp := hb.trans_lt h₀
  have hu := div_nonneg hb hp.le
  have hl := (div_le_one hp).mpr h₀.le
  have hx := h.clock.sum (z:=z) (q:=q) (k:=k) (low:=fun j => y₀ j (rows.level i))
    ht hs.stage he hn (by rw [hs.volume];exact hh _ h₀) (hd _ h₀) (hy _ h₀) (Factors.drop hu)
    (fun j hj => Balance.commonDrop h₀ (ha _ hj).2 (ha _ hj).1 (hq _ h₀ j hj))
  have ht' := sub_nonneg.mpr ((mul_le_of_le_one_right hu hw).trans hl)
  have hc := (mul_le_mul_of_nonneg_left ((sum_le_sum (hg _ h₀)).trans hx) ht').trans
    (hs.leak hu hl hv hw hr.le)
  rw [← mul_sum,← mul_assoc] at hc
  have heq : (1-b₀/rows.level i*v)*rows.level i = rows.level i-b₀*v := by
    rw [sub_mul,one_mul,mul_right_comm,div_mul_cancel₀ _ hp.ne']
  rw [heq] at hc
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right 0 _) (sub_nonneg.mpr hw))
  linarith only [hc]
end Atlas71.Multi
end
end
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
variable {b₁ m : ℕ}
local notation "whole" => AlgHom.id Ω R

variable {U : Finset (Ideal R)} {ω : Ideal R → ℚ}

/-- A point pays for the full interval above zero.  The curve starts at
    lastAt; half its available interval suffices to pay its error term. -/
def jointShare (E : ℚ) (P : Ideal R) (d : ℕ) (x : ℚ) :=
  (if d = 0 then 1 else 1/2 : ℚ) * (fiveCost 2 E P d * width5 d x)

theorem joint_nonneg (he : 0 < E) (ht : middle ≤ τ) : 0 ≤ jointShare E P d τ := by
  have hh := mul_nonneg (fiveCost_nn (b₁:=2) (P:=P) (d:=d) he) (width5_pos ht d).le
  unfold jointShare
  split <;> exact mul_nonneg (by norm_num) hh

theorem joint_le (he : 0 < E) (hd : d ≤ 1) (ht : middle ≤ τ) (hu : τ ≤ minCut)
    (ha : minCut < a) : a*jointShare E P d τ ≤
      rise a (markAt d) (stair τ a) (fiveCost 2 E P d) d 5 := by
  rw [← stair_eq (by omega) hu ha, jointShare, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_
    (mul_nonneg (fiveCost_nn he) (width5_pos ht _).le)
  have hx : 2*lastAt ≤ minCut := by
    norm_num [lastAt,minCut,start,Dual.val,Dual.unit,Certificate.rat]
  interval_cases d <;> simp [markAt] <;> linarith

theorem Survey.common (ss : Survey N G C E p tab) (sd : Schedule p c E)
    (hn : ∀ i ∈ U, ∀ j ∈ U, i ≤ j → i = j)
    (hd : ∀ i ∈ U, dim i ≤ 1)
    (hl : ∀ i ∈ U, Late N C i (dim i) (ω i))
    (hp : ∀ i ∈ U, TwoLight i) :
    (∑ i ∈ U, jointShare E i (dim i) (ω i)) ≤ 2297/1000 := by
  have hh (i) (hi : i ∈ U) := joint_nonneg (E:=E) (P:=i) (d:=dim i)
    ss.scale.large (hl i hi).lower
  have hk := ss.five.sharedFifth (L:=id) (U:=U) (b₀:=minCut) (z:=fun i => markAt (dim i))
    (q:=fun i => fiveCost 2 E i (dim i)) (k:=dim) (y₀:=fun i => stair (ω i))
    (ℓ:=fun i => jointShare E i (dim i) (ω i)) hn
    (fun a _ i hi => (hl i hi).site ss.scale (by have := hd i hi; omega)
      ((hl i hi).both ss.weights (by have := hd i hi; omega) (hp i hi)) a)
    (fun _ ha i hi => reach ((hd i hi).trans (by decide)) (hl i hi).lower ha)
    (fun _ _ _ _ => le_rfl)
    (fun _ _ i hi j _ _ => under (hl i hi).upper j)
    (fun i hi => by
      refine ⟨?_,mark_le ((hd i hi).trans (by decide))⟩
      rcases (hd i hi).eq_or_lt with h|h
      · rw [h]; exact lastAt_pos.le
      rw [show dim i = 0 by omega];exact le_rfl)
    minCut_pos.le hh
    (fun _ ha i hi => joint_le ss.scale.large (hd i hi) (hl i hi).lower (hl i hi).upper ha)
  have hu := (mul_le_mul_of_nonneg_right (sub_le_sub sd.minimum (le_refl minCut))
    (sum_nonneg hh)).trans hk
  rcases max_choice (0:ℚ) (1-minCut*∑ i ∈ U, jointShare E i (dim i) (ω i)) with h|h <;>
    rw [h] at hu <;> norm_num [minCut,start,Dual.val,Dual.unit,Certificate.rat] at hu <;>
    linarith only [hu]

def jointPrice : ℚ := 251140095/100000000*Census.scale
theorem joint_point (ss : Survey N G C E p tab) (sd : Schedule p c E) (hP : P.IsPrime) :
    1 ≤ jointPrice * jointShare E P 0 middle := by
  have hh : 1 ≤ area5 P 0 := by simpa [area5] using wide_ge hP
  have hn := house_pos
  have he := ss.scale.large
  have hp : 0 < jointPrice := by norm_num [jointPrice,Census.scale]
  have hd : 0 < width5 0 middle := width5_pos le_rfl 0
  rw [jointShare,ite_eq_left rfl,one_mul,fiveCost,div_mul_eq_mul_div,← mul_div_assoc,
    le_div_iff₀ (by positivity),one_mul]
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.le sd.high _) hn.le) ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh hd.le) hp.le)
  norm_num [width5,house,Dual.A,Dual.B,Dual.E₁,Dual.V,minCut,jointPrice,
    lastAt,middle,start,Dual.val,Dual.unit,Certificate.rat,Census.scale]

theorem joint_line (ss : Survey N G C E p tab) (sd : Schedule p c E)
    (hP : dim P = 1) (ht : middle ≤ τ) :
    curveLoss P τ ≤ jointPrice * jointShare E P 1 τ := by
  apply (curve_debit hP ht).trans
  have hn := house_pos
  have he := ss.scale.large
  rw [jointShare,ite_eq_right (by decide : ¬(1:ℕ)=0),fiveCost,div_mul_eq_mul_div (area5 P 1),
    ← mul_div_assoc,← mul_div_assoc,le_div_iff₀ (by positivity),mul_right_comm,
    ← mul_assoc jointPrice]
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (area5_nn _ _) (width5_pos ht _).le)
  have hh := last_lt.trans (start_lt.trans (middle_lt.trans stop_lt))
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ he.le sd.high _) hn.le) (div_nonneg (by norm_num) (sub_pos.mpr hh).le))
  norm_num [house,Dual.A,Dual.B,Dual.E₁,Dual.V,minCut,jointPrice,
    lastAt,start,Dual.val,Dual.unit,Certificate.rat,Census.scale]
end Iris71.Geo
end
end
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
variable {O₀ : Finset (Ideal R)} {owner : Ideal R → Ideal R} {bag : Ideal R → Finset K}
variable {Q : Motion} {u₀ : Ideal R → Entry} {cost extra : ℚ}
def curveBill (I : Finset (Ideal R)) (t : Ideal R → ℚ) :=
  ∑ J ∈ curvePart I, curveLoss J (t J)

theorem Terminals.split_loss (q : Terminals N C p g w₀ Γ I₀ f t₀)
    (ss : Survey N G C E p tab) (sd : Schedule p c E) :
    (∑ i ∈ I₀, kidLoss (t₀ i) i) ≤ 3/1000*Census.scale + curveBill I₀ t₀ := by
  have hs := ss.surface_total (U₀:=sheetPart I₀) (M:=id) (t:=t₀) sd Function.injective_id.injOn
    (fun i hi => (q.top hi).1) (fun i hi => (q.top hi).2)
    (fun i hi => (q.low i (mem_filter.mp hi).1).le) (fun i hi => q.high i (mem_filter.mp hi).1)
  rw [show (∑ i ∈ I₀, kidLoss (t₀ i) i) =
    (∑ i ∈ sheetPart I₀, surfaceLoss i) + ∑ i ∈ curvePart I₀, curveLoss i (t₀ i) by
      simp only [sheetPart,curvePart,kidLoss,Finset.sum_filter,←sum_add_distrib]
      exact sum_congr rfl (by intro i _;by_cases hi : rankKid i = 1 <;> simp [hi])]
  exact add_le_add hs le_rfl
end Iris71.Geo
end
end
end UnitSky060

section UnitSky101
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisRadialSmall -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
def tinyFee : ℕ → ℕ → ℕ
  | 2,2 => 19
  | 3,2 => 57
  | 3,3 => 40
  | 4,3 => 168
  | 4,4 => 172
  | 5,3 => 6515
  | 5,4 => 3275
  | _,_ => 0
def TinyPrice : Prop :=
  ∀ {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {H : Raw}
    {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ}
    {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Sheet} {cv : κ → Curve}
    {k : ℕ},
    Host c E P true z g s t Γ h I D sh cv →
    ((c = Dual.first ∧ E = E₁) ∨ (c = Dual.second ∧ E = E₂)) →
    dim (planeIdeal P) = 3 → PlaneLaw P F 1 → InGraph P F H →
    1 ≤ planeA F → 1 ≤ planeB F → planeA F ≤ 11000 → planeB F ≤ 2000 →
    k ∈ ([1,2,3,4,6,10,16,26,44,70] : List ℕ) →
    planeA F ≤ 500*k → planeB F ≤ 20*k →
    0 < tinyFee (planeX F) (planeY F) →
    Γ.card ≤ tinyFee (planeX F) (planeY F)*k^2*10^12
end Iris71.Geo.Radial
end
end

/- IrisAxisVote -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Sheet} {cv : κ → Curve}
namespace Radial
def family (x y b : ℕ) : Family :=
  if y ≥ 2 ∨ x ≥ 6 then .full
  else if x = 5 then .weak
  else if b ≥ 6 then .front else .base
def floorG (E : ℚ) (x y : ℕ) := E * Plane.fee θ x y
def floorH (E : ℚ) (x y b : ℕ) :=
  floorG E x y/2 + E * Plane.a θ * b/(2*Dual.B)
def floorJ (E : ℚ) (x y a : ℕ) :=
  floorG E x y/2 + E * Plane.a θ * a/(2*Dual.A)
structure Vote (row : Axis) (E : ℚ) (x y a b : ℕ) (N : ℚ) : Prop where
  cls : row.family = family x y b
  G : val row.G ≤ floorG E x y
  H : val row.H ≤ floorH E x y b
  J : val row.J ≤ floorJ E x y a
  g : val row.g*N ≤ floorG E x y
  h : val row.h*N ≤ floorH E x y b
  j : val row.j*N ≤ floorJ E x y a
  paid : row.z = 0 ∨ (Plane.fee θ x y / θ + 1 ≤ row.tick ∧ val row.z*N ≤ Dual.B*Plane.fee θ x y)
def Voting (D₁ : Catalog) (E : ℚ) (lo hi : ℕ) : Prop :=
  ∀ {P : Ideal R} {F : R} {H : Raw} {g : Decoders} {s : K}
    {t Γ : Finset K} {h : ℕ} {N : ℚ},
    Packet g s t h → lo ≤ h → h ≤ hi → Γ ⊆ t → On g s P Γ →
    PlaneLaw P F 1 → InGraph P F H → TwoLight P →
    1 ≤ planeY F → (planeY F ≤ 2 → 4 ≤ planeX F) →
    1 ≤ planeA F → 1 ≤ planeB F → planeA F ≤ 11000 → planeB F ≤ 2000 →
    0 ≤ N → N ≤ 251 → N*Census.scale ≤ Γ.card →
    (planeX F = 4 → planeY F = 1 → planeB F ≤ 30 →
       Γ.card ≤ 342500*(2130706433*planeB F+30100)) →
    (3 ≤ planeY F → 0 < tinyFee (planeX F) (planeY F) →
       Γ.card ≤ 402820*(2130706433*planeB F+30100)) →
    ∃ i < D₁.size, Vote (D₁.item i) E (planeX F) (planeY F) (planeA F) (planeB F) N
def FirstVote := Voting Dual.Data.catalog880 E₁ 980 1514
def SecondVote := Voting Dual.Data.catalog1080 E₂ 1515 5433
end Radial
end Iris71.Geo
end
end

/- IrisAxisTicket -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Sheet} {cv : κ → Curve}
namespace Radial
structure Ticket where
  x : ℕ
  y : ℕ
  al : ℕ
  ah : ℕ
  bl : ℕ
  bh : ℕ
  rate : ℕ
def Ticket.Valid (r : Ticket) (lo hi : ℕ) : Prop :=
  ∀ {P : Ideal R} {F : R} {H : Raw} {g : Decoders} {s : K}
    {t Γ : Finset K} {h : ℕ} {N : ℚ},
    Packet g s t h → lo ≤ h → h ≤ hi → Γ ⊆ t → On g s P Γ →
    PlaneLaw P F 1 → InGraph P F H → TwoLight P →
    planeX F = r.x → planeY F = r.y →
    r.al ≤ planeA F → planeA F ≤ r.ah → r.bl ≤ planeB F → planeB F ≤ r.bh →
    0 ≤ N → N ≤ 251 → N*Census.scale ≤ Γ.card →
    (planeX F = 4 → planeY F = 1 → planeB F ≤ 30 →
       Γ.card ≤ 342500*(2130706433*planeB F+30100)) →
    (3 ≤ planeY F → 0 < tinyFee (planeX F) (planeY F) →
       Γ.card ≤ 402820*(2130706433*planeB F+30100)) →
    N ≤ val r.rate
structure Book where
  size : ℕ
  row : ℕ → Ticket
def Book.Valid (b : Book) (lo hi : ℕ) : Prop := ∀ i < b.size, (b.row i).Valid lo hi
end Radial
end Iris71.Geo
end
end

/- AtlasVoteLink71 -/
section
set_option maxHeartbeats 1700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Iris71.Dual Iris71.Certificate
variable {u v : Ticket} {b : Book} {x y a k m n d i j : ℕ}
variable {E N : ℚ} {r : Axis} {C : Catalog}
def firstColumn (y : ℕ) : ℕ := if y ≤ 2 then 4 else y
structure Site (x y a k : ℕ) : Prop where
  x0 : firstColumn y ≤ x
  x1 : x+2*y ≤ 18
  y0 : 1 ≤ y
  y1 : y ≤ 5
  a0 : 1 ≤ a
  a1 : a ≤ 11000
  k0 : 1 ≤ k
  k1 : k ≤ 2000
def Ticket.nextTo (u v : Ticket) : Bool :=
  decide ((u.y = v.y ∧ u.x = v.x ∧ u.al = v.al ∧ u.ah = v.ah ∧ v.bl = u.bh+1) ∨
    (u.bh = 2000 ∧ v.bl = 1 ∧
      ((u.y = v.y ∧ u.x = v.x ∧ v.al = u.ah+1) ∨
       (u.ah = 11000 ∧ v.al = 1 ∧
         ((u.y = v.y ∧ v.x = u.x+1) ∨
          (u.x+2*u.y = 18 ∧ v.y = u.y+1 ∧ v.x = firstColumn v.y))))))
def Ticket.beginAt (u : Ticket) : Bool :=
  decide (u.y = 1 ∧ u.x = 4 ∧ u.al = 1 ∧ u.bl = 1)
def Ticket.endAt (u : Ticket) : Bool :=
  decide (u.y = 5 ∧ u.x+2*u.y = 18 ∧ u.ah = 11000 ∧ u.bh = 2000)
def Ticket.pending (u : Ticket) (x y a k : ℕ) : Prop :=
  u.y < y ∨ (u.y = y ∧ (u.x < x ∨ (u.x = x ∧ u.al ≤ a ∧ (u.ah < a ∨ u.bl ≤ k))))
def Ticket.covers (u : Ticket) (x y a k : ℕ) : Prop :=
  x = u.x ∧ y = u.y ∧ u.al ≤ a ∧ a ≤ u.ah ∧ u.bl ≤ k ∧ k ≤ u.bh
theorem Site.start (p : Site x y a k) (h : u.beginAt = true) : u.pending x y a k := by
  obtain ⟨r,s,t,w⟩ := of_decide_eq_true h
  have hx := p.x0
  have ha := p.a0
  have hk := p.k0
  have hy := p.y0
  unfold firstColumn at hx
  unfold Ticket.pending
  split at hx <;> omega
theorem Site.stop (p : Site x y a k) (h : u.endAt = true) (he : u.pending x y a k) :
    u.covers x y a k := by
  obtain ⟨r,s,t,w⟩ := of_decide_eq_true h
  have hx := p.x1
  have ha := p.a1
  have hk := p.k1
  have hy := p.y1
  unfold Ticket.pending at he
  unfold Ticket.covers
  omega
theorem Site.step (p : Site x y a k) (h : u.nextTo v = true) (he : u.pending x y a k)
    (hn : ¬ u.covers x y a k) : v.pending x y a k := by
  have ha := p.a0
  have ha' := p.a1
  have hk := p.k0
  have hk' := p.k1
  unfold Ticket.pending at he ⊢
  unfold Ticket.covers at hn
  rcases of_decide_eq_true h with h|⟨h₁,h₂,h|⟨h₃,h₄,h|⟨a₀,b₀,c₀⟩⟩⟩
  · omega
  · omega
  · omega
  have hx := p.x1
  by_cases h' : v.y = y
  · rw [h'] at c₀
    have := p.x0
    omega
  omega
end Iris71.Geo.Radial
end
end

/- AtlasVoteCover71 -/
section
set_option maxHeartbeats 1700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Iris71.Dual Iris71.Certificate
variable {u v : Ticket} {b : Book} {x y a k m n d i j : ℕ}
variable {E N : ℚ} {r : Axis} {C : Catalog}
def Book.linked (b : Book) : Bool :=
  decide (0 < b.size) && (b.row 0).beginAt && (b.row (b.size-1)).endAt &&
    allN (b.size-1) (fun i => (b.row i).nextTo (b.row (i+1)))
theorem Book.cover (h : b.linked = true) (p : Site x y a k) :
    ∃ i < b.size, (b.row i).covers x y a k := by
  simp only [linked,Bool.and_eq_true,decide_eq_true_eq,allN_eq] at h
  obtain ⟨⟨⟨hn,h₀⟩,hf⟩,hs⟩ := h
  by_contra! he
  have hu : ∀ i < b.size, (b.row i).pending x y a k := by
    intro i hi
    induction i with
    | zero => exact p.start h₀
    | succ i ih =>
      exact p.step (hs i (by omega)) (ih (by omega)) (he i (by omega))
  exact he _ (by show b.size-1 < b.size; omega) (p.stop hf (hu _ (by omega)))
theorem Ticket.covers.cls (hc : u.covers x y a k)
    (hf : family u.x u.y u.bl = family u.x u.y u.bh) :
    family x y k = family u.x u.y u.bl := by
  obtain ⟨rfl,rfl,_,_,hk,hk'⟩ := hc
  unfold family at *
  by_cases h : u.y ≥ 2 ∨ u.x ≥ 6
  · simp [h]
  simp only [ite_eq_right h] at *
  by_cases h₅ : u.x = 5
  · simp [h₅]
  simp only [ite_eq_right h₅] at *
  split_ifs at * <;> first | rfl | contradiction | omega
end Iris71.Geo.Radial
end
end

/- AtlasVoteRat71 -/
section
set_option maxHeartbeats 1700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Iris71.Dual Iris71.Certificate
variable {u v : Ticket} {b : Book} {x y a k m n d i j : ℕ}
variable {E N : ℚ} {r : Axis} {C : Catalog}
def entryOK (fixed unitCost rate top bottom : ℕ) : Bool :=
  decide (max (fixed * Dual.unit) (unitCost * rate) * bottom ≤ top * Dual.unit^2)
theorem entryOK_spec {f z : ℕ} (hc : entryOK f z n m d = true) (hd : 0 < d) :
    val f ≤ (m:ℚ)/d ∧ val z*val n ≤ (m:ℚ)/d := by
  have hu := Dual.unit_pos
  have h₀ := of_decide_eq_true hc
  have h₁ := (Nat.mul_le_mul_right d (le_max_left ..)).trans h₀
  have h₂ := (Nat.mul_le_mul_right d (le_max_right ..)).trans h₀
  have ha := Nat.cast_le (α:=ℚ) |>.mpr (Nat.le_of_mul_le_mul_right
    (show f*d*Dual.unit ≤ m*Dual.unit*Dual.unit by
      rw [mul_right_comm, mul_assoc m,←sq]
      exact h₁) hu)
  have hb := Nat.cast_le (α:=ℚ) |>.mpr h₂
  push_cast at ha hb
  unfold val rat
  constructor
  · exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr ha
  rw [div_mul_div_comm]
  exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by rw [←sq];exact hb)
def numeratorF (x y : ℕ) := 28896*x+59128*y
def numeratorSide (x y s b : ℕ) := 2*s*numeratorF x y+28896*147152*b
def denominatorSide (s : ℕ) := 4*88024*s
theorem fee_num (x y : ℕ) : Plane.fee θ x y = (numeratorF x y:ℚ)/88024 := by
  unfold Plane.fee θ numeratorF
  push_cast
  ring
theorem g_num (n d x y : ℕ) :
    floorG ((n:ℚ)/d) x y = (↑(n*numeratorF x y):ℚ)/↑(d*88024) := by
  rw [floorG,fee_num,div_mul_div_comm]
  push_cast
  rfl
theorem h_num (n d x y k : ℕ) :
    floorH ((n:ℚ)/d) x y k =
      (↑(n*numeratorSide x y 277200 k):ℚ)/↑(d*denominatorSide 277200) := by
  unfold floorH floorG Plane.fee Plane.a θ B numeratorSide numeratorF denominatorSide
  push_cast
  ring
theorem j_num (n d x y a : ℕ) :
    floorJ ((n:ℚ)/d) x y a =
      (↑(n*numeratorSide x y 3612000 a):ℚ)/↑(d*denominatorSide 3612000) := by
  unfold floorJ floorG Plane.fee Plane.a θ A numeratorSide numeratorF denominatorSide
  push_cast
  ring
end Iris71.Geo.Radial
end
end

/- AtlasVoteVerify71 -/
section
set_option maxHeartbeats 1700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Iris71.Dual Iris71.Certificate
variable {u v : Ticket} {b : Book} {x y a k m n d i j : ℕ}
variable {E N : ℚ} {r : Axis} {C : Catalog}
def rowValid (r : Axis) (u : Ticket) (n d : ℕ) : Bool :=
  decide (r.family = family u.x u.y u.bl ∧ family u.x u.y u.bl = family u.x u.y u.bh) &&
  entryOK r.G r.g u.rate (n*numeratorF u.x u.y) (d*88024) &&
  entryOK r.H r.h u.rate (n*numeratorSide u.x u.y 277200 u.bl) (d*denominatorSide 277200) &&
  entryOK r.J r.j u.rate (n*numeratorSide u.x u.y 3612000 u.al) (d*denominatorSide 3612000) &&
  (decide (r.z = 0) ||
    (decide (numeratorF u.x u.y + 28896 ≤ r.tick*28896) &&
      entryOK 0 r.z u.rate (277200*numeratorF u.x u.y) (88024*88024)))
theorem rowValid_vote (h : rowValid r u n d = true) (hd : 0 < d) :
    Vote r (↑n/d) u.x u.y u.al u.bl (val u.rate) ∧
    family u.x u.y u.bl = family u.x u.y u.bh := by
  simp only [rowValid,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hc,hf⟩,hg⟩,hh⟩,hj⟩,hz⟩ := h
  have hg' := entryOK_spec hg (by positivity)
  have hh' := entryOK_spec hh (by unfold denominatorSide;positivity)
  have hj' := entryOK_spec hj (by unfold denominatorSide;positivity)
  rw [←g_num] at hg'
  rw [←h_num] at hh'
  rw [←j_num] at hj'
  refine ⟨⟨hc,hg'.1,hh'.1,hj'.1,hg'.2,hh'.2,hj'.2,?_⟩,hf⟩
  rcases hz with hz|⟨hz,hk⟩
  · exact .inl hz
  refine .inr ⟨?_,?_⟩
  · rw [fee_num]
    have h₀ := Nat.cast_le (α := ℚ) |>.mpr hz
    norm_num [θ] at h₀ ⊢
    linarith only [h₀]
  have he := (entryOK_spec hk (by decide)).2
  rw [fee_num,B,div_mul_div_comm]
  push_cast at he
  norm_num
  exact he
end Iris71.Geo.Radial
end
end

/- AtlasVoteCertified71 -/
section
set_option maxHeartbeats 1700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Iris71.Dual Iris71.Certificate
variable {u v : Ticket} {b : Book} {x y a k m n d i j : ℕ}
variable {E N : ℚ} {r : Axis} {C : Catalog}
def Book.certified (b : Book) (C : Catalog) (n d : ℕ) (idx : ℕ → ℕ) : Bool :=
  b.linked && allN b.size (fun i =>
    decide (idx i < C.size) && rowValid (C.item (idx i)) (b.row i) n d)
/-- At degree six on both axes, the usual width argument still gives a
payment. On the wider phase this payment extends through weighted degree 22. -/
def smallEdgeRow : Ticket := ⟨6,6,1,1,1,1,25100000000⟩
def smallGuardRow (wide : Bool) : Ticket := ⟨if wide then 21 else 17,1,1,1,1,1,25100000000⟩
def edgeRow : Ticket := ⟨6,6,1,1,1,1,26500000000⟩
def guardRow (wide : Bool) : Ticket := ⟨if wide then 21 else 17,1,1,1,1,1,26500000000⟩
def Outside (C : Catalog) (n d j e : ℕ) : Bool :=
  decide (j < C.size) && rowValid (C.item j) (smallGuardRow (C.item e).wide) n d && decide ((C.item j).z = 0) &&
  decide (e < C.size) && rowValid (C.item e) smallEdgeRow n d
theorem Book.gather {idx : ℕ → ℕ} (hc : b.certified C n d idx = true) (hd : 0 < d)
    (p : Site x y a k) :
    ∃ i < b.size, ∃ j < C.size, (b.row i).covers x y a k ∧
      Vote (C.item j) ((n:ℚ)/d) (b.row i).x (b.row i).y
        (b.row i).al (b.row i).bl (val (b.row i).rate) ∧
      (C.item j).family = family x y k := by
  simp only [certified,Bool.and_eq_true,allN_eq] at hc
  obtain ⟨hl,hu⟩ := hc
  obtain ⟨i,hi,hs⟩ := Book.cover hl p
  obtain ⟨hq,hr⟩ := hu i hi
  obtain ⟨hv,hf⟩ := rowValid_vote hr hd
  exact ⟨i,hi,_,of_decide_eq_true hq,hs,hv,hv.cls.trans (hs.cls hf).symm⟩
end Iris71.Geo.Radial
end
end

/- AtlasVoteWide71 -/
section
set_option maxHeartbeats 1700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Iris71.Dual Iris71.Certificate
variable {u v : Ticket} {b : Book} {x y a k m n d i j : ℕ}
variable {E N : ℚ} {r : Axis} {C : Catalog}
variable {x' y' a' k' : ℕ} {N' : ℚ}
theorem Vote.relax (h : Vote r E x' y' a' k' N') (he : 0 ≤ E)
    (hp : r.family = family x y k)
    (hf : Plane.fee θ x' y' ≤ Plane.fee θ x y) (ha : a' ≤ a) (hk : k' ≤ k) (hn : N ≤ N')
    (hz : r.z = 0 ∨ Plane.fee θ x y ≤ Plane.fee θ x' y' ∨ Plane.fee θ x y / θ + 1 ≤ r.tick) : Vote r E x y a k N := by
  have hg : floorG E x' y' ≤ floorG E x y := mul_le_mul_of_nonneg_left hf he
  have hq := div_le_div_of_nonneg_right hg (by norm_num : (0:ℚ) ≤ 2)
  have hu := mul_nonneg he Dual.slope.ap.le
  have hh : floorH E x' y' k' ≤ floorH E x y k :=
    add_le_add hq (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) hu)
      (mul_pos (by norm_num) Dual.B_pos).le)
  have hj : floorJ E x' y' a' ≤ floorJ E x y a :=
    add_le_add hq (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ha) hu)
      (mul_pos (by norm_num) Dual.A_pos).le)
  refine ⟨hp,h.G.trans hg,h.H.trans hh,h.J.trans hj,
    (mul_le_mul_of_nonneg_left hn (val_nn _)).trans (h.g.trans hg),
    (mul_le_mul_of_nonneg_left hn (val_nn _)).trans (h.h.trans hh),
    (mul_le_mul_of_nonneg_left hn (val_nn _)).trans (h.j.trans hj),?_⟩
  rcases h.paid with hz'|⟨h₁,h₂⟩
  · exact .inl hz'
  rcases hz with hz'|hz'
  · exact .inl hz'
  have hb : Plane.fee θ x y / θ + 1 ≤ r.tick := by
    rcases hz' with hz'|hz'
    · exact (add_le_add_left (div_le_div_of_nonneg_right hz' Dual.slope.pos.le) _).trans h₁
    exact hz'
  exact .inr ⟨hb,(mul_le_mul_of_nonneg_left hn (val_nn _)).trans
    (h₂.trans (mul_le_mul_of_nonneg_left hf Dual.B_pos.le))⟩
theorem exterior_vote {e : ℕ} (h : Outside C n d j e = true) (hd : 0 < d)
    (he : 19 ≤ x+2*y ∨ 6 ≤ y) (hxy : y ≤ x) (hn : N ≤ 251) (hy : 1 ≤ y)
    (ha : 1 ≤ a) (hk : 1 ≤ k) :
    ∃ i < C.size, Vote (C.item i) (↑n/d) x y a k N := by
  simp only [Outside,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hj,hr⟩,hz⟩,hi⟩,ht⟩ := h
  have hf : family x y k = Family.full := by
    unfold family
    rw [ite_eq_left (by omega : y ≥ 2 ∨ x ≥ 6)]
  by_cases he₁ : x+2*y < (if (C.item e).wide then 23 else 19)
  · refine ⟨e,hi,(rowValid_vote ht hd).1.relax (by positivity) ?_ ?_ ha hk ?_ (.inr (.inr ?_))⟩
    · rw [hf]
      exact (rowValid_vote ht hd).1.cls
    · change Plane.fee θ (↑(6 : ℕ)) (↑(6 : ℕ)) ≤ Plane.fee θ x y
      rw [fee_num,fee_num]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact_mod_cast (show numeratorF 6 6 ≤ numeratorF x y by unfold numeratorF; omega)
    · exact hn.trans (by norm_num [smallEdgeRow,val,rat,unit])
    rw [fee_num]
    have ha : 5*numeratorF x y ≤ (if (C.item e).wide then 37 else 30)*88024 := by
      unfold numeratorF
      split at he₁ <;> rename_i h' <;> simp [h'] <;> omega
    have h₀ := Nat.cast_le (α := ℚ) |>.mpr ha
    have hfull : (C.item e).family = Family.full := (rowValid_vote ht hd).1.cls
    cases hb : (C.item e).wide <;> norm_num [hb,hfull,Axis.tick,θ] at h₀ ⊢ <;>
      linarith only [h₀]
  refine ⟨j,hj,(rowValid_vote hr hd).1.relax (by positivity) ?_ ?_ ha hk ?_ (.inl hz)⟩
  · rw [hf]
    refine (rowValid_vote hr hd).1.cls.trans ?_
    cases hb : (C.item e).wide <;> rfl
  · rw [fee_num,fee_num]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply Nat.cast_le.mpr
    unfold numeratorF smallGuardRow
    cases hb : (C.item e).wide <;> simp [hb] at he₁ ⊢ <;> omega
  exact hn.trans (by norm_num [smallGuardRow,val,rat,unit])
end Iris71.Geo.Radial
end
end

/- IrisBook880 -/
section
namespace Iris71.Geo.Radial
open Iris71.Certificate
def book880 : Book := ⟨2211, fun i => ⟨
    Iris71.Certificate.entry 5 0x21084210842108421084210842108421084210842108421084210842108421084210739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739cc6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a52a94a5294a5294a5294a5294a5294a5294a5294a5294a5294a525294a5294a5294a5294a5294a5294a5294a52842108421084210842108421084210842108421084210842108421084210841ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce7398c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6314a5210846318c6318c6318c6318c6318c6318c6318c6318c5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5a94a5294a5294a5294a5294a5294a5294a5294a529294a5294a5294a5294a5294a5294a5294a5294a5294a5294210842108421084210842108421084210842108421084210842108421084210842108421084210839ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739cc6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6314a5294a529084210842106318c6318c6318c6e739ce739ce739ce739ce6b5ad6b5ad6b5ad6b5ad6b5ad6b18c6318c6318c6318c6318c6318c62d6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6a5294a5294a5294a5294a5294a5294a5294a5294a529494a5294a5294a5294a5294a5294a529421084210842108421084210842108421084210842108421084210842108421084210739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce7318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5290842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108484210842107bdef7bdef739ce739ce735ad6b5ad6b5ad6b5ad6318c6318c6318c6318b5ad6b5ad6b5ad6b5ad6a5294a5294a5294a5294a5294a5294a5294a5294a5294a529294a5294a5294a5294a5294a5294a5294a5294a5294a528421084210842108421084210842108421084210839ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084 i,
    Iris71.Certificate.entry 3 0x16db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249246db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6db6da492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492492249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249249 i,
    Iris71.Certificate.entry 14 0x22618986261898626189862618986261898626101440510144051014405101440510144051014405101440510144015005401500540150054015005401500540150054015005400100040010004001000400100040010004001000400100062618986261898626189862618986261898626189840510144051014405101440510144051014405101440510144051014405101440010004001000400100040010004001000400100040010004001000400189862618986261898626189862618986261898626189862618986261898405101440510144051014405101440510144051014405101440510144051014405101440510054015005401500540150054015005401500540150054015005401500540150054015005400100040010004001000400100040010004001000400100040010004001000400100040018986261898626189862618986261898626189862618986261898626189862618986261014405101440510144051014405101440510144051014405101440510144051014405101440510144051014405100540150054015005401500540150054015005401500540150054015005401500540150054015005401500540010004001000400100040010004001000400100040010004001000400100040010004001000400100040510144051014405101440510144051014405101440510144051014401500540150054015005401500540150054015005400100040010004001000400100040010004001000405101440510144051014405101440510144051014405101440510004001000400100040010004001000400100040010004001000405101440510144051014405101440510144051014405101440510144015005401500540150054015005401500540150054015005401500540150004001000400100040010004001000400100040010004001000400100062618986261898626189862618986261898626189862618986261898626189862618984051014405101440510144051014405101440510144051014405101440510144051014405100540150054015005401500540150054015005401500540150054015005401500540150054015000400100040010004001000400100040010004001000400100040010004001000400100062618986261898626189862618986261898626189862618986261898626189862618986261898405101440510144051014405101440510144051014405101440510144051014405101440510144051014401500540150054015005401500540150054015005401500540150054015005401500540150054015000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001898626189862618986261898626189862610144051014405101440510144051014405101440010004001000400100040010004001000400189862618986261898626189862618984051014405101440510144051014405101440010004001000400100040010004001000626189862618986261898626189862618984051014405101440510144051014405101440010004001000400100040010004001000400100040018986261898626189862618986261898626189862610144051014405101440510144051014405101440510144001000400100040010004001000400100040010004001014405101440510144051014405101440510144051014405101440510144051014405100540150054015005401500540150054015005401500540150054015005401500540150054015000400100040010004001000400100040010004001000400100040010004001000400100040010144051014405101440510144051014405101440510144051014405101440510144051014405100540150054015005401500540150054015005401500540150054015005401500540150054015000400100040010004001000400100040010004001000400100040010004001000400100040010144051014405101440510144051014405101440510144051014405101440510144051014405101440150054015005401500540150054015005401500540150054015005401500540150054015005400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010006261898626189862618986261014405101440510144001000400100040018986261898626189862610144051014405101440510144001000400100040010004001000626189862618986261898626101440510144051014405101440510004001000400100040010004001000626189862618986261898626189862618984051014405101440510144051014405101440010004001000400100040010004001000626189862618986261898626189862618984051014405101440510144051014405101440510144051000400100040010004001000400100040010004001000405101440510144051014405101440510144051014400100040010004001000400100040010004001000400101440510144051014405101440510144051014405101440510144051014405101440150054015005401500540150054015005401500540150054015005401500540010004001000400100040010004001000400100040010004001000400100040510144051014405101440510144051014405101440510144051014405101440510054015005401500540150054015005401500540150054015005401500540150054015005400100040010004001000400100040010004001000400100040010004001000400100040010144051014405101440510144051014405101440510144051014405101440510144051005401500540150054015005401500540150054015005401500540150054015005401500040010004001000400100040010004001000400100040010004001000400100040010144051014405101440510144051014405101440510144051014405101440510144051014405101440510144015005401500540150054015005401500540150054015005401500540150054015005401500540150054015005400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100062618986261898626189862618986261898626189862618986261898626189862618986261898626189862618986261014405101440510144051014405101440510144051014405101440510144051014405101440510144051014405101440510144015005401500540150054015005401500540150054015005401500540150054015005401500540150054015005401500540150004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010144051014405100040010004001014405101440510004001000400101440510144051000400100040010006261898626189862610144051014405101440010004001000400101440510144051014405101440010004001000400100040010004051014405101440510144051014400100040010004001000400100062618986261898626189862618986261898626189862610144051014405101440510144051014405101440510144001000400100040010004001000400100040010004001898626189862618986261898626189862618986261014405101440510144051014405101440510144051000400100040010004001000400100040010004001000626189862618986261898626189862618986261014405101440510144051014405101440510144001000400100040010004001000400100040018986261898626189862618986261898626189862618986261898626189840510144051014405101440510144051014405101440510144051014405100040010004001000400100040010004001000400100040010004001000626189862618986261898626189862618986261898626189862618986261898626189862618986261898626189862618986261898626101440510144051014405101440510144051014405101440510144051014405101440510144051014405101440510144051014405101440510144015005401500540150054015005401500540150054015005401500540150054015005401500540150054015005401500540150054015005401500040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000405101440510144051014405101440510144051014405101440510144051014403d00f403d00f403d00f403d00f403d00f403d00f403d00f403d00f403d00f403d00c003000c003000c003000c003000c003000c003000c003000c003000c003000c0025009402500940250094025009402500940250094025009402500940250094025007001c007001c007001c007001c007001c007001c007001c007001c007001c007001500540150054015005401500540150054015005401500540150054015005401500400100040010004001000400100040010004001000400100040010004001000400100040010003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c00200080020008002000800200080020008002000800200080020008002000800200080020008001000400100040010004001000400100040010004001000400100040010004001000400100040008002000800200080020008002000800200080020008002000800200080020008002000800200040010004001000400100040010004001000400100040010004001000400100040010004001898626189862618986261898626189862618986261898626189862618986261898626189862618986261898626189862618986261898626189862618986261014405101440510144051014405101440510144051014405101440510144051014405101440510144051014405101440510144051014405101440510144051005401500540150054015005401500540150054015005401500540150054015005401500540150054015005401500540150054015005401500540150054015000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001000400100040010004001 i,
    Iris71.Certificate.entry 14 0x2af8abe2af8abe2af8abe2af8abe2af8abe2af88982260898226089822608982260898226089822608982260898005001400500140050014005001400500140050014005001400140050014005001400500140050014005001400500140052af8abe2af8abe2af8abe2af8abe2af8abe2af8abe226089822608982260898226089822608982260898226089822608982260898005001400500140050014005001400500140050014005001400500140050abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe22608982260898226089822608982260898226089822608982260898226089822608982260014005001400500140050014005001400500140050014005001400500140050014005001400140050014005001400500140050014005001400500140050014005001400500140050014abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af889822608982260898226089822608982260898226089822608982260898226089822608982260898226089822600140050014005001400500140050014005001400500140050014005001400500140050014005001400500140014005001400500140050014005001400500140050014005001400500140050014005001400500140052af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe0050014005001400500140050014005001400500140014005001400500140050014005001400500140052af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af801400500140050014005001400500140050014005001400500142af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe005001400500140050014005001400500140050014005001400500140050005001400500140050014005001400500140050014005001400500140052af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe226089822608982260898226089822608982260898226089822608982260898226089822600140050014005001400500140050014005001400500140050014005001400500140050014005000500140050014005001400500140050014005001400500140050014005001400500140052af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe226089822608982260898226089822608982260898226089822608982260898226089822608982260898005001400500140050014005001400500140050014005001400500140050014005001400500140050005001400500140050014005001400500140050014005001400500140050014005001400500140052af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af889822608982260898226089822608982260898005001400500140050014005001400500140050abe2af8abe2af8abe2af8abe2af8abe22608982260898226089822608982260898005001400500140050014005001400500142af8abe2af8abe2af8abe2af8abe2af8abe226089822608982260898226089822608980050014005001400500140050014005001400500140050abe2af8abe2af8abe2af8abe2af8abe2af8abe2af88982260898226089822608982260898226089822608980050014005001400500140050014005001400500140050abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af80140050014005001400500140050014005001400500140050014005001400500140050014005000500140050014005001400500140050014005001400500140050014005001400500140050014abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af80140050014005001400500140050014005001400500140050014005001400500140050014005000500140050014005001400500140050014005001400500140050014005001400500140050014abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe00500140050014005001400500140050014005001400500140050014005001400500140050014001400500140050014005001400500140050014005001400500140050014005001400500140052af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af889822608982260898005001400500140050abe2af8abe2af8abe2af889822608982260898226089800500140050014005001400500142af8abe2af8abe2af8abe2af8898226089822608982260898226001400500140050014005001400500142af8abe2af8abe2af8abe2af8abe2af8abe22608982260898226089822608982260898005001400500140050014005001400500142af8abe2af8abe2af8abe2af8abe2af8abe22608982260898226089822608982260898226089822600140050014005001400500140050014005001400500142af8abe2af8abe2af8abe2af8abe2af8abe2af8abe0050014005001400500140050014005001400500140050abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe0050014005001400500140050014005001400500140050014005001400500140014005001400500140050014005001400500140050014005001400500140052af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8014005001400500140050014005001400500140050014005001400500140050014005001400140050014005001400500140050014005001400500140050014005001400500140050014abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af801400500140050014005001400500140050014005001400500140050014005001400500050014005001400500140050014005001400500140050014005001400500140050014abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400140050014005001400500140050014005001400500140050014005001400500140050014005001400500140052af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af889822608982260898226089822608982260898226089822608982260898226089822608982260898226089822608982260898005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014abe2af8abe2af801400500140050abe2af8abe2af801400500140050abe2af8abe2af8014005001400500142af8abe2af8abe2af889822608982260898005001400500140050abe2af8abe2af8abe2af8abe00500140050014005001400500142af8abe2af8abe2af8abe2af8abe00500140050014005001400500142af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af88982260898226089822608982260898226089822608980050014005001400500140050014005001400500140050abe2af8abe2af8abe2af8abe2af8abe2af8abe2af88982260898226089822608982260898226089822600140050014005001400500140050014005001400500142af8abe2af8abe2af8abe2af8abe2af8abe2af889822608982260898226089822608982260898005001400500140050014005001400500140050abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe226089822608982260898226089822608982260898226089822608982260014005001400500140050014005001400500140050014005001400500142af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8898226089822608982260898226089822608982260898226089822608982260898226089822608982260898226089822608982260898226089800500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140052af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe005001400500140050014005001400500140050014005001400500140050014005000f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f002f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f00bc02f009002400900240090024009002400900240090024009002400900240090024009001b006c01b006c01b006c01b006c01b006c01b006c01b006c01b006c01b006c01b00500140050014005001400500140050014005001400500140050014005001400500140050014003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f003c00f002c00b002c00b002c00b002c00b002c00b002c00b002c00b002c00b002c00b002c00b002c00b001c007001c007001c007001c007001c007001c007001c007001c007001c007001c007001c007000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c00300040010004001000400100040010004001000400100040010004001000400100040010004001abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8abe2af8898226089822608982260898226089822608982260898226089822608982260898226089822608982260898226089822608982260898226089822608982260014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014005001400500140050014 i,
    Iris71.Certificate.entry 10 0x2e07c140340a0200601403008010c8280801a054110380b024070140400c020042f09c20068110380b024070140400c020042f09c20068110380b024070140400c02004320a41c04c0d02c0901c0500c02004380b82607c19050100340b0240801c060140400c020043d0c8290881c05c130400d02c0901c05010030080112c3f0b8220701704c100340b020060140400c020044f1103d0c8290881c05c130400d02c09020070180501003008011644a0f4320a4220701704c100340b0240801c060140400c02004591283d0c8290881c05c130400d02c090200701805010030080118c5611c400c4290881c05c1303c0c0280901c0501003008011805c14c4b1103d0dc2d0a42507c1a0581203c0c028090200701805010030080119c63158470fc390d02c0941f068160480f0300a0240801c060140400c020046718c5611c450f0320a8230741804c0f0300a0240801c060140400c02004330a02006817050100340b0240801c0500c020042f090170400d02c0901c06010020042f090170400d02c0901c06010020044a0d0260701704c100340b0240701403008011242e0881c05c130400d02c090200500c020044c0e0290881c05c130400d024070140400c02004530f8330a8220701704c100340b0200601003008011844c0cc2a0881c05c100340b024070180400c02004701744d100340a8220701704c100380c0280901c0500c020046c1744d100340a8220701704c100380c0280901c0501003008011dc7219c5d134400d02a0881c05c130400e0300a0200601003008011dc7219c5d134340a8220701704c100380c028080180400c02004871e86e16c490ec3009c2006815048100380c0280901c0500c0200487204751a8581243b0c0270801a054120400e0300a024070140400c020048d21c7a1b85b1243b0c0270801a054120400e0300a020060100300801234871e86e16c490ec3009c2006815048100380c028080180400c02004ce18c013f8bf158010e02705c100340b0240700c010e02305c130400d02c09014020043008c1704c100340b024050080111429070130340801002004450a41c05c130340801002004380a4220701303408010020045d0fc2a0701302c07010020044c0d02205c1002c0701002004611303f0d02a0881c0400b01c04008011e8611383f0a41b0480c01c04008012046b13833084160400c02807010020047a1844e0cc2906c120300a01c04008012508e1d86213c400d02a0881c06015048100380a01c04008012989f240821d86213c400d02a0881c06015048100380a01c04008012989f240821d86213c400d02a0881c06015048100380a01c04008012b8a7280851b85b1243b0c0270801c06015048100380a01c04008012e4b1280851b85b1243b0c0270801c06015048100380a01c04008012e4b1280851b85b1243b0c0270801c06015048100380a01c0400801324c12e49a2006a160470e42e0942007018054120400c0240601002004d5330b9268801a85811c390b8250801c060150400c0240601002004d8310b22507b19852108350ac250801c060150400c02406010020050c3a4ca2bc98210560051a3d4d52e4a022c6812801485193d0d42e0aa24c7f1b85f148400043208c140400d0100118c2603404004630980d010010cc2205c0900c01174330881702403004540cc2a08817024030044c0d01c02c04008011703f0a81702c040080120c4c0d02205c09010020049316c3b09c1502c07010020048516c3b09c1502c07010020049316c3b09c1502c0701002004c12145b0ec270601001c03004c9280851b8490ec30080150380700c01324a02146e1243b0c0200540e01c03004e82e49a1a8470b8200540b01803004e82e49a200580e4250701502c0600c013e0e12ec9b2046b164480e8320ac250801c0600e01c03004f8384bb26c811ac591203a0c82b094200600e01c03004f8384bb26c811ac591203a0c82b094200600e01c030050335cb32547c19c5310c3a0c82b094200540e020040080140cd72cc951f06714c430e8320ac250801c0601503808010020050335cb32547c19c5310c3a0c82b09420070180540e020040080141cdb2d8971f459134430e8320ac25080180480c01c040080141cdb2d8971f459134430e8320ac25080180400a01c040080141cdb2d8971f459134430e8320ac25080180400a01c04008015e957464e62f09a1f8671644d10c3a0c82b09420060120380a01c0500c020057a55d19398bc2687e19c59134430e8320ac25080180480e028080180400c02005764dd0335cb32547c19c59134430e8320ac25080180480e028080180400c020059f5651f3bcc7294891dc671644d10c3a0c82b0941c054100300901c0501003008015dd333eccd2a0891dc671644d10c3a0c82b09420060120380c0280901c060140400c02005774ccfb334a82247719c59134430e8320ac25080180480e0300a0200701805010030080167d5947cef31ca52247719c59134430e8320ac25080180480e0300a02007018050100300801204290200120429020011ac2201c011641c01c0117c170180129c4f05c060048d0fc16014012343f048050048d0cc12014012c87b10823034040050c2c87b1082303404004dc2605b0c01802c04004dc2605b0c01802c04005413c8c929c8b18c500f4270600b01001538f2324a722c631403d09c1802c04005413c8c929c8b18c500f4270600b01001518e12ec9b170480bc1b03c0800c01518e12ec9b170480bc1b03c0800c01518e12ec9b2045c1202f06c0f020030051c310871803d09c180340700c01470c421c600f4270600d01c030051c310871803d09c180340700c016f9734d501358941ec600f4270641102c07010020059c54514388b925c7b1803d09c190440b01c040080167151450e22e4971ec600f4270641102c0701002005de6394b44ce52f89e2247719c59134430e8320ac25070150480e0300a020070180501003008016b960480ec3049e2247719c59134430e8320ac2508018054120400e0300a0240801c060140400c02005ae581203b0c1278891dc671644d10c3a0c82b0942006015048100380c0280902007018050100300801839de6394b44ce52f89e2247719c59134430e8320ac2508018054120400e0300a0240801c060140400c02005ae581203b0c1278770e8190440c028070140400c02005ae581203b0c1278770e8190440c024070180501003008016b960480ec3049e1dc3a064110300901c060140400c02005ae581203b0c1278770e8190440c024070180501003008016b960480ec3049e1dc3a064110300901c060140400c02005ae581203b0c1278770e8190440c024070180501003008019e23e7798e52d13394be278770e8190440c024070180501003008019e23e7798e52d13394be278770e8190440c024070180501003008019e23e7798e52d13394be278770e8190440c024070180501003008019e23e7798e52d13394be278770e8190440c024070180501003008019e23e7798e52d13394be278770e8190440c024070180501003008019e23e7798e52d13394be278770e8190440c02407018050100300801b829d8b5d06094142cde278891dc671644d10c3a0c82b0942007c1d064150480f0340b02407018050100300801b829d8b5d06094142cde278891dc671644d10c3a0c82b0942007c1d064150480f0340b02407018050100300801b829d8b5d06094142cde278891dc671644d10c3a0c82b0942007c1d064150480f0340b02407018050100300801b829d8b5d06094142cde278891dc671644d10c3a0c82b0942007c1d064150480f0340b02407018050100300801 i,
    Iris71.Certificate.entry 11 0x1f401681e0260300480700a01001001fa00c41381f0320500800d0140200300400600800fd005c0980f8190200340500800c01001802003f401702603e0640800d0140200300400600800fd00620a00d8120180280400600800800fd006e0b41281e03004c0780c0140200380600a01001802003f401e0310500840d81602403c0600a01001802003004007e804a07c0b41081b02c0480780c01401c0280400600800fd009c10c1e0310500840d81602403c0600a01001c0300500800c01001fa01602483c0620a01081b02c0480780c0140200380600a01001802003f402c0490780c4140210360580900f0180280400700c01402003004007e80620aa1181f8300500840d8160240380580901001802003004007e805f0b6148250430780d8160280480780c8150220380580901001c0300500800c01001fa01983105508c0f81c0330560900f01902a0440700b0120200380600a01001802003f40330620aa1182203b0620a41101c02e0480700b0120200380600a01001802003f401902703e0640b01301e0300500800e01802002003f401702302c03c0600a01001802803003f401702302c03c0600a01001802803003f402483304a06c0b01201e0300500800c01001001fa0120168210360580900f0180280400700800800fd00960dc140210360580900f0180200300400600800fd00a40f41902904206c0b01201e0300500700a00c01001fa0180258320520840d81601e0300500800c01401802003f403785c0980fc1982904206c0b01201e0340580901001802002003f403585c0980fc1982904206c0b01201e0340580901001802003004007e80760e21982e04c07e0cc148210360580900f01a02c0480700a00c01001fa01d8388660b81301982904206c0b01201e0340580900e01401802003f40430790da1682403a05e0980f8190280440780d0160240400600800800fd010c2003a0690ae1201d02f04c07c0c81402203c0680b0120200300400600800fd01182183c86d0b41201d02f04c07c0c81402203c0680b01201c02803004007e808c10c1e43685a0900e81782603e0640a01101e0340580900e01401802003f4066862fa03f45f055fa00dc1301601e0300500800c00be80370440580900f01802804004003f401782202c0480780c01402002001fa01101401b02403003803003f40220280360580900c00e00c00fd006e0a01081b02403003803003f402e03e05206c0900a00c00c00fd00960cc1081601e02803003003f403004b07c0cc1482103603c05006006007e80790c01341f02803404405806006007e80800d41341902002a03c0580900c00c00fd00f2180268320500680880b01201801801fa024c468750c21381f8330520840d8170280440780d01201801801fa02944f08f1021d43084e07e0cc1482103605c0a01101e03404806006007e80a513c23c408750c21381f8330520840d8170280440780d01201801801fa02b45309f1081b42d0480740bc1301f03605c0a01101e03404806006007e80b816027c4206d0b41201d02f04c07c0d8170280440780d01201801801fa02e05809f1081b42d0480740bc1301f03605c0a01101e03404806006007e80c81802e04c87f0d215c2303805a0900f81b02e0500880f01602002803003f406a0cb1702643f8690ae1181c02d04807c0d81702803c0580800a00c00fd01ae30c588930f4194288410680a81201f03605c0a00f01602002803003f40858e81922b84b8830abf408c8f41a82e04f88a0ce127e81202303cc698b71522483f06d0bc1441ffd00620880980f01800fe806204a03001fd00c409406003fa00c81081601000be805c0640840b008005f40298320520840b008005f402583303602801801fa016c1f02902c02801801fa02082583304205804003003f404905a0740980a00a00c00c00fd01081681d02602802803003003f404905a0740980a00a00c00c00fd01802102d03a04c05c07806005f406409f1081b42403a05e07c0a00d00c00be80c813e210368480740bc0f81401a018017d01ce2e04c86908c0b40f814014014017d01ce2e04c87f0ae0e01201b02802802802fa03dc700ba1342003505808e0e41882a04807c0d81701a018017d01ee3805d09a1001a82c0470720c41502403e05c06806005f407b8e01742684006a0b011c1c8310540900f81701a018017d0204358590940f6198290420720c41502403e05006807006007e81021ac2c84a07b0cc148210390620a81201f03605c0a00d00e00c00fd0204358590940f6198290420720c41502403e06c0b81401a01c01801fa04186d0b512c1f02c04c0840e41882a04807c0b81101601801801fa04186d0b512c1f02c04c0840e41882a04807c0b80f01201801801fa04186d0b512c1f02c04c0840e41882a04807c0b80f01201801801fa05e4ab1181ca2ec4c87d0cc160260420720c41502403e05c0880d01201802002003f40bc9562303945d8990fa1982c04c0840e41882a04807c0b81101a0240380500600800fd02ea4d8810d61642503d8660b0130210390620a81201f02e0440680900e01401802003f40cf15823c3b8630a41101d8330580981081c8310540900d81401e02c0400600800c01001fa05d8990fa19829c440760cc160260420720c41502403e05c0880d0160240400600a01001802003f40bb1321f4330538880ec1982c04c0840e41882a04807c0b81101a02c0480700c01402003004007e819e2b0478770c61482203b0660b0130210390620a81201f02e0440680b01201c0300500800c01001fa020014007fa020014007fa01a810806fa01600d806fa01780b005fa02982701600bf404603e02a013e808c07c044027d01180c808804fa02c43d04104403001fd02162c43d04104403001fd01b625c2d02f02e02801fd01b625c2d02f02e02801fd02803c4640a61141882783c04c05c05003fa0534788c814c2283104f0780980b80a007f40a00f11902984506209e0f01301701400fe81451c02e84d05b08e0b80d00e00e00be81451c02e84d05b08e0b80d00e00e00be81451c02e84d0800b611c1701a01c01c017d023630c4305f0780980b80c00c00be811b1862182f83c04c05c06006005f408d8c310c17c1e02602e03003002fa06f4b91342003544987a0be0f01301802002803003003f40cd9502263845c0960f417c1e02603004005006006007e819b2a044c708b812c1e82f83c04c0600800a00c00c00fd03ba634a51121c82f44e8880ec1982c04c0840e41882a04806c0a01101a02c0480700c01402003004007e81ad2be47c758c013a2203b0660b0130210390620a81201f02e0500880f01a02c0480800e0180280400600800fd035a57c8f8eb180274440760cc160260420720c41502403e05c0a01101e0340580901001c0300500800c01001fa0834ee98d294448720bd13a2203b0660b0130210390620a81201f02e0500880f01a02c0480800e0180280400600800fd035a57c8f8eb1802743b0390300400580900c01001802003f40d695f23e3ac6009d0ec0e40c0100160200300500800c01001fa06b4af91f1d63004e8760720600800b0100180280400600800fd035a57c8f8eb1802743b0390300400580800c01402003004007e81ad2be47c758c013a1d81c81802002c0400600a01001802003f40d695f23e3ac6009d0ec0e40c0100160200300500800c01001fa09dd1e9dd31a528890e417a2743b0390300400580800c01402003004007e827747a774c694a2243905e89d0ec0e40c0100160200300500800c01001fa09dd1e9dd31a528890e417a2743b0390300400580800c01402003004007e827747a774c694a2243905e89d0ec0e40c0100160200300500800c01001fa09dd1e9dd31a528890e417a2743b0390300400580800c01402003004007e827747a774c694a2243905e89d0ec0e40c0100160200300500800c01001fa0b7d4e22c39e604a010a1ba274440760cc160260420720c41502403e0780e0180280440700c0140200300500800c01001fa0b7d4e22c39e604a010a1ba274440760cc160260420720c41502403e0780e0180280440700c0140200300500800c01001fa0b7d4e22c39e604a010a1ba274440760cc160260420720c41502403e0780e0180280440700c0140200300500800c01001fa0b7d4e22c39e604a010a1ba274440760cc160260420720c41502403e0780e0180280440700c0140200300500800c01001 i,
    Iris71.Certificate.entry 35 0x17604e6c028771323ece8a7722f93a37066cef0bf893596571c50318a5c6e2522a1fbaecbe16439d8db807b7b016967ccbb02736014789a205673a3e4dfcad9c239892c9c4db11e973508e288a49dd41d6ee65c75fc3752ee77681cadcda73b4caec7cb16c5ae346f0ec6dc03dbd80b4b3e65d8139b008f25b466d17618e7c2248cb8e44fd80a8d17fd5cdb49071d20b5dbcfaef55b6a4740a26d30402dab1399bcd958c057a729dafacf2512cbe6237604e6c023c96d19b45d8639f089232e39141b0e8085ff5736d241c7482d76f3ebbd56da91d0289b4c100b6ac4e66f36563015e9ca76beb3c944b2f988dd8139b00894a9f14731106d74e4398e5e043e69267f61087303cbbd87f9ed6d8ee5a2ad21ece7e5dab3b38c875401a9103f9f4a05d8139b00a034deab131d302e7656ecebcec9b37b3f69152a5a011d1ca1da9e87362cfb78bf99636c96e49f2bf42c680d75facb562da909638591a89008adaded8695218346fa91320e1e4fb5be70d7604e6c025bf75c2b47719db2488a9f8d1f0c58844020fdaaf56c0a39f4027d3c67c5ce5e067c9da2e3501233454aabb651c49c86cadd58c0549fdc267283676a924e4e1ed5a984322d72ec09cd804b87057289a55f2e331c25ff1ddeadd4606bbae8545173af4c71ecac5b6a0d8703bc822c3173f575e0df7b4ca62540c55147900db217d5150640c80b4027d08f03d8f0b5a53e5d8139b00a853e33c533d2a087a7cd1f3784c379582f92107b97b1f04ec416347eeeb53e48bf6fd7321b96f6e0af164e999e7cfa23239c61585898b0368ad81cadad537f6792a97a575c950fe633ee9df79ee3d33ae5d9325660e923bb02736015818a3b3e6daeaf9cc8c7c37d68b7a5dfe10be7c6dc61035adf4c132abc8d78a535302d87e38f199c369cf330644edc05f16d5588a7f2f5621495d94dba856d475c4efb8e0fe9a808ad012deb87d324d5296f347cd5855f7604e6c02b0314767cdb5d5f39918f86fad16f4bbfc217cf8db8c206b5be982655791af14a6a605b0fc71e333d2f18e560c89db80be2daab114fe5eac4292bb29b750ada8eb89df71c1fd350115a025bd70fa649aa52de68f9ab0abeec09cd8051f5c57b4997c709d10bbe3de5a43915b553f4a3acc97ae0ff0e0ef7cde849b93e5019320bb2179608e414a0b0c8f40313f07eb9ba36ac131e4d036016a991319598f7a225999dfda1ee739fe560dc6fdf00d82ec09cd80535dba3b8a752ff7073dec8484e60df8eb4ca4f7ecb68fa44c6712f14abf8a15ee096fc24e865268bf0d5a66fb2b96a71d1c8ba59b8a7b027d695ad881acecfdbf7978cfd5e62a0d3c5d9528a1501aa1e3a82a53d44175526d371c984bf289c8a9465e4409219ba56e234682693bb02736014ac916e229bfec0214ecd7e4a987a40becb0104641a9f180c423c0bea18527ebb2b456f95e6cd15dc372540355be427a67b181d42c1328c2557c24f9322b5eb042d4d853f3ba9853b67652b20153725dcb5cae4a4766410919a117cd1d26150f22ddf82e8442338aeb7604e6c0295922dc4537fd80429d9afc95302b77b30e2307ff8a43f99e63982397a002ffc196305f922b891392e8229a6da615790cdc5c2d0d7e7c96062ba51de8c4e05147bc9952ef7592d1da6ad25dcb5cae4a4766410919a117cd1d26150f22ddf82e8442338aeb7604e6c022002dcf03eb49f2ff7624ea204d38cc4171a4ccf536378f0de4a6a589c55cc734891a99238f0dc2b770fb2d54843bd9ebfab936b99022f78ca442ea9c845f3e4f217604e6c01ed8adf85432aa417e7575e18aac2ea82e796e3016a2ad11071855ade697789ae11332d6e0114a23399c961b42869d4057604e6c01ed8adf85432aa417e7575e18aac2ea82e796e3016a2ad5706b085ade697789ae11332d6e0114a23399c961b42869d4057604e6c029673d5284591f00b6810e13682df1a648a9af58d97233ab08ac468aac8a96c46d8d1796d48532cacbc8f9e2591afcb1ebacdec2c10f7e498da0d12d9b5bb02736014376d1f49e4abb967b435a4810658d6678ec520657117b3c8ffab03bedb8a5ad5cc5e8aca6fcb2d2e470f2231331882658cf71e12816baf4d8fb10fc3a5d8139b009778d1531124955975ce5344dcb81492f906d11e2830d3896efc19679b5e7b262d9bcc6573cb466a63c32b4d4c5c344121b8b3c2d4199f09b87f6c37e44f7110a825d8139b00980d81c58ee697fd4dbb7a1d7eb5bb878fa66121e03ac762a938179ff72dcad94de6be5fbff7460a2b1fdf2957a150d7265eca676505def9787d71405acf47380809dbb5c03cbb02736015313d54ae4b6678abb76f43afd6b770f1f4cc243c0758ec55270380b98cc35fbff7460a2b1fdf2939553e49a6a0407b9421c346bea0bbdf2f0fae280b59e8e701013b76b80797604e6c0299fc02adc7fce373e7cfe3953ae1b197ca1e38fd9c232432c8695f1e604d0b8fe4686566ee423aab21c2fc34e162e8ac908b3044d19a578a22358d051f4457408b48874021391ecc84dc9e02b61703a56445517604e6c02966bedc34a5c8678982dbfa7b8f21023889e38fd9c2369dafb0667f4df22ccb59a98218ca2ced02ed90a7685009083c09c6bdf98d325d42b12358d051f4b028a71496d634088f5a54bcb1df84faef3c056c2e074ac88aa2ec09cd8054f999433a7bf7b95b356bcfb4e46b59f26be9ea71557147eb1bedb526c18d983bebcab1f4c8342620c2b31ebfed9d0e16965b554a70dd6ff84aa37c3b695d0fb89527ab592e24e33890f4bd831a0c76b57e830e801d8e31c4e90964bb0273601549f5c1fa9efdee56cd5af3ed391ad67c9b126eb0df1b6a4d831b34e725bc63e990684c4185663d7fdb3a1c2d7351e434e215416a95fac7b852ba1f712a4f56b25c49c67121e97b063418ed6afd061d003b1c6389d212c97604e6c029fa57de8cd562e2e89181f839f0285a5531c82f7c1034da043f7642691d76be591d4ad7418f609ad98a02014e7b9a4da8c512d6e933c03a4a215f1eb7c413d2c11c83ee6eb64feaad46d9fe9328eb436188c3e719315f28dd54b2cddd8139b00ab4d5f6534d7ab0e0a69f2607649bf8369883baa02a6f47804dfdc7decb4ab6514fe0567e40b6c8cc78f97a988b516ed28c22e2a64bc36e2b499e01d25122eeb791a3bc6b68841f7375b28ccabcb591c52e7a51d01a75c538c2dcc10719315f28dd54b2cddd8139b00ac5a1368b5020cfd8671aa2630c9c8cad3581912e8b8e9fe514c1aa08b72332c66ad3361421ac6abff2575c57c472cc8a77e458c54827742088d8cca271161288f7231044d1a457e081888b5b2de6d186a25621c3fa28a0375ed49aa6c6d3fb5eec09cd80565b07685a86aed08938d5131864e46569ac10170e4674ff28a60d618b2509985e137030e68a2ce60880aca8bf48685913d4762f1a43ee4696471db8cba8bba662f11882268d22bf040c445ad96f368d04229ece1fd14501baf6a4d536369fdaf7604e6c020c5ef7fb1f5598f69bb0273601439343d41e6009b151b2d82196bb0273600e4e20ca2dbe8e0950ab98ca9274cd72729c845ab1de91e63e35b217f9ea9b64c13dff2b929ea202ec09cd803de5b515869076db949eff7b3c92d3e5735266b9394e461968b868f31f1ad96c00a986b31326d0a3106819bd7604e6c019de18934337afbb4a4e09833ca9409b22fd28ae2292228a74ce44559b6426b496ee26996de4ba8987237a7dbb02736010df951c11a30d21e42d11e86085a76a0d90ab52db49571037cb224ed3cb8d2f69b2c117604e6c021bf2a3823461a43c8510c400b49b13fae3969da83642bce2470b5c40df2c893b4f2e34bda6cb045d8139b0068afef436ad8c086a14bce81b02ec9373bd579fd0fa0adb1581d56b12e1d1247b1c1752ef4bd8677604e6c0236d480983687602d960e1480e2afe0370ad8078f61da6c19b0264b1031d948d256459cb5ec929add8139b007bc48772eda2e30c4d81b9f1ddac315818653f6ef4d89b066c0992c40c7652349591672d7b24a6b7604e6c023aa4a39f3a51a92e8655387518b7997496557b334c7a83f04f416b1724e64a780147c930992c24a516eb2a0461843f805a9de924aec09cd804cc5075cf7fa5109d6d7864ffc1aa345747af2779c8456e34392a9eb9500452db8bdffa3c08ce1943b03812a579630c96ec09cd805127335bb8fa73aa02ef62ccb71a6d716ae2f679f30453083fae28c60004f0ed4e2c89a094b0721478119c32876070254af2c6192dd8139b009ad65d83b018829d51d4b472122c0c7f32761be962ceb650976d53d8f3e079d77ee87640fffc8ca8e188c6f10eaa0dc895f79ce7abb0273601423901fd27e8cc481c4ab05e91775523aeacffb66bf17aaafae22c3f1cbfe5373eb53c9d8118b6526856f1b23593b7b146dc24c6082946a710eb73f6fa216256cb43e66ca4f088983a02904611a051523a7238bb027360159cf93d2ea0d0120c4d71876ff8e29256cd0d631c735d06d08cfb1736f2385972a521aa7018788d3b0f78d5254060d1f47507c0d889629de9914782a7ea09f2042d398fb64c4838377494f78972d4a2296128841962c6d6558bf58feec09cd8056962634fa87776e4936434f6f6398bdb6dc358c71cd744c8c97cc6512a4c5670ac3fe29e995b454f168fb3095a6414291d41f0362258a77a6451e0a9fa827c810b4e63ed93120e0ddd253de25cb5288a584a210658b1b59562fd63fbb027360149d882b767d41edc3ceaf2890b875049d2ee9ee49319a82edf5b2ffcfd12c580fbc51ea5926874539b5915123e11de3a47cf9357a8a776bc6cf7c96ab49c159c5c1371ccb58c7e16ec0f4ed73fb7ca0c62224d3ee8bf2b4520959a4aec09cd8054b138ae5a48827b7b327fc07620ef52360390c5ad206482e241eb520ea3654d4436b7a7263c6854a36865128ad909285113e71bca1c587e4c3deeffaa06dd7229a8d854d4df9f358682c3b442e414843b686a8ffebcb8894f4bdca2bb02736015349403f693245b17ccbebd7d183f2ec8a0e4316b4819334bfb92d71aaefd539afaf269d21bcbfd2a10b48f22b6424a1449f7cbba87161f930f7bbfea81b75c8a6a36153537e7cd61a0b0ed10b905210eda1aa3ffaf2e2253d2f728aec09cd805267bc5089f346a3d13a2502b021f0826f33b89ea3526a63b6a72c5a19f4b16b7758bf2a0efef2e4f930913c8fa927f7d16d32718a09068f4339f76b77470993d210d286b2019d83f625b3783badde740f23520d2ec241e1e94583042808839397604e6c02a3bd110a5205a259b98faafe5506f53f745c96dc73132829c4ac5d672c538ab9892ea53e513627a5b3946204425cee808475d65e904b84a9f9c2208d0e3cc9a488275028ce9cde063ecd9d5148b7635b84608a7ae86ff68a58ac204dd8139b00ac8db120d3d74d306e51717e33bfd37704c6f6e978f2c969be7cd6bfd78a5a9f16671e4dee5309c8d46aad6511c2971821477437541243b1e470c2bb7b8f32692209d40a33a737818fb36754522dd8d6e118229ee28254a2962b08137604e6c02aaf611904a2de71998088eb008de89b5989823e765929e2bf4f7365b0432d7604e6c02cec59b77ce042396f8791af3bceb53d48fd96b50e4b2c1fb7edf41ddb9ab05d5d16702ec09cd805c15ac0d7b30db21e736c924dce1bb7e9f13a831ac436c12530e6baba2bb0d424bdb8422d9fb1433c1c5eeee679862690a125eef1dd8139b00591dcc73eb3c18883ced3d1bbe9b89ffa28693c126cab432b8106ec09cd8056faa4b518c12a61ccd27824d9568657020dd8139b00ac9c346bb1700cf1fda27bf2c6ace99312fbb0273600b7c5216c53c6436e6314d70f985624e5ba474da524caec09cd80420ef06645be290b629e321b7318a6b87cc2b1272dd23a6d292657604e6c01d8f2f53327bda27494a3e036a29c329814987932abfaaf691ebc3a6d657f97604e6c018e8efe76b18d927aa60ae70d249d7a9c7c0b3fd6d600e4bbea84bb0273600e038247ed7c81a11caf3a75d6250d358c92a282a8640b3fd6d600e4bbea84bb02736012253b27399476c57a2c65dd08e4bb76d8e6bb272964104e9061a168ce05d11cb4dd3137604e6c0236f2e27336dc870865a0c1bf24b7a73be5d19b6499f98eec1ecf2f9ddf1b0585223fd470d694c8dd8139b00821ab5088db721c21968306fc92de9cef97466d9267e63bb07b3cbe777c6c161488ff51c35a53237604e6c023b196486b5fcdb57958d6c61f0b62185f1d187d033898ec78e4b2fca8d70a58f469c0c71e3c49bdd8139b009ed9fbb78efd540a1192b7dc13a9b0308334db0018f071b7ecec517b419721e2e22426383f837137604e6c028932e8064273f0ecd722b93f6adf84b12b149ecc6f3a573f3e584fbd2b9a2913660460e0069a739f581e51f3c5c4484c707f06e26ec09cd8050ca8cda6845251282e33b21e8dbb551258a8e9a5b654a60834ec9eca23a01226750681c04944693f1f5dd207a1af9bece4b2a075dd8139b00a73439c5f11bff7869f8c6eb1533d33f38a58af29d90938cb1df0fb979529a08c627d13600b08746457c9afce34e78e6dd8139b00a5d8d13f30f876af55d2384f9ab7b59b0905f3447644a2dd91b55046d74981b641da8141543c1426d5e8ef6cccb2acce9d28a5f3fbb027360139b84cf6e476fd311bed3473b06e5f10a98c4d21bea1606cae79a87d798ba4991c816e815938bf0f60b3c3a1d6b1520a3889cc0c86a4feed68b983860a1dde150cf3ce4a40e279ea9d5dce97c91755d8139b009b9add4f11fff7d535ed24484236535bcc260dda5266ad6fbf0413b85f8dd23d3d6ae23f019e530796e65478e8b25eb49c023ffd2352a063fa77ee9c2b4f854b74b9ef0a698f3cafac0277604e6c026e6b753c48128724b7b7466552d94d6f30983769499ab5befc104f0fe8e428fa8b5580fcab513b9e5b9951e3a2c97ad27008fff48d4b95c059dfba70ad3e152dd2e7c36d7c08f2beb009dd8139b00941e1184300b6a748dc42123c6321cb4b21599a0332ea3c3c89b925e62374201fbbbfd3cf7b9fd4746d4e7a8dfadbe5119854a17437804cd1a653dce8ccd87299681bd6d5b9b2e802302e3d218c252ec09cd80493ff2a5b7e841a18adc8d985e586f3b5a3ac1a7b0f74fc7e14ae8f2777cf0fd4d11cc1e1068f3a38c5d0bb26ea71c790cc1be39d9628c0d222b09d09985218fd810cc72e33e1bd13eb9d391d7a11e61ea0c5a081565f0add8139b00927fe54b6fd0834315b9f8e9b530f7eb63c5834f61ee9fea9e6bd1efb48ac1fa9a23983c20d1e7471d9d17a4dd4e38f219837c73b2c5181a445613a1330a431fb02198e5c67c37a27d73a72adacc9cc3d418b4102acbe15bb027360112c146195e18ddf6c3500e68025df3657aeb343207611147728e1fd0641043c3662bfc7299ee850db9d6895982b524842b588ef8c5da7c1514b45bb48d186e9888d34e0003ea638710e4cc513ee631055822b5bb02736010eb0a56e5da55a9d5b4331a6545ba255404aeb5cdd310a4b9b9d1f56478bd3aae649a66fbae0d88d653d039980ab99662b011a7ee5d414820ccc7d32aa9a763a35a2d563bcba69e83d518d3f7fedb91ab260eabb02736010eb0a56e5da55a9d5b4331a6545bd1f3110af1517dfd0ae202be1f56478bd3ad4ec4f87005d2e74d6ec3ee0980ab99662b011a7ee5d414820ccc7d32aa9a763a35a2d563bcba69e83d518d3f7fedb91ab260eabb02736014a28be06a71b1e33fc3477f327746e1d3d6ca8ff39796455d898a724ee54a445349f167ee18f420ecdf67bf1c14ee7f2340dc3ea25b2bdf6dca814bd79140b3ca002c32b35fc5704aa380a7237c5a1678708cf2cb4cf9fe53e69b108bb9ee0b791a5be43923690ec917604e6c028c94bb0fcc705e3728373966f4e35e612458b77933bab7746e2c4c58057d08699f1c38f754e6e09d2e2312f36c661eb068a2f9480b6aa8bd69497c1131272bc5f905842e7134b070a0f1157ed25a72f285bc8652ecda974af13d1c297e57414e269b644e64df9f27d89d81d2fcdd8139b00a34b584251b0766345ee2ab8feb602af72c5f563aa34a982271652d0d2d7321a67c70e3dfcc603274b88c4bcdbb229d299f0b7be62daaa2f5a528a4f4bc9d22cad29610b9c4d2c1c283c455fb4969cbca16f2194bb36a5d2bc4f470a5f95d05389a6d9139937e7c9f6276074bf37604e6c028b358888c66e8f0317a81774b2d6702b7d57a1302fb29c2f11fa4a6aa8bea859e8b550f755aabd9cbdcbdf9352ca965a5ed23b1e0ab45220893dd539672564fbe585096d437ca027c1831405ef0f3297d59cf4532877320a74834eb9533a1a2b25db640b24c9f86c809b1ab5eb139fdfd1bbb027360132bb6a4720ec4d7dd38d63b93d629e813d8ad6aa645129aaa2faa21acbf413f2fa16a0759a406e4d67c358598155a3f72b9454b2a5080010cc99b15d3b9281b81a729a6ee504549871e7ca7e6b8a613153f5d427935eb0048cb0384ca74834eb92e77ba2326533d3304bb6c8164993f0d90136356bd6273fbfa377604e6c025bb1c9a8c0c74ba4b6fcb9b5bac1eb1a58d54e34541a4a7257f243af82b947c23caf08e707c1809abf986142f35aed565612446249e6b421992e1e64e824ec25db053c10e9aca98cdf3615510198827d9b674a53a17b58cad9f851594143b87128ef18a805377e56b4aa3a68cd15b353cec2c43b96a65837e7b3eec09cd8051983a1418d397639ef5b19cc05ae32593f2f6c8413153dbd8af2929c95fc90ebe0ae51f1a610bc39e3a9e606b3f6386cbe9b6b82158de3ff327b1776aa4bbaa17ec93b0976c14f043a6b2a8d4911c559bc046c9f66d9d294e85ed632b9e68b205050ee1c4a3bc62a014ddf95ad2a8e9a33456cd4f3b0b10ee5a9962d62847bb02736014fb58259dca050c51afcecb2fcbb02736014eb39a251c99a0f132fd7e1162bb02736011dfc782f98e4d6d50a86ac8aa0bb027360100f8e1c9945f0ba61288058885bb027360120d38c8891e8b607e217278f0bbb027360134cb55ca9dee75aa723e096c6c4326201277604e6c02187a1c12ae7f955a04b25fba726b43e2936ec09cd80430f4382567cdf2a2a7b71f4a84d687c526dd8139b0091f55f6e4a7c12c734f80277ca9afa9b4a1bb0273600f89f3d5d5aeae64fe262c23199427fa363c6653979f4a34539e35d8139b00b14ae221cf77a68eedad4b9bb02627e687a42b4d2e6c670294574a4c1c6c25d8139b0087d3b9bf8dae66d541594064fea025e8a8031594ef2e566b14584a8946bb35d8139b0087c437ca6d9f846bd558ac13cc203c27fb731a5963ce574c929c0aad35407dd8139b00a714c5aaf09de04929bb30dacc30220c325599a4b7d08a4ff9674fbda12299e54e079e32ac1faea635bd5cd8b2f944df164de3965bb02736015e855390213bc092537661b59860441864ab33496fa1149ff2ce9f7b424533ca9c0f3c65583f5d4c6b7ab9b165f289be2c9bc72cb7604e6c029fdbed14c245f4d566ea8ba45cbfa8b7fa564e44d01a274187633ec8456ea795bcfc7ccba926cb1918188512d6b117985af2868b6ec09cd804ec61623e6e2b5e69abff48b69d7af366e49f1061ef93baacbd3a6f9131750b9c00081138980eeb2a87b23be414ae654aec09cd804ec61623e6e2b5e69abff48b69d7af366e49f1061ef93c60c2bd26f9131750b9c00081138980eeb2a87b23be414ae654aec09cd804ec2086f46dd3dbee4bf0c8ec154e7be8eea73a8442f3deec099678cb2d38ce07197e99784bed4a27ccc3392571f898c88650d029dd8139b007e6684642c184f00912882b53c9ffda878335a914378623eaa704bd6f622994262a659293b708244bd0e6af2ec09cd803f334232160c278048959c23d5502b879261ad48a1bc311f553825eb7b114ca131532c949db841225e8735797604e6c01f73e7d64b02b1182a4aab0dc24815372108d6d0d49018d12bd1c306a3b04452fb34a98ab10b3f793c5e44e3bb027360144491050625bd69a4baa0c79d46552fa018ba3223751110586319f62cedfb3b388995463d9b5808b8fcf00c1523b229729b03d7dc4de1f78809ad8bf1d928608ee8181802d857604e6c025bf179ccbfabb480a6d55fff5cba2d4565942cc22e623202af683ec59dbf677cf18518c7b36b01171f9e0182a476452e53607afb89bc3ef10135b17e3b250c11dd0303005b0aec09cd804b46754737f2b00520da2210c3d7376fb1ca8340e73a461d0e6747d13a642cefde6f0618feb1fc02ebbd67f056c9a186cad6a040494630e3da28ec1c94c4ee90d6746709f150dd8139b0098f4532d706b0f0871c2e53770b0a260a5354933054093451b12102492c059d0110163351c3968661c0c711cb29f1b9694c9d209926f1ebc1a4aa489cec8d21babc9100ff40724913f0fc4bcb61d448bdba87f93d6ddb6b2511c80ac4c64c0cb899c9e39011ab577782380bd344474aad7009cd0b00493ad5e96f277823a5a4f1813d72ec09cd80460cbdba07a03a9bcecbeb9d8a95df6347da5b4c31fb40924b01675090bbc0d6ca58e718a86311d2d1b8b5125406143b09db36ec592a92273b23486eaf24403fd01c831f211d12fa09aaf210a6d2a045edd43fc8bc457729222156912511c80ac4c64c0cb88dcce96891d9d438f2356aeef047017a6888e955ae0139a16009275abd2de4ef0474b49e3027ae5d8139b008b71ab5b8f4075379d951b36caab744d74e4ae487d28807d1157ce86f1b4e9a9ce8a0830fb682b459846f4d4a661e651137f2d819253d3c59e46eb78ba4885927e390819ccee25ea527504302a2fa48fd38a5d920d53b3325b3098fa4e70a393ca16c518192cd3bcfd2608cd46a4ce25fff89b46eab113313527227342c0124eb57a5bc9de08e9693c604f5cbb0273601490b6b41e65542eecc1bdd7f7b70e1858a6c2d6f8db152e69f0c24e54b357403e88abe7455ff0b8d520caf61884ae11f2ccfc3402534b973109c29f7ed929e9e2cf2375bc5d2442c93f1c840ce67712fe9a4872181517d247e9c52ec906a9d9992d984c7d273851c9e50f50ea389669de7e930466a3526712fffc4da3755889989a9391386db1bc275373c804c057ae80979f13115d8139b00810ad2dfadb384478175dba4d9282516195453f26b387c0d2bae50634ae9c1fb2a33aa2f2760b2e78b549fd8de6dda29257cd82ff466a674d67948570fcfa39ea23a03667aa3423ee4de57604e6c01ffdfc61eb6580d7a05cab007a09f32f32e912971c6e1ee1fb400411b28ef68028ec48cc31c9bca215a3640a4b2b2467a96a7abb9d0e58e7f7a35607a8249b6bc5c48d6e45e3523dd3f4425780984ebb0273600ffefe30f5b2c06bd02e55803d04f9979974894b8e370f70fda00208d9477b401476246618e4de510ad1b20525959233d4b53d5dce872c73fbd1ab03d4124db5e2e246b722f1a91ee9fa212bc04c275d8139b007ff7f187ad96035e8172ac01e827ccbccba44a5c71b87b87ed001046ca3bda00a3b12330c726f288568d90292cac919ea5a9eaee7439639fde8d581ea0926daf171235b9178d48f74fd1095e02613aec09cd803ffbf8c3d6cb01af40b95600f413e65e65d2252e38dc3dc3f6800823651ded0051d89198639379442b46c814965648cf52d4f5773a1cb1cfef46ac0f504936d78b891adc8bc6a47ba7e884af01309d7604e6c01ffdfc61eb6580d7a05cab007a09f32f32e912971c6e1ee1fb400411b28ef68028ec48cc31c9bca215a3640a4b2b2467a96a7abb9d0e58e7f7a35607a8249b6bc5c48d6e45e3523dd3f4425780984ebb027360154421cdce7a7ac1c4c5bd3b10b77d465ef2ce723c601649bda2fa6cdaab8343a3158127b87ed001046ca3bda00a3b12330c726f288568d90292cac919ea5a9eaee7439639fde8d581ea0926daf171235b9178d48f74fd1095e02613aec09cd805510873739e9eb071316f4ec42ddf5197bcb39c8f1805926f68be9b36aae0d0e8c56049ee1fb400411b28ef68028ec48cc31c9bca215a3640a4b2b2467a96a7abb9d0e58e7f7a35607a8249b6bc5c48d6e45e3523dd3f4425780984ebb027360154421cdce7a7ac1c4c5bd3b10b77d465ef2ce723c601649bda2fa6cdaab8343a3158127b87ed001046ca3bda00a3b12330c726f288568d90292cac919ea5a9eaee7439639fde8d581ea0926daf171235b9178d48f74fd1095e02613aec09cd805510873739e9eb071316f4ec42ddf5197bcb39c8f1805926f68be9b36aae0d0e8c56049ee1fb400411b28ef68028ec48cc31c9bca215a3640a4b2b2467a96a7abb9d0e58e7f7a35607a8249b6bc5c48d6e45e3523dd3f4425780984ebb027360154421cdce7a7ac1c4c5bd3b10b77d465ef2ce723c601649bda2fa6cdaab8343a3158127b87ed001046ca3bda00a3b12330c726f288568d90292cac919ea5a9eaee7439639fde8d581ea0926daf171235b9178d48f74fd1095e02613aec09cd805510873739e9eb071316f4ec42ddf5197bcb39c8f1805926f68be9b36aae0d0e8c56049ee1fb400411b28ef68028ec48cc31c9bca215a3640a4b2b2467a96a7abb9d0e58e7f7a35607a8249b6bc5c48d6e45e3523dd3f4425780984ebb02736015975463b682fdcdd244acfb31175cb8c3caca759dc955d2748e925ceb340444b99658866582dc94b9bfb6b09552b28c92784e115e489c8c96c86eb064f0fe5e11831e6f04f663aa1bb4c071f27a270e0cc128718efab2c2209f8620c3ce5830a86864e1370adfd78b4127c882d01e72c28703432729f056fec06208b3137080d0c9da9815bfb21c022cc51ca034327eb404598b3b004598d3fbb02736015ba67dca287251e38c5207352a7695a5784cbd930af95f9d1a212614e22e64541e76c067131757cbcd6a08b95858b3b827c905cda493d01d888934c6e6901b302021ece2e2d83b67d849073a9db620e54b53e01971be5c4209f8620c3ce5830a86864e1370adfd78b4127c882d01e72c28703432729f056fec06208b3137080d0c9da9815bfb21c022cc51ca034327eb404598b3b004598d3fbb0273601598d0a0b28331dcb0c4b36f41375d8ca6ceca91b46b95d633dfc25d69587f44cf92e7e6650c2770bbd37d111567a840a2772f25ea48c91eefc87062119901df70481ea0fc2443aa94fb00735955968e41a207d195ece8b8209f8620c3ce5830a86864e1370adfd78b4127c882d01e72c28703432729f056fec06208b3137080d0c9da9815bfb21c022cc51ca034327eb404598b3b004598d3fbb027360159d1e57f683b48fa344c19be4b75f15b78ccabccb8215dafa5df25df1310644dfe16c0666a02d1cbbd37d11156d61556277d8913e48dd872dc887daeb010242263a1e9a47e823b401155c73925cd00e46cbd9d196d586a2209f8620c3ce5830a86864e1370adfd78b4127c882d01e72c28703432729f056fec06208b3137080d0c9da9815bfb21c022cc51ca034327eb404598b3b004598d3f i⟩⟩
end Iris71.Geo.Radial
end

/- AtlasVoteEarlier71 -/
section
set_option maxHeartbeats 54000000
set_option maxRecDepth 46000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Iris71.Dual Iris71.Certificate
variable {u v : Ticket} {b : Book} {x y a k m n d i j : ℕ}
variable {E N : ℚ} {r : Axis} {C : Catalog}
open Iris71.Dual.Data
def select880 : ℕ → ℕ := Iris71.Certificate.entry 6 0x75861860820820821d75961861861820820820876061861861820820820876061861861820820820876161860820820820841d65861861820820820820820841d818618608208208208208215969b71c09c08208208208208515965b71c70270208208208208208214575d08208208208208208208208208515d74208208208208208208208208214515e7e082008208208208208208214514579e79f8208200820820820820820820820c31458618620820820820820820820820820830c51618620820820820820820820820820876165861861861820820820871861861860820820871861861860820820851d658618618208208208214718618608208208208208565b71c70208208208208208575d8c20820820820820820820c57630820820820820820820830c58610820820820820820820820831458610820820820820820820820820c30c39218420820820820820820820820c30c39210820820820820820820820a59659618629a69a69a69809a69a69a69a59659658618a69a69a69a60269a69a69a69a59659658618a69a69a69a69a69a69a69a69659659618629a69a69a60269a69a69a69819e60419e61d61861861820821d6186186186082087186186186182082a181861820820a860618618208208460218608208208565a70208208208565c70208208208315d7420820820820820c39210820820820820c39220820820820820830e48820820820820829659659690000000000009a69a69a69659659659670000000000269a69a69a69659659659670000000000269a69a69a69659659679e70000000000009a69a69a69659659679e70000000000009a69a69a69659659679e70000000000009a69a69a60410659659e70000000000009a69a69a69810419659679c00000000009a69a69a69810419659679c00000000009a69a69a69810410419e79810410419e79e60410410410679e79c09875861860820d61820836020821c618208214718608208512a08208208565c08208215969c0820820c57420820820830e10820820820830e10820820820830e10820820820a59679c00009a69819659679c00009a69a60659659e70000269a69819659670000269a69810659679c00009a69a60410419e79e70000269a69a69a69810410679e79c00009a69a69a69810410679e79c00009a69a69a69810410679e79c00000269a69a69a60410679e79e70000009a69a69a69a69810419e79e79c00000269a69a69a69a60410419e79c00000009a69a69a69a60410419e79c00000009a69a69a69a60410419e79c00000009a69a69a69a60410410419e79e70000000009a69a69a69a69810410410679e79c00000000269a69a69a69a69810410410679e79c00000000269a69a69a69a69810410410419e79e70000000269a69a69a69a69a60410410419e79e70000000269a69a69a69a69a69a69810410410679e79c00000009a69a69a69a69a69a69a60410410410679e79c00000009a69a69a69a69a69a69a60c70820c70820c608214208215c0820c50820838420820e10820838820829659c09a69819659c09a69819670009a69819670009a69810410679e79c09a69a60410419e79e70269a69810410679e79e69a69a60410419e70269a69a60410419e70269a69a60410419e79c09a69a69810679c00269a69a60419e70009a69a69810679c00269a69a60410410419e70009a69a69a69810410410679c00269a69a69a60410410419e70009a69a69a69810410419e79e79e79c00000000000000000000000000000410410679e79e79c00000000000000000000000000000000010410419e79e79e70000000000000000000000000000000000410410419e79e79e79c000000000000000000000000000000000b2cb2cb2ca28a28a28aaecb6ebf0c30c30c31c71c71c71cb3d35db7c30c30c30c71c71c71c72cf4d76df0c30c30c31c71c71c71cb3d35db7c30c30c30c71c71c71c72cf4d76df0c30c30c31c71c71c71cb3d35db7c30c30c30c30c71c71c71c71cb3d35db7c30c30c30c30c71c71c71c71cb3d35db7c30c30c30c30c71c71c71c71cb3d35db7c30c30c30c30c71c71c71c71cb3d35db7c30c30c30c30c71c71c71c71cb3d35db7c30c30c30c30c71c71c71c71cb3d35db75145145145145134d34d34d34924913cd38d34c30c30c3155555555145145145145134d34d34d34924913cd38d34c30c30c3155555555145145145145134d34d34d34924903cd38d34c30c30c3155555555145145145145134d34d34d34924903cd38d34c30c30c315555555
theorem outside880 : Outside catalog880 15803 1000 9 8 = true := by decide +kernel
theorem verified880 : book880.certified catalog880 15803 1000 select880 = true := by decide +kernel
end Iris71.Geo.Radial
end
end
end UnitSky101

section UnitRevisedIntegral
set_option autoImplicit false
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Iris71 Finset
variable {a b m q x y d v μ : ℚ} {rows : Layers μ}

/-- A supporting line for the cost of a family with two starting times. -/
theorem rising_tangent (hb : 0 ≤ b) (hm : b < m) (ha : b < a) (hq : 0 ≤ q)
    (hx : 0 ≤ x) (hy : 1-b*y > 0) (hd : 0 ≤ d)
    (hx' : a*x = a*y + (b*q/m)*(a-m))
    (hd' : d*(1-b*y) = (m-b)*b*q/m^2)
    (hv : v ≤ 1) (h : (a-b*v)*x ≤ 1-v) :
    (a-b)*(y+d) - (m-b)*d ≤ (1-v)*(1-b*y) := by
  have hp := hb.trans_lt ha
  have hn := hb.trans_lt hm
  have ht : (a-b)*x ≤ (1-v)*(1-b*x) := by linarith only [h]
  -- The residual denominator is positive.
  have hr : 0 < 1-b*x := by
    by_contra! hu
    have h₁ := ht.trans (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hv) hu)
    have h₂ := nonpos_of_mul_nonpos_right h₁ (sub_pos.mpr ha)
    rw [le_antisymm h₂ hx] at hu
    norm_num at hu
  have hw : (1-b*x)*d*(a-m) ≤ (a-b)*(x-y) := by
    have he : a*((a-b)*(x-y)-(1-b*x)*d*(a-m)) =
        ((b^2*q/m^2)+(b^2*q/m)*d)*(a-m)^2 := by
      have he' : a*(x-y) = b*q/m*(a-m) := by linarith only [hx']
      calc
        _ = ((a-b)+b*d*(a-m))*(a*(x-y)) - a*(d*(1-b*y))*(a-m) := by ring
        _ = _ := by rw [he',hd']; field_simp;ring
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (he.symm ▸ (show 0 ≤
       ((b^2*q/m^2)+(b^2*q/m)*d)*(a-m)^2 by positivity)) hp)
  apply le_of_mul_le_mul_left _ hr
  linarith only [hw,mul_le_mul_of_nonneg_left ht hy.le]

theorem mixed_integral (hb : 0 ≤ b) (hm : b < m) (hu : m < μ)
    (hx : 0 ≤ x) (hq : 0 ≤ q)
    (h : ∀ i < rows.n, b < rows.level i → ∀ v : ℚ, 0 ≤ v → v ≤ 1 → v^5 < rows.R i →
      (1-b/rows.level i*v)*(rows.level i*x+(rows.level i-b)*q) ≤ 1-v) :
    (m-b+1673/10000*b)*(x+((m-b)/m)*q) ≤ 1673/10000 := by
  have hp := hb.trans_lt hm
  let y := x+((m-b)/m)*q
  have hn : 0 ≤ y := add_nonneg hx (mul_nonneg (div_nonneg (sub_nonneg.mpr hm.le) hp.le) hq)
  have hh : ∃ i < rows.n, 0 < rows.R i ∧ m < rows.level i := by
    by_contra! hs
    have he : ∀ j < 1, rows.Width (strip 1 j) m := by
      intro j hj
      have he' : j = 0 := by omega
      exact ⟨hp.le,fun i hi hr => hs i hi (by simpa [he',strip] using hr)⟩
    exact hu.not_ge (by simpa using rows.integrate (by decide : 0 < 1) he)
  obtain ⟨i,hi,hv,ha⟩ := hh
  have hy : 0 < 1-b*y := by
    have he := h i hi (hm.trans ha) 0 le_rfl (by norm_num) (by simpa using hv)
    simp only [mul_zero,sub_zero,one_mul] at he
    have h₀ : m*y ≤ 1 := by
      have h₁ : m*y = m*x+(m-b)*q := by unfold y;field_simp
      rw [h₁]
      linarith only [he,mul_le_mul_of_nonneg_right ha.le hx,
        mul_le_mul_of_nonneg_right ha.le hq]
    by_cases h' : y = 0
    · simp [h']
    exact sub_pos.mpr ((mul_lt_mul_of_pos_right hm (lt_of_le_of_ne hn (Ne.symm h'))).trans_le h₀)
  let d := (m-b)*b*q/m^2/(1-b*y)
  have hd : 0 ≤ d := by unfold d; have := sub_pos.mpr hm; positivity
  by_cases hz : y+d = 0
  · change _ * y ≤ _
    rw [show y = 0 by linarith only [hz,hn,hd]]
    norm_num
  have hs := lt_of_le_of_ne (add_nonneg hn hd) (Ne.symm hz)
  let z := b + (m-b)*d/(y+d)
  have hl : b ≤ z := le_add_of_nonneg_right (div_nonneg (mul_nonneg (sub_nonneg.mpr hm.le) hd) hs.le)
  have he (a : ℚ) : (a-z)*(y+d) = (a-b)*(y+d)-(m-b)*d := by
    unfold z
    rw [sub_add_eq_sub_sub,sub_mul,div_mul_cancel₀ _ hs.ne']
  have ht : (μ-z)*(y+d) ≤ 1673/10000*(1-b*y) := by
    apply fifth_integral (rows:=rows) (hb.trans hl) hs.le hy.le
    intro j hj h₀ v hv hw hr
    rw [he]
    let a := rows.level j
    have ha : b < a := hl.trans_lt h₀
    have h₁ := hb.trans_lt ha
    let u := x+((a-b)/a)*q
    have hu' : 0 ≤ u := add_nonneg hx (mul_nonneg (div_nonneg (sub_nonneg.mpr ha.le) h₁.le) hq)
    refine rising_tangent hb hm ha hq hu' hy hd ?_ (div_mul_cancel₀ _ hy.ne') hw ?_
    · unfold u y;field_simp;ring
    have hw' : (a-b*v)*u = (1-b/a*v)*(a*x+(a-b)*q) := by unfold u;field_simp
    rw [hw']
    exact h j hj ha v hv hw hr
  rw [he] at ht
  change _ * y ≤ _
  linarith only [ht,mul_le_mul_of_nonneg_right hu.le hs.le]
end Atlas71.Multi
end
end

section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset Koala73.Geometry
open scoped Classical
variable {σ K τ F ι : Type} [Field K] [Field F] [Algebra K F] [Fintype σ] [Fintype τ]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
variable {J P : Ideal (MvPolynomial τ F)}
variable {D E : Submodule F (MvPolynomial τ F)}
variable {n m r j t : ℕ}
variable {U : Finset ι} {T : ι → JetTest τ F}
variable {v : ℕ → ι → ℚ} {c b : ℕ → ℚ} {d : ℕ → ℕ}
variable {Λ W : ℚ} {N : Net K σ} {π : MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable {z : ι → ℚ} {low : ι → ℕ → ℚ}
variable {q : ι → ℚ} {k : ι → ℕ} {a x : ℚ} {y : ℕ → ℚ} {l : ℕ}
variable {L : ι → Ideal (MvPolynomial τ F)}
variable {u S s «Z» B₀ R : ℚ} {κ : Type} [Fintype κ] {e : (Fin 3 ⊕ κ) ≃ τ}
variable {lim : κ → ℕ} {ℓ : ι → ℚ}
variable [Infinite F]
variable {μ : ℚ} {rows : Iris71.Layers μ}
variable {v₀ b₀ x₀ : ℚ}
variable {y₀ : ι → ℚ → ℕ → ℚ}

theorem Focus.blended {m₀ : ℚ} (L₁ : ι → ℚ) (h : Focus N π e lim Λ 5 rows)
    (hn : ∀ i ∈ U, ∀ j ∈ U, L i ≤ L j → i = j)
    (hh : ∀ a > b₀, ∀ i ∈ U, Site N π (paddedBox e F lim) Λ (spaceMass 5 lim) 5
      (L i) (z i) (q i) (k i) (y₀ i a))
    (hd : ∀ a > b₀, ∀ i ∈ U, ∀ j < 5, k i ≤ j → z i ≤ y₀ i a (j+1))
    (hy : ∀ a > b₀, ∀ i ∈ U, y₀ i a 5 ≤ a)
    (hq : ∀ a > b₀, ∀ i ∈ U, ∀ j < 5, k i ≤ j → j < 4 → y₀ i a (j+1) ≤ b₀)
    (ha : ∀ i ∈ U, 0 ≤ z i ∧ z i ≤ b₀) (hb : 0 ≤ b₀)
    (ho : ∀ i ∈ U, 0 ≤ ℓ i)
    (hp : ∀ i ∈ U, 0 ≤ L₁ i) (hm : b₀ < m₀) (hu : m₀ < μ)
    (hg : ∀ a > b₀, ∀ i ∈ U, a*ℓ i+(a-b₀)*L₁ i ≤ rise a (z i) (y₀ i a) (q i) (k i) 5) :
    (m₀-b₀+1673/10000*b₀)*((∑ i ∈ U, ℓ i)+((m₀-b₀)/m₀)*∑ i ∈ U, L₁ i) ≤ 1673/10000 := by
  apply mixed_integral (rows:=rows) hb hm hu (sum_nonneg ho) (sum_nonneg hp)
  intro i hi h₀ v hv hw hr
  obtain ⟨t,d,ht,he,hs⟩ := h.layer _ hi ((pow_nonneg hv 5).trans_lt hr)
  have hp := hb.trans_lt h₀
  have hu := div_nonneg hb hp.le
  have hl := (div_le_one hp).mpr h₀.le
  have hx := h.clock.sum (z:=z) (q:=q) (k:=k) (low:=fun j => y₀ j (rows.level i))
    ht hs.stage he hn (by rw [hs.volume];exact hh _ h₀) (hd _ h₀) (hy _ h₀) (Factors.drop hu)
    (fun j hj => Balance.commonDrop h₀ (ha _ hj).2 (ha _ hj).1 (hq _ h₀ j hj))
  have ht' := sub_nonneg.mpr ((mul_le_of_le_one_right hu hw).trans hl)
  have hc := (mul_le_mul_of_nonneg_left ((sum_le_sum (hg _ h₀)).trans hx) ht').trans
    (hs.leak hu hl hv hw hr.le)
  rw [sum_add_distrib,←mul_sum,←mul_sum] at hc
  exact hc
end Atlas71.Multi
end
end
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Iris71 Finset
variable {a b m q x y d v μ : ℚ} {rows : Layers μ}

theorem offset_integral {s : ℚ} (hs₀ : 0 ≤ s) (hb : 0 ≤ b) (hm : b < m) (hu : m < μ-s)
    (hx : 0 ≤ x) (hq : 0 ≤ q)
    (h : ∀ i < rows.n, b < (rows.level i-s) → ∀ v : ℚ, 0 ≤ v → v ≤ 1 → v^5 < rows.R i →
      (1-b/(rows.level i-s)*v)*((rows.level i-s)*x+((rows.level i-s)-b)*q) ≤ 1-v) :
    (m-b+1673/10000*b)*(x+((m-b)/m)*q) ≤ 1673/10000 := by
  have hp := hb.trans_lt hm
  let y := x+((m-b)/m)*q
  have hn : 0 ≤ y := add_nonneg hx (mul_nonneg (div_nonneg (sub_nonneg.mpr hm.le) hp.le) hq)
  have hh : ∃ i < rows.n, 0 < rows.R i ∧ m < (rows.level i-s) := by
    by_contra! hs
    have he : ∀ j < 1, rows.Width (strip 1 j) (m+s) := by
      intro j hj
      have he' : j = 0 := by omega
      exact ⟨add_nonneg hp.le hs₀,fun i hi hr => sub_le_iff_le_add.mp (hs i hi (by simpa [he',strip] using hr))⟩
    exact hu.not_ge (sub_le_iff_le_add.mpr (by simpa using rows.integrate (by decide : 0 < 1) he))
  obtain ⟨i,hi,hv,ha⟩ := hh
  have hy : 0 < 1-b*y := by
    have he := h i hi (hm.trans ha) 0 le_rfl (by norm_num) (by simpa using hv)
    simp only [mul_zero,sub_zero,one_mul] at he
    have h₀ : m*y ≤ 1 := by
      have h₁ : m*y = m*x+(m-b)*q := by unfold y;field_simp
      rw [h₁]
      linarith only [he,mul_le_mul_of_nonneg_right ha.le hx,
        mul_le_mul_of_nonneg_right ha.le hq]
    by_cases h' : y = 0
    · simp [h']
    exact sub_pos.mpr ((mul_lt_mul_of_pos_right hm (lt_of_le_of_ne hn (Ne.symm h'))).trans_le h₀)
  let d := (m-b)*b*q/m^2/(1-b*y)
  have hd : 0 ≤ d := by unfold d; have := sub_pos.mpr hm; positivity
  by_cases hz : y+d = 0
  · change _ * y ≤ _
    rw [show y = 0 by linarith only [hz,hn,hd]]
    norm_num
  have hs := lt_of_le_of_ne (add_nonneg hn hd) (Ne.symm hz)
  let z := b + (m-b)*d/(y+d)
  have hl : b ≤ z := le_add_of_nonneg_right (div_nonneg (mul_nonneg (sub_nonneg.mpr hm.le) hd) hs.le)
  have he (a : ℚ) : (a-z)*(y+d) = (a-b)*(y+d)-(m-b)*d := by
    unfold z
    rw [sub_add_eq_sub_sub,sub_mul,div_mul_cancel₀ _ hs.ne']
  have ht : (μ-s-z)*(y+d) ≤ 1673/10000*(1-b*y) := by
    rw [sub_sub]
    apply fifth_integral (rows:=rows) (add_nonneg hs₀ (hb.trans hl)) hs.le hy.le
    intro j hj h₀ v hv hw hr
    rw [←sub_sub,he]
    let a := (rows.level j-s)
    have ha : b < a := hl.trans_lt (by unfold a;linarith only [h₀])
    have h₁ := hb.trans_lt ha
    let u := x+((a-b)/a)*q
    have hu' : 0 ≤ u := add_nonneg hx (mul_nonneg (div_nonneg (sub_nonneg.mpr ha.le) h₁.le) hq)
    refine rising_tangent hb hm ha hq hu' hy hd ?_ (div_mul_cancel₀ _ hy.ne') hw ?_
    · unfold u y;field_simp;ring
    have hw' : (a-b*v)*u = (1-b/a*v)*(a*x+(a-b)*q) := by unfold u;field_simp
    rw [hw']
    exact h j hj ha v hv hw hr
  rw [he] at ht
  change _ * y ≤ _
  linarith only [ht,mul_le_mul_of_nonneg_right hu.le hs.le]
end Atlas71.Multi
end
end

section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset Koala73.Geometry
open scoped Classical
variable {σ K τ F ι : Type} [Field K] [Field F] [Algebra K F] [Fintype σ] [Fintype τ]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
variable {J P : Ideal (MvPolynomial τ F)}
variable {D E : Submodule F (MvPolynomial τ F)}
variable {n m r j t : ℕ}
variable {U : Finset ι} {T : ι → JetTest τ F}
variable {v : ℕ → ι → ℚ} {c b : ℕ → ℚ} {d : ℕ → ℕ}
variable {Λ W : ℚ} {N : Net K σ} {π : MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable {z : ι → ℚ} {low : ι → ℕ → ℚ}
variable {q : ι → ℚ} {k : ι → ℕ} {a x : ℚ} {y : ℕ → ℚ} {l : ℕ}
variable {L : ι → Ideal (MvPolynomial τ F)}
variable {u S s «Z» B₀ R : ℚ} {κ : Type} [Fintype κ] {e : (Fin 3 ⊕ κ) ≃ τ}
variable {lim : κ → ℕ} {ℓ : ι → ℚ}
variable [Infinite F]
variable {μ : ℚ} {rows : Iris71.Layers μ}
variable {v₀ b₀ x₀ : ℚ}
variable {y₀ : ι → ℚ → ℕ → ℚ}


theorem Focus.offset {m₀ : ℚ} (L₁ : ι → ℚ) (h : Focus N π e lim Λ 5 rows)
    (hn : ∀ i ∈ U, ∀ j ∈ U, L i ≤ L j → i = j)
    (hh : ∀ a > b₀, ∀ i ∈ U, Site N π (paddedBox e F lim) Λ (spaceMass 5 lim) 5
      (L i) (z i) (q i) (k i) (y₀ i a))
    (hd : ∀ a > b₀, ∀ i ∈ U, ∀ j < 5, k i ≤ j → z i ≤ y₀ i a (j+1))
    (hy : ∀ a > b₀, ∀ i ∈ U, y₀ i a 5 ≤ a)
    (hq : ∀ a > b₀, ∀ i ∈ U, ∀ j < 5, k i ≤ j → j < 4 → y₀ i a (j+1) ≤ b₀)
    (ha : ∀ i ∈ U, z i = x₀ ∨ (z i = b₀ ∧ k i = 4))
    (hb : 0 ≤ x₀) (hs : x₀ ≤ b₀)
    (ho : ∀ i ∈ U, 0 ≤ ℓ i)
    (hp : ∀ i ∈ U, 0 ≤ L₁ i) (hm : b₀ < m₀) (hu : m₀ < μ)
    (hg : ∀ a > b₀, ∀ i ∈ U, (a-x₀)*ℓ i+(a-b₀)*L₁ i ≤ rise a (z i) (y₀ i a) (q i) (k i) 5) :
    (m₀-b₀+1673/10000*(b₀-x₀))*((∑ i ∈ U, ℓ i)+((m₀-b₀)/(m₀-x₀))*∑ i ∈ U, L₁ i) ≤ 1673/10000 := by
  have hh' := offset_integral (rows:=rows) hb (sub_nonneg.mpr hs)
    (show b₀-x₀ < m₀-x₀ by linarith) (show m₀-x₀ < μ-x₀ by linarith) (sum_nonneg ho) (sum_nonneg hp)
  rw [sub_sub_sub_cancel_right] at hh'
  apply hh'
  intro i hi ht₀ v hv hw hr
  have h₀ : b₀ < rows.level i := by linarith only [ht₀]
  obtain ⟨t,d,ht,he,hw'⟩ := h.layer _ hi ((pow_nonneg hv 5).trans_lt hr)
  have hn' := sub_pos.mpr (hs.trans_lt h₀)
  have hu' := div_nonneg (sub_nonneg.mpr hs) hn'.le
  have hl := (div_le_one hn').mpr (sub_le_sub h₀.le (le_refl x₀))
  have hx := h.clock.sum (z:=z) (q:=q) (k:=k) (low:=fun j => y₀ j (rows.level i))
    ht hw'.stage he hn (by rw [hw'.volume];exact hh _ h₀) (hd _ h₀) (hy _ h₀) (Factors.drop hu')
    (by
      intro j hj
      rcases ha j hj with h|⟨h,he⟩
      · rw [h]
        exact Balance.drop (hs.trans_lt h₀) hs (hq _ h₀ j hj)
      rw [h,he]
      refine ⟨h₀,?_,fun _ _ _ _ => le_rfl⟩
      intro l hl hl'
      rw [show l = 4 by omega]
      simp [dropScale])
  have ht' := sub_nonneg.mpr ((mul_le_of_le_one_right hu' hw).trans hl)
  have hc := (mul_le_mul_of_nonneg_left ((sum_le_sum (hg _ h₀)).trans hx) ht').trans
    (hw'.leak hu' hl hv hw hr.le)
  rw [sum_add_distrib,←mul_sum,←mul_sum] at hc
  rw [sub_sub_sub_cancel_right]
  exact hc
end Atlas71.Multi
end
end
end UnitRevisedIntegral

section UnitRevisedCount
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasStaticCount71 -/
section
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
namespace Atlas71.Static72
open Polynomial MvPolynomial Finset
open K1 (I K node)
open K1_14 (L liftPoly)
open K1_14_1 (PoleData MarkResidues nodeL)
open Koala6971.Order2 (hasse2)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4)
open Koala7000.Bezout3Cap (emb45Exp emb45Exp_zero emb45Exp_single toGeo5 proj54 proj54_toGeo5
  ext5 mem_ext5_iff affineHilbertFunction_ext5_eq LengthAt4 DimLE4 dimLE4_bot dimLE4_of_le
  dimLE4_after_section one_le_lengthAt4 pointKer4 pointKer4_injective)
open Koala7014.Bezout4Cap
open K1_13_6 (GeoField)
open scoped Polynomial BigOperators TensorProduct Pointwise
noncomputable section
open Koala7000.StaticDiff
abbrev T7000 : ℕ := 178315
def Cstat (k : ℕ) : ℕ :=
  max (4 * k) (2 + (2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k))
theorem Cstat_upper {k : ℕ} (hk : k ≤ 136587) : Cstat k ≤ 548792 := by
  unfold Cstat
  apply max_le
  · omega
  have hd : 0 < T7000 - k := by unfold T7000;omega
  have hh := (Nat.div_lt_iff_lt_mul hd).mpr (show 2*k*(n7000-T7000)+(T7000-k)-1 <
      548791*(T7000-k) by unfold T7000 n7000;omega)
  omega
structure Data71 where
  overhead : ℕ
  word : I → K
structure Decode (M : Data71) (Γ : Finset K) where
  scalar : K → Polynomial K
  distinct : Set.InjOn scalar (Γ : Set K)
  degree : ∀ z ∈ Γ, (scalar z).natDegree ≤ b7000 + M.overhead
  hits : ∀ z ∈ Γ, T7000 ≤ (univ.filter fun i : I => (scalar z).eval (node i) = M.word i).card
def staticJetPoint (M : Data71) {Γ : Finset K}
    (F : Decode M Γ) (γ : K) : Fin 4 → BaseField :=
  let ι := algebraMap (Polynomial L) BaseField
  let sL := liftPoly (F.scalar γ)
  ![ι sL, ι sL.derivative, ι (hasse2 sL), 0]
lemma staticJetPoint_injOn (M : Data71) {Γ : Finset K}
    (F : Decode M Γ) : Set.InjOn (staticJetPoint M F) (Γ : Set K) := by
  intro a ha b hb heq
  have h0 := congrFun heq 0
  dsimp only [staticJetPoint, Matrix.cons_val_zero] at h0
  have hL : liftPoly (F.scalar a) = liftPoly (F.scalar b) :=
    IsFractionRing.injective (Polynomial L) BaseField h0
  exact F.distinct ha hb (Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective hL)
theorem curve_proper_cut_count (M : Data71) {Γ : Finset K}
    (_F : Decode M Γ) {C : Ideal Poly4} (hP : C.IsPrime) (hdim : DimLE4 C 1)
    {c : Class4} (_hc : Chamber4 c.1) {D : Poly4} (hD : HasCap4 D c) (hprop : D ∉ C)
    (pt : K → Fin 4 → BaseField) (hinj : Set.InjOn pt (Γ : Set K))
    {Γ_C : Finset K} (hsub : Γ_C ⊆ Γ)
    (honC : ∀ γ ∈ Γ_C, C ≤ pointKer4 (pt γ))
    (honD : ∀ γ ∈ Γ_C, MvPolynomial.eval (pt γ) D = 0) :
    (Γ_C.card : ℚ) ≤ curveDeg4 C c := by
  classical
  let cs : Fin 4 → Class4 := ![c, unitClass4, unitClass4, unitClass4]
  have hcov : CoversCoords4 cs := coversCoords4_of_unit (i := 1) (by simp [cs, leClass4, leCap4, unitClass4, unitCap4])
  have hdiv := divisorBound4_poly4 hcov C ∅ 0 hP (by simp) (by simpa using hdim) D
    (by simpa [cs] using hD) hprop Γ_C (fun γ => pointKer4 (pt γ)) (fun _ => 1)
    (fun a ha b hb heq => hinj (hsub ha) (hsub hb) (pointKer4_injective heq))
    (fun γ hγ => point_component4_poly4 hP hdim (honC γ hγ) hprop (honD γ hγ))
  have hsum : ∑ γ ∈ Γ_C, ((1 : ℕ) : ℚ) * mixedDeg4 cs (pointKer4 (pt γ)) ∅ = (Γ_C.card : ℚ) := by
    simp [mixedDeg4_pointKer4]
  rw [hsum] at hdiv
  simpa [cs, curveDeg4] using hdiv
def lowerJetPoint (M : Data71) {Γ : Finset K}
    (F : Decode M Γ) (γ : K) : Fin 4 → BaseField :=
  let ι := algebraMap (Polynomial L) BaseField
  let sL := liftPoly (F.scalar γ)
  ![ι sL, ι sL.derivative, 0, 0]
lemma lowerJetPoint_injOn (M : Data71) {Γ : Finset K}
    (F : Decode M Γ) : Set.InjOn (lowerJetPoint M F) (Γ : Set K) := by
  intro a ha b hb heq
  have h0 := congrFun heq 0
  dsimp only [lowerJetPoint, Matrix.cons_val_zero] at h0
  have hL : liftPoly (F.scalar a) = liftPoly (F.scalar b) :=
    IsFractionRing.injective (Polynomial L) BaseField h0
  exact F.distinct ha hb (Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective hL)
lemma eval_lowerJetPoint_eq_static (M : Data71) {Γ : Finset K}
    (F : Decode M Γ) (γ : K) {f : Poly4}
    (hZ : IsZFree f) (hE : ∀ m ∈ f.support, m 2 = 0) :
    MvPolynomial.eval (lowerJetPoint M F γ) f = MvPolynomial.eval (staticJetPoint M F γ) f := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq']
  refine Finset.sum_congr rfl fun m hm => ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  fin_cases i
  · rfl
  · rfl
  · change lowerJetPoint M F γ 2 ^ m 2 = staticJetPoint M F γ 2 ^ m 2
    rw [hE m hm, pow_zero, pow_zero]
  · change lowerJetPoint M F γ 3 ^ m 3 = staticJetPoint M F γ 3 ^ m 3
    rw [hZ m hm, pow_zero, pow_zero]
theorem static_curve_count_constY (M : Data71) {Γ : Finset K}
    (F : Decode M Γ) {C : Ideal Poly4} {c : BaseField}
    (hY : MvPolynomial.X 0 - MvPolynomial.C c ∈ C)
    (pt : K → Fin 4 → BaseField)
    (hpt0 : ∀ γ ∈ Γ, pt γ 0 = algebraMap (Polynomial L) BaseField (liftPoly (F.scalar γ)))
    {Γ_C : Finset K} (hsub : Γ_C ⊆ Γ)
    (honC : ∀ γ ∈ Γ_C, C ≤ pointKer4 (pt γ)) :
    Γ_C.card ≤ 1 := by
  refine Finset.card_le_one.mpr fun a ha b hb => ?_
  have h1 := RingHom.mem_ker.mp (honC a ha hY)
  have h2 := RingHom.mem_ker.mp (honC b hb hY)
  simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_eq_zero] at h1 h2
  rw [hpt0 a (hsub ha)] at h1
  rw [hpt0 b (hsub hb)] at h2
  have hL : liftPoly (F.scalar a) = liftPoly (F.scalar b) :=
    IsFractionRing.injective (Polynomial L) BaseField (h1.trans h2.symm)
  exact F.distinct (hsub ha) (hsub hb)
    (Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective hL)
theorem static_curve_count_gen (M : Data71) {Γ : Finset K}
    (F : Decode M Γ) (hlo : 1000 ≤ M.overhead) (hhi : M.overhead ≤ 5516)
    {C : Ideal Poly4} (hP : C.IsPrime) (hdim : DimLE4 C 1)
    {P : Cap4} (hCh : Chamber4 P) (h : ℕ) (hh : h = 1 ∨ h = 2)
    (hact : (h = 1 → 1 ≤ P.2.1) ∧ (h = 2 → 1 ≤ P.2.2.1))
    {R : Poly4} (hRcap : HasCap4 R (P, 0)) (hRE : h = 1 → ∀ m ∈ R.support, m 2 = 0)
    (hRinC : R ∈ C) (hsep_nC : sepH h R ∉ C)
    (pt : K → Fin 4 → BaseField)
    (hinj : Set.InjOn pt (Γ : Set K))
    (heval_eq : ∀ γ ∈ Γ, ∀ f : Poly4, IsZFree f → (h = 1 → ∀ m ∈ f.support, m 2 = 0) →
      MvPolynomial.eval (pt γ) f = MvPolynomial.eval (staticJetPoint M F γ) f)
    (hdeg_pos : 1 ≤ curveDeg4 C (P, 0))
    {Γ_C : Finset K} (hsub : Γ_C ⊆ Γ)
    (honC : ∀ γ ∈ Γ_C, C ≤ pointKer4 (pt γ)) :
    (Γ_C.card : ℚ) ≤ (Cstat (b7000 + M.overhead) : ℚ) * curveDeg4 C (P, 0) := by
  classical
  set m := M.overhead
  set k := b7000 + m
  have hkT : k < T7000 := by dsimp only [k, m, b7000, T7000]; omega
  have hkp : k < p7000 := by dsimp only [k, m, b7000, p7000]; omega
  have hk3 : 3 ≤ k := by dsimp only [k, m, b7000]; omega
  have hRZ : IsZFree R := isZFree_of_hasCap4 hRcap
  have hsepCap : HasCap4 (sepH h R) (P, 0) := by
    rcases P with ⟨d, t, u, w⟩
    rcases hh with rfl | rfl
    · exact hasCap4_mono (leClass4_mk (by omega) (by omega) le_rfl (by omega) le_rfl) (hasCap4_sepH_1 hRcap)
    · exact hasCap4_mono (leClass4_mk (by omega) (by omega) (by omega) (by omega) le_rfl) (hasCap4_sepH_2 hRcap)
  have hsepZ : IsZFree (sepH h R) := isZFree_sepH h hRZ
  have hsepE : h = 1 → ∀ m ∈ (sepH h R).support, m 2 = 0 := fun h1 => by
    subst h1; simp only [sepH, ↓reduceIte]; exact EFree_pderiv (hRE rfl) 1
  let Γ_bad := Γ_C.filter fun γ => MvPolynomial.eval (pt γ) (sepH h R) = 0
  let Γ_good := Γ_C.filter fun γ => MvPolynomial.eval (pt γ) (sepH h R) ≠ 0
  have hcard_split : Γ_C.card = Γ_bad.card + Γ_good.card := by
    have := Finset.card_filter_add_card_filter_not
      (s := Γ_C) (p := fun γ => MvPolynomial.eval (pt γ) (sepH h R) = 0)
    simpa [Γ_bad, Γ_good] using this.symm
  have hbad_le : (Γ_bad.card : ℚ) ≤ curveDeg4 C (P, 0) :=
    curve_proper_cut_count M F hP hdim hCh hsepCap hsep_nC pt hinj
      ((Finset.filter_subset _ _).trans hsub)
      (fun γ hγ => honC γ (Finset.mem_filter.mp hγ).1)
      (fun γ hγ => (Finset.mem_filter.mp hγ).2)
  have hdeg_s : ∀ γ ∈ Γ, (F.scalar γ).natDegree ≤ k := F.degree
  have hhits_s := F.hits
  have hnn : 0 ≤ curveDeg4 C (P, 0) := le_trans (by norm_num) hdeg_pos
  rcases Finset.eq_empty_or_nonempty Γ_good with hge | ⟨γ_ex, hγ_ex⟩
  · rw [hcard_split, hge, Finset.card_empty, add_zero]
    have h1C : (1 : ℚ) ≤ (Cstat k : ℚ) := by
      have : 1 ≤ Cstat k := le_trans (by omega : 1 ≤ 4 * k) (le_max_left _ _)
      exact_mod_cast this
    calc (Γ_bad.card : ℚ) ≤ 1 * curveDeg4 C (P, 0) := by simpa using hbad_le
      _ ≤ (Cstat k : ℚ) * curveDeg4 C (P, 0) := mul_le_mul_of_nonneg_right h1C hnn
  · have hfib : ∀ i : I, (∃ γ ∈ Γ_good, (F.scalar γ).eval (node i) ≠ M.word i) →
        ((Γ_good.filter fun γ => (F.scalar γ).eval (node i) = M.word i).card : ℚ) ≤
          (2 * k : ℚ) * curveDeg4 C (P, 0) := by
      intro i ⟨γ0, hγ0, hmiss⟩
      let Q := taylorCut h R k (nodeL i) (algebraMap K L (M.word i))
      have hQ_cap : HasCap4 Q (scaleClass4 (2 * k) (P, 0)) :=
        hasCap4_taylorCut hCh h hh hact hRcap k hk3 _ _
      have hQZ : IsZFree Q := isZFree_taylorCut h hRZ k _ _
      have hQE : h = 1 → ∀ m ∈ Q.support, m 2 = 0 := by
        intro h1; subst h1
        have hQE_cd : ∀ r, ∀ m ∈ (clearedDeriv 1 R k r).support, m 2 = 0 := by
          intro r m hm
          have hE0 : ∀ n ∈ (MvPolynomial.X (0 : Fin 4) : Poly4).support, n 2 = 0 := by
            intro n hn; rw [MvPolynomial.support_X, Finset.mem_singleton] at hn; subst hn
            exact Finsupp.single_eq_of_ne (by decide)
          have hE1 : ∀ n ∈ (MvPolynomial.X (1 : Fin 4) : Poly4).support, n 2 = 0 := by
            intro n hn; rw [MvPolynomial.support_X, Finset.mem_singleton] at hn; subst hn
            exact Finsupp.single_eq_of_ne (by decide)
          have hEpow : ∀ e, ∀ n ∈ (sepH 1 R ^ e).support, n 2 = 0 := by
            intro e
            induction e with
            | zero =>
              intro n hn
              rw [pow_zero, show (1 : Poly4) = MvPolynomial.C 1 from (map_one MvPolynomial.C).symm] at hn
              have := MvPolynomial.support_C_subset hn; rw [Finset.mem_singleton] at this; subst this; rfl
            | succ e ihe =>
              intro n hn; rw [pow_succ] at hn
              obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hn)
              simp [ihe m1 hm1, hsepE rfl m2 hm2]
          unfold clearedDeriv at hm
          split_ifs at hm
          · obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
            simp [hEpow _ m1 hm1, hE0 m2 hm2]
          · obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
            simp [hEpow _ m1 hm1, hE1 m2 hm2]
          · exfalso; omega
          · obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
            simp [hEpow _ m1 hm1, EFree_num1 (hRE rfl) _ m2 hm2]
        intro m hm
        unfold Q taylorCut at hm
        rw [sub_eq_add_neg] at hm
        rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1' | h2'
        · have hsumE : ∀ (s : Finset ℕ) (f : ℕ → Poly4),
              (∀ r ∈ s, ∀ n ∈ (f r).support, n 2 = 0) → ∀ n ∈ (∑ r ∈ s, f r).support, n 2 = 0 := by
            intro s f hf
            induction s using Finset.induction_on with
            | empty => intro n hn; simp at hn
            | insert a s ha ihs =>
              intro n hn; rw [Finset.sum_insert ha] at hn
              rcases Finset.mem_union.mp (MvPolynomial.support_add hn) with ha' | hs'
              · exact hf a (Finset.mem_insert_self a s) n ha'
              · exact ihs (fun r hr => hf r (Finset.mem_insert_of_mem hr)) n hs'
          refine hsumE _ _ (fun r _ n hn => ?_) m h1'
          obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hn)
          have := MvPolynomial.support_C_subset hm1; rw [Finset.mem_singleton] at this; subst this
          simp [hQE_cd r m2 hm2]
        · rw [MvPolynomial.support_neg] at h2'
          obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ h2')
          have := MvPolynomial.support_C_subset hm1; rw [Finset.mem_singleton] at this; subst this
          have hEpow : ∀ e, ∀ n ∈ (sepH 1 R ^ e).support, n 2 = 0 := by
            intro e
            induction e with
            | zero =>
              intro n hn
              rw [pow_zero, show (1 : Poly4) = MvPolynomial.C 1 from (map_one MvPolynomial.C).symm] at hn
              have := MvPolynomial.support_C_subset hn; rw [Finset.mem_singleton] at this; subst this; rfl
            | succ e ihe =>
              intro n hn; rw [pow_succ] at hn
              obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hn)
              simp [ihe m1 hm1, hsepE rfl m2 hm2]
          simp [hEpow _ m2 hm2]
      have hQ_eval : ∀ γ ∈ Γ_good,
          MvPolynomial.eval (pt γ) Q =
            MvPolynomial.eval (pt γ) (sepH h R) ^ (2 * (k - h) - 1) *
              algebraMap (Polynomial L) BaseField
                (Polynomial.C ((liftPoly (F.scalar γ)).eval (nodeL i) - algebraMap K L (M.word i))) := by
        intro γ hγ
        have hγΓ : γ ∈ Γ := hsub (Finset.mem_filter.mp hγ).1
        rw [heval_eq γ hγΓ Q hQZ hQE, heval_eq γ hγΓ (sepH h R) hsepZ hsepE]
        have hR0 : MvPolynomial.eval (polyJetPoint (liftPoly (F.scalar γ))) R = 0 := by
          have := RingHom.mem_ker.mp (honC γ (Finset.mem_filter.mp hγ).1 hRinC)
          rw [heval_eq γ hγΓ R hRZ hRE] at this
          simpa [staticJetPoint, polyJetPoint] using this
        have hdegL : (liftPoly (F.scalar γ)).natDegree ≤ k := by
          rw [liftPoly, Polynomial.natDegree_map]; exact hdeg_s γ hγΓ
        simpa [staticJetPoint, polyJetPoint, Q] using
          eval_taylorCut h hh hRZ hRE (by omega) hkp (nodeL i) (algebraMap K L (M.word i))
            (liftPoly (F.scalar γ)) hdegL hR0
      have hQ_nC : Q ∉ C := by
        intro hQinC
        have h0 : MvPolynomial.eval (pt γ0) Q = 0 :=
          RingHom.mem_ker.mp (honC γ0 (Finset.mem_filter.mp hγ0).1 hQinC)
        rw [hQ_eval γ0 hγ0] at h0
        have hS0 : MvPolynomial.eval (pt γ0) (sepH h R) ≠ 0 :=
          (Finset.mem_filter.mp hγ0).2
        have hdiff0 := (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hS0)
        have hC0 : Polynomial.C ((liftPoly (F.scalar γ0)).eval (nodeL i) - algebraMap K L (M.word i)) = 0 :=
          IsFractionRing.injective (Polynomial L) BaseField (by simpa using hdiff0)
        have hsub0 : (liftPoly (F.scalar γ0)).eval (nodeL i) - algebraMap K L (M.word i) = 0 :=
          Polynomial.C_eq_zero.mp hC0
        have hev : (liftPoly (F.scalar γ0)).eval (nodeL i) = algebraMap K L ((F.scalar γ0).eval (node i)) := by
          rw [liftPoly, nodeL, Polynomial.eval_map_apply]
        rw [hev, sub_eq_zero] at hsub0
        exact hmiss ((algebraMap K L).injective hsub0)
      have hcut := curve_proper_cut_count M F hP hdim (chamber4_scale hCh (2 * k)) hQ_cap hQ_nC
        pt hinj (Γ_C := Γ_good.filter fun γ => (F.scalar γ).eval (node i) = M.word i)
        ((Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans hsub))
        (fun γ hγ => honC γ (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1)
        (fun γ hγ => by
          have hγg := (Finset.mem_filter.mp hγ).1
          have hhit : (F.scalar γ).eval (node i) = M.word i := (Finset.mem_filter.mp hγ).2
          rw [hQ_eval γ hγg]
          have hev : (liftPoly (F.scalar γ)).eval (nodeL i) = algebraMap K L (M.word i) := by
            rw [liftPoly, nodeL, Polynomial.eval_map_apply, hhit]
          rw [hev, sub_self, map_zero, map_zero, mul_zero])
      simpa [Nat.cast_mul, Nat.cast_ofNat] using hcut.trans_eq (curveDeg4_scale hdim hCh (c := (P, 0)) (2 * k))
    let dNat : ℕ := ⌊(2 * k : ℚ) * curveDeg4 C (P, 0)⌋₊
    have hinc := incidence_bound hkT M.word F.scalar
      (F.distinct.mono ((Finset.filter_subset _ _).trans hsub))
      (fun γ hγ => hdeg_s γ (hsub (Finset.mem_filter.mp hγ).1))
      (fun γ hγ => hhits_s γ (hsub (Finset.mem_filter.mp hγ).1))
      dNat (fun i hi => Nat.le_floor (hfib i hi))
    have hincQ : ((T7000 - k : ℕ) : ℚ) * ((Γ_good.card - 1 : ℕ) : ℚ) ≤
        ((n7000 - T7000 : ℕ) : ℚ) * ((2 * k : ℚ) * curveDeg4 C (P, 0)) := by
      have h1 : (((T7000 - k) * (Γ_good.card - 1) : ℕ) : ℚ) ≤ (((n7000 - T7000) * dNat : ℕ) : ℚ) := by
        exact_mod_cast hinc
      push_cast at h1
      exact h1.trans (mul_le_mul_of_nonneg_left
        (Nat.floor_le (mul_nonneg (by positivity : (0 : ℚ) ≤ (2 * k : ℚ)) hnn)) (Nat.cast_nonneg _))
    have hpos_g : 1 ≤ Γ_good.card := Finset.card_pos.mpr ⟨γ_ex, hγ_ex⟩
    have hTpos : (0 : ℚ) < ((T7000 - k : ℕ) : ℚ) := by exact_mod_cast (show 0 < T7000 - k by omega)
    have hceil_le : ((2 * k * (n7000 - T7000) : ℕ) : ℚ) ≤
        (((2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k) : ℕ) : ℚ) * ((T7000 - k : ℕ) : ℚ) := by
      have hnat : 2 * k * (n7000 - T7000) ≤
          (2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k) * (T7000 - k) := by
        have hD : 0 < T7000 - k := by omega
        have hdm := Nat.div_add_mod (2 * k * (n7000 - T7000) + (T7000 - k) - 1) (T7000 - k)
        have hmod := Nat.mod_lt (2 * k * (n7000 - T7000) + (T7000 - k) - 1) hD
        rw [Nat.mul_comm] at hdm
        omega
      exact_mod_cast hnat
    have hCstat_ge : (2 : ℚ) + (((2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k) : ℕ) : ℚ) ≤
        (Cstat k : ℚ) := by
      exact_mod_cast (le_max_right (4 * k) (2 + (2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k)))
    have hgood_le : ((Γ_good.card - 1 : ℕ) : ℚ) ≤
        (((2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k) : ℕ) : ℚ) * curveDeg4 C (P, 0) := by
      have hmul : ((T7000 - k : ℕ) : ℚ) * ((Γ_good.card - 1 : ℕ) : ℚ) ≤
          ((T7000 - k : ℕ) : ℚ) *
            ((((2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k) : ℕ) : ℚ) * curveDeg4 C (P, 0)) := by
        calc ((T7000 - k : ℕ) : ℚ) * ((Γ_good.card - 1 : ℕ) : ℚ)
            ≤ ((n7000 - T7000 : ℕ) : ℚ) * ((2 * k : ℚ) * curveDeg4 C (P, 0)) := hincQ
          _ = ((2 * k * (n7000 - T7000) : ℕ) : ℚ) * curveDeg4 C (P, 0) := by push_cast; ring
          _ ≤ ((((2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k) : ℕ) : ℚ) *
                ((T7000 - k : ℕ) : ℚ)) * curveDeg4 C (P, 0) := mul_le_mul_of_nonneg_right hceil_le hnn
          _ = _ := by ring
      exact le_of_mul_le_mul_left hmul hTpos
    have hcardQ : (Γ_C.card : ℚ) = (Γ_bad.card : ℚ) + 1 + ((Γ_good.card - 1 : ℕ) : ℚ) := by
      have : Γ_C.card = Γ_bad.card + 1 + (Γ_good.card - 1) := by omega
      exact_mod_cast this
    rw [hcardQ]
    calc (Γ_bad.card : ℚ) + 1 + ((Γ_good.card - 1 : ℕ) : ℚ)
        ≤ curveDeg4 C (P, 0) + curveDeg4 C (P, 0) +
            (((2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k) : ℕ) : ℚ) * curveDeg4 C (P, 0) := by
          linarith
      _ = (2 + (((2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k) : ℕ) : ℚ)) * curveDeg4 C (P, 0) := by
          ring
      _ ≤ (Cstat k : ℚ) * curveDeg4 C (P, 0) := mul_le_mul_of_nonneg_right hCstat_ge hnn
theorem static_curve_count (M : Data71) {Γ : Finset K}
    (F : Decode M Γ) (hlo : 1000 ≤ M.overhead) (hhi : M.overhead ≤ 5516)
    {C : Ideal Poly4} (hP : C.IsPrime) (hdim : DimLE4 C 1)
    {P : Cap4} (hCh : Chamber4 P) (h : ℕ) (hh : h = 1 ∨ h = 2)
    (hact : (h = 1 → 1 ≤ P.2.1) ∧ (h = 2 → 1 ≤ P.2.2.1))
    {R : Poly4} (hRcap : HasCap4 R (P, 0)) (hRE : h = 1 → ∀ m ∈ R.support, m 2 = 0)
    (hRinC : R ∈ C) (hsep_nC : sepH h R ∉ C)
    (hdeg_pos : 1 ≤ curveDeg4 C (P, 0))
    {Γ_C : Finset K} (hsub : Γ_C ⊆ Γ)
    (honC : ∀ γ ∈ Γ_C, C ≤ pointKer4 (staticJetPoint M F γ)) :
    (Γ_C.card : ℚ) ≤ (Cstat (b7000 + M.overhead) : ℚ) * curveDeg4 C (P, 0) :=
  static_curve_count_gen M F hlo hhi hP hdim hCh h hh hact hRcap hRE hRinC hsep_nC
    (staticJetPoint M F) (staticJetPoint_injOn M F) (fun _ _ _ _ _ => rfl) hdeg_pos hsub honC
lemma one_le_curveDeg4_of_nonconstY (M : Data71) {Γ : Finset K}
    (F : Decode M Γ) {C : Ideal Poly4} (hP : C.IsPrime) (hdim : DimLE4 C 1)
    {P : Cap4} (hCh : Chamber4 P) (hd : 1 ≤ P.1)
    (pt : K → Fin 4 → BaseField) (hinj : Set.InjOn pt (Γ : Set K))
    {γ : K} (hγ : γ ∈ Γ) (honC : C ≤ pointKer4 (pt γ))
    (hY : MvPolynomial.X 0 - MvPolynomial.C (pt γ 0) ∉ C) :
    1 ≤ curveDeg4 C (P, 0) := by
  have hcap : HasCap4 (MvPolynomial.X 0 - MvPolynomial.C (pt γ 0)) (P, 0) :=
    hasCap4_sub (hasCap4_mono (leClass4_mk hd (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) le_rfl) hasCap4_X_0) (hasCap4_C _ _)
  have hc := curve_proper_cut_count M F hP hdim hCh hcap hY pt hinj (Γ_C := {γ})
    (Finset.singleton_subset_iff.mpr hγ)
    (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact honC)
    (fun a ha => by rw [Finset.mem_singleton.mp ha]; simp)
  simpa using hc
end
end Atlas71.Static72
end

/- AtlasStaticLower71 -/
section
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
namespace Atlas71.Static72
open Polynomial MvPolynomial Finset
open K1 (I K node)
open K1_14 (L liftPoly)
open K1_14_1 (PoleData MarkResidues nodeL)
open Koala6971.Order2 (hasse2)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4)
open Koala7000.Bezout3Cap (emb45Exp emb45Exp_zero emb45Exp_single toGeo5 proj54 proj54_toGeo5
  ext5 mem_ext5_iff affineHilbertFunction_ext5_eq LengthAt4 DimLE4 dimLE4_bot dimLE4_of_le
  dimLE4_after_section one_le_lengthAt4 pointKer4 pointKer4_injective)
open Koala7014.Bezout4Cap
open K1_13_6 (GeoField)
open scoped Polynomial BigOperators TensorProduct Pointwise
noncomputable section
open Koala7000.StaticDiff
theorem static_lower_irred_count (M : Data71) {Γ : Finset K}
    (F : Decode M Γ) (hlo : 1000 ≤ M.overhead) (hhi : M.overhead ≤ 5516)
    {d : ℕ} (hd1 : 1 ≤ d) (hdp : d < p7000)
    {R : Poly4} (hirr : Irreducible R)
    (hRcap : HasCap4 R ((d, d, 0, d), 0))
    {Γ_R : Finset K} (hsub : Γ_R ⊆ Γ)
    (honR : ∀ γ ∈ Γ_R, MvPolynomial.eval (staticJetPoint M F γ) R = 0) :
    (Γ_R.card : ℚ) ≤ (Cstat (b7000 + M.overhead) : ℚ) * (d : ℚ) ^ 2 := by
  classical
  set k := b7000 + M.overhead
  have hRZ : IsZFree R := isZFree_of_hasCap4 hRcap
  have hRE : ∀ m ∈ R.support, m 2 = 0 := fun m hm => Nat.eq_zero_of_le_zero (hRcap m hm).2.1
  by_cases hsep0 : MvPolynomial.pderiv 1 R = 0
  ·
    have hZ0 : ∀ m ∈ R.support, m 1 = 0 := by
      intro m hm
      by_contra hne
      have hpos : 0 < m 1 := Nat.pos_of_ne_zero hne
      have hlt : m 1 < p7000 := by
        have hm_cap := hRcap m hm
        simp only [Support4Cap, Set.mem_ofPred_eq] at hm_cap
        omega
      let m' := m - Finsupp.single 1 1
      have hm_eq : m' + Finsupp.single 1 1 = m := by
        ext i; simp only [m', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        split_ifs with hi
        · subst hi; omega
        · omega
      have hc := congrArg (fun p : Poly4 => p.coeff m') hsep0
      rw [MvPolynomial.coeff_pderiv, AddMonoidAlgebra.coeff_zero, hm_eq] at hc
      have hm'1 : (m' 1 + 1 : ℕ) = m 1 := by
        have := congrFun (congrArg DFunLike.coe hm_eq) 1
        simp at this; omega
      change R.coeff m * ((m' 1 + 1 : ℕ) : BaseField) = 0 at hc
      rw [hm'1] at hc
      rcases mul_eq_zero.mp hc with h0 | h0
      · exact MvPolynomial.mem_support_iff.mp hm h0
      · exact natCast_ne_zero_baseField hpos hlt h0
    let r : Polynomial BaseField := ∑ m ∈ R.support, Polynomial.monomial (m 0) (R.coeff m)
    have hR_eq : R = Polynomial.aeval (MvPolynomial.X (0 : Fin 4) : Poly4) r := by
      rw [R.as_sum, map_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, MvPolynomial.smul_eq_C_mul, mul_one]
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Fin.prod_univ_four, hZ0 m hm, hRE m hm, hRZ m hm, pow_zero, pow_zero, pow_zero,
        mul_one, mul_one, mul_one]
    have hr_irr : Irreducible r := by
      have hne : r ≠ 0 := fun h0 => hirr.ne_zero (by rw [hR_eq, h0, map_zero])
      let ret : Poly4 →+* Polynomial BaseField :=
        MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 0, 0, 0]
      have hret : ∀ p : Polynomial BaseField, ret (Polynomial.aeval (MvPolynomial.X 0) p) = p := by
        intro p
        induction p using Polynomial.induction_on' with
        | add p q hp hq => simp [map_add, hp, hq]
        | monomial n c => simp [ret, Polynomial.C_mul_X_pow_eq_monomial]
      refine ⟨fun hu => hirr.not_isUnit (by rw [hR_eq]; exact hu.map (Polynomial.aeval (MvPolynomial.X 0)).toRingHom),
        fun a b hab => ?_⟩
      have hmul : R = Polynomial.aeval (MvPolynomial.X 0) a * Polynomial.aeval (MvPolynomial.X 0) b := by
        rw [hR_eq, hab, map_mul]
      rcases hirr.isUnit_or_isUnit hmul with ha | hb
      · left
        have hu' : IsUnit (ret (Polynomial.aeval (MvPolynomial.X 0) a)) := ha.map ret
        rwa [hret] at hu'
      · right
        have hu' : IsUnit (ret (Polynomial.aeval (MvPolynomial.X 0) b)) := hb.map ret
        rwa [hret] at hu'
    have hcard1 : Γ_R.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun a ha b hb => ?_
      have hev : ∀ γ ∈ Γ_R, r.eval (staticJetPoint M F γ 0) = 0 := by
        intro γ hγ
        have h0 := honR γ hγ
        rw [hR_eq] at h0
        have hcomp : ∀ p : Polynomial BaseField,
            MvPolynomial.eval (staticJetPoint M F γ) (Polynomial.aeval (MvPolynomial.X 0) p) =
              p.eval (staticJetPoint M F γ 0) := by
          intro p
          induction p using Polynomial.induction_on' with
          | add p q hp hq => simp [map_add, hp, hq]
          | monomial n c => simp [Polynomial.eval_monomial]
        rwa [hcomp] at h0
      obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr (hev a ha)
      have hlin_nu : ¬ IsUnit (Polynomial.X - Polynomial.C (staticJetPoint M F a 0)) := by
        intro hu
        have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
        rw [Polynomial.natDegree_X_sub_C] at h0
        exact one_ne_zero h0
      have hq_u : IsUnit q := (hr_irr.isUnit_or_isUnit hq).resolve_left hlin_nu
      have hq_ne : q ≠ 0 := hq_u.ne_zero
      have hq_C : q = Polynomial.C (q.coeff 0) :=
        Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.natDegree_eq_zero_of_isUnit hq_u)
      have hq0_ne : q.coeff 0 ≠ 0 := fun h0 => hq_ne (by rw [hq_C, h0, map_zero])
      have hb0 := hev b hb
      rw [hq, hq_C, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        Polynomial.eval_C] at hb0
      have hab_eq : staticJetPoint M F a 0 = staticJetPoint M F b 0 :=
        (sub_eq_zero.mp ((mul_eq_zero.mp hb0).resolve_right hq0_ne)).symm
      exact staticJetPoint_injOn M F (hsub ha) (hsub hb) (by
        have hL : liftPoly (F.scalar a) = liftPoly (F.scalar b) :=
          IsFractionRing.injective (Polynomial L) BaseField hab_eq
        have hs : F.scalar a = F.scalar b :=
          Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective hL
        funext i; simp [staticJetPoint, hs])
    have hC1 : 1 ≤ Cstat k := le_trans (by dsimp only [k, b7000]; omega : 1 ≤ 4 * k) (le_max_left _ _)
    have hd2 : 1 ≤ d ^ 2 := by nlinarith
    have hnat : Γ_R.card ≤ Cstat k * d ^ 2 := hcard1.trans (Nat.mul_le_mul hC1 hd2)
    exact_mod_cast hnat
  ·
    let π : Poly4 →ₐ[BaseField] MvPolynomial (Fin 2) BaseField :=
      MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, 0, 0]
    let ι2 : MvPolynomial (Fin 2) BaseField →ₐ[BaseField] Poly4 :=
      MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1]
    have hπι : ∀ p : MvPolynomial (Fin 2) BaseField, π (ι2 p) = p := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C c => simp [π, ι2]
      | add p q hp hq => rw [map_add, map_add, hp, hq]
      | mul_X p i hp =>
        rw [map_mul, map_mul, hp]
        fin_cases i <;> simp [π, ι2]
    have hιπ_free : ∀ f : Poly4, IsZFree f → (∀ m ∈ f.support, m 2 = 0) → ι2 (π f) = f := by
      intro f hfZ hfE
      rw [f.as_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [MvPolynomial.monomial_eq, map_mul, map_mul, MvPolynomial.aeval_C,
        MvPolynomial.algebraMap_eq, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      congr 1
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_four,
        hfE m hm, hfZ m hm, pow_zero, pow_zero, mul_one, mul_one]
      simp [π, ι2]
    have hR_irr2 : Irreducible (π R) := by
      refine ⟨fun hu => hirr.not_isUnit (by rw [← hιπ_free R hRZ hRE]; exact hu.map ι2.toRingHom), fun a b hab => ?_⟩
      have hmul : R = ι2 a * ι2 b := by rw [← hιπ_free R hRZ hRE, hab, map_mul]
      rcases hirr.isUnit_or_isUnit hmul with ha | hb
      · left; simpa [hπι] using ha.map π.toRingHom
      · right; simpa [hπι] using hb.map π.toRingHom
    let C : Ideal Poly4 := Ideal.span {MvPolynomial.X 3, MvPolynomial.X 2, R}
    have hker_sub : ∀ p : Poly4, p - ι2 (π p) ∈ Ideal.span ({MvPolynomial.X 3, MvPolynomial.X 2} : Set Poly4) := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C c => simp [π, ι2]
      | add p q hp hq =>
        rw [map_add, map_add, show p + q - (ι2 (π p) + ι2 (π q)) = (p - ι2 (π p)) + (q - ι2 (π q)) by ring]
        exact Ideal.add_mem _ hp hq
      | mul_X p i hp =>
        rw [map_mul, map_mul]
        have hid : p * MvPolynomial.X i - ι2 (π p) * ι2 (π (MvPolynomial.X i)) =
            (p - ι2 (π p)) * MvPolynomial.X i + ι2 (π p) * (MvPolynomial.X i - ι2 (π (MvPolynomial.X i))) := by
          ring
        rw [hid]
        refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ ?_)
        fin_cases i
        · simp [π, ι2]
        · simp [π, ι2]
        · change MvPolynomial.X 2 - ι2 (π (MvPolynomial.X 2)) ∈ _
          simp only [π, ι2, MvPolynomial.aeval_X, Matrix.cons_val_two, Matrix.head_cons,
            Matrix.tail_cons, map_zero, sub_zero]
          exact Ideal.subset_span (Or.inr rfl)
        · change MvPolynomial.X 3 - ι2 (π (MvPolynomial.X 3)) ∈ _
          simp only [π, ι2, MvPolynomial.aeval_X, Matrix.cons_val_three, Matrix.head_cons,
            Matrix.tail_cons, map_zero, sub_zero]
          exact Ideal.subset_span (Or.inl rfl)
    have hC_eq : C = (Ideal.span {π R}).comap π.toRingHom := by
      apply le_antisymm
      · rw [Ideal.span_le]
        rintro f (rfl | rfl | rfl)
        · simp [π]
        · simp [π]
        · exact Ideal.subset_span rfl
      · intro f hf
        rw [Ideal.mem_comap, Ideal.mem_span_singleton] at hf
        obtain ⟨q, hq⟩ := hf
        have hq' : π f = π R * q := hq
        have hspan_le : Ideal.span ({MvPolynomial.X 3, MvPolynomial.X 2} : Set Poly4) ≤ C :=
          Ideal.span_mono (by intro x hx; rcases hx with rfl | rfl <;> simp)
        have hιπ_mem : ι2 (π f) ∈ C := by
          rw [hq', map_mul, hιπ_free R hRZ hRE]
          exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
        have := Ideal.add_mem C (hspan_le (hker_sub f)) hιπ_mem
        rwa [sub_add_cancel] at this
    have hC_prime : C.IsPrime := by
      rw [hC_eq]
      have : (Ideal.span {π R}).IsPrime :=
        (Ideal.span_singleton_prime hR_irr2.ne_zero).mpr hR_irr2.prime
      exact Ideal.IsPrime.comap π.toRingHom
    have hsep_nC : sepH 1 R ∉ C := by
      intro hmem
      rw [hC_eq, Ideal.mem_comap, Ideal.mem_span_singleton] at hmem
      obtain ⟨q, hq⟩ := hmem
      have hq' : π (sepH 1 R) = π R * q := hq
      have hd1 : (π (sepH 1 R)).degreeOf 1 < (π R).degreeOf 1 := by
        have hEq : π (sepH 1 R) = MvPolynomial.pderiv 1 (π R) := by
          rw [show sepH 1 R = MvPolynomial.pderiv 1 R by simp [sepH]]
          rw [R.as_sum, map_sum, map_sum, map_sum, map_sum]
          refine Finset.sum_congr rfl fun m hm => ?_
          have hmon : MvPolynomial.monomial m (R.coeff m) =
              MvPolynomial.C (R.coeff m) * MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1 := by
            rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
              Fin.prod_univ_four, hRE m hm, hRZ m hm, pow_zero, pow_zero, mul_one, mul_one, mul_assoc]
          rw [hmon]
          simp [π, Derivation.leibniz, MvPolynomial.pderiv_X]
        rw [hEq]
        have hpos1 : 0 < (π R).degreeOf 1 := by
          by_contra h0; push Not at h0
          have hz : MvPolynomial.pderiv 1 (π R) = 0 := by
            ext e; rw [MvPolynomial.coeff_pderiv, AddMonoidAlgebra.coeff_zero]
            have : e + Finsupp.single 1 1 ∉ (π R).support := by
              intro hmem'
              have := MvPolynomial.le_degreeOf_of_mem_support 1 hmem'
              simp at this; omega
            rw [MvPolynomial.notMem_support_iff.mp this]; simp
          rw [← hEq] at hz
          have hsepZ := isZFree_sepH 1 hRZ
          have hsepE : ∀ m ∈ (sepH 1 R).support, m 2 = 0 := by
            simp only [sepH, ↓reduceIte]; exact EFree_pderiv hRE 1
          have := hιπ_free (sepH 1 R) hsepZ hsepE
          rw [hz, map_zero] at this
          exact hsep0 (by simpa [sepH] using this.symm)
        rw [MvPolynomial.degreeOf_eq_sup, Finset.sup_lt_iff hpos1]
        intro e he
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at he
        have hne_c : (π R).coeff (e + Finsupp.single 1 1) ≠ 0 := by
          intro h0; exact he (by simp [h0])
        have hle := MvPolynomial.le_degreeOf_of_mem_support 1 (MvPolynomial.mem_support_iff.mpr hne_c)
        simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hle
        omega
      have hne_s : π (sepH 1 R) ≠ 0 := by
        intro h0
        have hsepZ := isZFree_sepH 1 hRZ
        have hsepE : ∀ m ∈ (sepH 1 R).support, m 2 = 0 := by
          simp only [sepH, ↓reduceIte]; exact EFree_pderiv hRE 1
        have := hιπ_free (sepH 1 R) hsepZ hsepE
        rw [h0, map_zero] at this
        exact hsep0 (by simpa [sepH] using this.symm)
      have hq_ne : q ≠ 0 := fun h0 => hne_s (by rw [hq', h0, mul_zero])
      have hdeg_mul := MvPolynomial.degreeOf_mul_eq (n := 1) hR_irr2.ne_zero hq_ne
      rw [← hq'] at hdeg_mul
      omega
    let cs : Fin 4 → Class4 := ![((d, d, 0, d), 0), UClass4, J0Class4, ((d, d, 0, d), 0)]
    have hChD : Chamber4 (d, d, 0, d) := by unfold Chamber4; dsimp only; omega
    have hcov : CoversCoords4 cs :=
      ⟨⟨2, by simp [cs, J0Class4]⟩, ⟨2, by simp [cs, J0Class4]⟩,
       ⟨2, by simp [cs, J0Class4]⟩, ⟨1, by simp [cs, UClass4]⟩⟩
    have hP0_prime : (Ideal.span ({MvPolynomial.X 3} : Set Poly4)).IsPrime :=
      (Ideal.span_singleton_prime (MvPolynomial.X_ne_zero 3)).mpr MvPolynomial.prime_X
    have hX3_reg : IsLeftRegular (Ideal.Quotient.mk (⊥ : Ideal Poly4) (MvPolynomial.X 3)) :=
      IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp (by
        simp [MvPolynomial.X_ne_zero]))
    have hdim3 : DimLE4 (Ideal.span ({MvPolynomial.X 3} : Set Poly4)) 3 := by
      simpa using dimLE4_after_section hX3_reg dimLE4_bot
    have hX2_nP0 : MvPolynomial.X 2 ∉ Ideal.span ({MvPolynomial.X 3} : Set Poly4) := by
      rw [Ideal.mem_span_singleton]
      intro ⟨q, hq⟩
      have := congrArg (MvPolynomial.eval ![0, 0, 1, 0]) hq
      simp at this
    have hP1_prime : (Ideal.span ({MvPolynomial.X 3, MvPolynomial.X 2} : Set Poly4)).IsPrime := by
      let π32 : Poly4 →+* MvPolynomial (Fin 2) BaseField := π.toRingHom
      have heq : Ideal.span ({MvPolynomial.X 3, MvPolynomial.X 2} : Set Poly4) = RingHom.ker π32 := by
        apply le_antisymm
        · rw [Ideal.span_le]; rintro f (rfl | rfl) <;> simp [π32, π]
        · intro f hf
          have h0 : π f = 0 := RingHom.mem_ker.mp hf
          have hsub := hker_sub f
          rw [h0, map_zero, sub_zero] at hsub
          exact hsub
      rw [heq]; exact RingHom.ker_isPrime π32
    have hX2_reg : IsLeftRegular (Ideal.Quotient.mk (Ideal.span ({MvPolynomial.X 3} : Set Poly4)) (MvPolynomial.X 2)) :=
      IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp hX2_nP0)
    have hP1_eq : Ideal.span ({MvPolynomial.X 3} : Set Poly4) ⊔ Ideal.span {MvPolynomial.X 2} =
        Ideal.span ({MvPolynomial.X 3, MvPolynomial.X 2} : Set Poly4) := by
      rw [← Ideal.span_union]; congr 1
    have hdim2 : DimLE4 (Ideal.span ({MvPolynomial.X 3, MvPolynomial.X 2} : Set Poly4)) 2 := by
      rw [← hP1_eq]; exact dimLE4_after_section hX2_reg hdim3
    have hR_nP1 : R ∉ Ideal.span ({MvPolynomial.X 3, MvPolynomial.X 2} : Set Poly4) := by
      intro hmem
      have hker : π R = 0 := by
        have hle : Ideal.span ({MvPolynomial.X 3, MvPolynomial.X 2} : Set Poly4) ≤ RingHom.ker π.toRingHom := by
          rw [Ideal.span_le]; rintro f (rfl | rfl) <;> simp [π]
        exact RingHom.mem_ker.mp (hle hmem)
      exact hR_irr2.ne_zero hker
    have hR_reg : IsLeftRegular (Ideal.Quotient.mk (Ideal.span ({MvPolynomial.X 3, MvPolynomial.X 2} : Set Poly4)) R) :=
      IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp hR_nP1)
    have hC_sup : Ideal.span ({MvPolynomial.X 3, MvPolynomial.X 2} : Set Poly4) ⊔ Ideal.span {R} = C := by
      dsimp only [C]; rw [← Ideal.span_union]; congr 1; ext x; simp [or_assoc, or_comm]
    have hdim1 : DimLE4 C 1 := by
      rw [← hC_sup]; exact dimLE4_after_section hR_reg hdim2
    have hdegC_le : curveDeg4 C ((d, d, 0, d), 0) ≤ (d : ℚ) ^ 2 := by
      have hstep0 := properCut4_poly4 cs ⊥ ({0, 2, 3} : Finset (Fin 4)) 1 (by decide) (by simpa using dimLE4_bot)
        (MvPolynomial.X 3) (by simpa [cs] using hasCap4_X_3) hX3_reg
      have hstep1 := properCut4_poly4 cs (Ideal.span {MvPolynomial.X 3}) ({0, 3} : Finset (Fin 4)) 2 (by decide)
        (by simpa using hdim3) (MvPolynomial.X 2) (by simpa [cs, J0Class4] using hasCap4_X_2) hX2_reg
      have hstep2 := properCut4_poly4 cs (Ideal.span {MvPolynomial.X 3, MvPolynomial.X 2}) ({0} : Finset (Fin 4)) 3 (by decide)
        (by simpa using hdim2) R (by simpa [cs] using hRcap) hR_reg
      rw [bot_sup_eq] at hstep0
      rw [hP1_eq] at hstep1
      rw [hC_sup] at hstep2
      have hbot := mixedDeg4_bot_eq_I4 cs (fun i => by fin_cases i <;> [exact hChD; exact chamber4_U; exact chamber4_J0; exact hChD])
      have hfin : insert (1 : Fin 4) ({0, 2, 3} : Finset (Fin 4)) = Finset.univ := by decide
      have hins1 : insert (2 : Fin 4) ({0, 3} : Finset (Fin 4)) = ({0, 2, 3} : Finset (Fin 4)) := by decide
      have hins2 : insert (3 : Fin 4) ({0} : Finset (Fin 4)) = ({0, 3} : Finset (Fin 4)) := by decide
      rw [hfin] at hstep0; rw [hins1] at hstep1; rw [hins2] at hstep2
      have hcur := mixedDeg4_curve_eq_curveDeg4 hdim1 (cs := cs)
        (fun i => by fin_cases i <;> [exact hChD; exact chamber4_U; exact chamber4_J0; exact hChD])
        (by
          have h1 : cs 1 = UClass4 := rfl
          have h2 : cs 2 = J0Class4 := rfl
          have h3 : cs 3 = ((d, d, 0, d), 0) := rfl
          rw [h1, h2, h3]
          simp only [leClass4, leCap4, addClass4, addCap4, UClass4, J0Class4, unitClass4, unitCap4]
          omega)
      have hI4 : I4 (cs 0) (cs 1) (cs 2) (cs 3) = (d : ℤ) ^ 2 := by
        simp only [cs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, I4, UClass4, J0Class4,
          M4, M4Z, cap4Z]
        ring
      calc curveDeg4 C ((d, d, 0, d), 0)
          = mixedDeg4 cs C {0} := hcur.symm
        _ ≤ mixedDeg4 cs (Ideal.span {MvPolynomial.X 3, MvPolynomial.X 2}) {0, 3} := hstep2
        _ ≤ mixedDeg4 cs (Ideal.span {MvPolynomial.X 3}) {0, 2, 3} := hstep1
        _ ≤ mixedDeg4 cs ⊥ Finset.univ := hstep0
        _ = (I4 (cs 0) (cs 1) (cs 2) (cs 3) : ℚ) := hbot
        _ = (d : ℚ) ^ 2 := by rw [hI4]; push_cast; rfl
    have honC : ∀ γ ∈ Γ_R, C ≤ pointKer4 (lowerJetPoint M F γ) := by
      intro γ hγ
      rw [show C = Ideal.span {MvPolynomial.X 3, MvPolynomial.X 2, R} from rfl, Ideal.span_le]
      rintro f (rfl | rfl | rfl)
      · simp [pointKer4, RingHom.mem_ker, lowerJetPoint]
      · simp [pointKer4, RingHom.mem_ker, lowerJetPoint]
      · rw [SetLike.mem_coe, pointKer4, RingHom.mem_ker, eval_lowerJetPoint_eq_static M F γ hRZ hRE]
        exact honR γ hγ
    by_cases hconstY : ∃ c : BaseField, MvPolynomial.X 0 - MvPolynomial.C c ∈ C
    · obtain ⟨c, hc⟩ := hconstY
      have hc1 := static_curve_count_constY M F hc (lowerJetPoint M F) (fun _ _ => rfl) hsub honC
      have hC1 : 1 ≤ Cstat k := le_trans (by dsimp only [k, b7000]; omega : 1 ≤ 4 * k) (le_max_left _ _)
      have hd2 : 1 ≤ d ^ 2 := by nlinarith
      exact_mod_cast (hc1.trans (Nat.mul_le_mul hC1 hd2))
    · push Not at hconstY
      rcases Finset.eq_empty_or_nonempty Γ_R with rfl | ⟨γ0, hγ0⟩
      · simp; positivity
      · have hdeg1 := one_le_curveDeg4_of_nonconstY M F hC_prime hdim1 hChD hd1
          (lowerJetPoint M F) (lowerJetPoint_injOn M F) (hsub hγ0) (honC γ0 hγ0)
          (hconstY (lowerJetPoint M F γ0 0))
        have hcnt := static_curve_count_gen M F hlo hhi hC_prime hdim1 hChD 1 (Or.inl rfl)
          ⟨fun _ => hd1, fun h => by omega⟩ hRcap (fun _ => hRE)
          (Ideal.subset_span (by simp)) hsep_nC
          (lowerJetPoint M F) (lowerJetPoint_injOn M F)
          (fun γ _ f hfZ hfE => eval_lowerJetPoint_eq_static M F γ hfZ (hfE rfl))
          hdeg1 hsub honC
        exact hcnt.trans (mul_le_mul_of_nonneg_left hdegC_le (Nat.cast_nonneg _))
theorem static_lower_count (M : Data71) {Γ : Finset K}
    (F : Decode M Γ) (hlo : 1000 ≤ M.overhead) (hhi : M.overhead ≤ 5516)
    {d0 : ℕ} (hdp : d0 < p7000)
    {R : Poly4} (hRne : R ≠ 0) (hRcap : HasCap4 R ((d0, d0, 0, d0), 0))
    {Γ_R : Finset K} (hsub : Γ_R ⊆ Γ)
    (honR : ∀ γ ∈ Γ_R, MvPolynomial.eval (staticJetPoint M F γ) R = 0) :
    (Γ_R.card : ℚ) ≤ 548792 * (d0 : ℚ) ^ 2 := by
  classical
  set k := b7000 + M.overhead
  have hC_le_cp : (Cstat k : ℚ) ≤ 548792 := by exact_mod_cast Cstat_upper (by unfold k b7000;omega)
  suffices hgen : ∀ (D : ℕ) (P : Poly4) (Γ_P : Finset K),
      P ≠ 0 → P.totalDegree ≤ D → D < p7000 →
      IsZFree P → (∀ m ∈ P.support, m 2 = 0) →
      Γ_P ⊆ Γ → (∀ γ ∈ Γ_P, MvPolynomial.eval (staticJetPoint M F γ) P = 0) →
      (Γ_P.card : ℚ) ≤ (Cstat k : ℚ) * (P.totalDegree : ℚ) ^ 2 by
    have htd_le : R.totalDegree ≤ d0 := by
      refine Finset.sup_le fun m hm => ?_
      have hm_cap := hRcap m hm
      simp only [Support4Cap, Set.mem_ofPred_eq] at hm_cap
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_four]; omega
    have hres := hgen d0 R Γ_R hRne htd_le hdp (isZFree_of_hasCap4 hRcap)
      (fun m hm => Nat.eq_zero_of_le_zero (hRcap m hm).2.1) hsub honR
    have htdQ : (R.totalDegree : ℚ) ≤ (d0 : ℚ) := by exact_mod_cast htd_le
    calc (Γ_R.card : ℚ) ≤ (Cstat k : ℚ) * (R.totalDegree : ℚ) ^ 2 := hres
      _ ≤ (548792 : ℚ) * (d0 : ℚ) ^ 2 :=
          mul_le_mul hC_le_cp (sq_le_sq' (by linarith) htdQ) (sq_nonneg _) (by norm_num)
  intro D
  induction D using Nat.strong_induction_on with
  | ind D ih =>
    intro P Γ_P hPne hPtd hDp hPZ hPE hPsub honP
    by_cases htd0 : P.totalDegree = 0
    ·
      have hP_C : P = MvPolynomial.C (P.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htd0
      have hc0 : P.coeff 0 ≠ 0 := fun h0 => hPne (by rw [hP_C, h0, map_zero])
      have hempty : Γ_P = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro γ hγ
        have h0 := honP γ hγ
        rw [hP_C, MvPolynomial.eval_C] at h0
        exact hc0 h0
      simp only [hempty, Finset.card_empty, Nat.cast_zero]
      positivity
    · by_cases hirr : Irreducible P
      · have hPcap : HasCap4 P ((P.totalDegree, P.totalDegree, 0, P.totalDegree), 0) := by
          intro m hm
          have hdeg : m.degree ≤ P.totalDegree := MvPolynomial.le_totalDegree hm
          rw [Finsupp.degree_eq_sum, Fin.sum_univ_four] at hdeg
          simp only [Support4Cap, Set.mem_ofPred_eq]
          have h2 := hPE m hm; have h3 := hPZ m hm
          omega
        exact static_lower_irred_count M F hlo hhi (Nat.pos_of_ne_zero htd0) (lt_of_le_of_lt hPtd hDp)
          hirr hPcap hPsub honP
      ·
        have hnu : ¬ IsUnit P := by
          intro hu
          obtain ⟨u, hu⟩ := hu
          have h1 : (P * (u⁻¹ : Poly4ˣ)).totalDegree = 0 := by
            rw [← hu, Units.mul_inv]; simp
          rw [MvPolynomial.totalDegree_mul_of_isDomain hPne (Units.ne_zero _)] at h1
          omega
        have hfac : ∃ A B : Poly4, P = A * B ∧ ¬ IsUnit A ∧ ¬ IsUnit B := by
          rw [irreducible_iff] at hirr
          push Not at hirr
          exact hirr hnu
        obtain ⟨A, B, hAB, hAnu, hBnu⟩ := hfac
        have hAne : A ≠ 0 := fun h0 => hPne (by rw [hAB, h0, zero_mul])
        have hBne : B ≠ 0 := fun h0 => hPne (by rw [hAB, h0, mul_zero])
        have hAtd_pos : 0 < A.totalDegree := by
          by_contra h0; push Not at h0
          have hAC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h0)
          exact hAnu (by rw [hAC]; exact (isUnit_iff_ne_zero.mpr (fun h => hAne (by rw [hAC, h, map_zero]))).map MvPolynomial.C)
        have hBtd_pos : 0 < B.totalDegree := by
          by_contra h0; push Not at h0
          have hBC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h0)
          exact hBnu (by rw [hBC]; exact (isUnit_iff_ne_zero.mpr (fun h => hBne (by rw [hBC, h, map_zero]))).map MvPolynomial.C)
        have htd_add : P.totalDegree = A.totalDegree + B.totalDegree := by
          rw [hAB]; exact MvPolynomial.totalDegree_mul_of_isDomain hAne hBne
        have hdeg_add_var : ∀ i : Fin 4, (A * B).degreeOf i = A.degreeOf i + B.degreeOf i :=
          fun i => MvPolynomial.degreeOf_mul_eq hAne hBne
        have hP3 : P.degreeOf 3 = 0 := by
          rw [MvPolynomial.degreeOf_eq_sup]
          exact Nat.eq_zero_of_le_zero (Finset.sup_le fun n hn => le_of_eq (hPZ n hn))
        have hP2 : P.degreeOf 2 = 0 := by
          rw [MvPolynomial.degreeOf_eq_sup]
          exact Nat.eq_zero_of_le_zero (Finset.sup_le fun n hn => le_of_eq (hPE n hn))
        have hAZ : IsZFree A := by
          intro m hm
          have hle := MvPolynomial.le_degreeOf_of_mem_support 3 hm
          rw [hAB, hdeg_add_var 3] at hP3; omega
        have hBZ : IsZFree B := by
          intro m hm
          have hle := MvPolynomial.le_degreeOf_of_mem_support 3 hm
          rw [hAB, hdeg_add_var 3] at hP3; omega
        have hAE : ∀ m ∈ A.support, m 2 = 0 := by
          intro m hm
          have hle := MvPolynomial.le_degreeOf_of_mem_support 2 hm
          rw [hAB, hdeg_add_var 2] at hP2; omega
        have hBE : ∀ m ∈ B.support, m 2 = 0 := by
          intro m hm
          have hle := MvPolynomial.le_degreeOf_of_mem_support 2 hm
          rw [hAB, hdeg_add_var 2] at hP2; omega
        let Γ_A := Γ_P.filter fun γ => MvPolynomial.eval (staticJetPoint M F γ) A = 0
        let Γ_B := Γ_P.filter fun γ => MvPolynomial.eval (staticJetPoint M F γ) B = 0
        have hcov : Γ_P ⊆ Γ_A ∪ Γ_B := by
          intro γ hγ
          have h0 := honP γ hγ
          rw [hAB, map_mul] at h0
          rcases mul_eq_zero.mp h0 with h1 | h2
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hγ, h1⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hγ, h2⟩)
        have hcard_le : Γ_P.card ≤ Γ_A.card + Γ_B.card :=
          (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
        have hA_cnt := ih A.totalDegree (by omega) A Γ_A hAne le_rfl (by omega) hAZ hAE
          ((Finset.filter_subset _ _).trans hPsub) (fun γ hγ => (Finset.mem_filter.mp hγ).2)
        have hB_cnt := ih B.totalDegree (by omega) B Γ_B hBne le_rfl (by omega) hBZ hBE
          ((Finset.filter_subset _ _).trans hPsub) (fun γ hγ => (Finset.mem_filter.mp hγ).2)
        calc (Γ_P.card : ℚ) ≤ (Γ_A.card : ℚ) + (Γ_B.card : ℚ) := by exact_mod_cast hcard_le
          _ ≤ (Cstat k : ℚ) * (A.totalDegree : ℚ) ^ 2 + (Cstat k : ℚ) * (B.totalDegree : ℚ) ^ 2 :=
              add_le_add hA_cnt hB_cnt
          _ ≤ (Cstat k : ℚ) * ((A.totalDegree : ℚ) + (B.totalDegree : ℚ)) ^ 2 := by
              have hnnC : (0 : ℚ) ≤ (Cstat k : ℚ) := Nat.cast_nonneg _
              have hnnAB : (0 : ℚ) ≤ 2 * (A.totalDegree : ℚ) * (B.totalDegree : ℚ) := by positivity
              nlinarith
          _ = (Cstat k : ℚ) * (P.totalDegree : ℚ) ^ 2 := by rw [htd_add]; push_cast; rfl
end
end Atlas71.Static72
end
end UnitRevisedCount
