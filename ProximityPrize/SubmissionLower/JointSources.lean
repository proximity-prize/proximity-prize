import ProximityPrize.SubmissionLower.Sky032
import ProximityPrize.SubmissionLower.Sky043
import ProximityPrize.SubmissionLower.Sky046
set_option linter.all false
set_option Elab.async false

section AgMerge_Cross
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
end AgMerge_Cross

section AgMerge_CrossSurvey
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
end AgMerge_CrossSurvey

section AgMerge_CrossReverse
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
end AgMerge_CrossReverse

section AgMerge_ShadowCap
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
end AgMerge_ShadowCap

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
