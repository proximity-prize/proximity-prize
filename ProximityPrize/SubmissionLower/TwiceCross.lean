import ProximityPrize.SubmissionLower.TwiceSky032
set_option Elab.async false
set_option linter.all false

namespace Twice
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
open _root_.Twice.Atlas71 Atlas71.Multi _root_.Atlas71.Physical _root_.Twice.Atlas71.Physical Koala73.Geometry Finset Module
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
open _root_.Twice.Atlas71 Atlas71.Multi _root_.Atlas71.Physical _root_.Twice.Atlas71.Physical Koala73.Geometry Finset Module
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
end Twice
