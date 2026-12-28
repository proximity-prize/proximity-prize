import ProximityPrize.SubmissionLower.LegacyPart175
import ProximityPrize.SubmissionLower.LegacyPart156
import ProximityPrize.SubmissionLower.LegacyPart169

set_option linter.all false
set_option Elab.async false

section UnitSky008
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasTwo71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open AddMonoidAlgebra Module Finset
open scoped Classical
variable {K L ι : Type*} [Field K] [CommRing L] [Algebra K L] [Fintype ι]
variable {V : ι → Submodule K L} {A B : Submodule K L}
open MvPolynomial Koala73.Geometry
variable {σ : Type*} [Finite σ]
local notation "R" => MvPolynomial σ K
variable {U : ι → Submodule K (MvPolynomial σ K)} {I J : Ideal (MvPolynomial σ K)}
variable {D E : Submodule K (MvPolynomial σ K)} {l r : List (Submodule K (MvPolynomial σ K))}
variable {n : ℕ}
variable [Infinite K] {g : MvPolynomial σ K}
def IndexTwo (A : Submodule K R) (n : ℕ) :=
  ∀ B : Submodule K R, Good B →
    mixed (⊥ : Ideal R) (List.replicate (n+2) A) *
      mixed (⊥ : Ideal R) (B::B::List.replicate n A) ≤
      mixed (⊥ : Ideal R) (B::List.replicate (n+1) A) ^ 2
structure Removed (E : Submodule K R) (n : ℕ) (S : List (Ideal R)) : Prop where
  has : ∀ P ∈ S, P.IsPrime ∧ hull E ≤ P ∧ dim P = n
  localTest : ∀ (T : JetTest σ K), n ≤ dim T.center → hull E ≤ T.center →
    ∀ t, (∀ b ∈ E, T.order b t) → (t:ℚ)^2 * T.mass (n+2) ⊥ ≤ (S.map (T.mass n)).sum
variable {d : ℕ → ℕ} {M : Submodule K (MvPolynomial σ K)}
theorem Stage.second (p : Stage D E ⊥ (n+2) d) (hI : IndexTwo D n)
    (hM : Good M) (hE : E ≤ M) (h : Sharp D M g) (hg : g ∈ E)
    (hr : RankStep D E ⊥ (Ideal.span {g})) (hf : ∃ z ∈ E, NZ (Ideal.span {g}) z) :
    ∃ S, Removed E n S ∧ (d 0:ℚ)*(fee D S + (d 2:ℚ)) ≤ (d 1:ℚ)^2 := by
  have hz := NZ.bot h.2.1
  have hd := hz.cut_dim p.dim_le
  rw [bot_sup_eq] at hd
  have q := p.advance hf hd hr
  obtain ⟨J,S,hs,_⟩ := q.next
  refine ⟨S,⟨fun P hP => ⟨(hs.has P hP).1,(hs.has P hP).2.2⟩,?_⟩,?_⟩
  · intro T ht he t ho
    have h₁ := T.cut_mass (ho g hg) p.dim_le (by rwa [bot_sup_eq])
    rw [bot_sup_eq] at h₁
    have h₂ := hs.germs T t ho
    rw [hs.end_germ T he ht,add_zero] at h₂
    rw [pow_two,mul_assoc]
    exact (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _)).trans h₂
  · have h₁ := q.bill hs hM hE
    have h₂ := hz.mixed_cut ((ProperList.replicate p.good n).cons hM)
      (by simpa using p.dim_le) hM (hE hg)
    rw [bot_sup_eq] at h₂
    have h₃ := hI M hM
    have h₄ : mixed ⊥ (M::List.replicate (n+1) D) = d 1 := by
      obtain ⟨hd',hv⟩ := q.dim_deg
      rw [deg,hd',mixed] at hv
      rw [mixed,h.symbol p.ample p.good hM p.dim_le]
      exact hv
    obtain ⟨hd',hv⟩ := p.dim_deg
    rw [deg,hd'] at hv
    rw [hv,h₄] at h₃
    exact (mul_le_mul_of_nonneg_left (h₁.trans h₂) (Nat.cast_nonneg _)).trans h₃
theorem Stage.two (p : Stage D E ⊥ (n+2) d) (hI : IndexTwo D n)
    (hM : Good M) (hE : E ≤ M) (h : General K (fun b : E => Sharp D M b.val))
    (hf : ∀ b ∈ E, b ≠ 0 → ∃ z ∈ E, NZ (Ideal.span {b}) z) :
    ∃ S, Removed E n S ∧ (d 0:ℚ)*(fee D S + (d 2:ℚ)) ≤ (d 1:ℚ)^2 := by
  have := p.finite
  have := p.good.2
  obtain ⟨⟨b,hb⟩,hs,hn,ht⟩ := (h.and (general_filtered p.ample p.good p.free)).choose
  have hr := ht.rank hn hb
  rw [bot_sup_eq] at hr
  exact p.second hI hM hE hs hb hr (hf b hb hs.2.1)
end Atlas71.Multi
end
end

/- AtlasEnlarged71 -/
section
set_option maxHeartbeats 1250000
noncomputable section
namespace Atlas71
open Finset MvPolynomial Module
open scoped Pointwise
universe uK
variable {σ ι K L : Type uK} [Field K] [Field L] [Algebra K L]
variable (E : (Fin 3 ⊕ ι) ≃ σ)
variable {D w D' w' : ℕ} {A A' : ι → ℕ} {f g : MvPolynomial σ K}
theorem box_incl (hd : D ≤ D') (hw : w ≤ w') (ha : ∀ i, A i ≤ A' i) :
    boxSpace E K D w A ≤ boxSpace E K D' w' A' := by
  intro p h e he
  have h₁ := ((mem_restrictSupport_iff K).mp h) he
  exact ⟨le_trans h₁.1 hd,le_trans h₁.2.1 hw, fun i => le_trans (h₁.2.2 i) (ha i)⟩
theorem box_mul (hf : f ∈ boxSpace E K D w A) (hg : g ∈ boxSpace E K D' w' A') :
    f*g ∈ boxSpace E K (D+D') (w+w') (fun i => A i + A' i) := by
  have h := Submodule.mul_mem_mul hf hg
  unfold boxSpace at *
  rw [← restrictSupport_add] at h
  apply (mem_restrictSupport_iff K).mpr
  intro e he
  obtain ⟨a,⟨h₀,h₁,h₂⟩,b,⟨k₀,k₁,k₂⟩,rfl⟩ := Set.mem_add.mp ((mem_restrictSupport_iff K).mp h he)
  simp only [box,Set.mem_ofPred_eq,Finsupp.add_apply]
  exact ⟨by omega,by omega,fun i => add_le_add (h₂ i) (k₂ i)⟩
theorem box_one : (1 : MvPolynomial σ K) ∈ boxSpace E K D w A := by
  simp [boxSpace,mem_restrictSupport_iff,box]
theorem box_X (ha : ∀ i, 0 < A i) (hd : 1 ≤ D) (hw : 2 ≤ w) (j : σ) :
    («X» j : MvPolynomial σ K) ∈ boxSpace E K D w A := by
  classical
  apply (monomial_mem_restrictSupport K).mpr
  left
  obtain ⟨i,rfl⟩ := E.surjective j
  cases i with
  | inl i =>
    fin_cases i <;> simp [box,xSlot,seedSlot] <;> omega
  | inr i =>
    simp [box,xSlot,seedSlot,Finsupp.single_apply]
    intro k
    split <;> first | exact ha _ | omega
theorem box_enlarge {V : Submodule K (MvPolynomial σ K)} (hv : V ≤ boxSpace E K D w A)
    (hd : D+3 ≤ D') (hw : w+3 ≤ w') (ha : ∀ i, A i + 1 ≤ A' i) :
    enlarge V ≤ boxSpace E K D' w' A' := by
  apply enlarge_le
  intro f hf e he
  have hb : (monomial e 1 : MvPolynomial σ K) ∈ boxSpace E K 3 3 (fun _ => 1) := by
    have h0 := he (xSlot E 0)
    have h1 := he (xSlot E 1)
    have h2 := he (xSlot E 2)
    exact (monomial_mem_restrictSupport K).mpr (.inl ⟨by omega,by omega,fun _ => he _⟩)
  exact box_incl E hd hw ha (box_mul E (hv hf) hb)
variable [Fintype σ] [Fintype ι] [Infinite K] {φ : MvPolynomial σ K →ₐ[K] L}
variable {V : Submodule K (MvPolynomial σ K)}
abbrev ambient (φ : MvPolynomial σ K →ₐ[K] L) (A : ι → ℕ) :=
  (boxSpace E K 88024 28896 (fun i => A i+1)).map φ.toLinearMap
structure Geometry (φ : MvPolynomial σ K →ₐ[K] L) (A : ι → ℕ)
    (V : Submodule K (MvPolynomial σ K)) where
  c : L
  nc : c ≠ 0
  p : Profile (ambient E φ A) (scaled φ (enlarge V) c) (Fintype.card σ)
  rank : ∀ m, finrank K V * m ^ Fintype.card σ ≤ Rk (scaled φ (enlarge V) c) m
  volume : p.d 0 = (Fintype.card σ).factorial * (14448^2*73576*∏ i, (A i + 1))
def geometry (ord : MonomialOrder σ) (mod : RationalModel φ) (hv : V ≤ boxSpace E K 88021 28892 A)
    (hn : V ≠ ⊥) : Geometry E φ A V := by
  let M := boxSpace E K 88024 28896 (fun i => A i + 1)
  have hM : Module.Finite K M := finite_boxSpace E K (m:=14448) (by decide : 2*14448 ≤ 88024) _
  have hV : Module.Finite K V := Submodule.finiteDimensional_of_le
    (hv.trans (box_incl E (by decide : 88021 ≤ 88024) (by decide : 28892 ≤ 28896)
      (A':=fun i => A i + 1) (fun i => Nat.le_succ _)))
  have hv' : enlarge V ≤ M := box_enlarge E hv (by decide) (by decide) (fun i => le_rfl)
  have law := box_law E mod.injective (fun i => A i+1) (by simp)
    (by decide : 2*14448 ≤ 88024) (by decide)
  have hp := polynomial_profile ord mod M V (box_one E)
    (box_X E (fun i => Nat.succ_pos (A i)) (by decide) (by decide)) hn hv' law.growth
  let c := hp.choose
  let p := hp.choose_spec.choose
  have hd := hp.choose_spec.choose_spec
  refine ⟨c,hd.1,p,hd.2.1,?_⟩
  exact Int.ofNat_inj.mp (Coeff.unique p.left law.lead)
theorem diff_mul_scalar (f : ℕ → ℤ) (a : ℤ) (d m : ℕ) :
    (diff^[d+1] fun i : ℕ => ((i:ℤ)*a)*f i) m =
      ((m:ℤ)*a)*(diff^[d+1] f m) + (d+1:ℤ)*a*(diff^[d] f (m+1)) := by
  induction d generalizing m with
  | zero =>
    simp only [Function.iterate_succ_apply',Function.iterate_zero_apply,diff,Nat.cast_add,Nat.cast_one]
    ring
  | succ d ih =>
    rw [Function.iterate_succ_apply',diff,ih,ih]
    simp only [Function.iterate_succ_apply',diff,Nat.cast_succ]
    ring
theorem general_monomial (a n : ℕ) :
    Coeff (fun m => (a:ℤ) * m^n) n ((n.factorial*a:ℕ):ℤ) := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨k,hk⟩ := ih
    refine ⟨k,?_⟩
    intro q hq
    rw [show (fun m : ℕ => (a:ℤ) * m^(n+1)) =
      fun m : ℕ => (m:ℤ)*1*((a:ℤ)*m^n) from funext fun m => by ring,
      diff_mul_scalar,Function.iterate_succ_apply',diff,hk _ (by omega),hk q hq,Nat.factorial_succ]
    push_cast
    ring
variable {E}
omit [Infinite K]
theorem Geometry.bound (G : Geometry E φ A V) :
    6 * (finrank K V : ℚ) / (92151602049024*∏ i, ((A i:ℚ)+1)) ≤ G.p.val (Fintype.card σ) := by
  have h := G.p.rank_bound (general_monomial (finrank K V) _)
    (fun q => by unfold term; exact_mod_cast G.rank q)
  rw [G.volume] at h
  push_cast at h
  have hp : 0 < ((Fintype.card σ).factorial:ℚ) := by exact_mod_cast Nat.factorial_pos _
  rw [mul_div_mul_left _ _ (ne_of_gt hp)] at h
  exact le_trans (le_of_eq (by field_simp; ring)) h
theorem Geometry.bound_drop (G : Geometry E φ A V) {b r : ℕ}
    (hr : r ≤ b * finrank K V) (hb : 0 < b) :
    6 * (r:ℚ) / ((b:ℚ)*92151602049024*∏ i, ((A i:ℚ)+1)) ≤ G.p.val (Fintype.card σ) := by
  refine le_trans ?_ G.bound
  rw [mul_assoc,div_mul_eq_div_div]
  have hq : (r:ℚ) ≤ (b:ℚ) * finrank K V := by exact_mod_cast hr
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (div_le_iff₀ (by positivity : 0 < (b:ℚ))).mpr
  linarith only [hq]
end Atlas71
end
end

/- AtlasForms71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 13000
noncomputable section
namespace Atlas71.Multi
open Module Finset MvPolynomial Koala73.Geometry
open scoped Classical Pointwise
variable {σ ι K : Type*} [Field K]
local notation "R" => MvPolynomial σ K
variable {M N : Submodule K (MvPolynomial σ K)} {f g : MvPolynomial σ K}
variable {w : (σ →₀ ℕ) → ℕ}
lemma sup_weight_mul_field {F σ : Type*} [Field F] (φ : (σ →₀ ℕ) → ℕ)
    (hφ : ∀ a b, φ (a + b) = φ a + φ b) {f g : MvPolynomial σ F} (hf : f ≠ 0) (hg : g ≠ 0) :
    (f * g).support.sup φ = f.support.sup φ + g.support.sup φ := by
  classical
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun m hm => ?_
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul f g hm)
    rw [hφ]
    exact Nat.add_le_add (Finset.le_sup (f := φ) ha) (Finset.le_sup (f := φ) hb)
  · let Mf := f.support.sup φ
    let Mg := g.support.sup φ
    let fTop : MvPolynomial σ F := ∑ a ∈ f.support.filter (fun a => φ a = Mf), MvPolynomial.monomial a (f.coeff a)
    let gTop : MvPolynomial σ F := ∑ b ∈ g.support.filter (fun b => φ b = Mg), MvPolynomial.monomial b (g.coeff b)
    have hfTop_c : ∀ a, fTop.coeff a = if φ a = Mf then f.coeff a else 0 := fun a => by
      dsimp only [fTop]; rw [MvPolynomial.coeff_sum]; simp_rw [MvPolynomial.coeff_monomial]
      rw [Finset.sum_ite_eq']
      simp only [Finset.mem_filter]
      by_cases h1 : φ a = Mf
      · rw [ite_eq_left h1]
        by_cases ha : a ∈ f.support
        · rw [ite_eq_left ⟨ha, h1⟩]
        · rw [ite_eq_right (fun h => ha h.1), MvPolynomial.notMem_support_iff.mp ha]
      · rw [ite_eq_right h1, ite_eq_right (fun h => h1 h.2)]
    have hgTop_c : ∀ b, gTop.coeff b = if φ b = Mg then g.coeff b else 0 := fun b => by
      dsimp only [gTop]; rw [MvPolynomial.coeff_sum]; simp_rw [MvPolynomial.coeff_monomial]
      rw [Finset.sum_ite_eq']
      simp only [Finset.mem_filter]
      by_cases h1 : φ b = Mg
      · rw [ite_eq_left h1]
        by_cases hb : b ∈ g.support
        · rw [ite_eq_left ⟨hb, h1⟩]
        · rw [ite_eq_right (fun h => hb h.1), MvPolynomial.notMem_support_iff.mp hb]
      · rw [ite_eq_right h1, ite_eq_right (fun h => h1 h.2)]
    have hfTop_ne : fTop ≠ 0 := by
      obtain ⟨a0, ha0, hmax⟩ := Finset.exists_mem_eq_sup' (MvPolynomial.support_nonempty.mpr hf) φ
      intro h0
      have hc := congrArg (fun p : MvPolynomial σ F => p.coeff a0) h0
      rw [hfTop_c, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
        ite_eq_left (by dsimp only [Mf]; rw [← Finset.sup'_eq_sup (MvPolynomial.support_nonempty.mpr hf)]; exact hmax.symm)] at hc
      exact MvPolynomial.mem_support_iff.mp ha0 hc
    have hgTop_ne : gTop ≠ 0 := by
      obtain ⟨b0, hb0, hmax⟩ := Finset.exists_mem_eq_sup' (MvPolynomial.support_nonempty.mpr hg) φ
      intro h0
      have hc := congrArg (fun p : MvPolynomial σ F => p.coeff b0) h0
      rw [hgTop_c, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
        ite_eq_left (by dsimp only [Mg]; rw [← Finset.sup'_eq_sup (MvPolynomial.support_nonempty.mpr hg)]; exact hmax.symm)] at hc
      exact MvPolynomial.mem_support_iff.mp hb0 hc
    obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr (mul_ne_zero hfTop_ne hgTop_ne)
    obtain ⟨a1, ha1, b1, hb1, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul fTop gTop hm)
    have hfa1 : φ a1 = Mf := by
      by_contra hne; have := MvPolynomial.mem_support_iff.mp ha1; rw [hfTop_c, ite_eq_right hne] at this; exact this rfl
    have hgb1 : φ b1 = Mg := by
      by_contra hne; have := MvPolynomial.mem_support_iff.mp hb1; rw [hgTop_c, ite_eq_right hne] at this; exact this rfl
    have hcoeff_eq : (f * g).coeff (a1 + b1) = (fTop * gTop).coeff (a1 + b1) := by
      rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
      refine Finset.sum_congr rfl fun xy hxy => ?_
      rw [hfTop_c, hgTop_c]
      by_cases ha : xy.1 ∈ f.support
      · by_cases hb : xy.2 ∈ g.support
        · have hleA : φ xy.1 ≤ Mf := Finset.le_sup (f := φ) ha
          have hleB : φ xy.2 ≤ Mg := Finset.le_sup (f := φ) hb
          have hsum : φ xy.1 + φ xy.2 = Mf + Mg := by
            rw [← hφ, Finset.mem_antidiagonal.mp hxy, hφ, hfa1, hgb1]
          rw [ite_eq_left (by omega), ite_eq_left (by omega)]
        · rw [MvPolynomial.notMem_support_iff.mp hb]; split_ifs <;> simp
      · rw [MvPolynomial.notMem_support_iff.mp ha]; split_ifs <;> simp
    have hm_fg : a1 + b1 ∈ (f * g).support := by
      rw [MvPolynomial.mem_support_iff, hcoeff_eq]; exact MvPolynomial.mem_support_iff.mp hm
    calc Mf + Mg = φ (a1 + b1) := by rw [hφ, hfa1, hgb1]
      _ ≤ (f * g).support.sup φ := Finset.le_sup (f := φ) hm_fg
def wt (w : (σ →₀ ℕ) → ℕ) (f : MvPolynomial σ K) := f.support.sup w
theorem wt_pow (hw : ∀ a b, w (a+b) = w a+w b) (hf : f ≠ 0) (n : ℕ) :
    wt w (f^n) = n*wt w f := by
  induction n with
  | zero =>
    have h0 : w 0 = 0 := by have := hw 0 0;rw [add_zero] at this;omega
    simp [wt,h0]
  | succ n ih =>
    rw [pow_succ,Nat.succ_mul,← ih]
    exact sup_weight_mul_field w hw (pow_ne_zero _ hf) hf
theorem wt_max (M : Submodule K R) [Module.Finite K M] (w : (σ →₀ ℕ) → ℕ) :
    ∃ f ∈ M, ∀ g ∈ M, wt w g ≤ wt w f := by
  obtain ⟨s,hs⟩ := (Module.Finite.iff_fg.mp (inferInstance : Module.Finite K M))
  by_cases h : s.Nonempty
  · obtain ⟨f,hf,hm⟩ := s.exists_mem_eq_sup h (wt w)
    refine ⟨f,hs ▸ Submodule.subset_span hf,?_⟩
    have he : M ≤ restrictSupport K {x | w x ≤ wt w f} := by
      rw [← hs]
      apply Submodule.span_le.mpr
      intro g hg
      apply (mem_restrictSupport_iff K).mpr
      intro e he
      exact (le_sup (f:=w) he).trans (show wt w g ≤ wt w f from hm ▸ le_sup hg)
    exact fun g hg => Finset.sup_le fun e he' => (mem_restrictSupport_iff K).mp (he hg) he'
  · rw [not_nonempty_iff_eq_empty.mp h] at hs
    simp at hs
    simp [← hs]
theorem general_wt (M : Submodule K R) [Module.Finite K M] (w : (σ →₀ ℕ) → ℕ) :
    General K (fun f : M => ∀ g ∈ M, wt w g ≤ wt w f.val) := by
  obtain ⟨f,hf,hm⟩ := wt_max M w
  by_cases h0 : wt w f = 0
  · exact ⟨∅,Set.finite_empty,by simp,fun x _ g hg => (hm g hg).trans (by rw [h0];omega)⟩
  let U := (restrictSupport K {e | w e < wt w f}).comap M.subtype
  have hu : U ≠ ⊤ := by
    intro hh
    have he : f ∈ restrictSupport K {e | w e < wt w f} := show (⟨f,hf⟩ : M) ∈ U by simp [hh]
    obtain ⟨d,hd,hd'⟩ := f.support.exists_mem_eq_sup
      (support_nonempty.mpr (fun h => h0 (by simp [h,wt]))) w
    exact (ne_of_lt (show w d < f.support.sup w from (mem_restrictSupport_iff K).mp he hd)) hd'.symm
  apply (General.avoid U hu).imp
  intro x hx g hg
  by_contra! he
  apply hx
  exact (mem_restrictSupport_iff K).mpr (fun e h => (le_sup (f:=w) h).trans_lt (he.trans_le (hm g hg)))
theorem General.finite {W : Type*} [AddCommGroup W] [Module K W]
    {p : W → ι → Prop} [Finite ι] (h : ∀ i, General K (fun x => p x i)) :
    General K (fun x => ∀ i, p x i) := by
  let := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, General K (fun x => ∀ i ∈ s, p x i) by
    simpa using this univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨∅,Set.finite_empty,by simp,by simp⟩
  | @insert i s hi ih =>
    apply ((h i).and ih).imp
    intro x hx j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact hx.1
    · exact hx.2 j hj
theorem general_nz (h : M ≠ ⊥) : General K (fun x : M => x.val ≠ 0) := by
  have hh : (⊥ : Submodule K M) ≠ ⊤ := by
    obtain ⟨f,hf,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    intro he
    have hh : (⟨f,hf⟩ : M) ∈ (⊥ : Submodule K M) := by rw [he];trivial
    exact hn (congrArg Subtype.val (show (⟨f,hf⟩ : M) = 0 from hh))
  exact (General.avoid _ hh).imp fun x hx hm => hx (show x = 0 from Subtype.ext hm)
end Atlas71.Multi
end
end

/- AtlasRanges71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 13000
noncomputable section
namespace Atlas71.Multi
open Module Finset MvPolynomial Koala73.Geometry
open scoped Classical Pointwise
universe uK
variable {σ ι K : Type uK} [Field K] [Fintype σ]
local notation "R" => MvPolynomial σ K
variable {M N : Submodule K (MvPolynomial σ K)} {f g : MvPolynomial σ K}
variable (E : (Fin 3 ⊕ ι) ≃ σ) {D w m : ℕ} {A : ι → ℕ}
def jetF (a : σ →₀ ℕ) := a (xSlot E 0) + a (xSlot E 1) + a (xSlot E 2)
def idxF (a : σ →₀ ℕ) := a (xSlot E 1) + 2*a (xSlot E 2)
def seedF (i : ι) (a : σ →₀ ℕ) := a (seedSlot E i)
theorem jetF_add (x y : σ →₀ ℕ) : jetF E (x+y) = jetF E x + jetF E y := by
  simp only [jetF,Finsupp.add_apply];omega
theorem idxF_add (x y : σ →₀ ℕ) : idxF E (x+y) = idxF E x + idxF E y := by
  simp only [idxF,Finsupp.add_apply];omega
theorem seedF_add (i : ι) (x y : σ →₀ ℕ) : seedF E i (x+y) = seedF E i x + seedF E i y := rfl
theorem box_mem : f ∈ boxSpace E K D w A ↔ wt (jetF E) f ≤ D ∧ wt (idxF E) f ≤ w ∧
    ∀ i, wt (seedF E i) f ≤ A i := by
  rw [boxSpace,mem_restrictSupport_iff]
  exact ⟨fun h => ⟨Finset.sup_le fun x hx => (h hx).1,Finset.sup_le fun x hx => (h hx).2.1,
    fun i => Finset.sup_le fun x hx => (h hx).2.2 i⟩,
    fun h x hx => ⟨(le_sup (f:=jetF E) hx).trans h.1,(le_sup (f:=idxF E) hx).trans h.2.1,
      fun i => (le_sup (f:=seedF E i) hx).trans (h.2.2 i)⟩⟩
theorem box_good [Fintype ι] (K : Type uK) [Field K] (D w : ℕ) (A : ι → ℕ) :
    Good (boxSpace E K D w A) := by
  have := finite_boxSpace E K (by omega : 2*w ≤ D+2*w) A
  exact ⟨box_one E,Submodule.finiteDimensional_of_le
    (box_incl E (by omega : D ≤ D+2*w) (by omega : w ≤ 2*w) (fun i => le_refl (A i)))⟩
theorem box_pow (h : f ∈ (boxSpace E K D w A)^m) :
    f ∈ boxSpace E K (m*D) (m*w) (fun i => m*A i) := by
  induction m generalizing f with
  | zero =>
    rw [pow_zero] at h
    exact Submodule.one_le.mpr (box_one E) h
  | succ m ih =>
    rw [pow_succ] at h
    simp only [Nat.succ_mul]
    exact (Submodule.mul_le (M:=(boxSpace E K D w A)^m) (N:=boxSpace E K D w A)).mpr
      (fun _ hx _ hy => box_mul E (ih hx) hy) h
theorem box_power_eq (hd : 2*m ≤ D) (A : ι → ℕ) (q : ℕ) :
    (boxSpace E K D (2*m) A)^q = boxSpace E K (q*D) (q*(2*m)) (fun i => q*A i) := by
  rw [boxSpace,← restrictSupport_nsmul,box_powers E hd,boxSpace,mul_left_comm q 2]
def envelope (f : MvPolynomial σ K) : Submodule K R :=
  boxSpace E K (wt (jetF E) f) (wt (idxF E) f) (fun i => wt (seedF E i) f)
theorem envelope_good [Fintype ι] (f : MvPolynomial σ K) : Good (envelope E f) := box_good _ _ _ _ _
theorem envelope_self (f : MvPolynomial σ K) : f ∈ envelope E f :=
  (box_mem E).mpr ⟨le_rfl,le_rfl,fun _ => le_rfl⟩
theorem envelope_le (h : f ∈ boxSpace E K D w A) : envelope E f ≤ boxSpace E K D w A :=
  box_incl E ((box_mem E).mp h).1 ((box_mem E).mp h).2.1 ((box_mem E).mp h).2.2
theorem cell_box {i j : ℕ} {D' w' : ℕ} {A' : ι → ℕ}
    (h : f ∈ cell (boxSpace E K D w A) (boxSpace E K D' w' A') i j) :
    f ∈ boxSpace E K (i*D+j*D') (i*w+j*w') (fun a => i*A a+j*A' a) :=
  (Submodule.mul_le (M:=(boxSpace E K D w A)^i) (N:=(boxSpace E K D' w' A')^j)).mpr
    (fun _ hx _ hy => box_mul E (box_pow E hx) (box_pow E hy)) h
theorem box_sharp (hd : 2*m ≤ D) (A : ι → ℕ) (hf : f ≠ 0) :
    Sharp (boxSpace E K D (2*m) A) (envelope E f) f := by
  refine ⟨envelope_self E _,hf,?_⟩
  intro i j x hx
  by_cases h0 : x = 0
  · rw [h0];exact Submodule.zero_mem _
  obtain ⟨h₀,h₁,h₂⟩ := (box_mem E).mp (cell_box E hx)
  rw [box_power_eq E hd,box_mem E]
  rw [wt,sup_weight_mul_field _ (jetF_add E) (pow_ne_zero _ hf) h0] at h₀
  rw [wt,sup_weight_mul_field _ (idxF_add E) (pow_ne_zero _ hf) h0] at h₁
  have ht := wt_pow (jetF_add E) hf j
  have hu := wt_pow (idxF_add E) hf j
  refine ⟨?_,?_,fun a => ?_⟩
  · unfold wt at *;omega
  · unfold wt at *;omega
  · specialize h₂ a
    rw [wt,sup_weight_mul_field _ (seedF_add E a) (pow_ne_zero _ hf) h0] at h₂
    have hv := wt_pow (seedF_add E a) hf j
    unfold wt at *;omega
end Atlas71.Multi
end
end

/- AtlasEnvelope71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 13000
noncomputable section
namespace Atlas71.Multi
open Module Finset MvPolynomial Koala73.Geometry
open scoped Classical Pointwise
universe uK
variable {σ ι K : Type uK} [Field K] [Fintype σ]
local notation "R" => MvPolynomial σ K
variable {M N : Submodule K (MvPolynomial σ K)} {f g : MvPolynomial σ K}
variable (E : (Fin 3 ⊕ ι) ≃ σ) {D w m : ℕ} {A : ι → ℕ}
def Attains (M : Submodule K R) (f : R) : Prop :=
  f ≠ 0 ∧ M ≤ envelope E f
theorem general_attain [Finite ι] [Module.Finite K M] (h : M ≠ ⊥) :
    General K (fun x : M => Attains E M x.val) := by
  have hs : General K (fun x : M => ∀ i, ∀ g ∈ M, wt (seedF E i) g ≤ wt (seedF E i) x.val) :=
    General.finite (fun i => general_wt M (seedF E i))
  apply ((general_nz h).and ((general_wt M (jetF E)).and ((general_wt M (idxF E)).and hs))).imp
  rintro x ⟨hx,hj,hw,hs⟩
  refine ⟨hx,fun y hy => ?_⟩
  exact (box_mem E).mpr ⟨hj y hy,hw y hy,fun i => hs i y hy⟩
theorem Attains.eq {E : (Fin 3 ⊕ ι) ≃ σ} (h : Attains E M f) (hf : f ∈ M)
    (h' : Attains E M g) (hg : g ∈ M) : envelope E f = envelope E g :=
  le_antisymm (envelope_le E (h'.2 hf)) (envelope_le E (h.2 hg))
theorem uniform_sharp [Finite ι] [Module.Finite K M] (h : M ≠ ⊥)
    (hd : 2*m ≤ D) (A : ι → ℕ) (hf : Attains E M f) (hm : f ∈ M) :
    General K (fun x : M => Sharp (boxSpace E K D (2*m) A) (envelope E f) x.val) := by
  apply (general_attain E h).imp
  intro x hx
  rw [hf.eq hm hx x.property]
  exact box_sharp E hd _ hx.1
theorem envelope_mul_le (hf : f ≠ 0) (hg : g ≠ 0) :
    envelope E f * envelope E g ≤ envelope E (f*g) := by
  have eq : envelope E (f*g) = boxSpace E K
      (wt (jetF E) f+wt (jetF E) g) (wt (idxF E) f+wt (idxF E) g)
      (fun i => wt (seedF E i) f+wt (seedF E i) g) := by
    unfold envelope wt
    simp_rw [sup_weight_mul_field _ (jetF_add E) hf hg,
      sup_weight_mul_field _ (idxF_add E) hf hg,sup_weight_mul_field _ (seedF_add E _) hf hg]
  rw [eq]
  exact Submodule.mul_le.mpr (fun _ hx _ hy => box_mul E hx hy)
theorem envelope_dvd (h : f ∣ g) (hg : g ≠ 0) : envelope E f ≤ envelope E g := by
  obtain ⟨q,rfl⟩ := h
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hg
  exact (le_prod (box_one E (D:=wt (jetF E) q) (w:=wt (idxF E) q)
    (A:=fun i => wt (seedF E i) q))).trans (envelope_mul_le E h₁ h₂)
theorem divide_box (hf : f ≠ 0) (h : f*g ∈ boxSpace E K D w A) :
    g ∈ boxSpace E K D w A := by
  by_cases h0 : g = 0
  · rw [h0];exact Submodule.zero_mem _
  exact envelope_le E h (envelope_dvd E (dvd_mul_left g f) (mul_ne_zero hf h0) (envelope_self E g))
end Atlas71.Multi
end
end

/- AtlasContent71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 13000
noncomputable section
namespace Atlas71.Multi
open Module Finset MvPolynomial Koala73.Geometry
open scoped Classical Pointwise
variable {σ ι K : Type*} [Field K]
local notation "R" => MvPolynomial σ K
variable {M N : Submodule K (MvPolynomial σ K)} {f g : MvPolynomial σ K}
variable {w : (σ →₀ ℕ) → ℕ}
def Primitive (M : Submodule K R) : Prop :=
  ∀ p : R, Prime p → ∃ f ∈ M, ¬p ∣ f
def discount (M : Submodule K R) (f : R) : Submodule K R :=
  M.comap (LinearMap.mulLeft K f)
theorem prime_deg (hp : Prime f) : 0 < f.totalDegree := by
  by_contra! he
  have h := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero he)
  have hn : constantCoeff f ≠ 0 := by
    intro hf
    change f.coeff 0 = 0 at hf
    rw [hf,map_zero] at h
    exact hp.ne_zero h
  exact hp.not_isUnit (h.symm ▸ (isUnit_iff_ne_zero.mpr hn).map (C : K →+* R))
theorem split_content (h : M ≠ ⊥) :
    ∃ c : R, c ≠ 0 ∧ (∀ f ∈ M, c ∣ f) ∧ Primitive (discount M c) := by
  obtain ⟨f,hf,h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  suffices ∀ u : R, u ≠ 0 → (∀ p ∈ M, u ∣ p) → ∀ v : R, f = u*v →
      ∃ c : R, c ≠ 0 ∧ (∀ p ∈ M, c ∣ p) ∧ Primitive (discount M c) from
    this _ one_ne_zero (fun p _ => one_dvd p) _ (one_mul f).symm
  intro u hu hd v he
  generalize hk : v.totalDegree = k
  induction k using Nat.strong_induction_on generalizing u v with
  | ind k ih =>
    by_cases ht : Primitive (discount M u)
    · exact ⟨u,hu,hd,ht⟩
    unfold Primitive at ht
    push Not at ht
    obtain ⟨p,hp,ht⟩ := ht
    have hh : v ∈ discount M u := show u*v ∈ M from he ▸ hf
    obtain ⟨q,rfl⟩ := ht v hh
    have hq : q ≠ 0 := by intro h;rw [h,mul_zero,mul_zero] at he;exact h0 he
    rw [totalDegree_mul_of_isDomain hp.ne_zero hq] at hk
    refine ih q.totalDegree (by have := prime_deg hp;omega)
      (u*p) (mul_ne_zero hu hp.ne_zero) ?_ q (by rw [mul_assoc];exact he) rfl
    intro g hg
    obtain ⟨a,rfl⟩ := hd g hg
    obtain ⟨b,rfl⟩ := ht a hg
    exact ⟨b,(mul_assoc _ _ _).symm⟩
theorem Primitive.div (h : Primitive M) (hf : f ≠ 0) (hh : ∀ y ∈ M, f ∣ y*g) : f ∣ g := by
  induction f using UniqueFactorizationMonoid.induction_on_prime generalizing g with
  | h₁ => exact (hf rfl).elim
  | h₂ u hu => exact hu.dvd
  | h₃ a p ha hp ih =>
    obtain ⟨y,hy,hn⟩ := h p hp
    obtain ⟨x,rfl⟩ := (hp.dvd_or_dvd ((dvd_mul_right p a).trans (hh y hy))).resolve_left hn
    suffices a ∣ x from mul_dvd_mul_left p this
    apply ih ha
    intro z hz
    have hc := hh z hz
    rw [mul_left_comm z p] at hc
    exact (mul_dvd_mul_iff_left hp.ne_zero).mp hc
theorem Primitive.free [Infinite K] [Finite σ] (h : Primitive M) (hf : f ≠ 0) :
    ∃ z ∈ M, NZ (Ideal.span {f}) z := by
  have ht : General K (fun x : M => NZ (Ideal.span {f}) x.val) := by
    apply general_sub M.subtype (Ideal.span {f})
    intro m hm
    apply Ideal.mem_span_singleton.mpr
    exact h.div hf (fun x hx => Ideal.mem_span_singleton.mp (hm ⟨x,hx⟩))
  obtain ⟨z,hz⟩ := ht.choose
  exact ⟨z.val,z.property,hz⟩
end Atlas71.Multi
end
end

/- AtlasCancel71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 13000
noncomputable section
namespace Atlas71.Multi
open Module Finset MvPolynomial Koala73.Geometry
open scoped Classical Pointwise
variable {σ ι K : Type*} [Field K]
local notation "R" => MvPolynomial σ K
variable {M N : Submodule K (MvPolynomial σ K)} {f g : MvPolynomial σ K}
variable {w : (σ →₀ ℕ) → ℕ}
def multiple (c : R) (V : Submodule K R) := V.map (LinearMap.mulLeft K c)
theorem multiple_mul (f g : R) (A B : Submodule K R) :
    multiple f A * multiple g B = multiple (f*g) (A*B) := by
  apply le_antisymm
  · apply Submodule.mul_le.mpr
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact ⟨x*y,Submodule.mul_mem_mul hx hy,mul_mul_mul_comm f g x y⟩
  · rintro _ ⟨x,hx,rfl⟩
    apply Submodule.mul_induction_on (C:=fun x => f*g*x ∈ multiple f A * multiple g B) hx
    · intro u hu v hv
      rw [mul_mul_mul_comm]
      exact Submodule.mul_mem_mul (show f*u ∈ multiple f A from ⟨u,hu,rfl⟩)
        (show g*v ∈ multiple g B from ⟨v,hv,rfl⟩)
    · intro u v hu hv
      rw [mul_add];exact Submodule.add_mem _ hu hv
theorem multiple_one (A : Submodule K R) : multiple 1 A = A := by simp [multiple]
theorem multiple_pow (f : R) (A : Submodule K R) (j : ℕ) :
    (multiple f A)^j = multiple (f^j) (A^j) := by
  induction j with
  | zero => simp only [pow_zero,multiple_one]
  | succ j ih => rw [pow_succ,ih,multiple_mul,pow_succ,pow_succ]
theorem multiple_discount (M : Submodule K R) (h : ∀ g ∈ M, f ∣ g) :
    multiple f (discount M f) = M := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x,hx,rfl⟩;exact hx
  · intro x hx
    obtain ⟨u,rfl⟩ := h x hx
    exact ⟨u,hx,rfl⟩
theorem discount_ne (h : M ≠ ⊥) (hd : ∀ g ∈ M, f ∣ g) : discount M f ≠ ⊥ := by
  intro ht
  have he := multiple_discount M hd
  rw [ht,multiple,Submodule.map_bot] at he
  exact h he.symm
theorem col_bot (M : Submodule K R) [Module.Finite K M] : col ⊥ M = finrank K M := by
  rw [col_eq,Submodule.restrictScalars_bot,inf_bot_eq];simp
theorem ranks_multiple [Module.Finite K M] [Module.Finite K N] (hf : f ≠ 0) :
    ranks M (multiple f N) ⊥ = ranks M N ⊥ := by
  have : Module.Finite K (multiple f N) := by unfold multiple;infer_instance
  funext i j
  rw [ranks,ranks,col_bot,col_bot,cell,multiple_pow,← multiple_one (M^i),multiple_mul,one_mul]
  have hinj : Function.Injective (LinearMap.mulLeft K (f^j)) :=
    fun _ _ h => mul_left_cancel₀ (pow_ne_zero _ hf) h
  rw [multiple,(Submodule.equivMapOfInjective _ hinj _).symm.finrank_eq,cell]
theorem Motion.discounted {d : ℕ → ℕ} {n : ℕ} (hm : Motion M N ⊥ n d)
    [Module.Finite K M] [Module.Finite K (discount N f)] (hf : f ≠ 0) (hd : ∀ g ∈ N, f ∣ g) :
    Motion M (discount N f) ⊥ n d := by
  unfold Motion
  rw [← ranks_multiple hf,multiple_discount N hd]
  exact hm
end Atlas71.Multi
end
end

/- AtlasSeparated71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 13000
noncomputable section
namespace Atlas71.Multi
open Module Finset MvPolynomial Koala73.Geometry
open scoped Classical Pointwise
universe uK
variable {σ ι K : Type uK} [Field K] [Fintype σ]
local notation "R" => MvPolynomial σ K
variable {M N : Submodule K (MvPolynomial σ K)} {f g : MvPolynomial σ K}
variable (E : (Fin 3 ⊕ ι) ≃ σ) {D w m : ℕ} {A : ι → ℕ}
variable [Fintype ι] [Infinite K] {n : ℕ} {d : ℕ → ℕ}
def price (B : Submodule K R) (n : ℕ) (f : R) :=
  mixed (⊥ : Ideal R) (envelope E f :: List.replicate n B)
theorem price_add (B : Submodule K R) (hB : Good B)
    (hd : dim (⊥ : Ideal R) ≤ n+1) (hf : f ≠ 0) (hg : g ≠ 0) :
    price E B n f + price E B n g ≤ price E B n (f*g) := by
  have h₁ := envelope_good E f
  have h₂ := envelope_good E g
  have h := ProperList.replicate hB n
  have ht : dim (⊥ : Ideal R) ≤ (List.replicate n B).length+1 := by simpa using hd
  unfold price
  rw [← mixed_mul h ht h₁ h₂]
  exact mixed_mono h ht (h₁.mul h₂) (envelope_good E _) (envelope_mul_le E hf hg)
theorem price_nonneg (hB : Good M) (hd : dim (⊥ : Ideal R) ≤ n+1) (f : R) :
    0 ≤ price E M n f :=
  mixed_nonneg ((ProperList.replicate hB n).cons (envelope_good E _)) (by simpa using hd)
theorem separated (hd : 2*m ≤ D)
    (p : Stage (boxSpace E K D (2*m) A) M ⊥ (n+2) d)
    (hM : M ≠ ⊥) (hinc : M ≤ boxSpace E K D (2*m) A)
    (hI : IndexTwo (boxSpace E K D (2*m) A) n) :
    ∃ c : R, c ≠ 0 ∧ (∀ g ∈ M, c ∣ g) ∧
      price E (boxSpace E K D (2*m) A) (n+1) c + (d 1:ℚ) ≤ d 0 ∧
      ∃ S, Removed (discount M c) n S ∧
        (d 0:ℚ)*(fee (boxSpace E K D (2*m) A) S + (d 2:ℚ)) ≤ (d 1:ℚ)^2 := by
  obtain ⟨c,hc,hdiv,hpr⟩ := split_content hM
  let B := boxSpace E K D (2*m) A
  let N := discount M c
  have hN : N ≠ ⊥ := discount_ne hM hdiv
  have hsub : N ≤ B := fun _ hx => divide_box E hc (hinc hx)
  have := p.good.2
  have : Module.Finite K N := Submodule.finiteDimensional_of_le hsub
  have q : Stage B N ⊥ (n+2) d :=
    Stage.initial p.good p.ample hN p.dim_le (p.motion.discounted hc hdiv) p.positive
  obtain ⟨⟨f,hf⟩,ht,hz,hu⟩ := ((general_attain E hN).and
    (general_filtered q.ample q.good q.free)).choose
  have hfree := hpr.free ht.1
  have hstep := hu.rank hz hf
  rw [bot_sup_eq] at hstep
  have hcap := box_sharp E hd A ht.1
  refine ⟨c,hc,hdiv,?_,q.second hI (envelope_good E _) ht.2 hcap hf hstep hfree⟩
  have hb := hz.cut_dim q.dim_le
  rw [bot_sup_eq] at hb
  obtain ⟨htd,hval⟩ := (q.advance hfree hb hstep).dim_deg
  have he : price E B (n+1) f = (d 1:ℚ) := by
    rw [deg,htd,mixed] at hval
    rw [price,mixed,hcap.symbol q.ample q.good (envelope_good E _) q.dim_le]
    exact hval
  change price E B (n+1) c + (d 1:ℚ) ≤ _
  rw [← he]
  refine (price_add E B q.good q.dim_le hc ht.1).trans ?_
  obtain ⟨h0,hm⟩ := q.dim_deg
  rw [deg,h0,List.replicate_succ] at hm
  exact (mixed_mono (ProperList.replicate q.good (n+1)) (by simpa using q.dim_le)
    (envelope_good E _) q.good (envelope_le E (hinc (show c*f ∈ M from hf)))).trans_eq hm
end Atlas71.Multi
end
end

/- AtlasPrepared71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 13000
noncomputable section
namespace Atlas71.Multi
open Module Finset MvPolynomial Koala73.Geometry
open scoped Classical Pointwise
universe uK
variable {σ ι K : Type uK} [Field K] [Fintype σ]
local notation "R" => MvPolynomial σ K
variable {M N : Submodule K (MvPolynomial σ K)} {f g : MvPolynomial σ K}
variable (E : (Fin 3 ⊕ ι) ≃ σ) {D w m : ℕ} {A : ι → ℕ}
variable [Fintype ι] [Infinite K] {L : Type uK} [Field L] [Algebra K L]
variable {φ : MvPolynomial σ K →ₐ[K] L} {n : ℕ}
abbrev paddedBox (K : Type uK) [Field K] (A : ι → ℕ) :=
  boxSpace E K 88024 28896 (fun i => A i+1)
theorem padded_good (K : Type uK) [Field K] (A : ι → ℕ) : Good (paddedBox E K A) :=
  box_good E K _ _ _
theorem padded_coords (K : Type uK) [Field K] (A : ι → ℕ) (i : σ) :
    («X» i : MvPolynomial σ K) ∈ paddedBox E K A :=
  box_X E (fun j => Nat.succ_pos (A j)) (by decide) (by decide) i
theorem padded_ample (K : Type uK) [Field K] (A : ι → ℕ) : Ample (paddedBox E K A) :=
  ample_coords (box_one E) (padded_coords E _ _)
omit [Infinite K] [Fintype ι] in
theorem dim_zero_ideal (K σ : Type*) [Field K] [Fintype σ] :
    dim (⊥ : Ideal (MvPolynomial σ K)) = Fintype.card σ := by
  rw [dim,natDegree_affineHilbertPolynomial_bot,Nat.card_eq_fintype_card]
theorem prepared (mod : RationalModel φ) (hv : M ≤ boxSpace E K 88021 28892 A)
    (G : Geometry E φ A M) (hn : Fintype.card σ = n) :
    Stage (paddedBox E K A) (enlarge M) ⊥ n G.p.d := by
  subst n
  have hD := padded_good E K A
  have he : enlarge M ≤ paddedBox E K A :=
    box_enlarge E hv (by decide) (by decide) (fun i => le_rfl)
  have := hD.2
  have : Module.Finite K (enlarge M) := Submodule.finiteDimensional_of_le he
  have hn : enlarge M ≠ ⊥ := by
    intro hh
    have hz := G.p.sys.oneB
    simp [scaled,hh] at hz
  exact Stage.initial hD (padded_ample E K A) hn (dim_zero_ideal K σ).le
    (scaled_motion (A:=paddedBox E K A) mod G.nc G.p) G.p.pos
theorem prepared_index (mod : RationalModel φ) (G : Geometry E φ A M)
    (hn : Fintype.card σ = n+2) : IndexTwo (paddedBox E K A) n := by
  intro B hB
  apply mixed_index_any mod (padded_good E _ _) hB (padded_coords E K A)
  · rw [← hn];exact G.p.sys.growth
  · rw [dim_zero_ideal,hn]
end Atlas71.Multi
end
end

/- AtlasCube71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset Module MvPolynomial
open scoped Classical Pointwise
variable {K E L ι σ : Type*} [Field K] [Field E] [Field L] [Algebra K E] [Algebra K L]
  [Algebra E L] [IsScalarTower K E L] [Fintype ι]
variable {A B : Submodule K L} {d e : G ι}
def cubeSet (d : G ι) := {x : ι →₀ ℕ | ∀ i, x i ≤ d i}
def cube (K : Type*) [Field K] (d : G ι) := restrictSupport K (cubeSet d)
def cubeEquiv (d : G ι) : cubeSet d ≃ (∀ i, Fin (d i + 1)) where
  toFun := fun x i => ⟨x.val i,Nat.lt_succ_iff.mpr (x.property i)⟩
  invFun := fun f => ⟨Finsupp.equivFunOnFinite.symm (fun i => (f i).val),
    fun i => Nat.le_of_lt_succ (f i).isLt⟩
  left_inv := fun x => Subtype.ext (by ext; rfl)
  right_inv := fun f => by ext; rfl
theorem cube_rank (K : Type*) [Field K] (d : G ι) :
    finrank K (cube K d) = ∏ i, (d i+1) := by
  let := Fintype.ofEquiv _ (cubeEquiv d).symm
  rw [cube,finrank_eq_card_basis (basisRestrictSupport K _),Fintype.card_congr (cubeEquiv d)]
  simp [Fintype.card_pi]
theorem cube_good (K : Type*) [Field K] (d : G ι) : Good (cube K d) := by
  let := Fintype.ofEquiv _ (cubeEquiv d).symm
  exact ⟨by simp [cube,mem_restrictSupport_iff,cubeSet],Module.Finite.of_basis (basisRestrictSupport K _)⟩
theorem cube_add (K : Type*) [Field K] (d e : G ι) :
    cube K (d+e) = cube K d * cube K e := by
  have he : cubeSet (d+e) = cubeSet d + cubeSet e := by
    ext x
    constructor
    · intro hx
      let y := Finsupp.equivFunOnFinite.symm (fun i => min (x i) (d i))
      have h : y ≤ x := fun i => min_le_left _ _
      refine Set.mem_add.mpr ⟨y,fun i => min_le_right _ _,x-y,?_,add_tsub_cancel_of_le h⟩
      intro i
      have hi : x i ≤ d i + e i := hx i
      change x i - min (x i) (d i) ≤ e i
      omega
    · intro hx
      obtain ⟨u,hu,v,hv,rfl⟩ := Set.mem_add.mp hx
      exact fun i => add_le_add (hu i) (hv i)
  rw [cube,he,restrictSupport_add];rfl
theorem cube_zero (K ι : Type*) [Field K] [Fintype ι] : cube K (0 : G ι) = 1 := by
  have he : cubeSet (0 : G ι) = 0 := by
    ext x
    exact ⟨fun h => Finsupp.ext fun i => Nat.eq_zero_of_le_zero (h i),by rintro rfl i; exact le_rfl⟩
  rw [cube,he]
  simp
def cubeDirs (K : Type*) [Field K] (i : ι) := cube K (unitAt i)
theorem cube_piece (K : Type*) [Field K] (d : G ι) :
    piece (cubeDirs K) d = cube K d := by
  have hh (s : Finset ι) :
      piece (cubeDirs K) (∑ i ∈ s, d i • unitAt i) = cube K (∑ i ∈ s, d i • unitAt i) := by
    induction s using Finset.induction_on with
    | empty => rw [sum_empty,piece_zero,cube_zero]
    | @insert i s hi ih =>
      rw [sum_insert hi,piece_add,cube_add,ih]
      congr 1
      generalize d i = a
      induction a with
      | zero => rw [zero_smul,piece_zero,cube_zero]
      | succ a ih => rw [succ_nsmul,piece_add,cube_add,ih,piece_unit];rfl
  simpa only [unit_sum] using hh univ
omit [Fintype ι] in
theorem cube_exhaust (f : MvPolynomial ι K) : ∃ d : G ι, f ∈ cube K d := by
  refine ⟨fun i => f.support.sup (fun a => a i),?_⟩
  exact (mem_restrictSupport_iff K).mpr fun a ha i => le_sup (f:=fun e => e i) ha
theorem cube_unit (K : Type*) [Field K] (i : ι) :
    cubeDirs K i = Submodule.span K ({1,MvPolynomial.X i} : Set (MvPolynomial ι K)) := by
  apply le_antisymm
  · intro f hf
    rw [as_sum f]
    apply Submodule.sum_mem
    intro a ha
    have h : ∀ j, a j ≤ unitAt i j := (mem_restrictSupport_iff K).mp hf ha
    have he : a = 0 ∨ a = Finsupp.single i 1 := by
      have h₀ (j : ι) (hne : j ≠ i) : a j = 0 :=
        Nat.eq_zero_of_le_zero (by simpa [unitAt,hne] using h j)
      have hi : a i ≤ 1 := by simpa [unitAt] using h i
      rcases Nat.eq_zero_or_pos (a i) with hz|hp
      · left;ext j
        by_cases hj : j=i
        · simp [hj,hz]
        · simp [h₀ j hj]
      · right;ext j
        by_cases hj : j=i
        · simp [hj];omega
        · simp [h₀ j hj,Ne.symm hj]
    have hs : monomial a (1:K) ∈ ({1,MvPolynomial.X i} : Set (MvPolynomial ι K)) := by
      rcases he with rfl|rfl
      · simp
      · exact Set.mem_insert_of_mem _ rfl
    simpa only [MvPolynomial.smul_monomial,smul_eq_mul,mul_one] using
      Submodule.smul_mem _ (f.coeff a) (Submodule.subset_span hs)
  · refine Submodule.span_le.mpr ?_
    rintro f (rfl|h)
    · exact (cube_good K _).1
    · obtain rfl : f = MvPolynomial.X i := h
      refine (monomial_mem_restrictSupport K).mpr (.inl ?_)
      intro j
      by_cases hj : j=i
      · simp [hj,unitAt]
      · simp [unitAt,hj]
end Atlas71.Multi
end
end

/- AtlasTensor71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset Module MvPolynomial
open scoped Classical Pointwise
variable {K E L ι σ : Type*} [Field K] [Field E] [Field L] [Algebra K E] [Algebra K L]
  [Algebra E L] [IsScalarTower K E L] [Fintype ι]
variable {A B : Submodule K L} {d e : G ι}
variable {κ γ : Type*} [Fintype κ] [Fintype γ]
theorem map_piece {R S : Type*} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    (V : ι → Submodule K R) (f : R →ₐ[K] S) (d : G ι) :
    (piece V d).map f.toLinearMap = piece (fun i => (V i).map f.toLinearMap) d := by
  suffices ∀ t : Finset ι, (∏ i ∈ t, V i ^ d i : Submodule K R).map f.toLinearMap =
      ∏ i ∈ t, ((V i).map f.toLinearMap) ^ d i from this univ
  intro t
  induction t using Finset.induction_on with
  | empty => rw [prod_empty,prod_empty,Submodule.map_one]
  | @insert i t hi ih => rw [prod_insert hi,prod_insert hi,Submodule.map_mul,Submodule.map_pow,ih]
theorem tensor_indep {x : κ → E} {y : γ → L}
    (hx : LinearIndependent K x) (hy : LinearIndependent E y) :
    LinearIndependent K (fun a : γ × κ => algebraMap E L (x a.2) * y a.1) := by
  rw [Fintype.linearIndependent_iff]
  intro f h a
  let g := fun i => ∑ j, f (i,j) • x j
  have hg : ∑ i, g i • y i = 0 := by
    rw [Fintype.sum_prod_type] at h
    simp only [g,Algebra.smul_def,map_sum,Finset.sum_mul] at h ⊢
    simpa only [IsScalarTower.algebraMap_apply K E L,map_mul,mul_assoc] using h
  have hg' := Fintype.linearIndependent_iff.mp hy g hg a.1
  exact Fintype.linearIndependent_iff.mp hx (fun j => f (a.1,j)) hg' a.2
omit [Fintype κ] in
theorem basis_span (A : Submodule K L) (v : Module.Basis κ K A) :
    Submodule.span K (Set.range (fun i => (v i).val)) = A := by
  have h := congrArg (Submodule.map A.subtype) v.span_eq
  rw [Submodule.map_span,← Set.range_comp,Submodule.map_subtype_top] at h
  exact h
theorem tensor_rank (M : Submodule K E) [Module.Finite K M]
    {y : γ → L} (hy : LinearIndependent E y) :
    finrank K (M.map (IsScalarTower.toAlgHom K E L).toLinearMap * Submodule.span K (Set.range y) :
      Submodule K L) = Fintype.card γ * finrank K M := by
  let v := Module.finBasis K M
  let x := fun i => (v i).val
  have hx : LinearIndependent K x := v.linearIndependent.map' M.subtype
    (LinearMap.ker_eq_bot.mpr M.injective_subtype)
  have hs := finrank_span_eq_card (tensor_indep hx hy)
  rw [Fintype.card_prod,Fintype.card_fin] at hs
  have he : Set.range (fun a : γ × Fin (finrank K M) =>
      algebraMap E L (x a.2) * y a.1) =
      (IsScalarTower.toAlgHom K E L).toLinearMap '' Set.range x * Set.range y := by
    ext z
    constructor
    · rintro ⟨⟨i,j⟩,rfl⟩
      exact Set.mem_mul.mpr ⟨_,⟨x j,⟨j,rfl⟩,rfl⟩,_,⟨i,rfl⟩,rfl⟩
    · intro hz
      obtain ⟨_,⟨_,⟨j,rfl⟩,rfl⟩,_,⟨i,rfl⟩,rfl⟩ := Set.mem_mul.mp hz
      exact ⟨(i,j),rfl⟩
  rw [he,← Submodule.span_mul_span,← Submodule.map_span,show Submodule.span K (Set.range x) = M
    from basis_span M v] at hs
  exact hs
end Atlas71.Multi
end
end

/- AtlasFractions71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset Module MvPolynomial
open scoped Classical Pointwise
variable {K E L ι σ : Type} [Field K] [Field E] [Field L] [Algebra K E] [Algebra K L]
  [Algebra E L] [IsScalarTower K E L] [Fintype ι]
variable {A B : Submodule K L} {d e : G ι}
variable {V : ι → Submodule K L} {θ : MvPolynomial ι K →ₐ[K] E} {x y : L}
def castTo (θ : MvPolynomial ι K →ₐ[K] E) (L : Type) [Field L] [Algebra K L]
    [Algebra E L] [IsScalarTower K E L] := (IsScalarTower.toAlgHom K E L).comp θ
def seed (θ : MvPolynomial ι K →ₐ[K] E) (L : Type) [Field L] [Algebra K L]
    [Algebra E L] [IsScalarTower K E L] (i : ι) :=
  (cubeDirs K i).map (castTo θ L).toLinearMap
theorem seed_good (θ : MvPolynomial ι K →ₐ[K] E) (i : ι) : Good (seed θ L i) := by
  have := (cube_good K (unitAt i)).2
  exact ⟨⟨1,(cube_good K (unitAt i)).1,map_one (castTo θ L)⟩,by unfold seed cubeDirs;infer_instance⟩
theorem seed_piece (θ : MvPolynomial ι K →ₐ[K] E) (d : G ι) :
    piece (seed θ L) d = (cube K d).map (castTo θ L).toLinearMap := by
  rw [← cube_piece,map_piece];rfl
theorem seed_mem (θ : MvPolynomial ι K →ₐ[K] E) (f : MvPolynomial ι K) :
    ∃ d : G ι, algebraMap E L (θ f) ∈ piece (seed θ L) d := by
  obtain ⟨d,hd⟩ := cube_exhaust f
  rw [show algebraMap E L (θ f) = castTo θ L f from rfl]
  exact ⟨d,by rw [seed_piece];exact Submodule.mem_map_of_mem hd⟩
def Clears (V : ι → Submodule K L) (B : Submodule K L) (x : L) :=
  ∃ d, ∃ a ∈ piece V d, a ≠ 0 ∧ a*x ∈ sheet V B d
theorem Clears.base (h : x ∈ B) : Clears V B x := by
  refine ⟨0,1,?_,one_ne_zero,?_⟩
  · rw [piece_zero];exact Submodule.one_le.mp le_rfl
  · rwa [sheet,piece_zero,one_mul,one_mul]
theorem Clears.add (hx : Clears V B x) (hy : Clears V B y) : Clears V B (x+y) := by
  obtain ⟨d,a,ha,ha0,hax⟩ := hx
  obtain ⟨e,b,hb,hb0,hby⟩ := hy
  refine ⟨d+e,a*b,cell_mul ha hb,mul_ne_zero ha0 hb0,?_⟩
  rw [mul_add,mul_assoc,mul_assoc,mul_left_comm a b x]
  exact Submodule.add_mem _ (add_comm e d ▸ sheet_mul hb hax) (sheet_mul ha hby)
theorem Clears.smul (hm : RationalModel θ) (hx : Clears (seed θ L) B x)
    (r : E) : Clears (seed θ L) B (r • x) := by
  obtain ⟨d,c,hc,hc0,hcx⟩ := hx
  obtain ⟨a,b,hb,rfl⟩ := hm.generate r
  obtain ⟨u,hu⟩ := seed_mem (L:=L) θ a
  obtain ⟨v,hv⟩ := seed_mem (L:=L) θ b
  have h0 : algebraMap E L (θ b) ≠ 0 := (map_ne_zero_iff _ (algebraMap E L).injective).mpr hb
  have ht := fun i => (seed_good (L:=L) θ i).1
  refine ⟨(u⊔v)+d,_,cell_mul (piece_mono ht (le_sup_right : v ≤ u ⊔ v) hv) hc,
    mul_ne_zero h0 hc0,?_⟩
  rw [Algebra.smul_def,map_div₀,mul_mul_mul_comm,mul_div_cancel₀ _ h0]
  exact sheet_mul (piece_mono ht (le_sup_left : u ≤ u ⊔ v) hu) hcx
theorem clear_mem (hm : RationalModel θ) (hx : x ∈ «over» E B) :
    Clears (seed θ L) B x := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact Clears.base hy
  | zero => exact Clears.base (B.zero_mem)
  | add _ _ _ _ h₁ h₂ => exact h₁.add h₂
  | smul r _ _ h => exact h.smul hm r
theorem clear_set (s : Set L) (hs : s.Finite) (h : ∀ x ∈ s, Clears V B x) :
    ∃ d, ∃ a ∈ piece V d, a ≠ 0 ∧ ∀ x ∈ s, a*x ∈ sheet V B d := by
  induction s,hs using Set.Finite.induction_on with
  | empty => exact ⟨0,1,by rw [piece_zero];exact Submodule.one_le.mp le_rfl,one_ne_zero,by simp⟩
  | @insert x s _ _ ih =>
    obtain ⟨d,a,ha,ha0,hax⟩ := h x (by simp)
    obtain ⟨e,b,hb,hb0,hby⟩ := ih (fun y hy => h _ (Set.mem_insert_of_mem _ hy))
    refine ⟨d+e,a*b,cell_mul ha hb,mul_ne_zero ha0 hb0,?_⟩
    intro y hy
    rcases Set.mem_insert_iff.mp hy with rfl|hh
    · rw [mul_comm a b,mul_assoc,add_comm d]
      exact sheet_mul hb hax
    · rw [mul_assoc]
      exact sheet_mul ha (hby y hh)
theorem clear_over (hm : RationalModel θ) [Module.Finite K A] (h : «over» E A ≤ «over» E B) :
    ∃ e, ∃ c : L, c ≠ 0 ∧ ∀ x ∈ A, c*x ∈ sheet (seed θ L) B e := by
  obtain ⟨s,hs,eq⟩ := Submodule.fg_def.mp (Submodule.FG.of_finite (N:=A))
  obtain ⟨e,c,_,hc,hh⟩ := clear_set s hs (fun x hx =>
    clear_mem hm (h (over_mem E (show x ∈ A from eq ▸ Submodule.subset_span hx))))
  have hi : A ≤ (sheet (seed θ L) B e).comap (LinearMap.mulLeft K c) := by
    rw [← eq]
    exact Submodule.span_le.mpr (fun _ hx => hh _ hx)
  exact ⟨e,c,hc,fun _ hx => hi hx⟩
end Atlas71.Multi
end
end

/- AtlasSeedDegree71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset Module MvPolynomial
open scoped Classical Pointwise
variable {K E L ι σ : Type} [Field K] [Field E] [Field L] [Algebra K E] [Algebra K L]
  [Algebra E L] [IsScalarTower K E L] [Fintype ι]
variable {A B : Submodule K L} {d e : G ι}
variable {V : ι → Submodule K L} {θ : MvPolynomial ι K →ₐ[K] E}
def size (V : ι → Submodule K L) (A : Submodule K L) (d : G ι) : ℤ :=
  finrank K (sheet V A d)
omit [Fintype ι] in
theorem steps_shift (l : List ι) (f : G ι → ℤ) (e d : G ι) :
    steps l (fun x => f (x+e)) d = steps l f (d+e) := by
  induction l generalizing f with
  | nil => rfl
  | cons i l ih =>
    rw [steps,steps,show step i (fun x => f (x+e)) = fun x => step i f (x+e) by
      funext x;rw [step,step,add_right_comm],ih]
theorem size_le [Infinite K] [∀ i, Module.Finite K (V i)] [Module.Finite K A]
    [Module.Finite K B] {c : L} (hc : c ≠ 0) (hh : ∀ x ∈ A, c*x ∈ sheet V B e)
    (l : List ι) : High (fun d => steps l (size V A) d ≤ steps l (size V B) (d+e)) := by
  have hp := gap_up V (bot_le : (⊥ : Ideal L) ≤ ⊤) (g:=c) (by trivial) hh l
  have ht (C : Submodule K L) [Module.Finite K C] : col (⊤ : Ideal L) C = 0 := by
    rw [col_eq,Submodule.restrictScalars_top,inf_top_eq,sub_self]
  have h₀ (C : Submodule K L) [Module.Finite K C] : col (⊥ : Ideal L) C = finrank K C := by
    rw [col_eq,Submodule.restrictScalars_bot,inf_bot_eq];simp
  have he : (fun d => col (⊥ : Ideal L) (sheet V (sheet V B e) d)) = fun d => size V B (d+e) := by
    funext d
    rw [h₀,size,sheet,sheet,sheet,piece_add,mul_assoc]
  have hq : (fun d => col (⊥ : Ideal L) (sheet V A d)) = size V A :=
    funext fun d => h₀ _
  simp only [ht,sub_zero,(NZ.bot hc).colon,steps_sub,sub_nonneg] at hp
  rw [he,hq] at hp
  simpa only [steps_shift] using hp
def counts (s : Finset ι) (n : ℕ) (d : G ι) : ℤ := n * ∏ i ∈ s, ((d i:ℤ)+1)
omit [Fintype ι] in
theorem counts_step (i : ι) (s : Finset ι) (hi : i ∉ s) (n : ℕ) :
    step i (counts (insert i s) n) = counts s n := by
  funext d
  simp only [step,counts,prod_insert hi,Pi.add_apply]
  have he : (∏ j ∈ s, ((↑(d j + unitAt i j):ℤ)+1)) = ∏ j ∈ s, ((d j:ℤ)+1) := by
    exact prod_congr rfl (fun j hj => by simp [unitAt,show j ≠ i by rintro rfl;contradiction])
  rw [he]
  simp [unitAt]
  ring
theorem counts_full (l : List ι) (hl : l.Nodup) (n : ℕ) (d : G ι) :
    steps l (counts l.toFinset n) d = n := by
  induction l with
  | nil => simp [steps,counts]
  | cons i l ih =>
    rw [List.toFinset_cons,steps,counts_step i l.toFinset (by simpa using (List.nodup_cons.mp hl).1)]
    exact ih (List.nodup_cons.mp hl).2
theorem free_size (hm : RationalModel θ) {γ : Type} [Fintype γ] {y : γ → L}
    (hy : LinearIndependent E y) :
    size (seed θ L) (Submodule.span K (Set.range y)) = counts univ (Fintype.card γ) := by
  funext d
  have h := (cube_good K d).2
  let M := (cube K d).map θ.toLinearMap
  have he : piece (seed θ L) d = M.map (IsScalarTower.toAlgHom K E L).toLinearMap := by
    rw [seed_piece]
    unfold M
    rw [← Submodule.map_comp]
    rfl
  have hh : finrank K M = ∏ i, (d i+1) :=
    (Submodule.equivMapOfInjective θ.toLinearMap hm.injective _).symm.finrank_eq.trans (cube_rank K d)
  have : Module.Finite K M := by unfold M;infer_instance
  rw [size,sheet,he,tensor_rank M hy,hh,counts]
  push_cast
  rfl
def enumeration (ι : Type) [Fintype ι] := (Finset.univ : Finset ι).toList
theorem scalar_size [Infinite K] (hm : RationalModel θ) (A : Submodule K L) [Module.Finite K A] :
    High (fun d => steps (enumeration ι) (size (seed θ L) A) d = finrank E («over» E A)) := by
  let b := Module.finBasis E («over» E A)
  let y := fun i => (b i).val
  let U := Submodule.span K (Set.range y)
  have hU : Module.Finite K U := Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range _))
  have hs : «over» E U = «over» E A := by
    unfold U
    rw [«over»,Submodule.span_span_of_tower]
    exact basis_span («over» E A) b
  have hy : LinearIndependent E y := b.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr
    («over» E A).injective_subtype)
  have ht (d : G ι) : steps (enumeration ι) (size (seed θ L) U) d = finrank E («over» E A) := by
    unfold U
    rw [free_size hm hy,Fintype.card_fin]
    simpa [enumeration] using counts_full (enumeration ι) (Finset.nodup_toList _) (finrank E («over» E A)) d
  have : ∀ i, Module.Finite K (seed θ L i) := fun i => (seed_good _ i).2
  obtain ⟨e,c,hc,h⟩ := clear_over hm hs.le
  obtain ⟨g,x,hx,r⟩ := clear_over hm hs.ge
  obtain ⟨a,ha⟩ := size_le hc h (enumeration ι)
  obtain ⟨j,hj⟩ := size_le hx r (enumeration ι)
  refine ⟨(a+e) ⊔ j,?_⟩
  intro d hd
  obtain ⟨h₁,h₂⟩ := sup_le_iff.mp hd
  have hh : a ≤ d-e := fun i => Nat.le_sub_of_add_le (h₁ i)
  have he : e ≤ d := fun i => (Nat.le_add_left _ _).trans (h₁ i)
  have h₀ : steps (enumeration ι) (size (seed θ L) U) (d-e) ≤
      steps (enumeration ι) (size (seed θ L) A) (d-e+e) := ha (d-e) hh
  rw [ht,show d-e+e=d from funext fun i => Nat.sub_add_cancel (he i)] at h₀
  exact le_antisymm ((hj _ h₂).trans_eq (ht (d+g))) h₀
end Atlas71.Multi
end
end

/- AtlasChange71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset Module Koala73.Geometry
open scoped Classical Pointwise
variable {K E L ι σ τ R S : Type} [Field K] [Field E] [Field L] [Algebra K E] [Algebra K L]
  [Algebra E L] [IsScalarTower K E L] [Fintype ι] [CommRing R] [CommRing S] [Algebra K R]
  [Algebra E S] [Algebra K S] [IsScalarTower K E S]
variable {A B : Submodule K R} {V : ι → Submodule K R}
def liftSystem (E : Type) [Field E] [Algebra K E] [Algebra E S] [IsScalarTower K E S]
    (π : R →ₐ[K] S) (A : Submodule K R) :=
  Submodule.span E (A.map π.toLinearMap : Set S)
variable (E) (π : R →ₐ[K] S)
theorem change_mul (A B : Submodule K R) :
    liftSystem E π (A*B) = liftSystem E π A * liftSystem E π B := by
  unfold liftSystem
  rw [Submodule.map_mul]
  conv_rhs => rw [Submodule.span_mul_span,← Submodule.span_span_of_tower K E,
    ← Submodule.span_mul_span, Submodule.span_eq, Submodule.span_eq]
theorem change_one : liftSystem E π 1 = 1 := by
  unfold liftSystem
  rw [Submodule.map_one,Submodule.one_eq_span,Submodule.span_span_of_tower,Submodule.one_eq_span]
theorem change_pow (A : Submodule K R) (n : ℕ) :
    liftSystem E π (A^n) = liftSystem E π A ^ n := by
  induction n with
  | zero => rw [pow_zero,pow_zero,change_one]
  | succ n ih => rw [pow_succ,change_mul,ih,pow_succ]
theorem change_piece (V : ι → Submodule K R) (d : G ι) :
    liftSystem E π (piece V d) = piece (fun i => liftSystem E π (V i)) d := by
  suffices ∀ t : Finset ι, liftSystem E π (∏ i ∈ t, V i ^ d i) =
      ∏ i ∈ t, (liftSystem E π (V i)) ^ d i from this univ
  intro t
  induction t using Finset.induction_on with
  | empty => rw [prod_empty,prod_empty,change_one]
  | @insert i t hi ih => rw [prod_insert hi,prod_insert hi,change_mul,change_pow,ih]
theorem change_mem {x : R} (hx : x ∈ A) : π x ∈ liftSystem E π A :=
  Submodule.subset_span (show π x ∈ A.map π.toLinearMap from Submodule.mem_map_of_mem hx)
instance change_finite [Module.Finite K A] : Module.Finite E (liftSystem E π A) := by
  obtain ⟨s,hs,eq⟩ := Submodule.fg_def.mp (Submodule.FG.of_finite (N:=A.map π.toLinearMap))
  unfold liftSystem
  rw [← eq, Submodule.span_span_of_tower]
  exact Module.Finite.iff_fg.mpr (Submodule.fg_span hs)
theorem Good.change_system (h : Good A) : Good (liftSystem E π A) := by
  have := h.2
  exact ⟨by simpa only [map_one] using change_mem E π h.1,inferInstance⟩
theorem change_span (s : Set R) :
    liftSystem E π (Submodule.span K s) = Submodule.span E (π '' s) := by
  rw [liftSystem,Submodule.map_span,Submodule.span_span_of_tower];rfl
end Atlas71.Multi
end
end
end UnitSky008

section UnitSky009
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasScalar71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset Module Koala73.Geometry
open scoped Classical Pointwise
variable {K E L ι σ τ R S : Type} [Field K] [Field E] [Field L] [Algebra K E] [Algebra K L]
  [Algebra E L] [IsScalarTower K E L] [Fintype ι] [CommRing R] [CommRing S] [Algebra K R]
  [Algebra E S] [Algebra K S] [IsScalarTower K E S]
variable {A B : Submodule K R} {V : ι → Submodule K R}
variable (E) (π : R →ₐ[K] S)
theorem col_ker (ψ : R →ₐ[K] L) (A : Submodule K R) [Module.Finite K A] :
    col (RingHom.ker ψ) A = finrank K (A.map ψ.toLinearMap) := by
  have he : LinearMap.ker ψ.toLinearMap = (RingHom.ker ψ).restrictScalars K := by
    ext x; rfl
  have hi := image_rank A ψ.toLinearMap
  rw [he] at hi
  rw [col_eq];omega
theorem push_span (δ : S →ₐ[E] L) (A : Submodule K R) :
    (liftSystem E π A).map δ.toLinearMap =
      «over» E (A.map (((δ.restrictScalars K).comp π).toLinearMap)) := by
  rw [liftSystem,Submodule.map_span,«over»]
  congr 1
  ext x
  constructor
  · rintro ⟨_,⟨a,ha,rfl⟩,rfl⟩;exact ⟨a,ha,rfl⟩
  · rintro ⟨a,ha,rfl⟩;exact ⟨π a,⟨a,ha,rfl⟩,rfl⟩
def varied (K : Type) [Field K] {R : Type} [CommRing R] [Algebra K R] (x : R) :=
  Submodule.span K ({1,x} : Set R)
theorem varied_good (x : R) : Good (varied K x) := by
  exact ⟨Submodule.subset_span (by simp),Module.Finite.iff_fg.mpr (Submodule.fg_span (by simp))⟩
variable {θ : MvPolynomial ι K →ₐ[K] E} {z : ι → R}
theorem varied_map (ψ : R →ₐ[K] L)
    (h : ∀ i, ψ (z i) = algebraMap E L (θ (MvPolynomial.X i))) (i : ι) :
    (varied K (z i)).map ψ.toLinearMap = seed θ L i := by
  rw [varied,seed,cube_unit,Submodule.map_span,Submodule.map_span]
  simp only [Set.image_insert_eq,Set.image_singleton,AlgHom.toLinearMap_apply,map_one,h]
  rfl
theorem seed_col [Infinite K] (hm : RationalModel θ) (ψ : R →ₐ[K] L)
    (h : ∀ i, ψ (z i) = algebraMap E L (θ (MvPolynomial.X i)))
    (A : Submodule K R) [Module.Finite K A] :
    High (fun d => moves ((enumeration ι).map (fun i => varied K (z i))) (col (RingHom.ker ψ))
        (sheet (fun i => varied K (z i)) A d) =
      finrank E («over» E (A.map ψ.toLinearMap))) := by
  let V := fun i => varied K (z i)
  have : ∀ i, Module.Finite K (V i) := fun i => (varied_good (K:=K) (z i)).2
  have he : (fun d => col (RingHom.ker ψ) (sheet V A d)) =
      size (seed θ L) (A.map ψ.toLinearMap) := by
    funext d
    rw [col_ker ψ,size,sheet,sheet,Submodule.map_mul,map_piece]
    have hv : (fun i => (V i).map ψ.toLinearMap) = seed θ L := funext (varied_map E ψ h)
    rw [hv]
  have hh := scalar_size hm (A.map ψ.toLinearMap)
  rw [← he,moves_steps] at hh
  exact hh
end Atlas71.Multi
end
end

/- AtlasEval71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset Module Koala73.Geometry
open scoped Classical Pointwise
variable {K E L ι σ τ R S : Type} [Field K] [Field E] [Field L] [Algebra K E] [Algebra K L]
  [Algebra E L] [IsScalarTower K E L] [Fintype ι] [CommRing R] [CommRing S] [Algebra K R]
  [Algebra E S] [Algebra K S] [IsScalarTower K E S]
variable {A B : Submodule K R} {V : ι → Submodule K R}
variable {θ : MvPolynomial ι K →ₐ[K] E} {z : ι → R}
def directions (K : Type) [Field K] {ι R : Type} [Fintype ι] [CommRing R] [Algebra K R]
    (z : ι → R) := (enumeration ι).map (fun i => varied K (z i))
theorem directions_proper (z : ι → R) : ProperList (directions K z) := by
  intro D hD
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hD
  exact varied_good _
theorem directions_length (z : ι → R) :
    (directions K z).length = Fintype.card ι := by
  simp [directions,enumeration]
variable [Infinite K] (E) (π : R →ₐ[K] S) (δ : S →ₐ[E] L)
theorem projection_eval (hm : RationalModel θ)
    (hz : ∀ i, π (z i) = algebraMap E S (θ (MvPolynomial.X i)))
    (l : List (Submodule K R)) (hl : ProperList l)
    (A : Submodule K R) [Module.Finite K A] :
    High (fun d => moves (directions K z ++ l) (col (RingHom.ker ((δ.restrictScalars K).comp π)))
      (sheet (fun i => varied K (z i)) A d) =
      moves (l.map (liftSystem E π)) (col (RingHom.ker δ)) (liftSystem E π A)) := by
  induction l generalizing A with
  | nil =>
    have hh : ∀ i, ((δ.restrictScalars K).comp π) (z i) =
        algebraMap E L (θ (MvPolynomial.X i)) := by
      intro i;change δ (π (z i)) = _;rw [hz,AlgHom.commutes]
    simp only [List.append_nil,List.map_nil,moves]
    rw [col_ker δ,push_span]
    exact seed_col E hm _ hh A
  | cons B l ih =>
    have hB := hl B (List.mem_cons_self ..)
    have := hB.2
    have : Module.Finite K (A*B) :=
      Module.Finite.iff_fg.mpr ((Submodule.FG.of_finite (N:=A)).mul Submodule.FG.of_finite)
    have hl' : ProperList l := fun _ h => hl _ (List.mem_cons_of_mem B h)
    apply ((ih hl' (A*B)).both (ih hl' A)).mp
    intro d h
    rw [moves_append,moves_cons,List.map_cons,moves_cons,
      show sheet (fun i => varied K (z i)) A d * B =
      sheet (fun i => varied K (z i)) (A*B) d from mul_assoc _ _ _,← change_mul,
      ← moves_append,h.1,h.2]
variable {κ : Type} [Fintype κ]
theorem piece_direct (U : κ → Submodule K R) (V : ι → Submodule K R) (a : G κ) (b : G ι) :
    piece (Sum.elim U V) (Sum.elim a b) = sheet V (piece U a) b := by
  rw [piece,Fintype.prod_sum_type,sheet,piece,piece,mul_comm]
  rfl
theorem Valid.join {U : κ → Submodule K R} (hu : Valid U)
    (hv : ∀ i, Good (V i)) : Valid (Sum.elim U V) := by
  refine ⟨by rintro (i|i);exact hu.1 _;exact hv _,hu.2.inc ?_⟩
  have he : (fun _ : κ ⊕ ι => (1:ℕ)) = Sum.elim (fun _ => 1) (fun _ => 1) := by
    funext x;cases x <;> rfl
  rw [product,product,he,piece_direct,sheet,mul_comm]
  exact le_prod (product_unit (fun i => (hv i).1))
end Atlas71.Multi
end
end

/- AtlasProjection71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset Module MvPolynomial Koala73.Geometry
open scoped Classical
variable {K E L ι σ τ : Type} [Field K] [Field E] [Field L] [Algebra K E] [Algebra K L]
  [Algebra E L] [IsScalarTower K E L] [Fintype ι] [Finite σ] [Finite τ]
local notation "R" => MvPolynomial σ K
local notation "S" => MvPolynomial τ E
variable {A B : Submodule K (MvPolynomial σ K)}
variable {l : List (Submodule K (MvPolynomial σ K))}
variable {θ : MvPolynomial ι K →ₐ[K] E} {z : ι → MvPolynomial σ K}
variable {π : MvPolynomial σ K →ₐ[K] MvPolynomial τ E}
variable {I : Ideal (MvPolynomial σ K)} {J : Ideal (MvPolynomial τ E)}
theorem canon_change (hl : ProperList l) (h : ∀ i, ∃ j, π («X» j) = «X» i) :
    Valid (fun i => liftSystem E π (canon l i)) := by
  have h₀ := fun i => ((canon_valid hl).1 i).change_system E π
  have h₁ := fun i => (h₀ i).1
  refine ⟨h₀,ample_coords (product_unit h₁) (fun i => product_le h₁ none ?_)⟩
  obtain ⟨j,hj⟩ := h i
  rw [← hj]
  exact change_mem E π (show «X» j ∈ restrictTotalDegree σ K 1 by simp [mem_restrictTotalDegree])
variable [Infinite K]
theorem projection_kernel (hm : RationalModel θ) (δ : S →ₐ[E] L)
    (hz : ∀ i, π (z i) = algebraMap E S (θ («X» i))) (h : ∀ i, ∃ j, π («X» j) = «X» i)
    (hl : ProperList l) (hd : dim (RingHom.ker ((δ.restrictScalars K).comp π)) ≤
        (directions K z ++ l).length)
    (he : dim (RingHom.ker δ) ≤ l.length) :
    symbol (RingHom.ker ((δ.restrictScalars K).comp π)) (directions K z ++ l) =
      symbol (RingHom.ker δ) (l.map (liftSystem E π)) := by
  have : Infinite E := Infinite.of_injective _ (algebraMap K E).injective
  let U := canon l
  let W := fun i => varied K (z i)
  have hu := canon_valid hl
  have hv := hu.join (V:=W) (fun i => varied_good _)
  have h₁ : ∀ A ∈ directions K z ++ l, ∃ i, Sum.elim U W i = A := by
    intro A hA
    rcases List.mem_append.mp hA with hA|hA
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hA
      exact ⟨.inr i,rfl⟩
    · obtain ⟨i,hi⟩ := canon_mem hA
      exact ⟨.inl i,hi⟩
  have h₂ : ∀ B ∈ l.map (liftSystem E π), ∃ i, liftSystem E π (U i) = B := by
    intro B hB
    obtain ⟨A,hA,rfl⟩ := List.mem_map.mp hB
    obtain ⟨i,hi⟩ := canon_mem hA
    exact ⟨i,congrArg (liftSystem E π) hi⟩
  obtain ⟨k,hk⟩ := High.uniform (symbol_fixed hv h₁ hd)
  obtain ⟨r,hr⟩ := High.uniform (symbol_fixed (canon_change hl h) h₂
    (I:=RingHom.ker δ) (by simpa using he))
  let d : G (Option (Fin l.length)) := fun _ => k+r
  have hD : Good (piece U d) := by
    have : ∀ i, Module.Finite K (U i) := fun i => (hu.1 i).2
    exact ⟨piece_contains (fun i => (hu.1 i).1) _,finite_piece _ _⟩
  have := hD.2
  obtain ⟨s,hs⟩ := (projection_eval E π δ hm hz l hl (piece U d)).uniform
  let e : G ι := fun _ => k+s
  have h₃ := hk (Sum.elim d e) (by
    rintro (i|i)
    · exact Nat.le_add_right _ _
    · exact Nat.le_add_right _ _)
  have h₄ := hr d (fun _ => Nat.le_add_left _ _)
  have h₅ := hs e (fun _ => Nat.le_add_left _ _)
  rw [piece_direct] at h₃
  rw [change_piece] at h₅
  exact h₃.symm.trans (h₅.trans h₄)
end Atlas71.Multi
end
end

/- AtlasTranscendence71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset Module MvPolynomial Koala73.Geometry
open scoped Classical
variable {K E L ι σ τ : Type} [Field K] [Field E] [Field L] [Algebra K E] [Algebra K L]
  [Algebra E L] [IsScalarTower K E L] [Fintype ι] [Finite σ] [Finite τ]
local notation "RkPoly" => MvPolynomial σ K
local notation "S" => MvPolynomial τ E
variable {A B : Submodule K (MvPolynomial σ K)}
variable {l : List (Submodule K (MvPolynomial σ K))}
variable {θ : MvPolynomial ι K →ₐ[K] E} {z : ι → MvPolynomial σ K}
variable {π : MvPolynomial σ K →ₐ[K] MvPolynomial τ E}
variable {I : Ideal (MvPolynomial σ K)} {J : Ideal (MvPolynomial τ E)}
open Algebra
open scoped nonZeroDivisors
theorem quotient_dimension (h : I.IsPrime) :
    trdeg K (RkPoly ⧸ I) = (dim I : Cardinal) := by
  let Q := RkPoly ⧸ I
  have : IsDomain Q := Ideal.Quotient.isDomain I
  obtain ⟨d,g,hg,hfin⟩ := exists_finite_inj_algHom_of_fg K Q
  have hd : dim I = d := by
    simpa [dim,Nat.card_fin] using
      natDegree_affineHilbertPolynomial_eq_card_of_finite_of_injective g hfin hg
  let N := MvPolynomial (Fin d) K
  let : Algebra N Q := g.toRingHom.toAlgebra
  let : IsScalarTower K N Q := IsScalarTower.of_algebraMap_eq fun a => (g.commutes a).symm
  let : FaithfulSMul N Q := (faithfulSMul_iff_algebraMap_injective N Q).mpr hg
  let : Module.Finite N Q := hfin
  let : Algebra.IsAlgebraic N Q := Algebra.IsAlgebraic.of_finite N Q
  rw [hd]
  simpa [N,trdeg_eq_zero (R:=N) (A:=Q),Cardinal.mk_fin] using (trdeg_add_eq (A:=Q) K N).symm
theorem rational_trdeg (K D : Type) [Field K] [CommRing D] [IsDomain D] [Algebra K D] :
    trdeg K (FractionRing D) = trdeg K D := by
  let : Algebra.IsAlgebraic D (FractionRing D) := IsLocalization.isAlgebraic _ D⁰
  rw [← trdeg_add_eq K D (A:=FractionRing D),
    trdeg_eq_zero (R:=D) (A:=FractionRing D),add_zero]
theorem parameter_trdeg (K ι : Type) [Field K] [Fintype ι] :
    trdeg K (FractionRing (MvPolynomial ι K)) = (Fintype.card ι : Cardinal) := by
  rw [rational_trdeg]
  simp
theorem project_upper (hj : J.IsPrime) (π : RkPoly →ₐ[K] S) (he : trdeg K E = (Fintype.card ι : Cardinal)) :
    dim (J.comap π) ≤ Fintype.card ι + dim J := by
  let ψ := ((Ideal.Quotient.mkₐ E J).restrictScalars K).comp π
  let f := Ideal.Quotient.liftₐ (J.comap π) ψ
    (fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr hx)
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro x hx
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk J (π a) = 0 at hx
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact (Ideal.Quotient.eq_zero_iff_mem.mp hx : π a ∈ J)
  have ht := trdeg_le_of_injective f hf
  rw [quotient_dimension (hj.comap π),← trdeg_add_eq K E (A:=S ⧸ J),
    quotient_dimension hj,he] at ht
  exact_mod_cast ht
variable [Infinite K]
theorem project_mixed (hm : RationalModel θ)
    (hz : ∀ i, π (z i) = algebraMap E S (θ («X» i))) (h : ∀ i, ∃ j, π («X» j) = «X» i)
    (hj : J.IsPrime) (hl : ProperList l)
    (hd : dim (J.comap π) ≤ (directions K z ++ l).length)
    (he : dim J ≤ l.length) :
    mixed (J.comap π) (directions K z ++ l) = mixed J (l.map (liftSystem E π)) := by
  let D := S ⧸ J
  let F := FractionRing D
  let δ : S →ₐ[E] F := (IsScalarTower.toAlgHom E D F).comp (Ideal.Quotient.mkₐ E J)
  have hk : RingHom.ker δ = J := by
    ext a
    change algebraMap D F (Ideal.Quotient.mk J a) = 0 ↔ a ∈ J
    rw [map_eq_zero_iff _ (IsFractionRing.injective D F),Ideal.Quotient.eq_zero_iff_mem]
  have hp : RingHom.ker ((δ.restrictScalars K).comp π) = J.comap π := by
    exact congrArg (fun W : Ideal S => W.comap π) hk
  have hh := projection_kernel hm δ hz h hl (by rwa [hp]) (by rwa [hk])
  rw [hp,hk] at hh
  rw [mixed,mixed,hh]
theorem lift_standard (h : ∀ i, ∃ j, π («X» j) = «X» i) :
    Ample (liftSystem E π (standard σ K)) := by
  have hA := (standard_good σ K).change_system E π
  apply ample_coords hA.1
  intro i
  obtain ⟨j,hj⟩ := h i
  rw [← hj]
  exact change_mem E π (show «X» j ∈ restrictTotalDegree σ K 1 by simp [mem_restrictTotalDegree])
theorem project_dimension (hm : RationalModel θ)
    (hz : ∀ i, π (z i) = algebraMap E S (θ («X» i))) (h : ∀ i, ∃ j, π («X» j) = «X» i)
    (hj : J.IsPrime) (he : Algebra.trdeg K E = (Fintype.card ι : Cardinal)) :
    dim (J.comap π) = Fintype.card ι + dim J := by
  have hu := project_upper hj π he
  refine eq_of_le_of_not_lt hu ?_
  intro hh
  let A := standard σ K
  let l := List.replicate (dim J) A
  have hl : ProperList l := ProperList.replicate (standard_good σ K) _
  have hd : dim (J.comap π) < (directions K z ++ l).length := by
    rw [List.length_append,directions_length,List.length_replicate];exact hh
  have hc := project_mixed hm hz h hj hl hd.le (by simp [l])
  have : Infinite E := Infinite.of_injective _ (algebraMap K E).injective
  have hp := deg_positive hj.ne_top ((standard_good σ K).change_system E π) (lift_standard h)
  have hf : ProperList (directions K z ++ l) := fun D hd =>
    (List.mem_append.mp hd).elim (directions_proper z D) (hl D)
  rw [mixed_drop hf hd,List.map_replicate] at hc
  exact (ne_of_gt hp) hc.symm
end Atlas71.Multi
end
end

/- AtlasParameter71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset Module Koala73.Geometry MvPolynomial
open scoped Classical nonZeroDivisors
variable {K ι σ τ : Type} [Field K]
variable (e : (τ ⊕ ι) ≃ σ)
variable {I : Ideal (MvPolynomial σ K)}
variable {l : List (Submodule K (MvPolynomial σ K))}
abbrev Param (K ι : Type) [Field K] := FractionRing (MvPolynomial ι K)
abbrev coeffMap (K ι : Type) [Field K] :=
  IsScalarTower.toAlgHom K (MvPolynomial ι K) (Param K ι)
def splitEquiv (K : Type) [Field K] :=
  (renameEquiv K e.symm).trans (sumAlgEquiv K τ ι)
def generic (K : Type) [Field K] : MvPolynomial σ K →ₐ[K] MvPolynomial τ (Param K ι) :=
  (mapAlgHom (coeffMap K ι)).comp (splitEquiv e K).toAlgHom
def seedPoly (K : Type) [Field K] (i : ι) : MvPolynomial σ K := «X» (e (.inr i))
def independent (I : Ideal (MvPolynomial σ K)) : Prop :=
  I.comap (aeval (R:=K) (seedPoly e K)) = ⊥
theorem split_left (K : Type) [Field K] (i : τ) :
    splitEquiv e K («X» (e (.inl i))) = «X» i := by
  simp only [splitEquiv,AlgEquiv.trans_apply,renameEquiv_apply,rename_X,
    Equiv.symm_apply_apply,sumAlgEquiv_X_inl]
theorem split_right (K : Type) [Field K] (i : ι) :
    splitEquiv e K (seedPoly e K i) = C («X» i) := by
  simp only [seedPoly,splitEquiv,AlgEquiv.trans_apply,renameEquiv_apply,rename_X,
    Equiv.symm_apply_apply,sumAlgEquiv_X_inr]
theorem split_coeff (f : MvPolynomial ι K) :
    splitEquiv e K (aeval (R:=K) (seedPoly e K) f) = C f := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C,AlgEquiv.commutes,MvPolynomial.algebraMap_apply,algebraMap_eq]
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add]
  | mul_X p i hp => rw [map_mul,map_mul,hp,aeval_X,split_right,map_mul]
theorem generic_left (K : Type) [Field K] (i : τ) :
    generic e K («X» (e (.inl i))) = «X» i := by
  simp [generic,split_left]
theorem generic_right (K : Type) [Field K] (i : ι) :
    generic e K (seedPoly e K i) = algebraMap (Param K ι) _ (coeffMap K ι («X» i)) := by
  simp [generic,split_right,algebraMap_eq]
theorem generic_injective (K : Type) [Field K] : Function.Injective (generic e K) :=
  (MvPolynomial.map_injective (coeffMap K ι).toRingHom
    (IsFractionRing.injective _ _)).comp (splitEquiv e K).injective
attribute [local instance] MvPolynomial.algebraMvPolynomial
theorem generic_prime (hp : I.IsPrime) (hi : independent e I) :
    (I.map (generic e K)).IsPrime ∧ (I.map (generic e K)).comap (generic e K) = I := by
  let M := (MvPolynomial ι K)⁰.map (C (σ:=τ))
  let f := splitEquiv e K
  let g := algebraMap (MvPolynomial τ (MvPolynomial ι K)) (MvPolynomial τ (Param K ι))
  have hf := I.comap_map_of_bijective f f.bijective
  have hP : (I.map f).IsPrime := Ideal.map_isPrime_of_equiv f
  have hm : Disjoint (M : Set (MvPolynomial τ (MvPolynomial ι K))) ↑(I.map f) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨a,ha,rfl⟩ ha'
    have hx : aeval (R:=K) (seedPoly e K) a ∈ I := by
      rw [← hf,Ideal.mem_comap]
      rw [show f _ = _ from split_coeff e a]
      exact ha'
    have h₀ : a ∈ I.comap (aeval (R:=K) (seedPoly e K)) := hx
    rw [show _ = _ from hi,Ideal.mem_bot] at h₀
    exact (mem_nonZeroDivisors_iff_ne_zero.mp ha) h₀
  have hs := IsLocalization.isPrime_of_isPrime_disjoint M (MvPolynomial τ (Param K ι)) _ hP hm
  have ht := IsLocalization.under_map_of_isPrime_disjoint M (MvPolynomial τ (Param K ι)) hP hm
  change (I.map (g.comp f.toRingEquiv.toRingHom)).IsPrime ∧
    (I.map (g.comp f.toRingEquiv.toRingHom)).comap (g.comp f.toRingEquiv.toRingHom) = I
  rw [← Ideal.map_map,← Ideal.comap_comap]
  refine ⟨hs,?_⟩
  exact (congrArg (fun P => Ideal.comap f P) ht).trans hf
theorem generic_cover (x : MvPolynomial τ (Param K ι)) :
    ∃ a b, generic e K a = x * generic e K b ∧ IsUnit (generic e K b) := by
  let M := (MvPolynomial ι K)⁰.map (C (σ:=τ))
  obtain ⟨⟨a,b⟩,h⟩ := IsLocalization.surj M x
  let f := splitEquiv e K
  let g := algebraMap (MvPolynomial τ (MvPolynomial ι K)) (MvPolynomial τ (Param K ι))
  refine ⟨f.symm a,f.symm b,?_⟩
  change g (f (f.symm a)) = x * g (f (f.symm b)) ∧ IsUnit (g (f (f.symm b)))
  rw [f.apply_symm_apply,f.apply_symm_apply]
  exact ⟨h.symm,IsLocalization.map_units _ b⟩
variable [Infinite K] [Finite σ] [Finite τ] [Fintype ι]
theorem generic_dimension (hp : I.IsPrime) (hi : independent e I) :
    dim I = Fintype.card ι + dim (I.map (generic e K)) := by
  obtain ⟨hj,hc⟩ := generic_prime e hp hi
  have h := project_dimension (fraction_model K ι) (generic_right e K)
    (fun i => ⟨e (.inl i),generic_left e K i⟩) hj (parameter_trdeg K ι)
  rwa [hc] at h
theorem generic_mixed (hp : I.IsPrime) (hi : independent e I) (hl : ProperList l)
    (hd : dim I ≤ Fintype.card ι + l.length) :
    mixed I (directions K (seedPoly e K) ++ l) =
    mixed (I.map (generic e K)) (l.map (liftSystem (Param K ι) (generic e K))) := by
  obtain ⟨hj,hc⟩ := generic_prime e hp hi
  have hx := generic_dimension e hp hi
  have h := project_mixed (fraction_model K ι) (generic_right e K)
    (fun i => ⟨e (.inl i),generic_left e K i⟩) hj hl
    (by rw [hc,List.length_append,directions_length]; exact hd) (by omega)
  rwa [hc] at h
end Atlas71.Multi
end
end

/- AtlasSeed71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset Module Koala73.Geometry MvPolynomial
open scoped Classical
variable {K ι σ τ : Type} [Field K]
variable {I : Ideal (MvPolynomial σ K)}
variable {l : List (Submodule K (MvPolynomial σ K))}
theorem seed_eq (e : (τ ⊕ ι) ≃ σ) (K : Type) [Field K] :
    aeval (R:=K) (seedPoly e K) = rename (fun i => e (.inr i)) := by
  ext i
  rw [aeval_X,rename_X]; rfl
theorem closed_const {F : Type} [CommRing F] [IsDomain F] [Algebra K F] [IsAlgClosed K]
    {x : F} (ha : IsAlgebraic K x) : ∃ a : K, x = algebraMap K F a := by
  have hi := ha.isIntegral
  have hq : (minpoly K x).leadingCoeff = 1 := minpoly.monic hi
  have h := IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible hi)
  have ht := minpoly.aeval K x
  rw [Polynomial.eq_X_add_C_of_degree_eq_one h,hq,Polynomial.C_1,one_mul,Polynomial.aeval_add,
    Polynomial.aeval_X,Polynomial.aeval_C,add_eq_zero_iff_eq_neg] at ht
  exact ⟨_,ht.trans (map_neg _ _).symm⟩
theorem single_independent [IsAlgClosed K] (e : (τ ⊕ Fin 1) ≃ σ) (hp : I.IsPrime)
    (hn : ∀ a : K, seedPoly e K 0 - C a ∉ I) : independent e I := by
  let φ := Ideal.Quotient.mkₐ K I
  have ht : AlgebraicIndependent K (fun i => φ (seedPoly e K i)) := by
    rw [algebraicIndependent_singleton_iff 0]
    intro ha
    obtain ⟨a,he⟩ := closed_const ha
    apply hn a
    rw [← Ideal.Quotient.eq_zero_iff_mem,map_sub,sub_eq_zero]
    exact he
  have he : φ.comp (aeval (R:=K) (seedPoly e K)) =
      aeval (R:=K) (fun i => φ (seedPoly e K i)) := by
    ext i
    rw [AlgHom.comp_apply,aeval_X,aeval_X]
  refine bot_unique (fun f hf => Ideal.mem_bot.mpr (ht ?_))
  rw [map_zero,← he,AlgHom.comp_apply]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hf
theorem seed_unit [Fintype ι] (E : (Fin 3 ⊕ ι) ≃ σ) (K : Type) [Field K] (i : ι) :
    boxSpace E K 0 0 (unitAt i) = varied K («X» (seedSlot E i) : MvPolynomial σ K) := by
  let _ := Fintype.ofEquiv (Fin 3 ⊕ ι) E
  have he : box E 0 0 (unitAt i) = cubeSet (unitAt (seedSlot E i)) := by
    ext a
    constructor
    · rintro ⟨hd,_,ha⟩ j
      obtain ⟨k,rfl⟩ := E.surjective j
      cases k with
      | inl k =>
        change a (xSlot E k) ≤ _
        have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
        rcases this with rfl|rfl|rfl <;> omega
      | inr k => simpa [unitAt,seedSlot] using ha k
    · intro h
      have h₁ : ∀ k, a (xSlot E k) = 0 := fun k => Nat.eq_zero_of_le_zero
        (by simpa [xSlot,seedSlot,unitAt] using h (xSlot E k))
      refine ⟨by simp [h₁],by simp [h₁],fun k => ?_⟩
      simpa [unitAt,seedSlot] using h (seedSlot E k)
  rw [boxSpace,he]
  exact cube_unit K _
theorem directions_single {R : Type} [CommRing R] [Algebra K R] (f : Fin 1 → R) :
    directions K f = [varied K (f 0)] := by
  have h : enumeration (Fin 1) = [0] := by
    unfold enumeration
    rw [show (univ : Finset (Fin 1)) = {0} by decide]
    simp
  rw [directions,h]; rfl
theorem directions_pair {R : Type} [CommRing R] [Algebra K R] (f : Fin 2 → R) :
    (directions K f).Perm [varied K (f 0), varied K (f 1)] := by
  have h : (enumeration (Fin 2)).Perm [0,1] := by
    unfold enumeration
    rw [show (univ : Finset (Fin 2)) = [0,1].toFinset by decide]
    exact List.toFinset_toList (by decide)
  exact h.map (fun i => varied K (f i))
end Atlas71.Multi
end
end

/- AtlasGeo71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry MvPolynomial
open scoped Classical
variable {P : Ideal R} {l : List System}
theorem S_varied : S = varied Ω (MvPolynomial.X 3 : R) := by
  have he : (![1,0] : Fin 2 → ℕ) = unitAt 0 := by funext i; fin_cases i <;> simp [unitAt]
  rw [S,he,seed_unit]; rfl
theorem T_varied : T = varied Ω (MvPolynomial.X 4 : R) := by
  have he : (![0,1] : Fin 2 → ℕ) = unitAt 1 := by funext i; fin_cases i <;> simp [unitAt]
  rw [T,he,seed_unit]; rfl
theorem directions_slots_perm : (directions Ω (seedPoly slots Ω)).Perm [S,T] := by
  rw [S_varied,T_varied]
  exact directions_pair (K:=Ω) (seedPoly slots Ω)
theorem directions_slotsS : directions Ω (seedPoly slotsS Ω) = [S] := by
  rw [directions_single,S_varied]
  rfl
theorem directions_slotsT : directions Ω (seedPoly slotsT Ω) = [T] := by
  rw [directions_single,T_varied]
  rfl
theorem independent_slots (hi : seedIdeal P = ⊥) : independent slots P := by
  rw [independent,seed_eq]
  exact hi
theorem independent_slotsS (hp : P.IsPrime) (hi : Nonconstant P 3) : independent slotsS P :=
  single_independent slotsS hp hi
theorem independent_slotsT (hp : P.IsPrime) (hi : Nonconstant P 4) : independent slotsT P :=
  single_independent slotsT hp hi
theorem mixed_slots (hp : P.IsPrime) (hi : seedIdeal P = ⊥) (hl : ProperList l)
    (hd : dim P ≤ 2 + l.length) :
    mixed P (S :: T :: l) = mixed (P.map (generic slots Ω))
      (l.map (liftSystem (Generic 2) (generic slots Ω))) := by
  have hx : dim P ≤ Fintype.card (Fin 2) + l.length := by simpa using hd
  rw [← generic_mixed slots hp (independent_slots hi) hl hx]
  apply mixed_perm ((hl.cons (box_good slots _ _ _ _)).cons (box_good slots _ _ _ _))
    (by simp; omega)
  exact directions_slots_perm.symm.append_right _
theorem mixed_slotsS (hp : P.IsPrime) (hi : Nonconstant P 3) (hl : ProperList l)
    (hd : dim P ≤ 1 + l.length) :
    mixed P (S :: l) = mixed (P.map (generic slotsS Ω))
      (l.map (liftSystem (Generic 1) (generic slotsS Ω))) := by
  have hx : dim P ≤ Fintype.card (Fin 1) + l.length := by simpa using hd
  have he := generic_mixed slotsS hp (independent_slotsS hp hi) hl hx
  rw [directions_slotsS] at he
  exact he
theorem mixed_slotsT (hp : P.IsPrime) (hi : Nonconstant P 4) (hl : ProperList l)
    (hd : dim P ≤ 1 + l.length) :
    mixed P (T :: l) = mixed (P.map (generic slotsT Ω))
      (l.map (liftSystem (Generic 1) (generic slotsT Ω))) := by
  have hx : dim P ≤ Fintype.card (Fin 1) + l.length := by simpa using hd
  have he := generic_mixed slotsT hp (independent_slotsT hp hi) hl hx
  rw [directions_slotsT] at he
  exact he
end Iris71.Geo
end
end
end UnitSky009

section UnitSky014
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisDegreeZero -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Height
open Module Atlas71.Multi Koala73.Geometry MvPolynomial
variable {k σ τ ι : Type} [Field k] [Finite σ] [Finite τ] [Fintype ι]
variable {I : Ideal (MvPolynomial σ k)}
theorem zero_maximal (hp : I.IsPrime) (hd : dim I = 0) : I.IsMaximal := by
  let S := MvPolynomial σ k ⧸ I
  let : Module.Finite k S := moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero hd
  let := Algebra.IsIntegral.of_finite k S
  have hs := (Algebra.IsIntegral.isField_iff_isField (R:=k) (S:=S)
    (algebraMap k S).injective).mp (Field.toIsField k)
  exact (Ideal.Quotient.maximal_ideal_iff_isField_quotient I).mpr hs
variable [Infinite k]
theorem zero_rank (hd : dim I = 0) : mixed I [] = finrank k (MvPolynomial σ k ⧸ I) := by
  let := moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero hd
  have h := ordinary_deg I
  rw [affineDegree_eq_finrank,deg,hd] at h
  exact h
theorem zero_positive (hp : I.IsPrime) (hd : dim I = 0) : 1 ≤ mixed I [] := by
  let := moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero hd
  rw [zero_rank hd]
  exact_mod_cast (finrank_pos (R:=k) (M:=MvPolynomial σ k ⧸ I))
variable (e : (τ ⊕ ι) ≃ σ)
theorem generic_zero (hp : I.IsPrime) (hi : independent e I) (hd : dim I = Fintype.card ι) :
    dim (I.map (generic e k)) = 0 := by
  have := generic_dimension e hp hi
  omega
theorem generic_rank (hp : I.IsPrime) (hi : independent e I) (hd : dim I = Fintype.card ι) :
    mixed I (directions k (seedPoly e k)) =
      finrank (Param k ι) (MvPolynomial τ (Param k ι) ⧸ I.map (generic e k)) := by
  let : Infinite (Param k ι) := Infinite.of_injective _ (algebraMap k (Param k ι)).injective
  have h := generic_mixed e (l:=[]) hp hi (by simp [ProperList]) (by simp [hd])
  rw [List.append_nil,List.map_nil,zero_rank (generic_zero e hp hi hd)] at h
  exact h
theorem via_fibre {Q : Prop} (hp : I.IsPrime) (hi : independent e I) (hd : dim I = Fintype.card ι)
    (h : ∀ (E : Type) [Field E] [Algebra k E] [Algebra (Param k ι) E]
      [IsScalarTower k (Param k ι) E] [Module.Finite (Param k ι) E]
      (f : MvPolynomial σ k →ₐ[k] E) (g : MvPolynomial τ (Param k ι) →ₐ[Param k ι] E),
        (∀ x, x ∈ I ↔ f x = 0) → (∀ x, g (generic e k x) = f x) →
        Function.Surjective g →
        mixed I (directions k (seedPoly e k)) = finrank (Param k ι) E → Q) : Q := by
  let D := Param k ι
  let J := I.map (generic e k)
  let E := MvPolynomial τ D ⧸ J
  obtain ⟨hj,hc⟩ := generic_prime e hp hi
  have h₀ := generic_zero e hp hi hd
  let : J.IsMaximal := zero_maximal hj h₀
  let : Field E := Ideal.Quotient.field J
  let : Module.Finite D E := moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero h₀
  let g : MvPolynomial τ D →ₐ[D] E := Ideal.Quotient.mkₐ D J
  let f := (g.restrictScalars k).comp (generic e k)
  apply h E f g _ (fun _ => rfl) (Ideal.Quotient.mk_surjective)
    (generic_rank e hp hi hd)
  intro x
  have hmem : x ∈ I ↔ generic e k x ∈ J := by
    exact Iff.of_eq (congrArg (fun P : Ideal _ => x ∈ P) hc.symm)
  exact hmem.trans Ideal.Quotient.eq_zero_iff_mem.symm
variable {E : Type} [Field E] [Algebra k E] [Algebra (Param k ι) E]
variable {f : MvPolynomial σ k →ₐ[k] E} {g : MvPolynomial τ (Param k ι) →ₐ[Param k ι] E}
omit [Infinite k] [Finite σ] [Finite τ] [Fintype ι] in
theorem generic_kernel (hf : ∀ x, x ∈ I ↔ f x = 0) (hc : ∀ x, g (generic e k x) = f x) :
    I.map (generic e k) = RingHom.ker g := by
  apply le_antisymm
  · apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    exact (hc x).trans ((hf x).mp hx)
  · intro x hx
    obtain ⟨a,b,ha,hb⟩ := generic_cover e x
    have hh : a ∈ I := by
      rw [hf,← hc,ha,map_mul,show g x = 0 from hx,zero_mul]
    apply (Ideal.unit_mul_mem_iff_mem _ hb).mp
    rw [mul_comm,← ha]
    exact Ideal.mem_map_of_mem _ hh
theorem generic_range (hp : I.IsPrime) (hi : independent e I) (hd : dim I ≤ Fintype.card ι)
    (hf : ∀ x, x ∈ I ↔ f x = 0) (hc : ∀ x, g (generic e k x) = f x) :
    mixed I (directions k (seedPoly e k)) = finrank (Param k ι) g.range := by
  have h := generic_dimension e hp hi
  rw [generic_rank e hp hi (by omega),generic_kernel e hf hc,
    (Ideal.quotientKerEquivRange g).toLinearEquiv.finrank_eq]
end Iris71.Height
end
end

/- IrisGeoFibre -/
section
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Atlas71.Multi Koala73.Geometry Iris71.Height
open MvPolynomial (aeval)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {J : Ideal R} {E : Type} [Field E] [Algebra Ω E]
variable {f : R →ₐ[Ω] E}
theorem coordinate_trans (hf : ∀ x, x ∈ J ↔ f x = 0) {i : Fin 5} (h : Nonconstant J i) :
    Transcendental Ω (f (MvPolynomial.X i)) := by
  intro ha
  obtain ⟨c,hc⟩ := closed_const ha
  apply h c
  rw [hf,map_sub,sub_eq_zero]
  exact hc.trans (f.commutes _).symm
variable [Algebra (Generic 1) E] [IsScalarTower Ω (Generic 1) E]
structure Fibre (J : Ideal R) (f : R →ₐ[Ω] E) : Prop where
  vanish : ∀ x, x ∈ J ↔ f x = 0
  seed : f (MvPolynomial.X 3) =
    algebraMap (Generic 1) E (coeffMap Ω (Fin 1) (MvPolynomial.X 0))
  full : Function.Surjective (aeval (R:=Generic 1)
    ![f (MvPolynomial.X 0),f (MvPolynomial.X 1),f (MvPolynomial.X 2),f (MvPolynomial.X 4)])
  degree : lineN J = finrank (Generic 1) E
theorem via_line {Q : Prop} (hp : J.IsPrime) (hd : dim J = 1) (hs : Nonconstant J 3)
    (h : ∀ (E : Type) [Field E] [Algebra Ω E] [Algebra (Generic 1) E]
      [IsScalarTower Ω (Generic 1) E] [Module.Finite (Generic 1) E]
      (f : R →ₐ[Ω] E), Fibre J f → Q) : Q := by
  apply via_fibre slotsS hp (independent_slotsS hp hs) (by simpa using hd)
  intro E _ _ _ _ _ f g hf hc hg hn
  apply h E f
  rw [directions_slotsS] at hn
  refine ⟨hf,?_,?_,hn⟩
  · have ht := hc (seedPoly slotsS Ω 0)
    rw [generic_right,g.commutes] at ht
    exact ht.symm
  · have hv (i : Fin 4) := hc (MvPolynomial.X (slotsS (.inl i)))
    have hh : aeval (R:=Generic 1) ![f (MvPolynomial.X 0),f (MvPolynomial.X 1),
        f (MvPolynomial.X 2),f (MvPolynomial.X 4)] = g := by
      ext i
      rw [MvPolynomial.aeval_X]
      have he := hv i
      rw [generic_left] at he
      rw [he]
      fin_cases i <;> rfl
    rw [hh]
    exact hg
section Surface
variable [Algebra (Generic 2) E] [IsScalarTower Ω (Generic 2) E]
structure Fibre2 (J : Ideal R) (f : R →ₐ[Ω] E) : Prop where
  vanish : ∀ x, x ∈ J ↔ f x = 0
  seed : ∀ i, f (seedPoly slots Ω i) =
    algebraMap (Generic 2) E (coeffMap Ω (Fin 2) (MvPolynomial.X i))
  full : Function.Surjective (aeval (R:=Generic 2)
    ![f (MvPolynomial.X 0),f (MvPolynomial.X 1),f (MvPolynomial.X 2)])
  degree : surfaceN J = finrank (Generic 2) E
theorem via_surface {Q : Prop} (hp : J.IsPrime) (hd : dim J = 2) (hs : seedIdeal J = ⊥)
    (h : ∀ (E : Type) [Field E] [Algebra Ω E] [Algebra (Generic 2) E]
      [IsScalarTower Ω (Generic 2) E] [Module.Finite (Generic 2) E]
      (f : R →ₐ[Ω] E), Fibre2 J f → Q) : Q := by
  apply via_fibre slots hp (independent_slots hs) (by simpa using hd)
  intro E _ _ _ _ _ f g hf hc hg hn
  apply h E f
  have hl : ProperList [S,T] := by
    intro A h
    simp at h
    rcases h with rfl|rfl <;> exact box_good ..
  rw [← mixed_perm hl (I:=J) (by simp [hd]) directions_slots_perm.symm] at hn
  refine ⟨hf,?_,?_,hn⟩
  · intro i
    have ht := hc (seedPoly slots Ω i)
    rw [generic_right,g.commutes] at ht
    exact ht.symm
  · have hv (i : Fin 3) := hc (MvPolynomial.X (slots (.inl i)))
    have hh : aeval (R:=Generic 2) ![f (MvPolynomial.X 0),f (MvPolynomial.X 1),
        f (MvPolynomial.X 2)] = g := by
      ext i
      rw [MvPolynomial.aeval_X]
      have he := hv i
      rw [generic_left] at he
      rw [he]
      fin_cases i <;> rfl
    rw [hh]
    exact hg
end Surface
end Iris71.Geo
end
end

/- IrisDescentTensor -/
section
set_option maxHeartbeats 1250000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Descent
open Module Submodule TensorProduct
open scoped TensorProduct
variable {k Ω L F ι : Type*} [Field k] [Field Ω] [Field L] [Field F]
variable [Algebra k Ω] [Algebra k L] [Algebra Ω L] [IsScalarTower k Ω L]
variable [Algebra k F] [Fintype ι]
theorem agree [Normal k Ω] (j : L →ₐ[k] F) (i : Ω →ₐ[k] F) (x : Ω) :
    ∃ y : Ω, j (algebraMap Ω L y) = i x := by
  let a := j.comp (IsScalarTower.toAlgHom k Ω L)
  letI : Algebra Ω F := a.toAlgebra
  letI : IsScalarTower k Ω F := IsScalarTower.of_algebraMap_eq fun x => (a.commutes x).symm
  exact ⟨i.restrictNormal Ω x,i.restrictNormal_commutes Ω x⟩
theorem independent [Normal k Ω] (j : L →ₐ[k] F) (i : Ω →ₐ[k] F)
    {b : ι → L} (hb : LinearIndependent Ω b) (c : ι → Ω)
    (h : ∑ t, i (c t)*j (b t) = 0) : ∀ t, c t = 0 := by
  choose d hd using fun t => agree j i (c t)
  have dz : ∑ t, d t • b t = 0 := by
    apply j.injective
    change j (∑ t, d t • b t) = j 0
    simp only [map_sum,Algebra.smul_def,map_mul,hd,map_zero,h]
  have de := Fintype.linearIndependent_iff.mp hb d dz
  intro t
  apply i.injective
  change i (c t) = i 0
  rw [← hd,de,map_zero,map_zero,map_zero]
def descend (k Ω L : Type*) [Field k] [Field Ω] [Field L] [Algebra k Ω]
    [Algebra k L] [Algebra Ω L] [IsScalarTower k Ω L] :
    (Ω ⊗[k] L) →ₐ[Ω] L :=
  Algebra.TensorProduct.lift (Algebra.ofId Ω L) (AlgHom.id k L) (fun _ _ => Commute.all _ _)
@[simp] theorem descend_tmul (c : Ω) (x : L) :
    descend k Ω L (c ⊗ₜ[k] x) = c • x := (Algebra.smul_def _ _).symm
theorem unit_sum [Normal k Ω] {b : ι → L} (hb : LinearIndependent Ω b)
    {c : ι → Ω} (hc : ¬∀ t, c t = 0) :
    IsUnit (∑ t, c t ⊗ₜ[k] b t : Ω ⊗[k] L) := by
  by_contra hn
  obtain ⟨M,hM,hx⟩ := exists_max_ideal_of_mem_nonunits hn
  letI := Ideal.Quotient.field M
  let q := Ideal.Quotient.mkₐ k M
  let i := q.comp (Algebra.TensorProduct.includeLeft : Ω →ₐ[k] Ω ⊗[k] L)
  let j := q.comp (Algebra.TensorProduct.includeRight : L →ₐ[k] Ω ⊗[k] L)
  apply hc
  apply independent j i hb
  have h₀ : q (∑ t, c t ⊗ₜ[k] b t) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
  rw [map_sum] at h₀
  simp only [i,j,AlgHom.comp_apply,← map_mul,Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.includeRight_apply,Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
  exact h₀
end Iris71.Descent
end
end

/- IrisDescentRank -/
section
set_option maxHeartbeats 1250000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Descent
open Module Submodule TensorProduct
open scoped TensorProduct
variable {k Ω L ι : Type*} [Field k] [Field Ω] [Field L]
variable [Algebra k Ω] [Algebra k L] [Algebra Ω L] [IsScalarTower k Ω L]
variable [Fintype ι]
theorem finrank_extension (Ω : Type*) [Field Ω] [Algebra k Ω]
    {U : Submodule k L} (hf : U.FG) :
    finrank Ω (U.baseChange Ω) ≤ finrank k U := by
  letI : Module.Finite k U := Module.Finite.iff_fg.mpr hf
  have h := LinearMap.finrank_le_finrank_of_surjective (U.toBaseChange_surjective Ω)
  rwa [Module.finrank_baseChange] at h
theorem product_tmul {U V : Submodule k L} {g : Ω ⊗[k] L}
    (hg : g ∈ U.baseChange Ω) (c : Ω) {b : L} (hb : b ∈ V) :
    g * (c ⊗ₜ[k] b) ∈ (U*V).baseChange Ω := by
  let f := LinearMap.mulRight Ω (c ⊗ₜ[k] b)
  have h : U.baseChange Ω ≤ ((U*V).baseChange Ω).comap f := by
    rw [baseChange_le_iff_le_comap]
    intro x hx
    change (1 ⊗ₜ[k] x) * (c ⊗ₜ[k] b) ∈ (U*V).baseChange Ω
    rw [Algebra.TensorProduct.tmul_mul_tmul]
    exact tmul_mem_baseChange_of_mem _ (mul_mem_mul hx hb)
  exact h hg
def paired (g : Ω ⊗[k] L) (b : ι → L) :
    ((ι → Ω) × (ι → Ω)) →ₗ[Ω] (Ω ⊗[k] L) where
  toFun w := (∑ i, w.1 i ⊗ₜ[k] b i) + g * (∑ i, w.2 i ⊗ₜ[k] b i)
  map_add' x y := by
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,add_tmul,Finset.sum_add_distrib,mul_add]
    exact add_add_add_comm _ _ _ _
  map_smul' c x := by
    simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,← smul_tmul',← Finset.smul_sum,
      mul_smul_comm,RingHom.id_apply,smul_add]
theorem paired_injective [Normal k Ω] {b : ι → L} (hb : LinearIndependent Ω b)
    {g : Ω ⊗[k] L} (hg : g ≠ 0) (h0 : descend k Ω L g = 0) :
    Function.Injective (paired g b) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  rintro ⟨a,c⟩ (h : (∑ i, a i ⊗ₜ[k] b i) + g * (∑ i, c i ⊗ₜ[k] b i) = 0)
  have h' := congrArg (descend k Ω L) h
  simp only [map_add,map_sum,map_mul,h0,zero_mul,add_zero,map_zero,descend_tmul] at h'
  have ha : a = 0 := funext <| Fintype.linearIndependent_iff.mp hb a h'
  subst a
  simp only [Pi.zero_apply,zero_tmul,Finset.sum_const_zero,zero_add] at h
  have hc : ∀ i, c i = 0 := by
    by_contra hn
    obtain ⟨v,hv⟩ := unit_sum (k:=k) hb hn
    apply hg
    rw [← hv] at h
    have := congrArg (fun x => x * (↑v⁻¹ : Ω ⊗[k] L)) h
    simpa [mul_assoc] using this
  exact Prod.ext rfl (funext hc)
theorem doubled [Normal k Ω] {U V : Submodule k L} (h1 : 1 ∈ U) (hf : U.FG) (ht : V.FG)
    {g : Ω ⊗[k] L} (hg : g ≠ 0) (hu : g ∈ U.baseChange Ω) (h0 : descend k Ω L g = 0)
    {b : ι → L} (hb : LinearIndependent Ω b) (hv : ∀ i, b i ∈ V) :
    2 * Fintype.card ι ≤ finrank k (U*V : Submodule k L) := by
  letI : Module.Finite k (U*V : Submodule k L) := Module.Finite.iff_fg.mpr (hf.mul ht)
  letI : Module.Finite Ω ((U*V).baseChange Ω) :=
    Module.Finite.of_surjective _ ((U*V).toBaseChange_surjective Ω)
  have hmem : ∀ w, paired g b w ∈ (U*V).baseChange Ω := by
    rintro ⟨a,c⟩
    apply add_mem
    · apply sum_mem
      intro i _
      exact tmul_mem_baseChange_of_mem _ (by simpa using mul_mem_mul h1 (hv i))
    · rw [Finset.mul_sum]
      exact sum_mem fun i _ => product_tmul hu _ (hv i)
  let f := (paired g b).codRestrict ((U*V).baseChange Ω) hmem
  have hin : Function.Injective f := fun _ _ h =>
    paired_injective hb hg h0 (congrArg Subtype.val h)
  have h := LinearMap.finrank_le_finrank_of_injective hin
  rw [Module.finrank_prod,Module.finrank_pi,← two_mul] at h
  exact h.trans (finrank_extension Ω (hf.mul ht))
end Iris71.Descent
end
end

/- IrisDescentSegments -/
section
set_option maxHeartbeats 1250000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Descent
open Module Submodule
open scoped Pointwise
variable {k L : Type*} [Field k] [Field L] [Algebra k L]
variable {s : L} {m n : ℕ} {V : Submodule k L}
def seg (k : Type*) [Field k] [Algebra k L] (s : L) (m : ℕ) : Submodule k L :=
  span k (Set.range fun i : Fin m => s^i.val)
theorem seg_fg (k : Type*) [Field k] [Algebra k L] (s : L) (m : ℕ) : (seg k s m).FG :=
  fg_span (Set.finite_range _)
theorem seg_mem (k : Type*) [Field k] [Algebra k L] (s : L) {i m : ℕ} (h : i < m) :
    s^i ∈ seg k s m := subset_span ⟨⟨i,h⟩,rfl⟩
theorem seg_one (k : Type*) [Field k] [Algebra k L] (s : L) (hm : 0 < m) :
    (1 : L) ∈ seg k s m := by simpa using seg_mem k s hm
theorem seg_monotone (h : m ≤ n) : seg k s m ≤ seg k s n :=
  span_le.mpr fun _ ⟨i,hi⟩ => hi ▸ seg_mem k s (i.isLt.trans_le h)
theorem seg_mul (s : L) (m n : ℕ) : seg k s m * seg k s n ≤ seg k s (m+n) := by
  unfold seg
  rw [span_mul_span,span_le]
  rintro _ ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
  change s^i.val * s^j.val ∈ seg k s (m+n)
  rw [← pow_add]
  exact seg_mem k s (Nat.add_lt_add i.isLt j.isLt)
theorem seg_split (s : L) (m n : ℕ) : seg k s (m+n) ≤
    seg k s m ⊔ (span k {s^m}) * seg k s n := by
  apply span_le.mpr
  rintro _ ⟨i,rfl⟩
  by_cases hi : i.val < m
  · exact mem_sup_left (seg_mem k s hi)
  apply mem_sup_right
  apply mem_span_singleton_mul.mpr
  refine ⟨s^(i.val-m),seg_mem k s (by omega),?_⟩
  rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_not_gt hi)]
theorem single_rank (a : L) (hf : V.FG) :
    finrank k ↥(span k {a} * V) ≤ finrank k V := by
  letI := Module.Finite.iff_fg.mpr hf
  have he : span k {a} * V = V.map (LinearMap.mulLeft k a) := by
    ext
    exact mem_span_singleton_mul
  rw [he]
  apply Submodule.finrank_map_le
theorem block_rank (s : L) (m q : ℕ) (hf : V.FG) :
    finrank k ↥(V*seg k s (q*m)) ≤ q * finrank k ↥(V*seg k s m) := by
  induction q with
  | zero =>
    have he : seg k s 0 = ⊥ := eq_bot_iff.mpr <| span_le.mpr fun _ ⟨i,_⟩ => Fin.elim0 i
    rw [Nat.zero_mul,he,Submodule.mul_bot]
    simp
  | succ q ih =>
    let A := V*seg k s (q*m)
    let B := V*seg k s m
    let D := span k {s^(q*m)} * B
    have hA : A.FG := hf.mul (seg_fg _ _ _)
    have hB : B.FG := hf.mul (seg_fg _ _ _)
    have hD : D.FG := (fg_span_singleton _).mul hB
    letI := Module.Finite.iff_fg.mpr hA
    letI := Module.Finite.iff_fg.mpr hD
    have hs : V*seg k s (q*m+m) ≤ A ⊔ D := by
      have h : V*seg k s (q*m+m) ≤ V*(seg k s (q*m) ⊔ span k {s^(q*m)}*seg k s m) :=
        mul_le.mpr fun _ hx _ hy => mul_mem_mul hx (seg_split s (q*m) m hy)
      rw [Submodule.mul_sup,mul_left_comm V (span k {s^(q*m)})] at h
      exact h
    rw [Nat.succ_mul,Nat.succ_mul]
    apply (finrank_mono hs).trans
    apply (Nat.le_add_right _ (finrank k ↥(A ⊓ D))).trans
    rw [finrank_sup_add_finrank_inf_eq]
    exact Nat.add_le_add ih (single_rank _ hB)
end Iris71.Descent
end
end

/- IrisDescentSmall -/
section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Descent
open Module Submodule TensorProduct
open scoped TensorProduct
variable {k Ω L : Type*} [Field k] [Field Ω] [Field L]
variable [Algebra k Ω] [Algebra k L] [Algebra Ω L] [IsScalarTower k Ω L]
variable {s : L} {m n : ℕ} {B : Submodule k L}
def Free (Ω : Type*) [Field Ω] [Algebra Ω L] (s : L) (B : Submodule k L) (n : ℕ) : Prop :=
  ∀ q : ℕ, ∃ b : (Fin n × Fin q) → L, LinearIndependent Ω b ∧ ∀ i, b i ∈ B*seg k s q
theorem rank_gap {a t : ℕ} (h : a < 2 * (m*n)) :
    ∃ q : ℕ, (t+q)*a < 2 * (n*(q*m)) := by
  let q := t*a + 1
  refine ⟨q,?_⟩
  rw [Nat.add_mul]
  have h1 := Nat.mul_le_mul_left q (Nat.succ_le_of_lt h)
  rw [Nat.mul_succ] at h1
  have h2 : q * (2*(m*n)) = 2*(n*(q*m)) := by ring
  rw [h2] at h1
  have ht : t*a < q := Nat.lt_succ_self _
  omega
theorem enlarge (hm : 0 < m) (t q : ℕ) :
    (B^2*seg k s t)*(B*seg k s (q*m)) ≤ B^3*seg k s ((t+q)*m) := by
  rw [mul_mul_mul_comm,← pow_succ,Nat.add_mul]
  apply mul_le.mpr
  intro x hx y hy
  have hm' : t ≤ t*m := by simpa using Nat.mul_le_mul_left t hm
  exact mul_mem_mul hx (seg_monotone (Nat.add_le_add_right hm' _) (seg_mul s _ _ hy))
theorem small [Normal k Ω] (hs : Free Ω s B n) (h1 : 1 ∈ B) (hf : B.FG)
    (hm : 0 < m) (hr : finrank k ↥(B^3 * seg k s m) < 2 * (m*n)) {t : ℕ} (ht : 0 < t)
    {g : Ω ⊗[k] L} (hu : g ∈ (B^2*seg k s t).baseChange Ω) (h0 : descend k Ω L g = 0) :
    g = 0 := by
  by_contra hg
  obtain ⟨q,hq⟩ := rank_gap (t:=t) hr
  obtain ⟨b,hb,hv⟩ := hs (q*m)
  have hU : 1 ∈ B^2*seg k s t := by
    simpa using mul_mem_mul (show (1:L) ∈ B^2 by simpa using pow_mem_pow B h1 2) (seg_one k s ht)
  have hd := doubled hU ((hf.pow 2).mul (seg_fg _ _ _)) (hf.mul (seg_fg _ _ _)) hg hu h0 hb hv
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hd
  letI := Module.Finite.iff_fg.mpr ((hf.pow 3).mul (seg_fg k s ((t+q)*m)))
  exact hq.not_ge (hd.trans ((finrank_mono (enlarge hm t q)).trans
    (block_rank s m (t+q) (hf.pow 3))))
end Iris71.Descent
end
end

/- IrisDescentFree -/
section
set_option maxHeartbeats 1250000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Descent
open Module Submodule Polynomial
variable {k Ω D L : Type*} [Field k] [Field Ω] [Field D] [Field L]
variable [Algebra k L] [Algebra Ω D] [Algebra Ω L] [Algebra D L] [IsScalarTower Ω D L]
variable {n : ℕ} {B : Submodule k L} {x : D}
theorem powers (hx : Transcendental Ω x) (q : ℕ) :
    LinearIndependent Ω (fun i : Fin q => x^i.val) := by
  have h := (basisMonomials Ω).linearIndependent.map' (aeval x).toLinearMap
    (LinearMap.ker_eq_bot.mpr (transcendental_iff_injective.mp hx))
  have hc := h.comp (fun i : Fin q => i.val) Fin.val_injective
  simpa only [coe_basisMonomials,Function.comp_def,AlgHom.toLinearMap_apply,aeval_monomial,
    map_one,one_mul] using hc
theorem free_basis (hx : Transcendental Ω x) {b : Fin n → L} (hb : LinearIndependent D b)
    (hB : ∀ i, b i ∈ B) : Free Ω (algebraMap D L x) B n := by
  intro q
  refine ⟨fun p => x^p.2.val • b p.1,?_,?_⟩
  · apply Fintype.linearIndependent_iff.mpr
    intro c hc p
    rw [Fintype.sum_prod_type] at hc
    let d (i : Fin n) := ∑ j : Fin q, c (i,j) • x^j.val
    have hd : ∑ i, d i • b i = 0 := by
      simpa only [d,Finset.sum_smul,smul_assoc] using hc
    have hd' := Fintype.linearIndependent_iff.mp hb d hd p.1
    exact Fintype.linearIndependent_iff.mp (powers hx q) (fun j => c (p.1,j)) hd' p.2
  · intro p
    simp only [Algebra.smul_def,map_pow]
    exact mul_mem_mul_rev (hB p.1) (seg_mem k _ p.2.isLt)
end Iris71.Descent
end
end

/- IrisDescentDirect -/
section
set_option maxHeartbeats 1250000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Descent
open Module Submodule TensorProduct
open scoped TensorProduct
variable {k Ω L : Type*} [Field k] [Field Ω] [Field L]
variable [Algebra k Ω] [Algebra k L] [Algebra Ω L] [IsScalarTower k Ω L]
variable {U V : Submodule k L} {W : Submodule Ω L}
def Direct (Ω : Type*) [Field Ω] [Algebra k Ω] [Algebra Ω L] [IsScalarTower k Ω L]
    (U : Submodule k L) : Prop :=
  ∀ g ∈ U.baseChange Ω, descend k Ω L g = 0 → g = 0
theorem Direct.mono (h : Direct Ω U) (hle : V ≤ U) : Direct Ω V := by
  intro g hg
  apply h g
  have hin : V.baseChange Ω ≤ U.baseChange Ω := by
    apply baseChange_le_iff_le_comap.mpr
    intro x hx
    exact tmul_mem_baseChange_of_mem 1 (hle hx)
  exact hin hg
theorem Direct.scale {a : L} (h : Direct Ω U) (ha : a ≠ 0)
    (hle : ∀ x ∈ V, a*x ∈ U) : Direct Ω V := by
  let f := LinearMap.mulLeft Ω ((1 : Ω) ⊗ₜ[k] a)
  have hin : V.baseChange Ω ≤ (U.baseChange Ω).comap f := by
    rw [baseChange_le_iff_le_comap]
    intro x hx
    change ((1 : Ω) ⊗ₜ[k] a)*((1 : Ω) ⊗ₜ[k] x) ∈ U.baseChange Ω
    rw [Algebra.TensorProduct.tmul_mul_tmul]
    exact tmul_mem_baseChange_of_mem _ (hle x hx)
  intro g hg hz
  have hz' : descend k Ω L (f g) = 0 := by
    change descend k Ω L (((1 : Ω) ⊗ₜ[k] a)*g) = 0
    rw [map_mul,hz,mul_zero]
  have he := congrArg (fun u => ((1 : Ω) ⊗ₜ[k] a⁻¹) * u) (h _ (hin hg) hz')
  change ((1 : Ω) ⊗ₜ[k] a⁻¹)*(((1 : Ω) ⊗ₜ[k] a)*g) = _ at he
  simpa only [← mul_assoc,Algebra.TensorProduct.tmul_mul_tmul,inv_mul_cancel₀ ha,
    one_mul,← Algebra.TensorProduct.one_def,mul_zero] using he
theorem Direct.linear {ι : Type*} {b : ι → L} (h : Direct Ω U) (hb : LinearIndependent k b)
    (hv : ∀ i, b i ∈ U) : LinearIndependent Ω b := by
  have h1 := Module.Flat.linearIndependent_one_tmul (S:=Ω) hb
  have h2 : span Ω (Set.range (fun i => (1 : Ω) ⊗ₜ[k] b i)) ≤ U.baseChange Ω :=
    span_le.mpr fun _ ⟨i,hi⟩ => hi ▸ tmul_mem_baseChange_of_mem 1 (hv i)
  have h3 : Disjoint (span Ω (Set.range (fun i => (1 : Ω) ⊗ₜ[k] b i)))
      (LinearMap.ker (descend k Ω L).toLinearMap) := by
    rw [disjoint_iff]
    exact eq_bot_iff.mpr fun g hg => h g (h2 hg.1) hg.2
  simpa only [Function.comp_def,AlgHom.toLinearMap_apply,descend_tmul,one_smul]
    using h1.map h3
theorem Direct.rank (h : Direct Ω U) (hu : U.FG) (hw : W.FG) (hle : ∀ x ∈ U, x ∈ W) :
    finrank k U ≤ finrank Ω W := by
  letI := Module.Finite.iff_fg.mpr hu
  letI := Module.Finite.iff_fg.mpr hw
  let b := Module.finBasis k U
  have hb := b.linearIndependent.map' U.subtype (LinearMap.ker_eq_bot.mpr U.injective_subtype)
  have h1 := h.linear hb (fun i => (b i).2)
  have h2 : span Ω (Set.range (U.subtype ∘ b)) ≤ W :=
    span_le.mpr fun _ ⟨i,hi⟩ => hi ▸ hle _ (b i).2
  simpa only [finrank_span_eq_card h1,Fintype.card_fin] using finrank_mono h2
end Iris71.Descent
end
end

/- IrisDescentDenom -/
section
set_option maxHeartbeats 1250000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Descent
open Module Submodule
variable {k D L : Type*} [Field k] [Field D] [Field L] [Algebra k L] [Algebra D L]
variable {s a b x y : L} {m n : ℕ} {U V : Submodule k L}
def Fractions (k D : Type*) [Field k] [Field D] [Algebra k L] [Algebra D L] (s : L) : Prop :=
  ∀ z : D, ∃ a : L, ∃ m : ℕ, a ≠ 0 ∧ 0 < m ∧ a ∈ seg k s m ∧
    a * algebraMap D L z ∈ seg k s m
theorem seg_scale (ha : a ∈ seg k s m) (hx : x ∈ U*seg k s n) :
    a*x ∈ U*seg k s (m+n) := by
  have h : seg k s m * (U*seg k s n) ≤ U*seg k s (m+n) := by
    rw [mul_left_comm]
    exact mul_le.mpr fun _ hu _ hs => mul_mem_mul hu (seg_mul s m n hs)
  exact h (mul_mem_mul ha hx)
def Admits (s : L) (U : Submodule k L) (x : L) : Prop :=
  ∃ a : L, ∃ m : ℕ, a ≠ 0 ∧ 0 < m ∧ a ∈ seg k s m ∧ a*x ∈ U*seg k s m
theorem Admits.mem (s : L) (hx : x ∈ U) : Admits s U x :=
  ⟨1,1,one_ne_zero,by decide,seg_one k s (by decide),
    by simpa using mul_mem_mul hx (seg_one k s (by decide : 0 < 1))⟩
theorem Admits.add (hx : Admits s U x) (hy : Admits s U y) : Admits s U (x+y) := by
  obtain ⟨a,m,ha,hm,hma,hx⟩ := hx
  obtain ⟨b,n,hb,hn,hnb,hy⟩ := hy
  refine ⟨a*b,m+n,mul_ne_zero ha hb,Nat.add_pos_left hm _,seg_mul s m n (mul_mem_mul hma hnb),?_⟩
  rw [mul_add,mul_assoc,mul_assoc,mul_left_comm a b x]
  apply add_mem
  · rw [Nat.add_comm]
    exact seg_scale hnb hx
  · exact seg_scale hma hy
theorem Admits.smul (hf : Fractions k D s) (z : D) (hx : Admits s U x) :
    Admits s U (z • x) := by
  obtain ⟨a,m,ha,hm,hma,ha'⟩ := hf z
  obtain ⟨b,n,hb,hn,hnb,hx⟩ := hx
  refine ⟨a*b,m+n,mul_ne_zero ha hb,Nat.add_pos_left hm _,seg_mul s m n (mul_mem_mul hma hnb),?_⟩
  rw [Algebra.smul_def,mul_mul_mul_comm]
  exact seg_scale ha' hx
theorem admits_span (hf : Fractions k D s) (hx : x ∈ span D (U : Set L)) : Admits s U x := by
  induction hx using Submodule.span_induction with
  | mem _ h => exact Admits.mem s h
  | zero => exact Admits.mem s (zero_mem _)
  | add _ _ _ _ h h' => exact h.add h'
  | smul z _ _ h => exact Admits.smul hf z h
theorem clear (hV : V.FG) (hx : ∀ x ∈ V, Admits s U x) :
    ∃ a : L, ∃ m : ℕ, a ≠ 0 ∧ 0 < m ∧ a ∈ seg k s m ∧ ∀ x ∈ V, a*x ∈ U*seg k s m := by
  induction V,hV using Submodule.fg_induction with
  | singleton x =>
    obtain ⟨a,m,ha,hm,hma,h⟩ := hx x (mem_span_singleton_self x)
    refine ⟨a,m,ha,hm,hma,?_⟩
    intro y hy
    obtain ⟨c,rfl⟩ := mem_span_singleton.mp hy
    rw [mul_smul_comm]
    exact smul_mem _ c h
  | sup V W hV hW iv iw =>
    obtain ⟨a,m,ha,hm,hma,h⟩ := iv fun y hy => hx _ (mem_sup_left hy)
    obtain ⟨b,n,hb,hn,hnb,h'⟩ := iw fun y hy => hx _ (mem_sup_right hy)
    refine ⟨a*b,m+n,mul_ne_zero ha hb,Nat.add_pos_left hm _,seg_mul s m n (mul_mem_mul hma hnb),?_⟩
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hz
    rw [mul_add,mul_assoc,mul_assoc,mul_left_comm a b x]
    apply add_mem
    · rw [Nat.add_comm]
      exact seg_scale hnb (h _ hx)
    · exact seg_scale hma (h' _ hy)
variable {Ω : Type*} [Field Ω] [Algebra k Ω] [Algebra Ω L] [IsScalarTower k Ω L]
theorem direct_span (hf : Fractions k D s) (ht : ∀ t, 0 < t → Direct Ω (U * seg k s t))
    (hV : V.FG) (hx : ∀ x ∈ V, x ∈ span D (U : Set L)) : Direct Ω V := by
  obtain ⟨a,m,ha,hm,_,h⟩ := clear hV fun x hx' => admits_span hf (hx x hx')
  exact (ht m hm).scale ha h
end Iris71.Descent
end
end

/- IrisDescentFractions -/
section
set_option maxHeartbeats 1250000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Descent
open Module Submodule Polynomial
variable {k D L : Type*} [Field k] [Field D] [Field L]
variable [Algebra k L] [Algebra D L]
theorem polynomial_segment (s : L) (p : Polynomial k) :
    ∃ m : ℕ, 0 < m ∧ aeval s p ∈ seg k s m := by
  induction p using Polynomial.induction_on' with
  | monomial n c =>
    refine ⟨n+1,Nat.succ_pos _,?_⟩
    rw [aeval_monomial,← Algebra.smul_def]
    exact smul_mem _ c (seg_mem k s (Nat.lt_succ_self n))
  | add p q hp hq =>
    obtain ⟨m,hm,hp⟩ := hp
    obtain ⟨n,hn,hq⟩ := hq
    refine ⟨m+n,Nat.add_pos_left hm _,?_⟩
    rw [map_add]
    exact add_mem (seg_monotone (Nat.le_add_right m n) hp)
      (seg_monotone (Nat.le_add_left n m) hq)
variable [Algebra k D] [Algebra (Polynomial k) D] [IsScalarTower k (Polynomial k) D]
variable [IsScalarTower k D L] [IsFractionRing (Polynomial k) D]
theorem parameter_eval (p : Polynomial k) :
    aeval (algebraMap D L (algebraMap (Polynomial k) D Polynomial.X)) p =
      algebraMap D L (algebraMap (Polynomial k) D p) := by
  let f := (IsScalarTower.toAlgHom k D L).comp (IsScalarTower.toAlgHom k (Polynomial k) D)
  change aeval (f Polynomial.X) p = f p
  rw [aeval_algHom_apply,aeval_X_left]; rfl
theorem parameter_fractions :
    Fractions k D (algebraMap D L (algebraMap (Polynomial k) D Polynomial.X)) := by
  let s := algebraMap D L (algebraMap (Polynomial k) D Polynomial.X)
  intro z
  obtain ⟨p,q,hq,rfl⟩ := IsFractionRing.div_surjective (Polynomial k) z
  obtain ⟨m,hm,hp⟩ := polynomial_segment s p
  obtain ⟨n,hn,hq'⟩ := polynomial_segment s q
  have hq0 : algebraMap D L (algebraMap (Polynomial k) D q) ≠ 0 := by
    exact (map_ne_zero_iff _ (algebraMap D L).injective).mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective (Polynomial k) D)).mpr
        (nonZeroDivisors.ne_zero hq))
  unfold s at hp hq'
  rw [parameter_eval] at hp hq'
  refine ⟨_,m+n,hq0,Nat.add_pos_left hm _,seg_monotone (Nat.le_add_left n m) hq',?_⟩
  rw [map_div₀,mul_div_cancel₀ _ hq0]
  exact seg_monotone (Nat.le_add_right m n) hp
theorem parameter_transcendental :
    Transcendental k (algebraMap (Polynomial k) D Polynomial.X) := by
  rw [transcendental_iff_injective]
  let f := IsScalarTower.toAlgHom k (Polynomial k) D
  have he : aeval (R:=k) (f Polynomial.X) = f := by ext; simp
  change Function.Injective (aeval (R:=k) (f Polynomial.X))
  rw [he]
  exact IsFractionRing.injective (Polynomial k) D
end Iris71.Descent
end
end

/- IrisDescentClosure -/
section
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Descent
open Module Submodule
open scoped Pointwise
variable {k Ω D L : Type*} [Field k] [Field Ω] [Field D] [Field L]
variable [Algebra k Ω] [Algebra k L] [Algebra Ω L] [IsScalarTower k Ω L]
variable [Algebra k D] [Algebra D L] [IsScalarTower k D L]
variable {B : Submodule k L} {s : L} {x : D} {n : ℕ} {b : Fin n → L}
def Tight (Ω : Type*) [Field Ω] [Algebra Ω L] (s : L) (U : Submodule k L) (n : ℕ) : Prop :=
  ∃ q > 0, ∃ W : Submodule Ω L, W.FG ∧ finrank Ω W < (n+1)*q ∧
    ∀ z ∈ U*seg k s q, z ∈ W
theorem single_square (h1 : (1 : L) ∈ B) : B ≤ B^2 := by
  rw [sq]
  exact fun _ hz => by simpa using mul_mem_mul hz h1
theorem forced (ht : ∀ t, 0 < t → Direct Ω (B^2 * seg k s t))
    (hu : Tight Ω s (B^2) n)
    (hx : Transcendental k x) (hs : algebraMap D L x = s)
    (hb : LinearIndependent D b) (hm : ∀ i, b i ∈ B) (h1 : (1 : L) ∈ B) :
    ∀ z ∈ B^2, z ∈ span D (Set.range b) := by
  intro z hz
  by_contra hn
  let c := (Fin.cons z b : Fin (n+1) → L)
  have hc : LinearIndependent D c := hb.finCons hn
  have hc' : ∀ i, c i ∈ B^2 := by
    intro i
    cases i using Fin.cases with
    | zero => simpa [c]
    | succ i => simpa [c] using single_square h1 (hm i)
  obtain ⟨q,hq,W,hW,hr,hsub⟩ := hu
  have hfree : Free k s (B^2 : Submodule k L) (n+1) := by
    rw [← hs]
    exact free_basis hx hc hc'
  obtain ⟨v,hi,hv⟩ := hfree q
  have hi' := (ht q hq).linear hi hv
  have hle : span Ω (Set.range v) ≤ W :=
    span_le.mpr fun _ ⟨i,hi⟩ => hi ▸ hsub _ (hv i)
  letI := Module.Finite.iff_fg.mpr hW
  have hh := finrank_mono hle
  rw [finrank_span_eq_card hi',Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hh
  exact hr.not_ge hh
def algebra (h1 : (1 : L) ∈ B) (hm : ∀ i, b i ∈ B)
    (hc : ∀ z ∈ B^2, z ∈ span D (Set.range b)) : Subalgebra D L where
  carrier := span D (Set.range b)
  zero_mem' := zero_mem _
  add_mem' := fun ha hb => add_mem ha hb
  one_mem' := hc _ (single_square h1 h1)
  algebraMap_mem' a := by
    change algebraMap D L a ∈ span D (Set.range b)
    rw [Algebra.algebraMap_eq_smul_one]
    exact smul_mem _ a (hc _ (single_square h1 h1))
  mul_mem' := by
    have h : span D (Set.range b) * span D (Set.range b) ≤ span D (Set.range b) := by
      rw [span_mul_span,span_le]
      rintro _ ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
      exact hc _ (by rw [sq];exact mul_mem_mul (hm i) (hm j))
    intro a b ha hb
    exact h (mul_mem_mul ha hb)
theorem algebra_direct (hf : Fractions k D s) (ht : ∀ t, 0 < t → Direct Ω (B^2 * seg k s t))
    (h1 : (1 : L) ∈ B) (hm : ∀ i, b i ∈ B)
    (hc : ∀ z ∈ B^2, z ∈ span D (Set.range b))
    {V : Submodule k L} (hv : V.FG) (hle : ∀ x ∈ V, x ∈ algebra h1 hm hc) :
    Direct Ω V := by
  have h : span D (Set.range b) ≤ span D (↑(B^2 : Submodule k L) : Set L) :=
    span_mono fun _ ⟨i,hi⟩ => hi ▸ single_square h1 (hm i)
  exact direct_span hf ht hv fun x hx => h (hle x hx)
end Iris71.Descent
end
end

/- IrisDescentTight -/
section
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Descent
open Module Submodule
open scoped Pointwise
variable {k Ω D L : Type*} [Field k] [Field Ω] [Field D] [Field L]
variable [Algebra k Ω] [Algebra k L] [Algebra Ω L] [IsScalarTower k Ω L]
variable [Algebra Ω D] [Algebra D L] [IsScalarTower Ω D L]
variable {U : Submodule k L} {s : L} {n : ℕ} {b : Fin n → L}
theorem product_bound (Ω : Type*) [Field Ω] [Algebra Ω L] (b : Fin n → L) (s : L) (m : ℕ) :
    finrank Ω ↥(span Ω (Set.range b) * seg Ω s m) ≤ n*m := by
  let f : (Fin n × Fin m) → L := fun p => b p.1 * s^p.2.val
  have h : span Ω (Set.range b) * seg Ω s m ≤ span Ω (Set.range f) := by
    rw [seg,span_mul_span]
    apply span_mono
    rintro _ ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
    exact ⟨(i,j),rfl⟩
  letI := Module.Finite.iff_fg.mpr (fg_span (R:=Ω) (Set.finite_range f))
  apply (finrank_mono h).trans
  apply (finrank_span_le_ncard _ (Set.finite_range f)).trans
  simpa [Nat.card_prod] using Finite.card_range_le f
theorem extend_fg (Ω : Type*) [Field Ω] [Algebra k Ω] [Algebra Ω L] [IsScalarTower k Ω L]
    (hf : U.FG) : (span Ω (U : Set L)).FG := by
  obtain ⟨t,ht,he⟩ := fg_def.mp hf
  rw [← he,span_span_of_tower]
  exact fg_span ht
theorem tight (hf : U.FG) (hd : Fractions Ω D s) (hs : ∀ x ∈ U, x ∈ span D (Set.range b)) :
    Tight Ω s U n := by
  let A := span Ω (Set.range b)
  let W := span Ω (U : Set L)
  have hw : W ≤ (span D (A:Set L)).restrictScalars Ω := by
    apply span_le.mpr
    intro x hx
    exact span_mono (show Set.range b ⊆ (A:Set L) from subset_span) (hs x hx)
  obtain ⟨a,m,ha,hm,_,hac⟩ := clear (extend_fg Ω hf) (fun x hx => admits_span hd (show x ∈
    span D (A:Set L) from hw hx))
  let q := n*m + 1
  let f := LinearMap.mulLeft Ω a⁻¹
  let J := A * seg Ω s (q+m)
  have hfJ : J.FG := (fg_span (Set.finite_range b)).mul (seg_fg Ω s _)
  letI := Module.Finite.iff_fg.mpr hfJ
  refine ⟨q,Nat.succ_pos _,J.map f,hfJ.map f,?_,?_⟩
  · apply (Submodule.finrank_map_le f J).trans_lt
    apply (product_bound Ω b s (q+m)).trans_lt
    rw [Nat.mul_add,Nat.succ_mul]
    exact Nat.add_lt_add_left (Nat.lt_succ_self _) _
  · have h : U * seg k s q ≤ (J.map f).restrictScalars k := by
      apply mul_le.mpr
      intro x hx y hy
      have hy' : y ∈ seg Ω s q :=
        (show seg k s q ≤ (seg Ω s q).restrictScalars k from
          span_le.mpr fun _ ⟨i,hi⟩ => hi ▸ seg_mem Ω s i.isLt) hy
      have hax : a*x ∈ A*seg Ω s m := hac x (subset_span hx)
      refine ⟨y*(a*x),seg_scale hy' hax,?_⟩
      change a⁻¹ * (y*(a*x)) = x*y
      rw [mul_comm y,← mul_assoc,← mul_assoc,inv_mul_cancel₀ ha,one_mul]
    exact fun _ hx => h hx
end Iris71.Descent
end
end

/- IrisDescentSamples -/
section
set_option maxHeartbeats 1250000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Descent
open Module Submodule
variable {k R E ι : Type*} [Field k] [CommRing R] [Field E] [Algebra k R] [Algebra k E]
variable {V A : Submodule k R} {N m : ℕ} {t : Finset ι} {x : R}
theorem rank_at (φ : R →ₐ[k] E) (g : ι → R →ₐ[k] k) (hv : V.FG) (ht : N ≤ t.card)
    (h : ∀ u ⊆ t, N ≤ u.card → ∀ f ∈ V, (∀ i ∈ u, g i f = 0) → φ f = 0) :
    finrank k ↥(V.map φ.toLinearMap) ≤ N := by
  obtain ⟨u,hu,he⟩ := Finset.exists_subset_card_eq ht
  let f := φ.toLinearMap.domRestrict V
  let p := LinearMap.pi fun i : u => (g i).toLinearMap.domRestrict V
  letI := Module.Finite.iff_fg.mpr hv
  have hle : LinearMap.ker p ≤ LinearMap.ker f := by
    intro v hv
    change p v = 0 at hv
    exact h u hu he.ge _ v.2 fun i hi => congrFun hv ⟨i,hi⟩
  have h1 := finrank_mono hle
  have h2 := f.finrank_range_add_finrank_ker
  have h3 := p.finrank_range_add_finrank_ker
  have h4 := Submodule.finrank_le (LinearMap.range p)
  rw [Module.finrank_pi,Fintype.card_coe,he] at h4
  rw [← LinearMap.range_domRestrict]
  change finrank k (LinearMap.range f) ≤ N
  omega
theorem all_powers {s : E} {A : Submodule k E} (h1 : (1:E) ∈ A) (hs : s ∈ A) (m : ℕ) :
    seg k s m ≤ A^(m-1) := by
  apply span_le.mpr
  rintro _ ⟨i,rfl⟩
  have e : m-1 = i.val+(m-1-i.val) := by omega
  rw [e,pow_add]
  simpa using mul_mem_mul (pow_mem_pow A hs i.val) (pow_mem_pow A h1 (m-1-i.val))
theorem rank_window (φ : R →ₐ[k] E) (g : ι → R →ₐ[k] k) (hv : V.FG) (ha : A.FG)
    (h1 : (1:R) ∈ A) (hx : x ∈ A) (ht : N ≤ t.card)
    (h : ∀ u ⊆ t, N ≤ u.card → ∀ f ∈ V^3 * A^(m-1), (∀ i ∈ u, g i f = 0) → φ f = 0) :
    finrank k ↥((V.map φ.toLinearMap)^3 * seg k (φ x) m) ≤ N := by
  have hh := rank_at φ g ((hv.pow 3).mul (ha.pow (m-1))) ht h
  rw [Submodule.map_mul,Submodule.map_pow,Submodule.map_pow] at hh
  letI := Module.Finite.iff_fg.mpr (((hv.map φ.toLinearMap).pow 3).mul
    ((ha.map φ.toLinearMap).pow (m-1)))
  have h1' : (1:E) ∈ A.map φ.toLinearMap := ⟨1,h1,map_one φ⟩
  have h2' : φ x ∈ A.map φ.toLinearMap := ⟨x,hx,rfl⟩
  exact (finrank_mono (mul_le.mpr fun _ ha _ hb =>
    mul_mem_mul ha (all_powers h1' h2' _ hb))).trans hh
end Iris71.Descent
end
end

/- IrisParameter -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Parameter
open Module Submodule Atlas71.Multi
open Iris71.Descent
open MvPolynomial («X»)
abbrev FieldOf (Ω : Type) [Field Ω] := Param Ω (Fin 1)
variable {Ω E : Type} [Field Ω] [Field E]
variable [Algebra Ω E] [Algebra (FieldOf Ω) E] [IsScalarTower Ω (FieldOf Ω) E]
def parameter (w : Ω) : FieldOf Ω := coeffMap Ω (Fin 1) («X» 0) + algebraMap Ω _ w
theorem trans (w : Ω) : Transcendental Ω (parameter w) := by
  have hx : Transcendental Ω (coeffMap Ω (Fin 1) («X» 0)) :=
    (transcendental_algebraMap_iff (IsFractionRing.injective _ _)).mpr
      (MvPolynomial.transcendental_X Ω (0:Fin 1))
  intro ha
  have hb := ha.sub (isAlgebraic_algebraMap (A:=FieldOf Ω) w)
  apply hx
  simpa only [parameter,add_sub_cancel_right] using hb
def src (E : Type) [Field E] (w : Ω) [Algebra (FieldOf Ω) E] :=
  algebraMap (FieldOf Ω) E (parameter w)
theorem src_eq (w : Ω) :
    src E w = algebraMap (FieldOf Ω) E (coeffMap Ω (Fin 1) («X» 0)) + algebraMap Ω E w := by
  rw [src,parameter,map_add,← IsScalarTower.algebraMap_apply]
theorem polynomial (w : Ω) (f : MvPolynomial (Fin 1) Ω) :
    ∃ m : ℕ, 0 < m ∧ algebraMap (FieldOf Ω) E (coeffMap Ω (Fin 1) f) ∈ seg Ω (src E w) m := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    refine ⟨1,by decide,?_⟩
    rw [show MvPolynomial.C c = algebraMap Ω (MvPolynomial (Fin 1) Ω) c from rfl,
      AlgHom.commutes,← IsScalarTower.algebraMap_apply,Algebra.algebraMap_eq_smul_one]
    exact smul_mem _ _ (seg_one _ _ (by decide))
  | add p q hp hq =>
    obtain ⟨m,hm,hp⟩ := hp
    obtain ⟨n,hn,hq⟩ := hq
    refine ⟨m+n,Nat.add_pos_left hm _,?_⟩
    rw [map_add,map_add]
    exact add_mem (seg_monotone (Nat.le_add_right m n) hp) (seg_monotone (Nat.le_add_left n m) hq)
  | mul_X p i hp =>
    obtain ⟨m,hm,hp⟩ := hp
    refine ⟨m+2,Nat.add_pos_left hm _,?_⟩
    rw [map_mul,map_mul,Subsingleton.elim i (0:Fin 1)]
    apply seg_mul (k:=Ω) (src E w) m 2
    apply mul_mem_mul hp
    have hx : src E w ∈ seg Ω (src E w) 2 := by
      simpa using seg_mem Ω (src E w) (show 1 < 2 by decide)
    have hc : algebraMap Ω E w ∈ seg Ω (src E w) 2 := by
      rw [Algebra.algebraMap_eq_smul_one]
      exact smul_mem _ _ (seg_one _ _ (by decide))
    simpa only [src_eq,add_sub_cancel_right] using sub_mem hx hc
theorem fractions (w : Ω) : Fractions Ω (FieldOf Ω) (src E w) := by
  intro z
  let θ := coeffMap Ω (Fin 1)
  obtain ⟨p,q,hq,rfl⟩ := IsFractionRing.div_surjective (MvPolynomial (Fin 1) Ω) z
  obtain ⟨m,hm,hp⟩ := polynomial (E:=E) w p
  obtain ⟨n,hn,hq'⟩ := polynomial (E:=E) w q
  have hq0 : algebraMap (FieldOf Ω) E (θ q) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap (FieldOf Ω) E).injective).mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin 1) Ω) (FieldOf Ω))).mpr
        (nonZeroDivisors.ne_zero hq))
  refine ⟨_,m+n,hq0,Nat.add_pos_left hm _,seg_monotone (Nat.le_add_left n m) hq',?_⟩
  change algebraMap (FieldOf Ω) E (θ q) * algebraMap (FieldOf Ω) E (θ p / θ q) ∈ _
  rw [map_div₀,mul_div_cancel₀ _ hq0]
  exact seg_monotone (Nat.le_add_right m n) hp
end Iris71.Parameter
end
end

/- IrisHeightPush -/
section
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Height
open Module Submodule Atlas71.Multi Koala73.Geometry MvPolynomial Filter
open Iris71.Descent
variable {k Ω E R W : Type*} [Field k] [Field Ω] [Field E] [CommRing R] [CommRing W]
variable [Algebra k Ω] [Algebra k E] [Algebra Ω E] [IsScalarTower k Ω E]
variable [Algebra k R] [Algebra Ω W]
variable {f : R →ₐ[k] E} {g : W →ₐ[Ω] E}
variable {A A' : Submodule k R} {B B' : Submodule Ω W}
def Realize (f : R →ₐ[k] E) (g : W →ₐ[Ω] E) (A : Submodule k R) (B : Submodule Ω W) : Prop :=
  ∀ a ∈ A, f a ∈ B.map g.toLinearMap
theorem Realize.mul (h : Realize f g A B) (h' : Realize f g A' B') :
    Realize f g (A*A') (B*B') := by
  intro a ha
  rw [Submodule.map_mul]
  exact Submodule.mul_induction_on ha
    (fun x hx y hy => by rw [map_mul];exact mul_mem_mul (h x hx) (h' y hy))
    (fun x y hx hy => by rw [map_add];exact add_mem hx hy)
theorem Realize.pow (h : Realize f g A B) (n : ℕ) : Realize f g (A^n) (B^n) := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero]
    intro x hx
    obtain ⟨a,rfl⟩ := Submodule.mem_one.mp hx
    rw [AlgHom.commutes,IsScalarTower.algebraMap_apply k Ω E,Submodule.map_one]
    exact Submodule.mem_one.mpr ⟨_,rfl⟩
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h
theorem col_map {I : Ideal R} (hf : ∀ x, x ∈ I ↔ f x = 0) [Module.Finite k A] :
    col I A = finrank k (A.map f.toLinearMap) := by
  have h := image_rank A f.toLinearMap
  have he : LinearMap.ker f.toLinearMap = I.restrictScalars k := by
    ext x
    exact (hf x).symm
  rw [he] at h
  rw [col_eq]
  omega
theorem Realize.col_le {I : Ideal R} {J : Ideal W} (h : Realize f g A B)
    (hf : ∀ x, x ∈ I ↔ f x = 0) (hg : ∀ x, x ∈ J ↔ g x = 0)
    (ha : Good A) (hb : Good B) (hd : Direct Ω (A.map f.toLinearMap)) :
    col I A ≤ col J B := by
  letI := ha.2
  letI := hb.2
  rw [col_map hf,col_map hg]
  exact_mod_cast hd.rank (FG.of_finite (N:=A.map f.toLinearMap))
    (FG.of_finite (N:=B.map g.toLinearMap)) (by rintro _ ⟨a,ha,rfl⟩;exact h a ha)
theorem slope_mono {F G : ℕ → ℤ} {a b : ℤ} {u v : ℕ}
    (hf : ∀ m ≥ u, F (m+1)-F m = a) (hg : ∀ m ≥ v, G (m+1)-G m = b)
    (h : ∀ m, F m ≤ G m) : a ≤ b := by
  by_contra! hn
  let t := u+v
  have gap (m : ℕ) : G (t+m)-F (t+m)+m ≤ G t-F t := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hf' := hf (t+m) (by unfold t;omega)
      have hg' := hg (t+m) (by unfold t;omega)
      rw [← Nat.add_assoc]
      omega
  let m := (G t-F t).toNat+1
  have := gap m
  have := h (t+m)
  unfold m at *
  omega
variable {σ τ : Type*} [Finite σ] [Finite τ]
variable {I : Ideal (MvPolynomial σ k)} {J : Ideal (MvPolynomial τ Ω)}
theorem dim_le (h : ∀ n : ℕ, col I ((standard σ k)^n) ≤ col J ((standard τ Ω)^n)) :
    dim I ≤ dim J := by
  have he : ∀ᶠ n : ℕ in atTop, (affineHilbertPolynomial I).eval (n:ℚ) ≤
      (affineHilbertPolynomial J).eval (n:ℚ) := by
    filter_upwards [eventually_eval_affineHilbertPolynomial I,
      eventually_eval_affineHilbertPolynomial J] with n hn hn'
    rw [hn,hn']
    have hh := h n
    rw [standard_pow,standard_pow] at hh
    exact_mod_cast (show affineHilbertFunction I n ≤ affineHilbertFunction J n from
      Int.ofNat_le.mp hh)
  exact (Polynomial.natDegree_le_of_eventually_eval_natCast_le
    (eventually_eval_affineHilbertPolynomial_nonneg I) he).1
variable [Infinite k] [Infinite Ω]
variable {U : Submodule k (MvPolynomial σ k)} {V : Submodule Ω (MvPolynomial τ Ω)}
theorem diff_at (hu : Good U) (hd : dim I ≤ 1) :
    ∃ t : ℕ, ∀ j ≥ t, ∀ m ≥ t,
      col I ((standard σ k)^j * U^(m+1))-col I ((standard σ k)^j * U^m) = symbol I [U] := by
  obtain ⟨t,ht⟩ := on_pair (l:=[U]) (I:=I) (standard_ample σ k) (standard_good σ k) hu
    (fun _ ha => .inr (List.mem_singleton.mp ha)) hd
  refine ⟨t,fun j hj m hm => ?_⟩
  rw [pow_succ,← mul_assoc]
  exact ht j m hj hm
theorem degree_le (hu : Good U) (hv : Good V) (hi : dim I ≤ 1) (hj : dim J ≤ 1)
    (h : ∀ i j : ℕ, col I ((standard σ k)^i * U^j) ≤ col J ((standard τ Ω)^i * V^j)) :
    mixed I [U] ≤ mixed J [V] := by
  obtain ⟨a,ha⟩ := diff_at hu hi
  obtain ⟨b,hb⟩ := diff_at hv hj
  have hh := slope_mono (ha (a+b) (Nat.le_add_right _ _)) (hb (a+b) (Nat.le_add_left _ _))
    (h (a+b))
  unfold mixed
  exact_mod_cast hh
end Iris71.Height
end
end

/- IrisHeightMono -/
section
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Height
open Module Submodule Atlas71.Multi Koala73.Geometry MvPolynomial
open scoped Pointwise
variable {k : Type*} [Field k] {σ τ : Type*} [Finite σ] [Finite τ]
variable {I : Ideal (MvPolynomial σ k)} {S T : Set (σ →₀ ℕ)}
omit [Finite σ] in
theorem support_map [Finite S] (h0 : 0 ∈ S) :
    (standard S k).map (monomialMap k S).toLinearMap = restrictSupport k S := by
  apply le_antisymm
  · rintro _ ⟨p,hp,rfl⟩
    simpa only [one_smul,AlgHom.toLinearMap_apply] using monomialMap_mem_restrictSupport_nsmul h0
      ((mem_restrictTotalDegree S 1 p).mp hp)
  · rw [restrictSupport_eq_span,span_le]
    rintro _ ⟨m,hm,rfl⟩
    exact ⟨MvPolynomial.X ⟨m,hm⟩,by simp [standard,mem_restrictTotalDegree],monomialMap_X ⟨m,hm⟩⟩
omit [Finite σ] in
theorem support_mul (k : Type*) [Field k] (S T : Set (σ →₀ ℕ)) :
    restrictSupport k (S+T) = restrictSupport k S * restrictSupport k T := by
  rw [restrictSupport_eq_span,restrictSupport_eq_span,restrictSupport_eq_span,span_mul_span]
  congr 1
  ext x
  constructor
  · rintro ⟨_,⟨a,ha,b,hb,rfl⟩,rfl⟩
    exact ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,by simp [monomial_mul_monomial]⟩
  · rintro ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,rfl⟩
    exact ⟨_,⟨a,ha,b,hb,rfl⟩,by simp [monomial_mul_monomial]⟩
omit [Finite σ] in
theorem support_good [Finite S] (h0 : 0 ∈ S) : Good (restrictSupport k S) := by
  rw [← support_map h0]
  refine ⟨⟨1,(standard_good S k).1,map_one (monomialMap k S)⟩,?_⟩
  letI := (standard_good S k).2
  infer_instance
omit [Finite σ] in
theorem support_ample [Finite S] (h0 : 0 ∈ S) (hs : ∀ i, Finsupp.single i 1 ∈ S) :
    Ample (restrictSupport k S) := by
  apply ample_coords (support_good h0).1
  intro i
  exact (monomial_mem_restrictSupport _).mpr (.inl (hs i))
theorem col_comap (φ : MvPolynomial τ k →ₐ[k] MvPolynomial σ k)
    (A : Submodule k (MvPolynomial τ k)) [Module.Finite k A] :
    col (I.comap φ) A = col I (A.map φ.toLinearMap) := by
  let f := ((Ideal.Quotient.mkₐ k I).toLinearMap).comp φ.toLinearMap
  have h := image_rank A f
  have he : LinearMap.ker f = (I.comap φ).restrictScalars k := by
    ext x
    exact Ideal.Quotient.eq_zero_iff_mem
  have hm : A.map f = (A.map φ.toLinearMap).map (Ideal.Quotient.mkₐ k I).toLinearMap := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨_,⟨x,hx,rfl⟩,rfl⟩
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨x,hx,rfl⟩
  rw [he,hm] at h
  rw [col_eq,col]
  omega
theorem support_rank [Finite S] (h0 : 0 ∈ S) (n : ℕ) :
    (affineHilbertFunction (I.comap (monomialMap k S)) n : ℤ) =
      col I ((restrictSupport k S)^n) := by
  letI := ((standard_good S k).pow n).2
  have h := col_comap (I:=I) (monomialMap k S) ((standard S k)^n)
  rw [Submodule.map_pow,support_map h0,standard_pow] at h
  exact h
theorem coeff_one {d : ℤ} (I : Ideal (MvPolynomial σ k))
    (h : Atlas71.Coeff (fun n => affineHilbertFunction I n) 1 d) :
    (affineHilbertPolynomial I).coeff 1 = d := by
  obtain ⟨m,hm⟩ := h
  let Q := Polynomial.C ((affineHilbertFunction I m:ℚ) - (d:ℚ)*m) +
    Polynomial.C (d:ℚ) * Polynomial.X
  have hQ : Q = affineHilbertPolynomial I := by
    apply eq_affineHilbertPolynomial_of_eval_eq (N₀:=m)
    intro n hn
    induction n,hn using Nat.le_induction with
    | base => simp [Q]
    | succ n hn ih =>
      have ht : (affineHilbertFunction I (n+1) : ℤ) - affineHilbertFunction I n = d := hm n hn
      have ht' : (affineHilbertFunction I (n+1) : ℚ) - affineHilbertFunction I n = d := by
        exact_mod_cast ht
      simp only [Q,Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_mul,
        Polynomial.eval_X,Nat.cast_succ] at ih ⊢
      linarith
  rw [← hQ]
  unfold Q
  rw [Polynomial.coeff_add,Polynomial.coeff_C,Polynomial.coeff_C_mul,Polynomial.coeff_X]
  simp
theorem support_coeff [Infinite k] [Finite S] (hd : dim I ≤ 1)
    (h0 : 0 ∈ S) (hs : ∀ i, Finsupp.single i 1 ∈ S) :
    (affineHilbertPolynomial (I.comap (monomialMap k S))).coeff 1 =
      mixed I [restrictSupport k S] := by
  apply coeff_one
  simp_rw [support_rank h0]
  exact pure_symbol I (support_good h0) (support_ample h0 hs) hd
end Iris71.Height
end
end

/- IrisHeightProjection -/
section
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Height
open Module Submodule Atlas71.Multi Koala73.Geometry MvPolynomial
open Iris71.Descent
variable {k Ω E σ τ : Type*} [Field k] [Field Ω] [Field E]
variable [Algebra k Ω] [Algebra k E] [Algebra Ω E] [IsScalarTower k Ω E]
variable {I : Ideal (MvPolynomial σ k)} {J : Ideal (MvPolynomial τ Ω)}
variable {f : MvPolynomial σ k →ₐ[k] E} {g : MvPolynomial τ Ω →ₐ[Ω] E}
variable {A : Submodule k (MvPolynomial σ k)} {B : Submodule Ω (MvPolynomial τ Ω)}
theorem standard_single {d : σ →₀ ℕ} (hd : d.degree ≤ 1) (hn : d ≠ 0) :
    ∃ i, d = Finsupp.single i 1 := by
  obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr hn
  have hl : Finsupp.single i 1 ≤ d := Finsupp.single_le_iff.mpr
    (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
  have hg := congrArg Finsupp.degree (tsub_add_cancel_of_le hl)
  rw [map_add,Finsupp.degree_single] at hg
  have hz := (Finsupp.degree_eq_zero_iff _).mp (show (d - Finsupp.single i 1).degree = 0 by omega)
  exact ⟨i,le_antisymm (tsub_eq_zero_iff_le.mp hz) hl⟩
theorem realize_standard (h0 : f 1 ∈ B.map g.toLinearMap)
    (h : ∀ i, f («X» i) ∈ B.map g.toLinearMap) : Realize f g (standard σ k) B := by
  intro p hp
  rw [standard,mem_restrictTotalDegree] at hp
  rw [as_sum p,map_sum]
  apply sum_mem
  intro d hd
  let c := p.coeff d
  have he : monomial d (p.coeff d) = c • (monomial d (1:k)) := by
    simp [c,smul_monomial]
  rw [he,map_smul,← IsScalarTower.algebraMap_smul Ω c]
  apply smul_mem
  by_cases hz : d = 0
  · simpa [hz] using h0
  obtain ⟨i,hi⟩ := standard_single ((le_totalDegree hd).trans hp) hz
  rw [hi]
  exact h i
theorem realize_support {S : Set (σ →₀ ℕ)}
    (h : ∀ d ∈ S, f (monomial d 1) ∈ B.map g.toLinearMap) :
    Realize f g (restrictSupport k S) B := by
  have hs : restrictSupport k S ≤
      ((B.map g.toLinearMap).restrictScalars k).comap f.toLinearMap := by
    rw [restrictSupport_eq_span,span_le]
    rintro _ ⟨d,hd,rfl⟩
    exact h d hd
  exact fun _ hx => hs hx
variable [Finite σ] [Finite τ] [Infinite k] [Infinite Ω]
theorem projection (hf : ∀ x, x ∈ I ↔ f x = 0) (hg : ∀ x, x ∈ J ↔ g x = 0)
    (hs : Realize f g (standard σ k) (standard τ Ω))
    (hd : ∀ U : Submodule k (MvPolynomial σ k), U.FG → Direct Ω (U.map f.toLinearMap))
    (hj : dim J ≤ 1) :
    dim I ≤ 1 ∧ ∀ U V, Good U → Good V → Realize f g U V → mixed I [U] ≤ mixed J [V] := by
  have hi : dim I ≤ 1 := by
    apply LE.le.trans _ hj
    apply dim_le
    intro n
    exact (hs.pow n).col_le hf hg ((standard_good σ k).pow n) ((standard_good τ Ω).pow n)
      (hd _ (Module.Finite.iff_fg.mp ((standard_good σ k).pow n).2))
  refine ⟨hi,?_⟩
  intro U V hu hv h
  apply degree_le hu hv hi hj
  intro i j
  have hA := ((standard_good σ k).pow i).mul (hu.pow j)
  have hB := ((standard_good τ Ω).pow i).mul (hv.pow j)
  exact ((hs.pow i).mul (h.pow j)).col_le hf hg hA hB (hd _ (Module.Finite.iff_fg.mp hA.2))
end Iris71.Height
end
end

/- IrisHeightFour -/
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Height
open Module Submodule Atlas71.Multi Koala73.Geometry MvPolynomial
open Koala7000.IsolatedJet22J (BaseField Poly4)
open Koala7014.Bezout4Cap
open scoped Pointwise
local instance : Infinite BaseField :=
  Infinite.of_injective (algebraMap (Polynomial K1_14.L) BaseField)
    (IsFractionRing.injective (Polynomial K1_14.L) BaseField)
variable {I : Ideal Poly4} {s : Cap4}
def flat (s : Cap4) := Support4Cap s.1 s.2.1 s.2.2.1 s.2.2.2 0
instance (s : Cap4) : Finite (flat s) := by unfold flat;infer_instance
theorem cap_four_coeff (hd : dim I ≤ 1) {d t u w : ℕ} (hd' : 1 ≤ d)
    (ht : 1 ≤ t) (hu : 1 ≤ u) (hw : 2 ≤ w) :
    (affineHilbertPolynomial (I.comap
      (monomialMap BaseField (Support4Cap d t u w 1)))).coeff 1 =
    mixed I [restrictSupport BaseField (Support4Cap d t u w 1)] := by
  apply support_coeff hd (zero_mem_Support4Cap ..)
  intro i
  fin_cases i <;> simp [Support4Cap] <;> omega
theorem cap_four (hd : dim I ≤ 1) (hs : Chamber4 s) :
    deg4Cap I s = mixed I [restrictSupport BaseField (flat s)] := by
  obtain ⟨h2,h1⟩ := support4Cap_deg4Cap_sets hs
  have ha : Good (restrictSupport BaseField (flat s)) := support_good (zero_mem_Support4Cap ..)
  have hb := support_good (k:=BaseField) (zero_mem_Support4Cap 1 1 1 2 1)
  unfold flat at ha ⊢
  unfold deg4Cap
  rw [cap_four_coeff hd (by omega) (by omega) (by omega) (by omega),
    cap_four_coeff hd (by omega) (by omega) (by omega) (by omega),← h2,← h1,two_smul,add_assoc,
    support_mul,support_mul,mixed_mul (l:=[]) (by simp [ProperList]) hd ha (ha.mul hb)]
  simp
theorem flat_single : flat (1,0,0,0) = {0,Finsupp.single 0 1} := by
  ext m
  constructor
  · intro h
    have hh : m 3 ≤ 0 ∧ m 2 ≤ 0 ∧ m 1 + m 2 ≤ 0 ∧ m 1 + 2*m 2 ≤ 0 ∧ m 0+m 1+m 2 ≤ 1 := h
    by_cases hx : m 0 = 0
    · exact .inl (by ext i;fin_cases i <;> simp <;> omega)
    · exact .inr (show m = Finsupp.single 0 1 by ext i;fin_cases i <;> simp <;> omega)
  · rintro (rfl|h)
    · exact zero_mem_Support4Cap ..
    · rw [Set.mem_singleton_iff] at h
      rw [h]
      simp [flat,Support4Cap]
end Iris71.Height
end
end

/- IrisCurveGrowth -/
section
noncomputable section
open Submodule Module
namespace Iris71.Height
variable {k L : Type*} [Field k] [Field L] [Algebra k L]
variable {A U V : Submodule k L} {d : ℕ}
structure Growth (A : Submodule k L) (d : ℕ) : Prop where
  finite : A.FG
  unit : (1 : L) ∈ A
  bound : ∀ U : Submodule k L, U.FG →
    ∃ b : ℕ, ∀ m : ℕ, finrank k ↥(A^m * U) ≤ m*d+b
def Cost (A : Submodule k L) (d : ℕ) : Prop :=
  ∀ U : Submodule k L, U.FG → ∃ V : Submodule k L, U ≤ V ∧ V.FG ∧
    finrank k ↥(A * V) ≤ finrank k V+d
def Charge (A : Submodule k L) (d : ℕ) : Prop :=
  ∃ U : Submodule k L, U.FG ∧ ∀ V : Submodule k L, U ≤ V → V.FG →
    finrank k V+d ≤ finrank k ↥(A * V)
theorem le_inc (h : (1 : L) ∈ A) (U : Submodule k L) : U ≤ A*U := by
  intro x hx
  simpa using mul_mem_mul h hx
theorem dim_inc (hf : A.FG) (h : (1 : L) ∈ A) (hu : U.FG) :
    finrank k U ≤ finrank k ↥(A*U) := by
  have := Module.Finite.iff_fg.mpr (hf.mul hu)
  exact finrank_mono (le_inc h U)
theorem Growth.step (h : Growth A d) (hu : U.FG) :
    ∃ m : ℕ, finrank k ↥(A * (A^m * U)) ≤ finrank k ↥(A^m * U)+d := by
  by_contra! hn
  obtain ⟨b,hb⟩ := h.bound U hu
  have h₁ (m : ℕ) : m*d+m ≤ finrank k ↥(A^m * U) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul,pow_succ',mul_assoc]
      have := hn m
      omega
  have := h₁ (b+1)
  have := hb (b+1)
  omega
theorem Growth.cost (h : Growth A d) : Cost A d := by
  intro U hu
  obtain ⟨m,hm⟩ := h.step hu
  refine ⟨A^m * U,?_,(h.finite.pow m).mul hu,hm⟩
  clear hm
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ',mul_assoc]
    exact ih.trans (le_inc h.unit _)
theorem Cost.exact (h : Cost A d) (hf : A.FG) (ha : (1 : L) ∈ A) :
    ∃ m ≤ d, Cost A m ∧ Charge A m := by
  classical
  have h₀ : Charge A 0 :=
    ⟨⊥,fg_bot,fun _ _ hv => by simpa using dim_inc hf ha hv⟩
  let m := Nat.findGreatest (Charge A) d
  have hm : m ≤ d := Nat.findGreatest_le _
  refine ⟨m,hm,?_,Nat.findGreatest_spec (Nat.zero_le d) h₀⟩
  rcases hm.eq_or_lt with he|hl
  · rwa [he]
  by_contra hn
  apply Nat.findGreatest_is_greatest (P := Charge A) (show m < m+1 by omega) hl
  unfold Cost at hn
  push Not at hn
  obtain ⟨U,hU,hu⟩ := hn
  exact ⟨U,hU,fun V hV hv => by have := hu V hV hv; omega⟩
theorem submodular (hf : A.FG) (hu : U.FG) (hv : V.FG) :
    finrank k ↥(A*(U ⊔ V)) + finrank k ↥(A*(U ⊓ V)) ≤
      finrank k ↥(A*U) + finrank k ↥(A*V) := by
  have h₁ := Module.Finite.iff_fg.mpr (hf.mul hu)
  have h₂ := Module.Finite.iff_fg.mpr (hf.mul hv)
  have hs : A*(U ⊓ V) ≤ A*U ⊓ A*V := by
    apply le_inf <;> apply mul_le.mpr
    · exact fun _ ha _ h => mul_mem_mul ha h.1
    · exact fun _ ha _ h => mul_mem_mul ha h.2
  rw [Submodule.mul_sup,← finrank_sup_add_finrank_inf_eq (A*U) (A*V)]
  exact Nat.add_le_add_left (finrank_mono hs) _
end Iris71.Height
end
end
end UnitSky014

section UnitSky016
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisCurveCost -/
section
noncomputable section
set_option maxHeartbeats 1250000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Height
open Module Submodule
variable {k L : Type*} [Field k] [Field L] [Algebra k L]
variable {A B U V W : Submodule k L} {d : ℕ}
def Efficient (A : Submodule k L) (d : ℕ) (V : Submodule k L) : Prop :=
  finrank k ↥(A*V) ≤ finrank k V+d
def Minimizes (A : Submodule k L) (d : ℕ) (U : Submodule k L) : Prop :=
  ∀ V : Submodule k L, U ≤ V → V.FG → finrank k V+d ≤ finrank k ↥(A*V)
theorem Efficient.sup (h : Efficient A d V) (h' : Efficient A d W) (ha : A.FG)
    (hv : V.FG) (hw : W.FG) (hm : Minimizes A d U) (h₀ : U ≤ V) (h₁ : U ≤ W) :
    Efficient A d (V ⊔ W) := by
  let := Module.Finite.iff_fg.mpr hv
  let := Module.Finite.iff_fg.mpr hw
  have hi := hm _ (le_inf h₀ h₁) (FG.of_finite (N:=V ⊓ W))
  have hs := submodular ha hv hw
  have he := finrank_sup_add_finrank_inf_eq V W
  unfold Efficient at *
  omega
theorem translate_rank {x : L} (hn : x ≠ 0) (V : Submodule k L) :
    finrank k ↥(span k {x} * V) = finrank k V := by
  let f := LinearMap.mulLeft k x
  have hh : span k {x} * V = V.map f := by
    ext a
    exact mem_span_singleton_mul
  have hi : Function.Injective f := fun _ _ he => mul_left_cancel₀ hn he
  rw [hh]
  exact (Submodule.equivMapOfInjective f hi _).finrank_eq.symm
theorem Efficient.translate (h : Efficient A d V) {x : L} (hn : x ≠ 0) :
    Efficient A d (span k {x}*V) := by
  unfold Efficient
  rw [mul_left_comm,translate_rank hn,translate_rank hn]
  exact h
theorem stable_aux (ha : A.FG) (hb : B.FG) (hu : U.FG) (hm : Minimizes A d U) :
    ∃ W : Submodule k L, W.FG ∧ U ≤ W ∧
      ∀ V : Submodule k L, W ≤ V → V.FG → Efficient A d V → Efficient A d (V ⊔ B*V) := by
  induction B,hb using Submodule.fg_induction with
  | singleton x =>
    by_cases hx : x = 0
    · refine ⟨U,hu,le_rfl,fun V _ _ h => ?_⟩
      simpa [hx] using h
    let «Y» := span k {x⁻¹} * U
    have hy : «Y».FG := (fg_span_singleton _).mul hu
    refine ⟨U ⊔ «Y»,hu.sup hy,le_sup_left,?_⟩
    intro V hv hf he
    apply he.sup (he.translate hx) ha hf ((fg_span_singleton _).mul hf) hm (le_trans le_sup_left hv)
    intro u hu
    have h₁ : x⁻¹*u ∈ «Y» := mul_mem_mul (mem_span_singleton_self _) hu
    have h₂ : x⁻¹*u ∈ V := hv (mem_sup_right h₁)
    simpa only [mul_inv_cancel_left₀ hx] using mul_mem_mul (mem_span_singleton_self x) h₂
  | sup B C hb hc ib ic =>
    obtain ⟨«Y»,hy,h₁,iy⟩ := ib
    obtain ⟨«Z»,hz,h₂,iz⟩ := ic
    refine ⟨«Y» ⊔ «Z»,hy.sup hz,le_trans h₁ le_sup_left,?_⟩
    intro V hv hf he
    have hv₁ : «Y» ≤ V := le_trans le_sup_left hv
    have hv₂ : «Z» ≤ V := le_trans le_sup_right hv
    have hu' := le_trans h₁ hv₁
    have h := (iy V hv₁ hf he).sup (iz V hv₂ hf he) ha (hf.sup (hb.mul hf))
      (hf.sup (hc.mul hf)) hm (hu'.trans le_sup_left) (hu'.trans le_sup_left)
    rw [Submodule.sup_mul]
    have hh : (V ⊔ B*V) ⊔ (V ⊔ C*V) = V ⊔ (B*V ⊔ C*V) := by
      calc
        _ = (V ⊔ V) ⊔ (B*V ⊔ C*V) := by ac_rfl
        _ = _ := by rw [sup_idem]
    rwa [hh] at h
theorem le_powers (hb : (1:L) ∈ B) (V : Submodule k L) (m : ℕ) : V ≤ B^m * V := by
  apply le_inc
  simpa only [one_pow] using B.pow_mem_pow hb m
theorem Cost.stable (h : Cost A d) (ha : A.FG) (ha' : (1 : L) ∈ A)
    (hb : B.FG) (hb' : (1 : L) ∈ B) (hv : V.FG) :
    ∃ W : Submodule k L, W.FG ∧ V ≤ W ∧ ∀ m : ℕ, Efficient A d (B^m*W) := by
  obtain ⟨e,he,hc,U,hu,hm⟩ := h.exact ha ha'
  obtain ⟨«Y»,hy,_,ht⟩ := stable_aux ha hb hu (show Minimizes A e U from hm)
  obtain ⟨W,hw,hf,hw'⟩ := hc _ (hv.sup hy)
  have h₀ (m : ℕ) : Efficient A e (B^m*W) := by
    induction m with
    | zero => simpa using (show Efficient A e W from hw')
    | succ m ih =>
      have hv' := ((show «Y» ≤ V ⊔ «Y» from le_sup_right).trans hw).trans (le_powers hb' W m)
      have hh := ht _ hv' ((hb.pow m).mul hf) ih
      rw [sup_eq_right.mpr (le_inc hb' _)] at hh
      rw [pow_succ',mul_assoc]
      exact hh
  exact ⟨W,hf,le_trans le_sup_left hw,fun m =>
    (show finrank k ↥(A*(B^m*W)) ≤ _ from h₀ m).trans (Nat.add_le_add_left he _)⟩
theorem Cost.growth (h : Cost A d) (ha : A.FG) (ha' : (1 : L) ∈ A) : Growth A d := by
  refine ⟨ha,ha',?_⟩
  intro V hv
  obtain ⟨W,hf,hw,he⟩ := h.stable ha ha' ha ha' hv
  refine ⟨finrank k W,?_⟩
  have hh (m : ℕ) : finrank k ↥(A^m*W) ≤ m*d+finrank k W := by
    induction m with
    | zero => rw [pow_zero,one_mul,Nat.zero_mul,Nat.zero_add]
    | succ m ih =>
      rw [pow_succ',mul_assoc,Nat.succ_mul]
      have hme := he m
      unfold Efficient at hme
      omega
  intro m
  let := Module.Finite.iff_fg.mpr ((ha.pow m).mul hf)
  apply le_trans _ (hh m)
  exact finrank_mono (mul_le.mpr (fun _ hx _ hy => mul_mem_mul hx (hw hy)))
theorem Growth.mul {e : ℕ} (h : Growth A d) (g : Growth B e) : Growth (A*B) (d+e) := by
  apply Cost.growth _ (h.finite.mul g.finite) (by simpa only [one_mul] using mul_mem_mul h.unit g.unit)
  intro V hv
  obtain ⟨W,hf,hw,he⟩ := h.cost.stable h.finite h.unit g.finite g.unit hv
  obtain ⟨m,hm⟩ := g.step hf
  refine ⟨B^m*W,hw.trans (le_powers g.unit _ _),(g.finite.pow m).mul hf,?_⟩
  have hh := he (m+1)
  unfold Efficient at hh
  rw [pow_succ',mul_assoc] at hh
  rw [mul_assoc]
  omega
end Iris71.Height
end
end

/- IrisCurveUpper -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Height
open Module Submodule Atlas71.Multi Koala73.Geometry
open Atlas71 (Cover pow_inc cover_from_ratios)
variable {k E σ : Type} [Field k] [Field E] [Algebra k E] [Finite σ] [Infinite k]
variable {J : Ideal (MvPolynomial σ k)} {f : MvPolynomial σ k →ₐ[k] E}
variable {U : Submodule k (MvPolynomial σ k)} {d : ℕ}
theorem degree_growth (hf : ∀ x, x ∈ J ↔ f x = 0) (hd : dim J ≤ 1)
    (hc : Cover ((standard σ k).map f.toLinearMap)) (hu : Good U) (he : mixed J [U] = d) :
    Growth (U.map f.toLinearMap) d := by
  let A := (standard σ k).map f.toLinearMap
  let B := U.map f.toLinearMap
  have hA := standard_good σ k
  have h₁ : (1:E) ∈ A := ⟨1,hA.1,map_one f⟩
  have h₂ : (1:E) ∈ B := ⟨1,hu.1,map_one f⟩
  have ha : A.FG := (Module.Finite.iff_fg.mp hA.2).map _
  have hb : B.FG := (Module.Finite.iff_fg.mp hu.2).map _
  obtain ⟨t,ht⟩ := diff_at hu hd
  have hh (n m : ℕ) : col J (standard σ k ^ n * U^m) = finrank k ↥(A^n * B^m) := by
    let := ((hA.pow n).mul (hu.pow m)).2
    rw [col_map hf,Submodule.map_mul,Submodule.map_pow,Submodule.map_pow]
  have he' : symbol J [U] = d := by unfold mixed at he;exact_mod_cast he
  apply Cost.growth _ hb h₂
  intro V hv
  let := Module.Finite.iff_fg.mpr hv
  obtain ⟨r,c,hc,hV⟩ := hc.clear V
  let W := A^(r+t)*B^t
  let ZZ := span k {c⁻¹}
  have hy : ZZ.FG := fg_span_singleton _
  have hw : W.FG := (ha.pow _).mul (hb.pow _)
  refine ⟨ZZ*W,?_,hy.mul hw,?_⟩
  · intro x hx
    have hs : c*x ∈ A^(r+t) := pow_inc h₁ (Nat.le_add_right _ _) (hV x hx)
    have hbt : (1:E) ∈ B^t := by simpa using B.pow_mem_pow h₂ t
    have hh : c*x ∈ W := by simpa using mul_mem_mul hs hbt
    simpa only [inv_mul_cancel_left₀ hc] using
      mul_mem_mul (show c⁻¹ ∈ ZZ from mem_span_singleton_self _) hh
  · change finrank k ↥(B*(ZZ*W)) ≤ _
    unfold ZZ
    rw [mul_left_comm B,translate_rank (inv_ne_zero hc),translate_rank (inv_ne_zero hc)]
    have h := ht (r+t) (Nat.le_add_left _ _) t le_rfl
    rw [hh,hh,he',pow_succ' B,mul_left_comm (A^(r+t)) B] at h
    unfold W
    omega
end Iris71.Height
namespace Iris71.Geo
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Height
open Atlas71 (Cover pow_inc cover_from_ratios)
open MvPolynomial (aeval)
variable {J : Ideal R} {E : Type} [Field E] [Algebra Ω E] {f : R →ₐ[Ω] E}
variable [Algebra (Generic 1) E] [IsScalarTower Ω (Generic 1) E]
theorem Fibre.cover (hf : Fibre J f) : Cover ((standard (Fin 5) Ω).map f.toLinearMap) := by
  let v := ![f (MvPolynomial.X 0),f (MvPolynomial.X 1),f (MvPolynomial.X 2),f (MvPolynomial.X 4)]
  let g := aeval (R:=Generic 1) v
  have hh : (g.restrictScalars Ω).comp (generic slotsS Ω) = f := by
    ext i
    rw [AlgHom.comp_apply]
    obtain ⟨j,rfl⟩ := slotsS.surjective i
    cases j with
    | inl j =>
      change g (generic slotsS Ω _) = _
      rw [generic_left]
      unfold g
      rw [MvPolynomial.aeval_X]
      fin_cases j <;> rfl
    | inr j =>
      change g (generic slotsS Ω (seedPoly slotsS Ω j)) = _
      rw [generic_right,g.commutes,Subsingleton.elim j (0:Fin 1)]
      exact hf.seed.symm
  have he (x : R) : g (generic slotsS Ω x) = f x := DFunLike.congr_fun hh x
  apply cover_from_ratios
  intro x
  obtain ⟨p,hp⟩ := hf.full x
  obtain ⟨a,b,ha,hb⟩ := generic_cover slotsS p
  have hc : f b ≠ 0 := by rw [← he];exact (hb.map g).ne_zero
  have hd : f b*x = f a := by
    rw [← he,← he,ha,map_mul,show g p = x from hp,mul_comm]
  refine ⟨a.totalDegree+b.totalDegree,f b,hc,?_,?_⟩
  · rw [← Submodule.map_pow,standard_pow]
    exact ⟨_,(MvPolynomial.mem_restrictTotalDegree ..).mpr (Nat.le_add_left _ _),rfl⟩
  · rw [hd,← Submodule.map_pow,standard_pow]
    exact ⟨_,(MvPolynomial.mem_restrictTotalDegree ..).mpr (Nat.le_add_right _ _),rfl⟩
end Iris71.Geo
end
end

/- IrisSpecialTransfer -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Height
open Module Submodule Atlas71.Multi
open MvPolynomial (aeval)
variable {k D E F R ι : Type} [Field k] [Field D] [Field E] [Field F]
variable [CommRing R] [Algebra k R] [Algebra k E] [Algebra k D] [Algebra k F]
variable [Algebra D F] [IsScalarTower k D F] [Algebra (Param k ι) E] [IsScalarTower k (Param k ι) E]
variable {u : ι → R} {f : R →ₐ[k] E} {g : R →ₐ[k] F} {V : Submodule D F}
theorem seed_action (hv : ∀ i, ∀ y ∈ V, g (u i)*y ∈ V)
    (b : MvPolynomial ι k) (y : F) (hy : y ∈ V) :
    g (aeval u b)*y ∈ V := by
  induction b using MvPolynomial.induction_on generalizing y with
  | C a =>
    rw [MvPolynomial.aeval_C,g.commutes,IsScalarTower.algebraMap_apply k D F,← Algebra.smul_def]
    exact V.smul_mem _ hy
  | add b c hb hc =>
    rw [map_add,map_add,add_mul]
    exact V.add_mem (hb y hy) (hc y hy)
  | mul_X b i hb =>
    rw [map_mul,map_mul,MvPolynomial.aeval_X,mul_assoc]
    exact hb _ (hv _ _ hy)
theorem seed_scalar (hf : ∀ i, f (u i) = algebraMap (Param k ι) E (coeffMap k ι (MvPolynomial.X i)))
    (b : MvPolynomial ι k) :
    f (aeval u b) = algebraMap (Param k ι) E (coeffMap k ι b) := by
  induction b using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C,f.commutes,show MvPolynomial.C a =
      algebraMap k (MvPolynomial ι k) a from rfl, AlgHom.commutes,
      ← IsScalarTower.algebraMap_apply]
  | add b c hb hc => rw [map_add,map_add,hb,hc,map_add,map_add]
  | mul_X b i hb => rw [map_mul,map_mul,MvPolynomial.aeval_X,hb,hf,map_mul,map_mul]
theorem seed_ne (hf : ∀ i, f (u i) = algebraMap (Param k ι) E (coeffMap k ι (MvPolynomial.X i)))
    {b : MvPolynomial ι k} (hb : b ≠ 0) :
    f (aeval u b) ≠ 0 := by
  rw [seed_scalar hf]
  exact (map_ne_zero_iff _ (algebraMap (Param k ι) E).injective).mpr
    ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hb)
theorem seed_clear (hf : ∀ i, f (u i) = algebraMap (Param k ι) E (coeffMap k ι (MvPolynomial.X i)))
    (hv : ∀ i, ∀ y ∈ V, g (u i)*y ∈ V)
    {A : Set R} (ha : ∀ a ∈ A, g a ∈ V)
    {z : E} (hz : z ∈ span (Param k ι) (f '' A)) :
    ∃ b : MvPolynomial ι k, b ≠ 0 ∧ ∃ a : R, g a ∈ V ∧ f (aeval u b)*z = f a := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,ha',rfl⟩ := hx
    exact ⟨1,one_ne_zero,a,ha a ha',by simp⟩
  | zero => exact ⟨1,one_ne_zero,0,by simp,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨b,hb,a,ha,he⟩ := hx
    obtain ⟨d,hd,c,hc,he'⟩ := hy
    refine ⟨b*d,mul_ne_zero hb hd,aeval u d*a+aeval u b*c,?_,?_⟩
    · rw [map_add,map_mul,map_mul]
      exact V.add_mem (seed_action hv d _ ha) (seed_action hv b _ hc)
    rw [map_mul,map_mul,map_add,map_mul,map_mul,← he,← he']
    ring
  | smul x z _ hz =>
    obtain ⟨b,hb,a,ha,he⟩ := hz
    obtain ⟨p,q,hq,rfl⟩ := IsFractionRing.div_surjective (MvPolynomial ι k) x
    have hq' := nonZeroDivisors.ne_zero hq
    refine ⟨b*q,mul_ne_zero hb hq',aeval u p*a,?_,?_⟩
    · rw [map_mul]
      exact seed_action hv p _ ha
    change f (aeval u (b*q)) * ((coeffMap k ι p / coeffMap k ι q) • z) = _
    rw [map_mul,map_mul,map_mul,Algebra.smul_def,map_div₀,← seed_scalar hf,
      ← seed_scalar hf,← he]
    have hn := seed_ne hf hq'
    field_simp
theorem transfer (hf : ∀ i, f (u i) = algebraMap (Param k ι) E (coeffMap k ι (MvPolynomial.X i)))
    (hg : ∀ x : R, f x = 0 ↔ g x = 0) (hv : ∀ i, ∀ y ∈ V, g (u i)*y ∈ V)
    [Module.Finite D V] {A : Set R} (ha : ∀ a ∈ A, g a ∈ V)
    {w : R} (hw : f w ∈ span (Param k ι) (f '' A)) : g w ∈ V := by
  obtain ⟨b,hb,a,ha,he⟩ := seed_clear hf hv ha hw
  have hn : g (aeval u b) ≠ 0 := fun h => seed_ne hf hb ((hg _).mpr h)
  have he' : g (aeval u b)*g w = g a := by
    rw [← map_mul,← sub_eq_zero,← map_sub,← hg,map_sub,map_mul,he,sub_self]
  have hm : span D {g (aeval u b)}*V ≤ V := by
    intro z hz
    obtain ⟨v,hv',rfl⟩ := mem_span_singleton_mul.mp hz
    exact seed_action hv _ _ hv'
  have ht := Submodule.eq_of_le_of_finrank_eq hm (translate_rank hn V)
  have hh : g (aeval u b)*g w ∈ span D {g (aeval u b)}*V := by rw [ht,he'];exact ha
  obtain ⟨v,hv',he''⟩ := mem_span_singleton_mul.mp hh
  rwa [← mul_left_cancel₀ hn he'']
end Iris71.Height
end
end

/- IrisSpecialOrigin -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Height
open Module Submodule
variable {k E : Type} [Field k] [Field E] [Algebra k E]
variable {A U V : Submodule k E} {d : ℕ}
structure Origin (A : Submodule k E) (d : ℕ) (V : Submodule k E) : Prop where
  finite : V.FG
  unit : (1:E) ∈ V
  step : Efficient A d V
theorem Growth.origin (g : Growth A d) :
    ∃ e ≤ d, ∃ V, Origin A e V ∧
      (∀ U : Submodule k E, U.FG → (1:E) ∈ U → finrank k U+e ≤ finrank k ↥(A*U)) ∧
      (∀ U, Origin A e U → finrank k V ≤ finrank k U) := by
  classical
  let P (e : ℕ) := ∃ V, Origin A e V
  have h : P d := by
    obtain ⟨V,h₁,hV,he⟩ := g.cost _ (fg_span_singleton (R:=k) (1:E))
    exact ⟨V,hV,h₁ (mem_span_singleton_self _),he⟩
  have hP : ∃ e, P e := ⟨_,h⟩
  let e := Nat.find hP
  have hj : P e := Nat.find_spec hP
  let R (n : ℕ) := ∃ V, Origin A e V ∧ finrank k V = n
  have hR : ∃ n, R n := by
    obtain ⟨V,hV⟩ := hj
    exact ⟨_,V,hV,rfl⟩
  obtain ⟨V,hV,hv⟩ := Nat.find_spec hR
  refine ⟨e,Nat.find_min' hP h,V,hV,?_,?_⟩
  · intro U hu h₁
    let n := finrank k ↥(A*U) - finrank k U
    have hn : P n := ⟨U,hu,h₁,by unfold Efficient n;omega⟩
    have he : e ≤ n := Nat.find_min' hP hn
    have h₀ := dim_inc g.finite g.unit hu
    unfold n at he
    omega
  · intro U hU
    rw [hv]
    exact Nat.find_min' hR ⟨U,hU,rfl⟩
theorem Growth.closed (g : Growth A d) :
    ∃ V, Origin A d V ∧ V*V ≤ V := by
  obtain ⟨e,he,V,hV,h₁,h₂⟩ := g.origin
  have hv := hV.step
  unfold Efficient at hv
  let := Module.Finite.iff_fg.mpr hV.finite
  refine ⟨V,⟨hV.finite,hV.unit,by unfold Efficient;omega⟩,mul_le.mpr ?_⟩
  intro x hx y hy
  by_cases h : x = 0
  · simp [h]
  let W := span k {x⁻¹}*V
  have hw : W.FG := (fg_span_singleton _).mul hV.finite
  have hw' : (1:E) ∈ W := mem_span_singleton_mul.mpr ⟨x,hx,inv_mul_cancel₀ h⟩
  have hu := h₁ (V ⊔ W) (hV.finite.sup hw) (mem_sup_left hV.unit)
  have hj : Efficient A e W := hV.step.translate (inv_ne_zero h)
  unfold Efficient at hj
  have hI : Origin A e (V ⊓ W) := by
    refine ⟨FG.of_finite,⟨hV.unit,hw'⟩,?_⟩
    have ht := submodular g.finite hV.finite hw
    let := Module.Finite.iff_fg.mpr hw
    have hh := finrank_sup_add_finrank_inf_eq V W
    unfold Efficient
    omega
  have hi : V ⊓ W = V := Submodule.eq_of_le_of_finrank_le inf_le_left (h₂ _ hI)
  have hy' : y ∈ V ⊓ W := hi.symm ▸ hy
  obtain ⟨z,hz,hzy⟩ := mem_span_singleton_mul.mp hy'.2
  rw [← hzy,mul_inv_cancel_left₀ h]
  exact hz
end Iris71.Height
end
end

/- IrisSpecialSlope -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Height
open Module Submodule
variable {k E : Type} [Field k] [Field E] [Algebra k E]
variable {A U V W : Submodule k E} {d m n : ℕ} {s : E}
def pencil (k : Type) [Field k] [Algebra k E] (s : E) : Submodule k E :=
  1 ⊔ span k {s}
theorem pencil_fg (k : Type) [Field k] [Algebra k E] (s : E) : (pencil k s).FG := by
  rw [pencil,Submodule.one_eq_span]
  exact (fg_span_singleton _).sup (fg_span_singleton _)
theorem pencil_unit (k : Type) [Field k] [Algebra k E] (s : E) : (1:E) ∈ pencil k s :=
  mem_sup_left (Submodule.mem_one.mpr ⟨1,map_one _⟩)
theorem pencil_mem (k : Type) [Field k] [Algebra k E] (s : E) : s ∈ pencil k s :=
  mem_sup_right (mem_span_singleton_self _)
theorem pencil_mul (s : E) (V : Submodule k E) :
    pencil k s*V = V ⊔ span k {s}*V := by rw [pencil,Submodule.sup_mul,one_mul]
theorem pencil_next (s : E) (V : Submodule k E) (m : ℕ) :
    pencil k s^(m+1)*V = V ⊔ span k {s}*(pencil k s^m * V) := by
  induction m with
  | zero => rw [pow_zero,one_mul,pow_one,pencil_mul]
  | succ m ih =>
    rw [pow_succ' _ (m+1),mul_assoc,pencil_mul]
    apply le_antisymm
    · refine sup_le ?_ le_sup_right
      conv_lhs => rw [ih]
      exact sup_le_sup le_rfl (mul_le.mpr fun _ hx _ hy =>
        mul_mem_mul hx (by rw [pow_succ',mul_assoc];exact le_inc (pencil_unit _ _) _ hy))
    exact sup_le_sup (le_powers (pencil_unit _ _) _ _) le_rfl
theorem pencil_strict (hx : Transcendental k s) (hV : V.FG) (hv : (1:E) ∈ V) :
    ¬ span k {s}*V ≤ V := by
  intro h
  have ht (i : ℕ) : s^i ∈ V := by
    induction i with
    | zero => simpa using hv
    | succ i ih =>
      rw [pow_succ']
      exact h (mul_mem_mul (mem_span_singleton_self _) ih)
  let := Module.Finite.iff_fg.mpr hV
  have hi := Descent.powers hx (finrank k V+1)
  have hh : span k (Set.range (fun i : Fin (finrank k V+1) => s^i.val)) ≤ V :=
    span_le.mpr fun _ ⟨i,h⟩ => h ▸ ht i.val
  have hq := finrank_mono hh
  rw [finrank_span_eq_card hi,Fintype.card_fin] at hq
  omega
theorem closed_rank (hx : Transcendental k s) (g : Growth (pencil k s) n)
    (hV : V.FG) (hv : (1:E) ∈ V) (hm : V*V ≤ V) : finrank k V ≤ n := by
  let S := pencil k s
  obtain ⟨m,h⟩ := g.step hV
  let W := S^m*V
  have hw : W.FG := (g.finite.pow _).mul hV
  have hh : span k {s}*W ≤ S*W :=
    mul_le.mpr fun _ hx _ hy => mul_mem_mul (mem_sup_right hx) hy
  let := Module.Finite.iff_fg.mpr hw
  let := Module.Finite.iff_fg.mpr (g.finite.mul hw)
  have hs : ¬ V ≤ span k {s}*W := by
    intro hi
    have ht : S*W = span k {s}*W := by
      unfold W S
      rw [← mul_assoc,← pow_succ',pencil_next]
      exact sup_eq_right.mpr hi
    have he : W = S*W := Submodule.eq_of_le_of_finrank_eq
      (le_inc g.unit W) (by rw [ht,translate_rank hx.ne_zero])
    have hu : (1:E) ∈ W := le_powers g.unit V m hv
    exact pencil_strict hx hw hu (ht.symm.trans he.symm).le
  have hi : V ⊓ (span k {s}*W) = ⊥ := by
    by_contra hn
    obtain ⟨x,hx',hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
    have hxv : span k {x}*V ≤ V := by
      apply le_trans _ hm
      have ht : span k {x} ≤ V := by rw [span_singleton_le_iff_mem];exact hx'.1
      exact mul_le.mpr fun _ ha _ hb => mul_mem_mul (ht ha) hb
    let := Module.Finite.iff_fg.mpr hV
    have he := Submodule.eq_of_le_of_finrank_eq hxv (translate_rank hne V)
    apply hs
    conv_lhs => rw [← he]
    have ht : span k {x} ≤ span k {s}*W := by rw [span_singleton_le_iff_mem];exact hx'.2
    have hm' : W*V ≤ W := by
      unfold W
      rw [mul_assoc]
      exact mul_le.mpr fun _ ha _ hb => mul_mem_mul ha (hm hb)
    calc
      _ ≤ (span k {s}*W)*V := mul_le.mpr fun _ ha _ hb => mul_mem_mul (ht ha) hb
      _ ≤ _ := by rw [mul_assoc];exact mul_le.mpr fun _ ha _ hb => mul_mem_mul ha (hm' hb)
  let := Module.Finite.iff_fg.mpr hV
  let := Module.Finite.iff_fg.mpr ((fg_span_singleton s).mul hw)
  have he := finrank_sup_add_finrank_inf_eq V (span k {s}*W)
  rw [hi,finrank_bot,add_zero,translate_rank hx.ne_zero] at he
  change finrank k ↥(S*W) ≤ finrank k W+n at h
  have h₁ : V ⊔ span k {s}*W ≤ S*W := sup_le
    ((le_powers g.unit V m).trans (le_inc g.unit W)) hh
  have h₂ := finrank_mono h₁
  omega
theorem Growth.rank (g : Growth A d) (hx : Transcendental k s)
    (gs : Growth (pencil k s) n) : finrank k A ≤ n+d := by
  obtain ⟨V,hV,hm⟩ := g.closed
  have ht := closed_rank hx gs hV.finite hV.unit hm
  let := Module.Finite.iff_fg.mpr (g.finite.mul hV.finite)
  have ha : A ≤ A*V := by rw [mul_comm];exact le_inc hV.unit A
  exact (finrank_mono ha).trans (hV.step.trans (Nat.add_le_add_right ht d))
end Iris71.Height
end
end

/- IrisCurveTower -/
section
noncomputable section
set_option maxHeartbeats 1250000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Height
open Module Submodule
variable {k E L : Type} [Field k] [Field E] [Field L] [Algebra k E] [Algebra k L]
variable {A U : Submodule k E} {V : Submodule k L} {d n : ℕ}
theorem product_finrank (f : E →ₐ[k] L) (u : U.FG) (b : Fin n → L) :
    finrank k ↥(U.map f.toLinearMap * span k (Set.range b)) ≤ finrank k U*n := by
  let := Module.Finite.iff_fg.mpr u
  let a := Module.finBasis k U
  let q := fun i => (a i).val
  have he : span k (Set.range q) = U := by
    have ht : Set.range q = U.subtype '' Set.range a := by
      rw [← Set.range_comp];rfl
    rw [ht,← Submodule.map_span,a.span_eq,Submodule.map_top,U.range_subtype]
  let g := fun i : Fin (finrank k U) × Fin n => f (q i.1) * b i.2
  have hs : U.map f.toLinearMap * span k (Set.range b) ≤ span k (Set.range g) := by
    have hq := congrArg (fun W : Submodule k E => W.map f.toLinearMap) he
    change (span k (Set.range q)).map f.toLinearMap = U.map f.toLinearMap at hq
    rw [← hq,Submodule.map_span,← Set.range_comp,span_mul_span]
    apply span_mono
    rintro _ ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
    exact ⟨(i,j),rfl⟩
  let := Module.Finite.iff_fg.mpr (fg_span (R:=k) (Set.finite_range g))
  apply (finrank_mono hs).trans
  apply (finrank_span_le_ncard _ (Set.finite_range g)).trans
  simpa [Nat.card_prod] using Finite.card_range_le g
variable [Algebra E L] [IsScalarTower k E L]
theorem basis_cover (b : Basis (Fin n) E L) (hv : V.FG) :
    ∃ U : Submodule k E, U.FG ∧ V ≤ U.map (IsScalarTower.toAlgHom k E L).toLinearMap *
      span k (Set.range b) := by
  let f := IsScalarTower.toAlgHom k E L
  induction V,hv using Submodule.fg_induction with
  | singleton x =>
    let q := fun i => b.repr x i
    refine ⟨span k (Set.range q),fg_span (Set.finite_range q),?_⟩
    rw [span_singleton_le_iff_mem,← b.sum_repr x]
    apply Submodule.sum_mem
    intro i _
    rw [Algebra.smul_def]
    exact mul_mem_mul (show algebraMap E L (b.repr x i) ∈ (span k (Set.range q)).map f.toLinearMap
      from ⟨q i,subset_span (Set.mem_range_self _),rfl⟩) (subset_span (Set.mem_range_self _))
  | sup A B ha hb ia ib =>
    obtain ⟨U,hu,h₁⟩ := ia
    obtain ⟨W,hw,h₂⟩ := ib
    exact ⟨U ⊔ W,hu.sup hw,by rw [Submodule.map_sup,Submodule.sup_mul]; exact sup_le_sup h₁ h₂⟩
theorem Growth.extend [Module.Finite E L] (h : Growth A d) :
    Growth (A.map (IsScalarTower.toAlgHom k E L).toLinearMap) (d*finrank E L) := by
  let f := IsScalarTower.toAlgHom k E L
  let b := Module.finBasis E L
  refine ⟨h.finite.map _,⟨1,h.unit,map_one f⟩,?_⟩
  intro V hv
  obtain ⟨U,hu,hs⟩ := basis_cover b hv
  obtain ⟨r,hr⟩ := h.bound U hu
  refine ⟨r*finrank E L,?_⟩
  intro m
  have he : (A.map f.toLinearMap)^m * V ≤
      (A^m * U).map f.toLinearMap * span k (Set.range b) := by
    rw [Submodule.map_mul,Submodule.map_pow,mul_assoc]
    exact mul_le.mpr fun _ ha _ hv => mul_mem_mul ha (hs hv)
  have hU := (h.finite.pow m).mul hu
  let := Module.Finite.iff_fg.mpr ((hU.map f.toLinearMap).mul (fg_span (R:=k) (Set.finite_range b)))
  exact (finrank_mono he).trans ((product_finrank f hU b).trans
    ((Nat.mul_le_mul_right (finrank E L) (hr m)).trans (by rw [Nat.add_mul,Nat.mul_assoc])))
end Iris71.Height
end
end

/- IrisCurveConj -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Height
open Module Submodule
variable {k E L D : Type} [Field k] [Field E] [Field L] [Field D] [Algebra k E] [Algebra k L]
variable {A : Submodule k E} {d n : ℕ}
theorem Growth.one : Growth (1 : Submodule k E) 0 := by
  refine ⟨?_,Submodule.mem_one.mpr ⟨1,map_one _⟩,?_⟩
  · rw [Submodule.one_eq_span];exact fg_span_singleton _
  · intro U _
    exact ⟨finrank k U,fun m => by rw [one_pow,one_mul,Nat.mul_zero,Nat.zero_add]⟩
variable {ι : Type} {V : ι → Submodule k E}
theorem Growth.prod (s : Finset ι) (h : ∀ i, Growth (V i) d) :
    Growth (∏ i ∈ s, V i) (s.card*d) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.prod_empty,Finset.card_empty,Nat.zero_mul];exact Growth.one
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.card_insert_of_notMem hi,Nat.succ_mul,Nat.add_comm]
    exact (h i).mul ih
theorem prod_mem (s : Finset ι) {v : ι → E} (h : ∀ i, v i ∈ V i) :
    ∏ i ∈ s, v i ∈ ∏ i ∈ s, V i := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.prod_empty,Finset.prod_empty];exact Submodule.mem_one.mpr ⟨1,map_one _⟩
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi]
    exact mul_mem_mul (h i) ih
theorem det_mem [Fintype ι] [DecidableEq ι] {M : Matrix ι ι E} (h : ∀ i j, M i j ∈ V i) :
    M.det ∈ ∏ i, V i := by
  rw [← Matrix.det_transpose M,Matrix.det_apply]
  apply Submodule.sum_mem
  intro σ _
  rw [Units.smul_def]
  exact zsmul_mem (prod_mem _ (fun i => h i (σ i))) _
variable [Algebra k D] [Algebra D E] [Algebra D L] [IsScalarTower k D E] [IsScalarTower k D L]
variable [Module.Finite D E] [Module.Finite D L]
theorem Growth.conjugate (h : Growth A d) (f : E →ₐ[D] L) :
    Growth (A.map (f.restrictScalars k).toLinearMap)
      (d*(finrank D L / finrank D E)) := by
  let : Algebra E L := f.toAlgebra
  let : IsScalarTower D E L := IsScalarTower.of_algebraMap_eq fun x => (f.commutes x).symm
  let : IsScalarTower k E L := IsScalarTower.of_algebraMap_eq fun x =>
    ((f.restrictScalars k).commutes x).symm
  let : Module.Finite E L := Module.Finite.of_restrictScalars_finite D E L
  rw [← finrank_mul_finrank D E L,Nat.mul_div_cancel_left _ finrank_pos]
  exact h.extend
theorem Growth.conjugate_product [Fintype ι] (h : Growth A d) (f : ι → E →ₐ[D] L) :
    Growth (∏ i, A.map ((f i).restrictScalars k).toLinearMap)
      (Fintype.card ι*(d*(finrank D L / finrank D E))) := by
  simpa only [Finset.card_univ] using
    Growth.prod Finset.univ (fun i => h.conjugate (f i))
end Iris71.Height
end
end

/- IrisSpecialImage -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Height
open Module Submodule
variable {k E F : Type} [Field k] [Field E] [Field F] [Algebra k E] [Algebra k F]
variable {A U V W «Z» : Submodule k E} {d m n : ℕ} {s : E} {φ : E →ₗ[k] F}
theorem Growth.pow (g : Growth A d) (m : ℕ) : Growth (A^m) (m*d) := by
  induction m with
  | zero => rw [pow_zero,Nat.zero_mul];exact Growth.one
  | succ m ih => rw [pow_succ,Nat.succ_mul];exact ih.mul g
theorem image_nullity (φ : E →ₗ[k] F) (hu : U.FG) :
    finrank k ↥(U.map φ) + finrank k ↥(U ⊓ LinearMap.ker φ) = finrank k U := by
  let := Module.Finite.iff_fg.mpr hu
  have hh := LinearMap.finrank_range_add_finrank_ker (φ.domRestrict U)
  rw [LinearMap.range_domRestrict] at hh
  have he := (Submodule.equivMapOfInjective U.subtype U.subtype_injective
    (LinearMap.ker (φ.domRestrict U))).finrank_eq
  have hk : (LinearMap.ker (φ.domRestrict U)).map U.subtype = U ⊓ LinearMap.ker φ := by
    change ((LinearMap.ker φ).comap U.subtype).map U.subtype = _
    rw [Submodule.map_comap_eq,U.range_subtype,inf_comm]
  rw [hk] at he
  rwa [← he]
theorem image_compare (φ : E →ₗ[k] F) (hu : U.FG) (hv : V.FG) (hl : U ≤ V) :
    finrank k ↥(V.map φ) + finrank k U ≤ finrank k ↥(U.map φ) + finrank k V := by
  let := Module.Finite.iff_fg.mpr hv
  have hi : U ⊓ LinearMap.ker φ ≤ V ⊓ LinearMap.ker φ := inf_le_inf hl le_rfl
  have h := finrank_mono hi
  have h₁ := image_nullity φ hu
  have h₂ := image_nullity φ hv
  omega
theorem image_gap (hw : W.FG) (hz : «Z».FG) (ha : A.FG)
    (h₁ : W ≤ A) (h₂ : «Z» ≤ A) (h₃ : «Z» ≤ LinearMap.ker φ)
    (h₄ : finrank k A ≤ finrank k «Z» + finrank k W) :
    finrank k ↥(A.map φ) ≤ finrank k ↥(W.map φ) + finrank k ↥(W ⊓ «Z») := by
  have hi := image_compare φ (hw.sup hz) ha (sup_le h₁ h₂)
  have hz' : «Z».map φ = ⊥ := by
    apply bot_unique
    rintro _ ⟨z,hz,rfl⟩
    exact (show φ z = 0 from h₃ hz)
  rw [Submodule.map_sup,hz',sup_bot_eq] at hi
  let := Module.Finite.iff_fg.mpr hw
  let := Module.Finite.iff_fg.mpr hz
  have hh := finrank_sup_add_finrank_inf_eq W «Z»
  rw [inf_comm W «Z»] at hh
  rw [inf_comm W «Z»]
  omega
variable {f : E} {M : Submodule k E}
theorem pow_inside (hl : A*M ≤ M) (h : V ≤ M) (m : ℕ) : A^m*V ≤ M := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    rw [pow_succ',mul_assoc]
    exact mul_le.mpr fun _ ha _ hx => hl (mul_mem_mul ha (ih hx))
theorem Growth.image (g : Growth A n) (hf : f ≠ 0) (hf' : f ∈ A)
    (hl : A*M ≤ M) (hk : span k {f}*M ≤ LinearMap.ker φ)
    (hw : W.FG) (hw' : W ≤ M) (hn : n ≤ finrank k W)
    (hv : V.FG) (hv' : V ≤ M) (he : V.map φ = ⊤) :
    finrank k F ≤ finrank k ↥(W.map φ) + finrank k ↥(W ⊓ (span k {f}*M)) := by
  obtain ⟨m,hm⟩ := g.step (hw.sup hv)
  let B := A^m*(W ⊔ V)
  have hb : B.FG := (g.finite.pow _).mul (hw.sup hv)
  have hi : W ⊔ V ≤ A*B := (le_powers g.unit _ m).trans (le_inc g.unit B)
  have hi' : (A*B).map φ = ⊤ :=
    top_unique (he.symm.le.trans (Submodule.map_mono (le_trans le_sup_right hi)))
  have hB : B ≤ M := pow_inside hl (sup_le hw' hv') _
  have hZ : span k {f}*B ≤ span k {f}*M :=
    mul_le.mpr fun _ ha _ hx => mul_mem_mul ha (hB hx)
  have hf₁ : span k {f} ≤ A := by rwa [span_singleton_le_iff_mem]
  have hf₂ : span k {f}*B ≤ A*B := mul_le.mpr fun _ ha _ hx => mul_mem_mul (hf₁ ha) hx
  have hh := image_gap hw ((fg_span_singleton f).mul hb) (g.finite.mul hb)
    (le_trans le_sup_left hi) hf₂ (hZ.trans hk)
    (by rw [translate_rank hf];exact hm.trans (Nat.add_le_add_left hn _))
  rw [hi',finrank_top] at hh
  let := Module.Finite.iff_fg.mpr hw
  exact hh.trans (Nat.add_le_add_left (finrank_mono (inf_le_inf le_rfl hZ)) _)
end Iris71.Height
end
end

/- IrisSpecialMask -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Height
open Module Submodule
variable {k E : Type} [Field k] [Field E] [Algebra k E]
variable {A S U V W T M : Submodule k E} {d m n : ℕ} {s : E}
theorem prod_mono (h : U ≤ V) (h' : W ≤ T) : U*W ≤ V*T :=
  mul_le.mpr fun _ hx _ hy => mul_mem_mul (h hx) (h' hy)
theorem pow_increase (h : (1:E) ∈ S) (hl : m ≤ n) : S^m ≤ S^n := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [pow_add,mul_comm]
  exact le_powers h _ _
theorem Growth.mask (g : Growth A d) (hT : T.FG) (hv : V.FG) (h₁ : (1:E) ∈ V)
    (h : T*V ≤ A*V) : Growth (A ⊔ T) d := by
  have hm (m : ℕ) : (A ⊔ T)^m * V = A^m * V := by
    induction m with
    | zero => rw [pow_zero,pow_zero]
    | succ m ih =>
      rw [pow_succ',mul_assoc,ih,mul_left_comm (A ⊔ T),Submodule.sup_mul,sup_eq_left.mpr h,
        ← mul_assoc,← pow_succ]
  refine ⟨g.finite.sup hT,mem_sup_left g.unit,?_⟩
  intro U hu
  obtain ⟨b,hb⟩ := g.bound _ (hv.mul hu)
  refine ⟨b,?_⟩
  intro m
  have hh : (A ⊔ T)^m*U ≤ A^m*(V*U) := by
    rw [← mul_assoc,← hm,mul_assoc]
    exact prod_mono le_rfl (le_inc h₁ _)
  let := Module.Finite.iff_fg.mpr ((g.finite.pow m).mul (hv.mul hu))
  exact (finrank_mono hh).trans (hb m)
theorem stable_rec (h₁ : (1:E) ∈ S) (h : S*T ≤ T ⊔ A) (n : ℕ) :
    S^n*T ≤ T ⊔ S^n*A := by
  induction n with
  | zero => rw [pow_zero,one_mul];exact le_sup_left
  | succ n ih =>
    rw [pow_succ',mul_assoc,mul_assoc]
    refine le_trans (prod_mono le_rfl ih) ?_
    rw [Submodule.mul_sup]
    exact sup_le (h.trans (sup_le_sup le_rfl ((le_powers h₁ A n).trans (le_inc h₁ _)))) le_sup_right
theorem Growth.stabilize (g : Growth A d) (hT : T.FG) (hv : V.FG) (h₁ : (1:E) ∈ V)
    (hs : (1:E) ∈ S) (hs' : S.FG) (h : S*T ≤ T ⊔ A) (hb : T*V ≤ S^n*(A*V)) :
    Growth (A ⊔ T) d := by
  apply g.mask hT ((hs'.pow n).mul hv) (le_powers hs V n h₁)
  rw [mul_left_comm,← mul_assoc,mul_left_comm A]
  refine le_trans (prod_mono (stable_rec hs h n) le_rfl) ?_
  rw [Submodule.sup_mul,mul_assoc]
  exact sup_le hb le_rfl
def Covered (S B V : Submodule k E) (x : E) : Prop :=
  ∃ n : ℕ, ∀ y ∈ V, x*y ∈ S^n * B
theorem cover_finite (h₁ : (1:E) ∈ S) (ht : T.FG) (h : ∀ x ∈ T, Covered S U V x) :
    ∃ n : ℕ, T*V ≤ S^n*U := by
  induction T,ht using Submodule.fg_induction with
  | singleton x =>
    obtain ⟨m,hm⟩ := h x (mem_span_singleton_self x)
    refine ⟨m,?_⟩
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_span_singleton_mul.mp hz
    exact hm y hy
  | sup T W hT hW ih ih' =>
    obtain ⟨m,hm⟩ := ih fun x hx => h x (mem_sup_left hx)
    obtain ⟨n,hn⟩ := ih' fun x hx => h x (mem_sup_right hx)
    rw [Submodule.sup_mul]
    exact ⟨m+n,sup_le (hm.trans (prod_mono (pow_increase h₁ (Nat.le_add_right m n)) le_rfl))
      (hn.trans (prod_mono (pow_increase h₁ (Nat.le_add_left n m)) le_rfl))⟩
def room (S B V : Submodule k E) (h₁ : (1:E) ∈ S) : Submodule k E where
  carrier := {x | Covered S B V x}
  zero_mem' := ⟨0,fun _ _ => by simp⟩
  add_mem' := by
    rintro x y ⟨m,hx⟩ ⟨n,hy⟩
    refine ⟨m+n,?_⟩
    intro z hz
    rw [add_mul]
    exact add_mem (prod_mono (pow_increase h₁ (Nat.le_add_right m n)) le_rfl (hx z hz))
      (prod_mono (pow_increase h₁ (Nat.le_add_left n m)) le_rfl (hy z hz))
  smul_mem' := by
    rintro c x ⟨m,hx⟩
    exact ⟨m,fun z hz => by rw [smul_mul_assoc];exact smul_mem _ _ (hx z hz)⟩
theorem room_stable (hs : (1:E) ∈ S) (B V : Submodule k E) :
    S * room S B V hs ≤ room S B V hs := by
  apply mul_le.mpr
  rintro x hx y ⟨m,hy⟩
  refine ⟨m+1,?_⟩
  intro z hz
  rw [mul_assoc,pow_succ',mul_assoc]
  exact mul_mem_mul hx (hy _ hz)
end Iris71.Height
end
end

/- IrisSpecialShift -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Height
open Module Submodule Iris71.Descent
variable {k E : Type} [Field k] [Field E] [Algebra k E]
variable {U : Submodule k E} {p n : ℕ} {s : E}
theorem seg_first (k : Type) [Field k] [Algebra k E] (s : E) :
    seg k s 1 = 1 := by
  rw [Submodule.one_eq_span]
  refine le_antisymm (span_le.mpr ?_) ?_
  · rintro _ ⟨i,rfl⟩
    rw [Subsingleton.elim i (0:Fin 1)]
    exact pow_zero s ▸ mem_span_singleton_self _
  · rw [span_singleton_le_iff_mem];exact seg_one k s (by decide)
theorem shift (k : Type) [Field k] [Algebra k E] (s : E) (p : ℕ) :
    pencil k s * seg k s p ≤ seg k s (p+1) := by
  rw [pencil_mul]
  apply sup_le (seg_monotone (by omega))
  unfold seg
  rw [span_mul_span,span_le]
  rintro _ ⟨a,ha,_,⟨j,rfl⟩,rfl⟩
  rw [Set.mem_singleton_iff] at ha
  subst a
  change s*s^j.val ∈ seg k s (p+1)
  rw [← pow_succ']
  exact seg_mem k s (Nat.succ_lt_succ j.isLt)
theorem pencil_pow (k : Type) [Field k] [Algebra k E] (s : E) (m : ℕ) :
    pencil k s^m = seg k s (m+1) := by
  apply le_antisymm
  · induction m with
    | zero => rw [pow_zero,seg_first]
    | succ m ih =>
      rw [pow_succ']
      exact (prod_mono le_rfl ih).trans (shift _ _ _)
  apply span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact pow_increase (pencil_unit k s) (Nat.le_of_lt_succ i.isLt)
    ((pencil k s).pow_mem_pow (pencil_mem k s) i.val)
theorem pencil_pred (hp : 0 < p) (k : Type) [Field k] [Algebra k E] (s : E) :
    pencil k s^(p-1) = seg k s p := by rw [pencil_pow,Nat.sub_add_cancel hp]
theorem graph_block (hp : 0 < p) (s : E) (a : k) :
    seg k s (p+1) ≤ seg k s p ⊔ span k {s^p - algebraMap k E a} := by
  apply span_le.mpr
  rintro _ ⟨i,rfl⟩
  rcases (Nat.le_of_lt_succ i.isLt).eq_or_lt with he|hl
  · change s^i.val ∈ seg k s p ⊔ span k {s^p - algebraMap k E a}
    rw [he]
    have hh : algebraMap k E a ∈ seg k s p := by
      rw [Algebra.algebraMap_eq_smul_one]
      exact smul_mem _ _ (seg_one k s hp)
    simpa only [add_sub_cancel] using add_mem (mem_sup_left hh)
      (mem_sup_right (mem_span_singleton_self (R:=k) (s^p - algebraMap k E a)))
  exact mem_sup_left (seg_mem k s hl)
theorem block_lower (h : Descent.Free k s U n) (hu : U.FG) (m : ℕ) :
    m*n ≤ finrank k ↥(seg k s m * U) := by
  obtain ⟨b,hb,hv⟩ := h m
  have hl : span k (Set.range b) ≤ U*seg k s m := span_le.mpr fun _ ⟨i,hi⟩ => hi ▸ hv i
  let := Module.Finite.iff_fg.mpr (hu.mul (seg_fg k s m))
  have hh := finrank_mono hl
  rw [finrank_span_eq_card hb,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hh
  rwa [mul_comm _ U,Nat.mul_comm]
theorem block_upper (hu : U.FG) (s : E) (m : ℕ) :
    finrank k ↥(seg k s m*U) ≤ m*finrank k U := by
  have hh := block_rank s 1 m hu
  rw [Nat.mul_one,seg_first,mul_one,mul_comm U] at hh
  exact hh
theorem graph_disjoint (hp : 0 < p) (a : k) (h : Descent.Free k s U n)
    (hu : U.FG) (hn : finrank k U = n) :
    (seg k s p*U) ⊓ (span k {s^p-algebraMap k E a}*U) = ⊥ := by
  let W := seg k s p*U
  let «Z» := span k {s^p-algebraMap k E a}*U
  let := Module.Finite.iff_fg.mpr ((seg_fg k s p).mul hu)
  let := Module.Finite.iff_fg.mpr ((fg_span_singleton (s^p-algebraMap k E a)).mul hu)
  have hi : seg k s (p+1)*U ≤ W ⊔ «Z» := by
    have ht := prod_mono (graph_block hp s a) (le_refl U)
    rwa [Submodule.sup_mul] at ht
  have hl := (block_lower h hu (p+1)).trans (finrank_mono hi)
  rw [Nat.succ_mul] at hl
  have hw : finrank k W ≤ p*n := by rw [← hn];exact block_upper hu _ _
  have hz : finrank k «Z» ≤ n := (single_rank _ hu).trans hn.le
  have he := finrank_sup_add_finrank_inf_eq W «Z»
  apply Submodule.finrank_eq_zero.mp
  change finrank k ↥(W ⊓ «Z») = 0
  omega
end Iris71.Height
end
end

/- IrisSpecialLoss -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Height
open Module Submodule Iris71.Descent
variable {k E F : Type} [Field k] [Field E] [Field F] [Algebra k E] [Algebra k F]
variable {U V M W A H S : Submodule k E} {p n d : ℕ} {s f : E} {φ : E →ₗ[k] F}
def quot (f : E) (M W : Submodule k E) : Submodule k E :=
  span k {f⁻¹}*(W ⊓ (span k {f}*M))
theorem mem_quot (hf : f ≠ 0) {x : E} :
    x ∈ quot f M W ↔ x ∈ M ∧ f*x ∈ W := by
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := mem_span_singleton_mul.mp h
    rw [mul_inv_cancel_left₀ hf]
    refine ⟨?_,hy.1⟩
    obtain ⟨z,hz,rfl⟩ := mem_span_singleton_mul.mp hy.2
    rwa [inv_mul_cancel_left₀ hf]
  · rintro ⟨hx,hw⟩
    exact mem_span_singleton_mul.mpr ⟨f*x,⟨hw,mem_span_singleton_mul.mpr ⟨x,hx,rfl⟩⟩,
      inv_mul_cancel_left₀ hf _⟩
theorem quot_disjoint (hf : f ≠ 0) (hd : W ⊓ (span k {f}*U) = ⊥) :
    U ⊓ quot f M W = ⊥ := by
  apply bot_unique
  intro x hx
  have hh : f*x ∈ W ⊓ (span k {f}*U) :=
    ⟨((mem_quot hf).mp hx.2).2,mem_span_singleton_mul.mpr ⟨x,hx.1,rfl⟩⟩
  rw [hd,Submodule.mem_bot,mul_eq_zero] at hh
  exact hh.resolve_left hf
theorem quot_stable (hf : f ≠ 0) (h : S*M ≤ M)
    (hu : U ≤ M) (ha : U ≤ A) (hw : S*W ≤ W ⊔ span k {f}*U) :
    S * quot f M W ≤ quot f M W ⊔ A := by
  apply mul_le.mpr
  intro x hx y hy
  obtain ⟨hy',hy''⟩ := (mem_quot hf).mp hy
  have hh := hw (mul_mem_mul hx hy'')
  obtain ⟨b,hb,c,hc,he⟩ := Submodule.mem_sup.mp hh
  obtain ⟨z,hz,rfl⟩ := mem_span_singleton_mul.mp hc
  refine Submodule.mem_sup.mpr ⟨x*y-z,(mem_quot hf).mpr ?_,z,ha hz,sub_add_cancel _ _⟩
  refine ⟨sub_mem (h (mul_mem_mul hx hy')) (hu hz),?_⟩
  rw [mul_sub,mul_left_comm f x,← he,add_sub_cancel_right]
  exact hb
theorem Growth.loss (g : Growth A d) (hx : Transcendental k s)
    (gs : Growth (pencil k s) n) (hp : 0 < p) (a : k)
    (hf : f = s^p-algebraMap k E a) (hf' : f ≠ 0)
    (hu : U.FG) (hn : finrank k U = n) (hc : Descent.Free k s U n) (ha : U ≤ A)
    (hm : pencil k s*M ≤ M) (hU : U ≤ M) (hk : span k {f}*M ≤ LinearMap.ker φ)
    (hh : H.FG) (hh' : H ≤ M) (hH : H.map φ = ⊤)
    (hv : V.FG) (hv' : (1:E) ∈ V) (hV : ∀ x ∈ M, Covered (pencil k s) (A*V) V x) :
    finrank k F ≤ finrank k ↥((seg k s p*U).map φ)+d := by
  let W := seg k s p*U
  let T := quot f M W
  have hW : W.FG := (seg_fg k s _).mul hu
  let := Module.Finite.iff_fg.mpr hW
  have hT : T.FG := (fg_span_singleton _).mul (FG.of_finite (N:=W ⊓ span k {f}*M))
  have h₁ : f ∈ pencil k s^p := by
    rw [hf,pencil_pow]
    apply sub_mem (seg_mem k s (Nat.lt_succ_self p))
    rw [Algebra.algebraMap_eq_smul_one]
    exact smul_mem _ _ (seg_one k s (by omega))
  have h₂ : pencil k s^p * M ≤ M := pow_inside hm le_rfl _
  have h₃ : W ≤ M := by
    unfold W
    rw [← pencil_pred hp]
    exact pow_inside hm hU _
  have hi := (gs.pow p).image hf' h₁ h₂ hk hW h₃ (block_lower hc hu _) hh hh' hH
  have h₄ : pencil k s*W ≤ W ⊔ span k {f}*U := by
    unfold W
    rw [← mul_assoc,hf,← Submodule.sup_mul]
    exact prod_mono ((shift k s p).trans (graph_block hp s a)) le_rfl
  have hs := quot_stable hf' hm hU ha h₄
  obtain ⟨l,hl⟩ := cover_finite gs.unit hT fun x h => hV x ((mem_quot hf').mp h).1
  have hg := g.stabilize hT hv hv' gs.unit gs.finite hs hl
  have hd : U ⊓ T = ⊥ := quot_disjoint hf' (by rw [hf];exact graph_disjoint hp a hc hu hn)
  let := Module.Finite.iff_fg.mpr hu
  let := Module.Finite.iff_fg.mpr hT
  let := Module.Finite.iff_fg.mpr hg.finite
  have hb := (finrank_mono (sup_le_sup ha (le_refl T))).trans (hg.rank hx gs)
  have he := finrank_sup_add_finrank_inf_eq U T
  rw [hd,finrank_bot,hn] at he
  have ht : finrank k T = finrank k ↥(W ⊓ span k {f}*M) :=
    translate_rank (inv_ne_zero hf') _
  exact hi.trans (Nat.add_le_add_left (ht.symm.le.trans (by omega)) _)
end Iris71.Height
end
end

/- IrisCurvePrimitive -/
section
set_option maxHeartbeats 1250000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Height
open Polynomial Submodule
variable {k ι : Type} [Field k] [Fintype ι]
variable {d m : ℕ} {f p q r : k[X]}
theorem short_quotient (hd : d = f.natDegree) (hp : 0 < d) (hm : 0 < m)
    (hr : r.natDegree < d+m) (hl : f*q + r = p) (ht : p.natDegree < d + m) :
    q.natDegree < m := by
  by_cases hq : q = 0
  · simpa [hq] using hm
  have hf : f ≠ 0 := by intro he;rw [he,natDegree_zero] at hd;omega
  have hs := natDegree_sub_le p r
  rw [← eq_sub_iff_add_eq.mpr hl,natDegree_mul hf hq] at hs
  omega
theorem short_div (hd : d = f.natDegree) (hp : 0 < d) (hm : 0 < m) (h : d ≤ m)
    (ht : p.natDegree < d+m) : (p/f).natDegree < m := by
  have hr := (natDegree_mod_lt p (show f.natDegree ≠ 0 by omega)).trans_le (hd ▸ h)
  exact short_quotient hd hp hm (hr.trans_le (Nat.le_add_left _ _)) (EuclideanDomain.div_add_mod p f) ht
theorem primitive_short {P : ι → k[X]} (H : Ideal.span (Set.range P) = ⊤)
    (i₀ : ι) (hd : d = (P i₀).natDegree) (hp : 0 < d)
    (hb : ∀ i, (P i).natDegree ≤ d)
    (U : Submodule k k[X]) (hU : ∀ i, ∀ r : k[X], r.natDegree < d → P i * r ∈ U)
    (ht : p.natDegree < d+d) : p ∈ U := by
  obtain ⟨c,hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp
    (show p ∈ Ideal.span (Set.range P) by rw [H];trivial)
  let f := P i₀
  let a := fun i => c i % f
  let b := fun i => c i / f
  let q := ∑ i, b i * P i
  let r := ∑ i, P i * a i
  have ha (i : ι) : (a i).natDegree < d := by
    rw [hd]
    exact natDegree_mod_lt (c i) (show (P i₀).natDegree ≠ 0 by omega)
  have hr : r.natDegree < d+d := by
    refine lt_of_le_of_lt (natDegree_sum_le _ _) ?_
    apply Finset.sup_lt_iff (by omega : 0 < d+d) |>.mpr
    intro i _
    exact natDegree_mul_le.trans_lt (Nat.add_lt_add_of_le_of_lt (hb i) (ha i))
  have he : f*q + r = p := by
    unfold q r
    rw [Finset.mul_sum,← Finset.sum_add_distrib,← hc]
    apply Finset.sum_congr rfl
    intro i _
    have hh : f*b i + a i = c i := EuclideanDomain.div_add_mod _ _
    rw [mul_comm (P i),← mul_assoc,← add_mul,hh]
  have hq := short_quotient hd hp (by omega : 0 < d) hr he ht
  rw [← he]
  apply add_mem (hU i₀ q hq)
  exact Submodule.sum_mem _ (fun i _ => hU i _ (ha i))
end Iris71.Height
end
end

/- IrisCurveLower -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Height
open Module Submodule Polynomial
open Iris71.Descent
variable {k D L ι : Type} [Field k] [Field D] [Field L] [Fintype ι] [Algebra k L]
variable {s a : L} {A : Submodule k L} {d m : ℕ} {P : ι → k[X]}
theorem seg_eval (s : L) {p : k[X]} (hp : p.natDegree < d) : aeval s p ∈ seg k s d := by
  rw [← sum_monomial_eq p]
  unfold Polynomial.sum
  rw [map_sum]
  apply Submodule.sum_mem
  intro i hi
  rw [aeval_monomial,← Algebra.smul_def]
  exact smul_mem _ _ (seg_mem k s ((le_natDegree_of_mem_supp i hi).trans_lt hp))
theorem tuple_growth (h : Ideal.span (Set.range P) = ⊤) (i : ι) (hd : d = (P i).natDegree)
    (hp : 0 < d) (hb : ∀ j, (P j).natDegree ≤ d)
    (hm : ∀ j, a*aeval s (P j) ∈ A) (m : ℕ) {p : k[X]} (ht : p.natDegree < (m+1)*d) :
    a^m*aeval s p ∈ A^m*seg k s d := by
  induction m generalizing p with
  | zero =>
    rw [pow_zero,one_mul,pow_zero,one_mul]
    exact seg_eval s (by simpa using ht)
  | succ m ih =>
    let q := p / P i
    let r := p % P i
    have hr : r.natDegree < d := hd.symm ▸ natDegree_mod_lt p (show (P i).natDegree ≠ 0 by omega)
    have hv : d ≤ (m+1)*d := by rw [Nat.succ_mul];omega
    have hq : q.natDegree < (m+1)*d :=
      short_div hd hp (hp.trans_le hv) hv (by rwa [add_comm,← Nat.succ_mul])
    have he : P i*q + r = p := EuclideanDomain.div_add_mod _ _
    let W := A^(m+1)*seg k s d
    let U := W.comap ((LinearMap.mulLeft k (a^(m+1))).comp (aeval s).toLinearMap)
    have hy (j : ι) (v : k[X]) (h : v.natDegree < (m+1)*d) : P j * v ∈ U := by
      change a^(m+1)*aeval s (P j*v) ∈ A^(m+1)*seg k s d
      rw [map_mul,pow_succ' a,pow_succ' A,mul_assoc A,mul_mul_mul_comm a]
      exact mul_mem_mul (hm j) (ih h)
    change p ∈ U
    rw [← he]
    apply add_mem (hy i _ hq)
    exact primitive_short h i hd hp hb U (fun j v h => hy j v (h.trans_le hv)) (by omega)
theorem tuple_span (h : Ideal.span (Set.range P) = ⊤) (i : ι) (hd : d = (P i).natDegree)
    (hp : 0 < d) (hb : ∀ j, (P j).natDegree ≤ d)
    (hm : ∀ j, a*aeval s (P j) ∈ A) (m : ℕ) :
    span k {a^m} * seg k s ((m+1)*d) ≤ A^m*seg k s d := by
  intro x hx
  obtain ⟨r,hr,rfl⟩ := mem_span_singleton_mul.mp hx
  have ht : seg k s ((m+1)*d) ≤ (A^m*seg k s d).comap (LinearMap.mulLeft k (a^m)) := by
    apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    change a^m*s^j.val ∈ A^m*seg k s d
    simpa only [map_pow,aeval_X] using tuple_growth h i hd hp hb hm m
      (p:=Polynomial.X^j.val) (by rw [natDegree_X_pow];exact j.isLt)
  exact ht hr
end Iris71.Height
end
end

/- IrisSpecialTail -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Height
open Module Submodule Polynomial Iris71.Descent
variable {k E F : Type} [Field k] [Field E] [Field F] [Algebra k E] [Algebra k F]
variable {m d : ℕ} {s y : E} {Q : Fin m → k[X]}
def tail (Q : Fin m → k[X]) (s y : E) (j : Fin m) : E :=
  ∑ i, if j.val ≤ i.val then aeval s (Q i)*y^(i.val-j.val+1) else 0
theorem tail_short (Q : Fin m → k[X]) (s y : E) (j : Fin m)
    (hQ : ∀ i, (Q i).natDegree ≤ d) (u : Fin m) (hu : u.val+1 < j.val) :
    tail Q s y j * y^u.val ∈ seg k s (d+1)*seg k y m := by
  rw [tail,Finset.sum_mul]
  apply Submodule.sum_mem
  intro i _
  split
  · rw [mul_assoc,← pow_add]
    exact mul_mem_mul (seg_eval _ (Nat.lt_succ_of_le (hQ i))) (seg_mem _ _ (by omega))
  rw [zero_mul];exact zero_mem _
theorem tail_long (h : ∑ i, aeval s (Q i)*y^i.val = 0)
    (hQ : ∀ i, (Q i).natDegree ≤ d) (j u : Fin m) (hu : j.val ≤ u.val+1) :
    tail Q s y j * y^u.val ∈ seg k s (d+1)*seg k y m := by
  let b := fun i : Fin m => if i.val < j.val then aeval s (Q i)*y^(i.val+(u.val+1-j.val)) else 0
  have hb : ∑ i, b i ∈ seg k s (d+1)*seg k y m := by
    apply Submodule.sum_mem
    intro i _
    unfold b
    split
    · exact mul_mem_mul (seg_eval _ (Nat.lt_succ_of_le (hQ i))) (seg_mem _ _ (by omega))
    exact zero_mem _
  have he : tail Q s y j * y^u.val + ∑ i, b i = 0 := by
    rw [tail,Finset.sum_mul,← Finset.sum_add_distrib]
    conv_rhs => rw [← zero_mul (y^(u.val+1-j.val)),← h,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    unfold b
    rcases lt_or_ge i.val j.val with h'|h'
    · rw [ite_eq_right h'.not_ge,zero_mul,zero_add,ite_eq_left h',mul_assoc,← pow_add]
    rw [ite_eq_left h',ite_eq_right h'.not_gt,add_zero,mul_assoc,mul_assoc,← pow_add,← pow_add,
      show i.val-j.val+1+u.val=i.val+(u.val+1-j.val) by omega]
  rw [eq_neg_of_add_eq_zero_left he]
  exact neg_mem hb
theorem tail_covered (h : ∑ i, aeval s (Q i)*y^i.val = 0) (j : Fin m) :
    Covered (pencil k s) (seg k y m) (seg k y m) (tail Q s y j) := by
  let d := Finset.univ.sup (fun i => (Q i).natDegree)
  have hQ (i) : (Q i).natDegree ≤ d := Finset.le_sup (f:=fun i => (Q i).natDegree) (Finset.mem_univ i)
  refine ⟨d,?_⟩
  rw [pencil_pow]
  have hl : seg k y m ≤ (seg k s (d+1)*seg k y m).comap (LinearMap.mulLeft k (tail Q s y j)) := by
    apply span_le.mpr
    rintro _ ⟨u,rfl⟩
    rcases lt_or_ge (u.val+1) j.val with hh|hh
    · exact tail_short Q s y j hQ u hh
    exact tail_long h hQ j u hh
  exact fun _ hv => hl hv
theorem tail_eval (s y : E) (j : Fin m)
    (h : ∀ i, j.val < i.val → aeval s (Q i) = 0) :
    tail Q s y j = aeval s (Q j)*y := by
  unfold tail
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · simp
  intro i _ hi
  split
  · rw [h i (by omega),zero_mul]
  rfl
theorem tail_map {R : Type} [CommRing R] [Algebra k R] (f : R →ₐ[k] E)
    (Q : Fin m → k[X]) (s y : R) (j : Fin m) :
    f (∑ i, if j.val ≤ i.val then aeval s (Q i)*y^(i.val-j.val+1) else 0) =
      tail Q (f s) (f y) j := by
  rw [map_sum,tail]
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp [aeval_algHom_apply]
end Iris71.Height
end
end

/- IrisCurveClear -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Height
open Module Submodule Polynomial Iris71.Descent
variable {k D ι : Type} [Field k] [Field D] [Fintype ι] [Algebra k D]
variable {x : D} {m : ℕ} {c : ι → D} {i : ι}
theorem eval_seg {a : D} (ha : a ∈ seg k x m) : ∃ p : k[X], aeval x p = a := by
  have hl : seg k x m ≤ LinearMap.range (aeval (R:=k) x).toLinearMap := by
    apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact ⟨Polynomial.X^j.val,by simp⟩
  exact hl ha
theorem primitive_tuple_aux (P : ι → k[X]) (hi : P i ≠ 0) :
    ∃ g : k[X], g ≠ 0 ∧ ∃ Q : ι → k[X], Ideal.span (Set.range Q) = ⊤ ∧ ∀ j, P j = g*Q j := by
  let I := Ideal.span (Set.range P)
  let g := IsPrincipal.generator I
  have hs (j : ι) : g ∣ P j :=
    (IsPrincipal.mem_iff_generator_dvd _).mp (Ideal.subset_span (Set.mem_range_self _))
  choose Q hQ using hs
  have hg : g ≠ 0 := by intro hz;exact hi (by rw [hQ,hz,zero_mul])
  refine ⟨g,hg,Q,?_,hQ⟩
  obtain ⟨u,hu⟩ := Ideal.mem_span_range_iff_exists_fun.mp (IsPrincipal.generator_mem I)
  apply (Ideal.eq_top_iff_one _).mpr
  apply Ideal.mem_span_range_iff_exists_fun.mpr
  refine ⟨u,mul_left_cancel₀ hg ?_⟩
  rw [mul_one,Finset.mul_sum]
  exact Eq.trans (Finset.sum_congr rfl fun j _ => by rw [mul_left_comm,← hQ]) hu
theorem primitive_tuple (hx : Transcendental k x) (hf : Fractions k D x) (hi : c i ≠ 0) :
    ∃ (a : D) (Q : ι → k[X]), a ≠ 0 ∧ Ideal.span (Set.range Q) = ⊤ ∧
      ∀ j, aeval x (Q j) = a*c j := by
  have h (z : D) : Admits x (1 : Submodule k D) z := by
    obtain ⟨a,m,ha,hm,ha',hz⟩ := hf z
    exact ⟨a,m,ha,hm,ha',by simpa using hz⟩
  obtain ⟨a,m,ha,_,_,hz⟩ := Descent.clear (fg_span (R:=k) (Set.finite_range c)) fun z _ => h z
  have hp (j : ι) : ∃ p : k[X], aeval x p = a*c j :=
    eval_seg (m:=m) (by simpa using hz _ (subset_span (Set.mem_range_self j)))
  choose P hP using hp
  have h₀ : P i ≠ 0 := by
    intro hz;exact mul_ne_zero ha hi (by rw [← hP,hz,map_zero])
  obtain ⟨g,hg,Q,hQ,he⟩ := primitive_tuple_aux P h₀
  have h₁ := (map_ne_zero_iff _ (transcendental_iff_injective.mp hx)).mpr hg
  refine ⟨(aeval x g)⁻¹*a,Q,mul_ne_zero (inv_ne_zero h₁) ha,hQ,?_⟩
  intro j
  rw [mul_assoc,← hP,he,map_mul,inv_mul_cancel_left₀ h₁]
end Iris71.Height
end
end

/- IrisSpecialPoly -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Height
open Module Submodule Polynomial Iris71.Descent
variable {k D E F : Type} [Field k] [Field D] [Field E] [Field F]
variable [Algebra k D] [Algebra k E] [Algebra k F] [Algebra D E] [IsScalarTower k D E]
variable {m : ℕ} {Q : Fin m → k[X]} {x : D} {s : E} {V : Submodule k E}
theorem survives (h : Ideal.span (Set.range Q) = ⊤) (r : F) :
    ∃ j : Fin m, aeval r (Q j) ≠ 0 ∧ ∀ i, j.val < i.val → aeval r (Q i) = 0 := by
  classical
  let I := Finset.univ.filter fun i => aeval r (Q i) ≠ 0
  have hn : I.Nonempty := by
    obtain ⟨a,ha⟩ := Ideal.mem_span_range_iff_exists_fun.mp
      (show (1:k[X]) ∈ Ideal.span (Set.range Q) by rw [h];trivial)
    by_contra hh
    have hz (i : Fin m) : aeval r (Q i) = 0 :=
      by_contra fun hs => hh ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩⟩
    have he := DFunLike.congr_arg (aeval r) ha
    simp [hz] at he
  obtain ⟨j,hj,hm⟩ := Finset.exists_max_image I Fin.val hn
  refine ⟨j,(Finset.mem_filter.mp hj).2,?_⟩
  intro i hi
  by_contra hz
  exact hi.not_ge (hm i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩))
theorem primitive_eq [Module.Finite D E] (hx : Transcendental k x) (hf : Fractions k D x)
    (y : E) (r : F) :
    ∃ (m : ℕ) (Q : Fin m → k[X]) (j : Fin m), aeval r (Q j) ≠ 0 ∧
      (∀ i, j.val < i.val → aeval r (Q i) = 0) ∧
      ∑ i, aeval (algebraMap D E x) (Q i)*y^i.val = 0 := by
  let P := minpoly D y
  let c := fun i : Fin (P.natDegree+1) => P.coeff i.val
  have hh : c ⟨P.natDegree,Nat.lt_succ_self _⟩ ≠ 0 :=
    leadingCoeff_ne_zero.mpr (minpoly.ne_zero (IsIntegral.of_finite _ _))
  obtain ⟨t,Q,_,hg,hQ⟩ := primitive_tuple hx hf hh
  obtain ⟨j,hj,hs⟩ := survives hg r
  refine ⟨_,Q,j,hj,hs,?_⟩
  have hn : ∑ i, c i • y^i.val = 0 := by
    unfold c
    rw [Fin.sum_univ_eq_sum_range fun i => P.coeff i • y^i,← aeval_eq_sum_range]
    exact minpoly.aeval _ _
  conv_rhs => rw [← smul_zero t,← hn,Finset.smul_sum]
  let e := IsScalarTower.toAlgHom k D E
  apply Finset.sum_congr rfl
  intro i _
  change aeval (e x) _ * _ = _
  rw [aeval_algHom_apply,hQ,← mul_smul,Algebra.smul_def]
  rfl
theorem inverse_poly [Module.Finite k F] (r : F) (P : k[X]) :
    ∃ R : k[X], aeval r R = (aeval r P)⁻¹ := by
  have hi : (aeval r P)⁻¹ ∈ Algebra.adjoin k {r} := by
    have hh : Algebra.adjoin k {aeval r P} ≤ Algebra.adjoin k {r} := by
      apply Algebra.adjoin_le
      rw [Set.singleton_subset_iff,Algebra.adjoin_singleton_eq_range_aeval]
      exact ⟨P,rfl⟩
    exact hh (IsIntegral.of_finite _ _).inv_mem_adjoin
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hi
  exact hi
theorem Covered.polynomial {y : E} (hy : Covered (pencil k s) V V y) (P : k[X]) :
    Covered (pencil k s) V V (aeval s P*y) := by
  obtain ⟨m,hm⟩ := hy
  refine ⟨P.natDegree+m,?_⟩
  intro z hz
  rw [mul_assoc,pow_add,mul_assoc,pencil_pow]
  exact mul_mem_mul (seg_eval s (Nat.lt_succ_self _)) (hm z hz)
end Iris71.Height
end
end
end UnitSky016
