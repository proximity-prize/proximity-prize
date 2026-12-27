-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.TwiceSky007
set_option linter.all false
set_option Elab.async false

namespace Twice
set_option autoImplicit false
set_option Elab.async false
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
end Twice
