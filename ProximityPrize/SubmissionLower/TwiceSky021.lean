-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.TwiceSky009
set_option linter.all false
set_option Elab.async false

namespace Twice
set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasRestrict71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Koala73.Geometry Module
open scoped Classical
variable {σ τ ι K : Type} [Field K] [Fintype τ] [Fintype ι]
variable (e : (τ ⊕ ι) ≃ σ)
variable {A : ι → ℕ} {F : Set (σ →₀ ℕ)} {H : Set (τ →₀ ℕ)}
variable {V : Submodule K (MvPolynomial σ K)} {f : MvPolynomial σ K}
def keep (d : σ →₀ ℕ) : τ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j => d (e (.inl j))
def omitExp (d : σ →₀ ℕ) : ι →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j => d (e (.inr j))
@[simp] theorem keep_at (d : σ →₀ ℕ) (j : τ) : keep e d j = d (e (.inl j)) := rfl
@[simp] theorem omit_at (d : σ →₀ ℕ) (j : ι) : omitExp e d j = d (e (.inr j)) := rfl
theorem generic_monomial (d : σ →₀ ℕ) (c : K) :
    generic e K (monomial d c) =
    monomial (keep e d) (coeffMap K ι (monomial (omitExp e d) c)) := by
  induction d using Finsupp.induction with
  | zero =>
    rw [show keep e 0 = 0 by ext; simp,show omitExp e 0 = 0 by ext; simp]
    simp only [monomial_zero',← algebraMap_eq,AlgHom.commutes]
    rfl
  | single_add i n d _ _ ih =>
    obtain ⟨j,rfl⟩ := e.surjective i
    rw [add_comm,monomial_add_single,map_mul,map_pow,ih]
    cases j with
    | inl j =>
      rw [generic_left,← monomial_add_single]
      have h₁ : keep e (d + Finsupp.single (e (.inl j)) n) =
          keep e d + Finsupp.single j n := by ext i;simp [Finsupp.single_apply]
      have he : omitExp e (d + Finsupp.single (e (.inl j)) n) = omitExp e d := by
        ext i;simp
      rw [he,h₁]
    | inr j =>
      have he : keep e (d + Finsupp.single (e (.inr j)) n) = keep e d := by
        ext i;simp
      have ht : omitExp e (d + Finsupp.single (e (.inr j)) n) =
          omitExp e d + Finsupp.single j n := by
        ext i;simp [Finsupp.single_apply]
      rw [he,ht,monomial_add_single,map_mul,map_pow]
      rw [show MvPolynomial.X (e (.inr j)) = seedPoly e K j from rfl,generic_right,algebraMap_eq,
        ←map_pow,mul_comm,C_mul_monomial,mul_comm]
theorem generic_left_le (h : ∀ d ∈ F, keep e d ∈ H) (hv : V ≤ restrictSupport K F) :
    liftSystem (Param K ι) (generic e K) V ≤ restrictSupport (Param K ι) H := by
  apply Submodule.span_le.mpr
  rintro _ ⟨f,hf,rfl⟩
  simp only [AlgHom.toLinearMap_apply]
  rw [as_sum f,map_sum]
  apply Submodule.sum_mem
  intro d hd
  rw [generic_monomial]
  apply (mem_restrictSupport_iff _).mpr
  intro a ha
  have he := mem_support_iff.mp ha
  rw [coeff_monomial] at he
  split at he
  · subst a
    exact h d ((mem_restrictSupport_iff _).mp (hv hf) hd)
  · contradiction
theorem generic_right_mem (h : ∀ d ∈ F, omitExp e d ∈ cubeSet A)
    (hf : f ∈ restrictSupport K F) (a : τ →₀ ℕ) :
    (generic e K f).coeff a ∈ (cube K A).map (coeffMap K ι).toLinearMap := by
  rw [as_sum f,map_sum,coeff_sum]
  apply Submodule.sum_mem
  intro d hd
  rw [generic_monomial,coeff_monomial]
  split
  · refine Submodule.mem_map_of_mem ?_
    apply (mem_restrictSupport_iff _).mpr
    intro b hb
    change b ∈ (monomial (omitExp e d) (f.coeff d)).support at hb
    have he := mem_support_iff.mp hb
    rw [coeff_monomial] at he
    split at he
    · subst b
      exact h d ((mem_restrictSupport_iff _).mp hf hd)
    · contradiction
  · exact Submodule.zero_mem _
theorem generic_lift_le (h : ∀ a ∈ H, ∃ d ∈ F, keep e d = a ∧ omitExp e d = 0) :
    restrictSupport (Param K ι) H ≤ liftSystem (Param K ι) (generic e K) (restrictSupport K F) := by
  intro f hf
  rw [as_sum f]
  apply Submodule.sum_mem
  intro a ha
  obtain ⟨d,hd,rfl,h₀⟩ := h _ ((mem_restrictSupport_iff _).mp hf ha)
  have hx : monomial d 1 ∈ restrictSupport K F := by
    rw [mem_restrictSupport_iff]
    simpa [support_monomial] using hd
  have hu := change_mem (Param K ι) (generic e K) hx
  rw [generic_monomial,h₀,monomial_zero',map_one,map_one] at hu
  simpa only [smul_monomial,smul_eq_mul,mul_one] using
    Submodule.smul_mem _ (f.coeff (keep e d)) hu
end Atlas71.Multi
end
end

/- AtlasWOrd71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
variable {σ K L : Type} [Field K] [Field L] [Algebra K L]
variable {x : σ → K} {w : σ → ℕ} {d : σ →₀ ℕ} {f g : MvPolynomial σ K} {s t : ℕ}
def WOrd (w : σ → ℕ) (x : σ → K) (f : MvPolynomial σ K) (t : ℕ) :=
  ∀ d ∈ (around x f).support, t ≤ Finsupp.weight w d
theorem around_eval (x : σ → K) (f : MvPolynomial σ K) :
    (around x f).coeff 0 = aeval x f := by
  change (constantCoeff.comp (around x).toRingHom) f = (aeval x).toRingHom f
  congr 1
  ext <;> simp [around]
theorem around_partial (x : σ → K) (i : σ) (f : MvPolynomial σ K) :
    around x (pderiv i f) = pderiv i (around x f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [around]
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add,map_add]
  | mul_X p j hp =>
    rw [pderiv_mul,map_add,map_mul,map_mul,hp,map_mul,pderiv_mul]
    by_cases h : j = i
    · subst j; simp [around]
    · simp [around,pderiv_X_of_ne h]
theorem support_partial {i : σ} (h : d ∈ (pderiv i f).support) :
    d + Finsupp.single i 1 ∈ f.support := by
  rw [mem_support_iff,coeff_pderiv] at h
  exact mem_support_iff.mpr (left_ne_zero_of_mul h)
theorem support_remove {i : σ} (h : d ∈ f.support) (hp : 0 < d i)
    (hc : (d i : K) ≠ 0) : d - Finsupp.single i 1 ∈ (pderiv i f).support := by
  have hi : Finsupp.single i 1 ≤ d := Finsupp.single_le_iff.mpr hp
  rw [mem_support_iff,coeff_pderiv,tsub_add_cancel_of_le hi,← Nat.cast_add_one]
  rw [Finsupp.tsub_apply,Finsupp.single_eq_same,Nat.sub_add_cancel hp]
  exact mul_ne_zero (mem_support_iff.mp h) hc
theorem WOrd.lower (h : WOrd w x f t) (hs : s ≤ t) : WOrd w x f s :=
  fun d hd => hs.trans (h d hd)
theorem WOrd.partial (h : WOrd w x f t) (i : σ) :
    WOrd w x (pderiv i f) (t - w i) := by
  intro d hd
  rw [around_partial] at hd
  have hh := h _ (support_partial hd)
  rw [map_add,Finsupp.weight_single,one_smul] at hh
  omega
theorem WOrd.mul (h : WOrd w x f t) (h' : WOrd w x g s) :
    WOrd w x (f*g) (t+s) := by
  intro d hd
  rw [map_mul] at hd
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp (support_mul _ _ hd)
  rw [map_add]
  exact Nat.add_le_add (h a ha) (h' b hb)
theorem WOrd.vanish (h : WOrd w x f t) (ht : 0 < t) : aeval x f = 0 := by
  by_contra hn
  rw [← around_eval] at hn
  have hu := h _ (mem_support_iff.mpr hn)
  rw [map_zero] at hu;omega
end Atlas71.Multi
end
end

/- AtlasExtended71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
variable {σ K L : Type} [Field K] [Field L]
variable {x : σ → K} {w : σ → ℕ} {d : σ →₀ ℕ} {f g : MvPolynomial σ K} {s t : ℕ}
theorem WOrd.add (h : WOrd w x f t) (h' : WOrd w x g t) : WOrd w x (f+g) t := by
  intro d hd
  rw [map_add] at hd
  exact (Finset.mem_union.mp (support_add hd)).elim (h d) (h' d)
theorem WOrd.zero (w : σ → ℕ) (x : σ → K) (t : ℕ) : WOrd w x 0 t := by
  intro d hd
  simp at hd
theorem WOrd.smul (h : WOrd w x f t) (c : K) : WOrd w x (c • f) t := by
  rw [← C_mul']
  exact WOrd.mul (t:=0) (fun _ _ => Nat.zero_le _) h |>.lower (by omega)
theorem around_map (φ : K →+* L) (x : σ → K) (f : MvPolynomial σ K) :
    around (φ ∘ x) (MvPolynomial.map φ f) = MvPolynomial.map φ (around x f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [around]
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p j hp =>
    rw [map_mul,map_mul,map_mul,map_mul,hp]
    simp [around]
theorem WOrd.map (h : WOrd w x f t) (φ : K →+* L) :
    WOrd w (φ ∘ x) (MvPolynomial.map φ f) t := by
  intro d hd
  rw [around_map] at hd
  exact h d (support_map_subset _ _ hd)
theorem WOrd.raise {v : σ → ℕ} (h : WOrd w x f t)
    (a : ℕ) (hv : ∀ j, a*w j ≤ v j) : WOrd v x f (a*t) := by
  intro d hd
  refine (Nat.mul_le_mul_left a (h d hd)).trans ?_
  simp only [Finsupp.weight_apply,Finsupp.sum,smul_eq_mul,Finset.mul_sum]
  exact sum_le_sum fun j _ => by rw [mul_left_comm];exact Nat.mul_le_mul_left _ (hv j)
theorem box_partial {ι : Type} (e : (Fin 3 ⊕ ι) ≃ σ) {D m : ℕ} {A : ι → ℕ}
    (h : f ∈ boxSpace e K D m A) (j : σ) :
    pderiv j f ∈ boxSpace e K D m A := by
  apply (mem_restrictSupport_iff _).mpr
  intro d hd
  obtain ⟨ha,hb,hc⟩ := (mem_restrictSupport_iff K).mp h (support_partial hd)
  simp only [Finsupp.add_apply] at ha hb hc
  exact ⟨by omega,by omega,fun i => (Nat.le_add_right _ _).trans (hc i)⟩
theorem larger_rank (L : Type) [Field L] [Algebra K L] (ord : MonomialOrder σ)
    (V : Submodule K (MvPolynomial σ K)) (W : Submodule L (MvPolynomial σ L))
    [Module.Finite K V] [Module.Finite L W]
    (h : ∀ f ∈ V, MvPolynomial.map (algebraMap K L) f ∈ W) :
    Module.finrank K V ≤ Module.finrank L W := by
  obtain ⟨T,p,hT,hp⟩ := pivot_card ord V
  let q := fun i => MvPolynomial.map (algebraMap K L) (p i)
  have hn : ∀ i, q i ≠ 0 := fun i => (map_ne_zero_iff _
    (MvPolynomial.map_injective _ (algebraMap K L).injective)).mpr (hp i).2.1
  have hd : ∀ i, ord.degree (q i) = i.val := by
    intro i
    rw [← (hp i).2.2]
    simp only [q,MonomialOrder.degree,support_map_of_injective _ (algebraMap K L).injective]
  have li := distinct_leaders ord q hn (by
    intro a b hab;simp only [hd] at hab;exact Subtype.ext hab)
  refine hT.trans ?_
  simpa only [Fintype.card_coe] using!
    (li.codRestrict W (fun i => h _ (hp i).1)).fintype_card_le_finrank
end Atlas71.Multi
end
end

/- AtlasNet71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
variable {σ K L : Type} [Field K] [Field L] [Algebra K L]
local notation "R" => MvPolynomial σ K
variable {w : σ → ℕ} {d : σ →₀ ℕ} {f g : MvPolynomial σ K} {s t : ℕ}
variable {I J : Ideal (MvPolynomial σ K)} {δ : MvPolynomial σ K →ₐ[K] L}
structure Net (K σ : Type) [Field K] where
  w : σ → ℕ
  T : ℕ
  V : ℕ → Submodule K (MvPolynomial σ K)
  initial : 1 ∈ V 0
  nested : Antitone V
  derive : ∀ t f, f ∈ V t → ∀ i, pderiv i f ∈ V (t - w i)
  bound : ∀ i, 0 < w i
variable (N : Net K σ)
def Net.atLevel (I : Ideal R) (t : ℕ) := ∃ f ∈ N.V t, f ∉ I
def Net.top (I : Ideal R) := Nat.findGreatest (N.atLevel I) N.T
theorem Net.attain (hi : I ≠ ⊤) : N.atLevel I (N.top I) :=
  Nat.findGreatest_spec (Nat.zero_le _) ⟨1,N.initial,fun h => hi (Ideal.eq_top_iff_one _ |>.mpr h)⟩
theorem Net.top_le (I : Ideal R) : N.top I ≤ N.T := Nat.findGreatest_le _
theorem Net.vanish (ht : t ≤ N.T) (hi : N.top I < t) (hf : f ∈ N.V t) : f ∈ I :=
  Classical.byContradiction fun hn => Nat.findGreatest_is_greatest hi ht ⟨f,hf,hn⟩
theorem Net.anti (h : I ≤ J) : N.top J ≤ N.top I :=
  Nat.findGreatest_mono_left (fun _ ⟨f,hf,hn⟩ => ⟨f,hf,fun hi => hn (h hi)⟩) _
def atImage (δ : R →ₐ[K] L) := fun j => δ («X» j)
def original (L : Type) [Field L] [Algebra K L] := MvPolynomial.map (σ:=σ) (algebraMap K L)
theorem image_eval (δ : R →ₐ[K] L) (f : R) :
    aeval (atImage δ) (original L f) = δ f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [original]
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p j hp => rw [map_mul,map_mul,hp,map_mul];simp [original,atImage]
def Net.Valid (p : ℕ) := ∀ i, N.T ≤ p * N.w i
theorem Net.order [Finite σ] (δ : R →ₐ[K] L) {p : ℕ} [CharP L p] (ha : N.Valid p)
    (ht : t ≤ N.T) (hf : f ∈ N.V t) :
    WOrd N.w (atImage δ) (original L f) (t - N.top (RingHom.ker δ)) := by
  let _ := Fintype.ofFinite σ
  induction t using Nat.strong_induction_on generalizing f with
  | ind t ih =>
    intro d hd
    by_contra! he
    by_cases hz : d = 0
    · rw [hz,mem_support_iff,around_eval,image_eval] at hd
      rw [hz,map_zero] at he
      exact hd (N.vanish ht (by omega : N.top (RingHom.ker δ) < t) hf)
    obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr hz
    have hp := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    have h₁ : d i * N.w i ≤ Finsupp.weight N.w d := by
      rw [Finsupp.weight_eq_sum]
      exact single_le_sum (f:=fun j => d j • N.w j) (fun _ _ => Nat.zero_le _) (mem_univ i)
    have hc : (d i : L) ≠ 0 := by
      intro hm
      have h₂ := Nat.mul_le_mul_right (N.w i) (Nat.le_of_dvd hp ((CharP.cast_eq_zero_iff L p _).mp hm))
      have := ha i;omega
    have hx := support_remove hd hp hc
    rw [← around_partial,original,pderiv_map] at hx
    have hv := N.bound i
    have hi' := ih (t-N.w i) (by omega) (by omega) (N.derive t f hf i) _ hx
    have := Finsupp.weight_sub_single_add (w:=N.w) (Finsupp.mem_support_iff.mp hi)
    omega
end Atlas71.Multi
end
end

/- AtlasBottom71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
variable {σ K L : Type} [Field K] [Field L]
variable {x : σ → K} {w : σ → ℕ} {d : σ →₀ ℕ} {f g : MvPolynomial σ K} {s t : ℕ}
lemma inf_weight_mul_field {F σ : Type*} [Field F] (φ : (σ →₀ ℕ) → ℕ)
    (hφ : ∀ a b, φ (a + b) = φ a + φ b) {f g : MvPolynomial σ F} (hf : f ≠ 0) (hg : g ≠ 0) :
    (f * g).support.inf' (support_nonempty.mpr (mul_ne_zero hf hg)) φ = f.support.inf' (support_nonempty.mpr hf) φ + g.support.inf' (support_nonempty.mpr hg) φ := by
  classical
  refine le_antisymm ?_ ?_
  swap
  · rw [Finset.le_inf'_iff]
    intro m hm
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul f g hm)
    rw [hφ]
    exact Nat.add_le_add (Finset.inf'_le _ ha) (Finset.inf'_le _ hb)
  · let Mf := f.support.inf' (support_nonempty.mpr hf) φ
    let Mg := g.support.inf' (support_nonempty.mpr hg) φ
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
      obtain ⟨a0, ha0, hmax⟩ := Finset.exists_mem_eq_inf' (MvPolynomial.support_nonempty.mpr hf) φ
      intro h0
      have hc := congrArg (fun p : MvPolynomial σ F => p.coeff a0) h0
      rw [hfTop_c, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
        ite_eq_left (hmax.symm)] at hc
      exact MvPolynomial.mem_support_iff.mp ha0 hc
    have hgTop_ne : gTop ≠ 0 := by
      obtain ⟨b0, hb0, hmax⟩ := Finset.exists_mem_eq_inf' (MvPolynomial.support_nonempty.mpr hg) φ
      intro h0
      have hc := congrArg (fun p : MvPolynomial σ F => p.coeff b0) h0
      rw [hgTop_c, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
        ite_eq_left (hmax.symm)] at hc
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
        · have hleA : Mf ≤ φ xy.1 := Finset.inf'_le _ ha
          have hleB : Mg ≤ φ xy.2 := Finset.inf'_le _ hb
          have hsum : φ xy.1 + φ xy.2 = Mf + Mg := by
            rw [← hφ, Finset.mem_antidiagonal.mp hxy, hφ, hfa1, hgb1]
          rw [ite_eq_left (by omega), ite_eq_left (by omega)]
        · rw [MvPolynomial.notMem_support_iff.mp hb]; split_ifs <;> simp
      · rw [MvPolynomial.notMem_support_iff.mp ha]; split_ifs <;> simp
    have hm_fg : a1 + b1 ∈ (f * g).support := by
      rw [MvPolynomial.mem_support_iff, hcoeff_eq]; exact MvPolynomial.mem_support_iff.mp hm
    apply (Finset.inf'_le φ hm_fg).trans_eq
    rw [hφ, hfa1, hgb1]
def lowest (w : σ → ℕ) (f : MvPolynomial σ K) :=
  if h : f ≠ 0 then f.support.inf' (support_nonempty.mpr h) (Finsupp.weight w) else 0
theorem lowest_mul (w : σ → ℕ) (hf : f ≠ 0) (hg : g ≠ 0) :
    lowest w (f*g) = lowest w f + lowest w g := by
  rw [lowest,dite_eq_left (mul_ne_zero hf hg),lowest,dite_eq_left hf,lowest,dite_eq_left hg]
  exact inf_weight_mul_field _ (map_add _) hf hg
theorem le_lowest (hf : f ≠ 0) :
    t ≤ lowest w f ↔ ∀ d ∈ f.support, t ≤ Finsupp.weight w d := by
  rw [lowest,dite_eq_left hf,Finset.le_inf'_iff]
theorem around_injective (x : σ → K) : Function.Injective (around x) := by
  have h : (around (-x)).comp (around x) = AlgHom.id _ _ := by
    ext i
    simp [around]
  exact Function.LeftInverse.injective (g:=around (-x))
    (fun f => DFunLike.congr_fun h f)
theorem WOrd.iff_lowest (hf : f ≠ 0) :
    WOrd w x f t ↔ t ≤ lowest w (around x f) :=
  (le_lowest ((map_ne_zero_iff _ (around_injective x)).mpr hf)).symm
end Atlas71.Multi
end
end

/- AtlasCharts71 -/
section
set_option maxHeartbeats 1250000
noncomputable section
namespace Atlas71
open Koala73.Geometry MvPolynomial Finset Module
open scoped Classical
variable {σ k ξ F R : Type*} [Field k] [Field F] [CommRing R]
local notation "A" => MvPolynomial σ k
local notation "S" => MvPolynomial ξ F
local notation "D" => thick (0 : ξ → F)
variable {I J P : Ideal (MvPolynomial σ k)}
variable {π : R →+* MvPolynomial σ k} {ρ : R →+* MvPolynomial ξ F}
variable {g : MvPolynomial σ k} {a b : R}
theorem local_unit {u : S} (hu : u ∉ D 1) {J : Ideal S} {m : ℕ} (hm : D (m+1) ≤ J)
    {x : S} (hx : x * u ∈ J) : x ∈ J := by
  let y : S := C ((aeval (0 : ξ → F) u)⁻¹)
  have hy : 1-u*y ∈ D 1 := by
    rw [thick_one] at hu ⊢
    dsimp only [y]
    rw [map_sub,map_one,map_mul,aeval_C]
    change 1-aeval (0 : ξ → F) u * (aeval (0 : ξ → F) u)⁻¹ = 0
    rw [mul_inv_cancel₀ hu,sub_self]
  have hz := hm (thick_pow (0 : ξ → F) (m+1) (Ideal.pow_mem_pow hy (m+1)))
  have hv (i : ℕ) (hi : x * (1-u*y)^i ∈ J) : x ∈ J := by
    induction i with
    | zero => simpa using hi
    | succ i ih =>
      apply ih
      have h := J.add_mem hi (J.mul_mem_right (y*(1-u*y)^i) hx)
      convert h using 1
      ring
  exact hv (m+1) (J.mul_mem_left _ hz)
def Represents (π : R →+* A) (ρ : R →+* S) (g : A) (a b : R) :=
  π a = g * π b ∧ ρ b ∉ D 1
structure ChartAt (π : R →+* A) (ρ : R →+* S) (P : Ideal A) : Prop where
  cover : ∀ g, ∃ a b, Represents π ρ g a b
  atPoint : ∀ x, π x ∈ P ↔ ρ x ∈ D 1
def chartIdeal (π : R →+* A) (ρ : R →+* S) (I : Ideal A) :=
  Ideal.map ρ (I.comap π)
def chartOrder (π : R →+* A) (ρ : R →+* S) (g : A) (t : ℕ) :=
  ∃ a b, Represents π ρ g a b ∧ ρ a ∈ D t
theorem chart_mem {x : R} (h : π x ∈ I) : ρ x ∈ chartIdeal π ρ I :=
  Ideal.mem_map_of_mem ρ (show x ∈ I.comap π from h)
theorem chart_colon (I : Ideal A) (h : Represents π ρ g a b) :
    chartIdeal π ρ (I.colon {g}) ≤ (chartIdeal π ρ I).colon {ρ a} := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro x hx
  change π x ∈ I.colon {g} at hx
  apply Submodule.mem_colon_singleton.mpr
  change ρ x * ρ a ∈ chartIdeal π ρ I
  rw [← map_mul]
  apply chart_mem
  rw [map_mul,h.1,← mul_assoc]
  exact I.mul_mem_right _ (Submodule.mem_colon_singleton.mp hx)
theorem chart_cut (c : ChartAt π ρ P) (I : Ideal A) (h : Represents π ρ g a b) (m : ℕ) :
    chartIdeal π ρ (I ⊔ Ideal.span {g}) ≤ chartIdeal π ρ I ⊔ Ideal.span {ρ a} ⊔ D (m+1) := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro x hx
  change π x ∈ I ⊔ Ideal.span {g} at hx
  obtain ⟨y,hy,z,hz,he⟩ := Submodule.mem_sup.mp hx
  obtain ⟨u,rfl⟩ := Ideal.mem_span_singleton.mp hz
  obtain ⟨v,w,hw⟩ := c.cover u
  have hm : π (x*b*w - v*a) ∈ I := by
    rw [map_sub,map_mul,map_mul,map_mul,← he,hw.1,h.1]
    convert I.mul_mem_right (π b * π w) hy using 1
    ring
  apply local_unit h.2 (m:=m) le_sup_right
  apply local_unit hw.2 (m:=m) le_sup_right
  apply Ideal.mem_sup_left
  have hs : ρ (x*b*w - v*a) ∈ chartIdeal π ρ I := chart_mem hm
  rw [map_sub,map_mul,map_mul,map_mul] at hs
  exact (sub_add_cancel _ _ : ρ x*ρ b*ρ w - ρ v*ρ a + ρ v*ρ a = _ ) ▸
    (Submodule.add_mem_sup hs (Ideal.mem_span_singleton.mpr ⟨ρ v,mul_comm _ _⟩))
end Atlas71
end
end

/- AtlasTesting71 -/
section
set_option maxHeartbeats 1250000
noncomputable section
namespace Atlas71
open Koala73.Geometry MvPolynomial Finset Module
open scoped Classical
variable {σ k ξ F R : Type*} [Field k] [Field F] [CommRing R]
local notation "A" => MvPolynomial σ k
local notation "S" => MvPolynomial ξ F
local notation "D" => thick (0 : ξ → F)
variable {I J P : Ideal (MvPolynomial σ k)}
variable {π : R →+* MvPolynomial σ k} {ρ : R →+* MvPolynomial ξ F}
variable {g : MvPolynomial σ k} {a b : R}
variable [Finite ξ]
theorem chart_step (c : ChartAt π ρ P) (I : Ideal A) {t : ℕ} (hg : chartOrder π ρ g t) (m : ℕ) :
    localSize (chartIdeal π ρ I) 0 (m+t) ≤
      localSize (chartIdeal π ρ (I ⊔ Ideal.span {g})) 0 (m+t) +
      localSize (chartIdeal π ρ (I.colon {g})) 0 m := by
  obtain ⟨a,b,h,hg⟩ := hg
  refine (local_step _ _ _ 0 m t (chart_colon I h) hg).trans (Nat.add_le_add ?_ le_rfl)
  have he : chartIdeal π ρ (I ⊔ Ideal.span {g}) ⊔ D (m+t+1) ≤
      chartIdeal π ρ I ⊔ Ideal.span {ρ a} ⊔ D (m+t+1) :=
    sup_le (chart_cut c I h _) le_sup_right
  exact LinearMap.finrank_le_finrank_of_surjective
    (f := (Ideal.Quotient.factorₐ F he).toLinearMap) (Ideal.Quotient.factor_surjective he)
omit [Finite ξ] in
theorem chart_zero_order (c : ChartAt π ρ P) (g : A) : chartOrder π ρ g 0 := by
  obtain ⟨a,b,h⟩ := c.cover g
  exact ⟨a,b,h,by rw [thick_at_zero,pow_zero,Ideal.one_eq_top]; trivial⟩
omit [Finite ξ] in
theorem chart_one_order (c : ChartAt π ρ P) (hg : g ∈ P) : chartOrder π ρ g 1 := by
  obtain ⟨a,b,h⟩ := c.cover g
  refine ⟨a,b,h,(c.atPoint a).mp ?_⟩
  rw [h.1]
  exact P.mul_mem_right _ hg
omit [Finite ξ] in
theorem chart_off (c : ChartAt π ρ P) (hp : P.IsPrime) (h : ¬ I ≤ P) :
    tangent (chartIdeal π ρ I) = ⊤ := by
  obtain ⟨g,hg,hn⟩ := IsConcreteLE.not_le_iff_exists.mp h
  obtain ⟨a,b,h⟩ := c.cover g
  have ha : ρ a ∉ D 1 := by
    rw [← c.atPoint,h.1]
    exact fun he => ((c.atPoint b).not.mpr h.2) ((hp.mem_or_mem he).resolve_left hn)
  apply (Ideal.eq_top_iff_one _).mpr
  intro i
  rw [← thick_at_zero]
  apply local_unit ha (m:=i) le_sup_right
  apply Ideal.mem_sup_left
  apply Ideal.mul_mem_left
  apply chart_mem
  rw [h.1]
  exact I.mul_mem_right _ hg
variable [Finite σ]
def ChartAt.test (c : ChartAt π ρ P) (hp : P.IsPrime) (d : ℕ)
    (hd : dim (tangent (chartIdeal π ρ P)) ≤ dim P+d) : JetTest σ k where
  center := P
  prime := hp
  extra := d
  rank := fun I => localSize (chartIdeal π ρ I) 0
  poly := fun I => affineHilbertPolynomial (tangent (chartIdeal π ρ I))
  formula := fun _ => germ_eventual _
  base := hd
  off := fun _ h => by rw [chart_off c hp h,affineHilbertPolynomial_top]
  split := fun I g m => chart_step c I (chart_zero_order c g) m
  order := chartOrder π ρ
  first := fun _ h => chart_one_order c h
  cut := by
    intro I g t ho m
    refine (chart_step c I ho m).trans (Nat.add_le_add le_rfl ?_)
    have he : chartIdeal π ρ I ⊔ D (m+1) ≤ chartIdeal π ρ (I.colon {g}) ⊔ D (m+1) :=
      sup_le_sup (Ideal.map_mono (Ideal.comap_mono Ideal.le_colon)) le_rfl
    exact LinearMap.finrank_le_finrank_of_surjective
      (f := (Ideal.Quotient.factorₐ F he).toLinearMap) (Ideal.Quotient.factor_surjective he)
end Atlas71
end
end

/- AtlasTransverse71 -/
section
set_option maxHeartbeats 1250000
noncomputable section
namespace Atlas71
open Koala73.Geometry MvPolynomial Finset Module
open scoped Classical
variable {σ k : Type*} [Field k]
local notation "R" => MvPolynomial σ k
local notation "M" => idealOfVars σ k
variable {I J : Ideal (MvPolynomial σ k)} {f g : MvPolynomial σ k} {n : ℕ}
theorem monomial_vanish (d : σ →₀ ℕ) (a : k) {i : σ}
    (h : «X» i ^ n ∈ I) (hd : n ≤ d i) :
    monomial d a ∈ I := by
  have he : Finsupp.single i n ≤ d := Finsupp.single_le_iff.mpr hd
  have hm := I.mul_mem_left (monomial (d-Finsupp.single i n) a) h
  rwa [ X_pow_eq_monomial,monomial_mul_monomial,mul_one,tsub_add_cancel_of_le he] at hm
theorem quotient_cap (I : Ideal R) (w : σ → ℕ) (h : ∀ i, «X» i ^ w i ∈ I)
    [Fintype σ] : finrank k (R ⧸ I) ≤ ∏ i, w i := by
  let s := {d : σ →₀ ℕ | ∀ i, d i < w i}
  let r : s → ∀ i, Fin (w i) := fun d i => ⟨_,d.property i⟩
  have hr : Function.Injective r := fun _ _ he =>
    Subtype.ext (Finsupp.ext fun i => congrArg Fin.val (congrFun he i))
  let _ := Fintype.ofInjective r hr
  let V := restrictSupport k s
  let a := (Ideal.Quotient.mkₐ k I).toLinearMap.domRestrict V
  have ha : Function.Surjective a := by
    intro y
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective y
    induction p using MvPolynomial.induction_on' with
    | monomial u b =>
      by_cases he : u ∈ s
      · exact ⟨⟨monomial u b,(monomial_mem_restrictSupport k).mpr (.inl he)⟩,rfl⟩
      change ¬ ∀ i, u i < w i at he
      obtain ⟨i,hi⟩ := not_forall.mp he
      exact ⟨0,by rw [map_zero,Ideal.Quotient.eq_zero_iff_mem.mpr
        (monomial_vanish u b (h i) (le_of_not_gt hi))]⟩
    | add p q hp hq =>
      obtain ⟨u,hu⟩ := hp
      obtain ⟨v,hv⟩ := hq
      exact ⟨u+v,by rw [map_add,hu,hv,map_add]⟩
  have : Module.Finite k V := Module.Finite.of_basis (basisRestrictSupport k s)
  refine (LinearMap.finrank_le_finrank_of_surjective ha).trans ?_
  unfold V
  rw [finrank_eq_card_basis (basisRestrictSupport k s)]
  simpa using Fintype.card_le_of_injective r hr
theorem local_zero_step (I : Ideal R) (i : σ) :
    localSize I 0 0 = localSize (I ⊔ Ideal.span {«X» i}) 0 0 := by
  have hi : «X» i ∈ thick (0 : σ → k) 1 := thick_one.mpr (by simp)
  have ha : Ideal.span {«X» i} ≤ thick (0 : σ → k) 1 :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hi)
  rw [localSize,localSize,sup_assoc,sup_eq_right.mpr ha]
def via (I : Ideal R) (s : Finset σ) := I ⊔ Ideal.span («X» '' (s : Set σ))
variable [Finite σ]
theorem local_via (I : Ideal R) (s : Finset σ) {C₀ : ℕ}
    (h : ∀ n, localSize (via I s) 0 n ≤ C₀) :
    ∀ n, localSize I 0 n ≤ C₀ * (n+s.card).choose s.card := by
  induction s using Finset.induction_on generalizing I with
  | empty => simpa [via] using h
  | @insert i s hi ih =>
    have he : via I (insert i s) = via (I ⊔ Ideal.span {«X» i}) s := by
      simp [via,Ideal.span_insert,sup_assoc]
    rw [he] at h
    have ht := ih _ h
    rw [card_insert_of_notMem hi]
    intro n
    induction n with
    | zero =>
      rw [local_zero_step I i]
      simpa using ht 0
    | succ n hn =>
      have hg : «X» i ∈ thick (0 : σ → k) 1 := thick_one.mpr (by simp)
      apply (local_step I I _ 0 n 1 Ideal.le_colon hg).trans
      rw [← Nat.add_assoc, Nat.choose_succ_succ (n+1+s.card) s.card,mul_add,
        show n+1+s.card = n+(s.card+1) by omega]
      exact Nat.add_le_add (by simpa only [show n+1+s.card = n+(s.card+1) by omega] using ht (n+1)) hn
omit [Finite σ] in
theorem local_replace {B : Ideal R} (h : B ≤ I ⊔ M * B) (m : ℕ) :
    B ≤ I ⊔ M ^ m := by
  induction m with
  | zero => rw [pow_zero,Ideal.one_eq_top,sup_top_eq];exact le_top
  | succ n ih =>
    refine h.trans (sup_le le_sup_left ((mul_le_mul_right ih M).trans ?_))
    rw [Ideal.mul_sup,pow_succ']
    exact sup_le_sup (Ideal.mul_le_right) le_rfl
def weightedVars (k : Type*) [Field k] (w : σ → ℕ) :=
  Ideal.span (Set.range (fun i : σ => («X» i : R)^w i))
omit [Finite σ] in
theorem transverse {w : σ → ℕ} (I : Ideal R) (s : Finset σ)
    (h : weightedVars k w ≤ via I s ⊔ M * weightedVars k w) [Fintype σ] :
    ∀ n, localSize I 0 n ≤ (∏ i, if i ∈ s then 1 else w i) * (n+s.card).choose s.card := by
  apply local_via
  intro n
  unfold localSize
  rw [thick_at_zero]
  apply quotient_cap
  intro i
  by_cases hi : i ∈ s
  · simp only [hi,ite_true,pow_one]
    exact Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.subset_span ⟨i,hi,rfl⟩))
  · simp only [hi,ite_false]
    exact local_replace h (n+1) (Ideal.subset_span ⟨i,rfl⟩)
open Filter
theorem local_cmp (I : Ideal R) {d b : ℕ}
    (h : ∀ n, localSize I 0 n ≤ b * (n+d).choose d) :
    dim (tangent I) ≤ d ∧ localCost I d ≤ b := by
  let Q := (⊥ : Ideal (MvPolynomial (Fin d) k))
  let F := Polynomial.C (b:ℚ) * affineHilbertPolynomial Q
  have he : ∀ᶠ m : ℕ in atTop, (affineHilbertPolynomial (tangent I)).eval (m:ℚ) ≤ F.eval (m:ℚ) := by
    filter_upwards [germ_eventual I,eventually_eval_affineHilbertPolynomial Q] with m hm hx
    rw [hm,show F = _ * _ from rfl,Polynomial.eval_mul,Polynomial.eval_C,hx]
    simpa only [Q,affineHilbertFunction_bot,Nat.card_fin,Nat.cast_mul] using
      (Nat.cast_le (α:=ℚ)).mpr (h m)
  have hq : dim Q = d := by simp [dim,Q]
  have hf : F.natDegree ≤ d := (Polynomial.natDegree_C_mul_le _ _).trans hq.le
  have hi := (Polynomial.natDegree_le_of_eventually_eval_natCast_le
    (eventually_eval_affineHilbertPolynomial_nonneg _) he).1.trans hf
  refine ⟨hi,?_⟩
  have hc := Polynomial.coeff_le_of_natDegree_le_of_eventually_eval_natCast_le hi hf he
  unfold localCost cost
  have hu : cost Q d = 1 := by
    have hh := cost_at_dim Q
    rw [hq] at hh
    exact hh.trans affineDegree_bot
  unfold cost at hu
  unfold F at hc
  rw [Polynomial.coeff_C_mul] at hc
  exact (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg d.factorial)).trans
    (by rw [mul_left_comm,hu,mul_one])
end Atlas71
end
end

/- AtlasSpread71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
variable {σ K L : Type} [Field K] [Field L] [Algebra K L]
local notation "A" => MvPolynomial σ K
variable {w : σ → ℕ} {d : σ →₀ ℕ} {f g : MvPolynomial σ K} {s t : ℕ}
variable {I J : Ideal (MvPolynomial σ K)} {δ : MvPolynomial σ K →ₐ[K] L}
variable [Fintype σ]
def grow (w : σ → ℕ) (d : σ →₀ ℕ) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => d i * w i
@[simp] theorem grow_apply (w : σ → ℕ) (d : σ →₀ ℕ) (i : σ) : grow w d i = d i * w i := rfl
theorem grow_injective (hw : ∀ i, 0 < w i) : Function.Injective (grow w) := by
  intro a b h
  ext i
  exact Nat.eq_of_mul_eq_mul_right (hw i) (congrArg (fun d : σ →₀ ℕ => d i) h)
theorem grow_degree (w : σ → ℕ) (d : σ →₀ ℕ) :
    (grow w d).degree = Finsupp.weight w d := by
  simp [Finsupp.degree_eq_sum,Finsupp.weight_eq_sum]
def spread (w : σ → ℕ) (K : Type) [Field K] :=
  aeval (R:=K) (fun i => («X» i : MvPolynomial σ K)^w i)
theorem spread_monomial (w : σ → ℕ) (c : K) (d : σ →₀ ℕ) :
    spread w K (monomial d c) = monomial (grow w d) c := by
  induction d using Finsupp.induction with
  | zero =>
    rw [show grow w 0 = 0 by ext; simp,monomial_zero']
    exact AlgHom.commutes _ _
  | single_add i n d _ _ ih =>
    have he : grow w (Finsupp.single i n + d) = grow w d + Finsupp.single i (w i * n) := by
      ext j
      by_cases h : j = i
      · subst j;simp;ring
      · simp [h,Ne.symm h]
    rw [he,add_comm (Finsupp.single i n),monomial_add_single,monomial_add_single,
      map_mul,map_pow,ih,show spread w K («X» i) = «X» i ^ w i from aeval_X _ _,pow_mul]
theorem spread_read (hw : ∀ i, 0 < w i) (f : A) (d : σ →₀ ℕ) :
    (spread w K f).coeff (grow w d) = f.coeff d := by
  conv => lhs; rw [as_sum f,map_sum,coeff_sum]
  simp_rw [spread_monomial,coeff_monomial,(grow_injective hw).eq_iff]
  rw [sum_ite_eq']
  split
  · rfl
  · exact (notMem_support_iff.mp (by assumption)).symm
theorem spread_thick (hw : ∀ i, 0 < w i) (f : A) (t : ℕ) :
    spread w K f ∈ thick 0 t ↔ ∀ d ∈ f.support, t ≤ Finsupp.weight w d := by
  rw [thick_at_zero,mem_pow_idealOfVars_iff]
  constructor
  · intro h d hd
    rw [← grow_degree]
    exact h _ (mem_support_iff.mpr (by rwa [spread_read hw,← mem_support_iff]))
  · intro h d hd
    rw [as_sum f,map_sum] at hd
    obtain ⟨a,ha,hn⟩ := mem_biUnion.mp (support_sum hd)
    rw [spread_monomial,mem_support_iff,coeff_monomial] at hn
    split at hn
    · subst d;rw [grow_degree];exact h a ha
    · contradiction
end Atlas71.Multi
end
end

/- AtlasAtPoint71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
variable {σ K L : Type} [Field K] [Field L] [Algebra K L]
local notation "A" => MvPolynomial σ K
variable {w : σ → ℕ} {d : σ →₀ ℕ} {f g : MvPolynomial σ K} {s t : ℕ}
variable {I J : Ideal (MvPolynomial σ K)} {δ : MvPolynomial σ K →ₐ[K] L}
local notation "Germ" => MvPolynomial σ L
variable {a b : MvPolynomial σ K}
def displacement (δ : A →ₐ[K] L) : A →+* Germ :=
  (around (atImage δ)).toRingHom.comp (original L)
def branch (δ : A →ₐ[K] L) (w : σ → ℕ) : A →+* Germ :=
  (spread w L).toRingHom.comp (displacement δ)
def orderAt (δ : A →ₐ[K] L) (w : σ → ℕ) (f : A) :=
  lowest w (displacement δ f)
theorem displacement_inj (δ : A →ₐ[K] L) : Function.Injective (displacement δ) :=
  (around_injective _).comp (MvPolynomial.map_injective _ (algebraMap K L).injective)
theorem displacement_zero (δ : A →ₐ[K] L) (f : A) :
    (displacement δ f).coeff 0 = δ f :=
  (around_eval _ _).trans (image_eval δ f)
theorem branch_X (δ : A →ₐ[K] L) (w : σ → ℕ) (j : σ) :
    branch δ w («X» j) = C (δ («X» j)) + «X» j ^ w j := by
  simp [branch,displacement,spread,original,around,atImage]
theorem branch_C (δ : A →ₐ[K] L) (w : σ → ℕ) (a : K) :
    branch δ w (C a) = C (algebraMap K L a) := by
  simp [branch,displacement,spread,original,around,atImage]
theorem branch_eval (δ : A →ₐ[K] L) (hw : ∀ i, 0 < w i) (f : A) :
    aeval (0 : σ → L) (branch δ w f) = δ f := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [branch_C,aeval_C];exact (δ.commutes a).symm
  | add f g hf hg => rw [map_add,map_add,hf,hg,map_add]
  | mul_X f i hf =>
    rw [map_mul,map_mul,hf,branch_X,map_add,map_pow,aeval_X,Pi.zero_apply,
      zero_pow (hw i).ne',add_zero,aeval_C,map_mul];rfl
theorem branch_first (hw : ∀ i, 0 < w i) :
    branch δ w f ∈ thick 0 1 ↔ δ f = 0 := by
  rw [thick_one,branch_eval δ hw]
theorem orderAt_mul (δ : A →ₐ[K] L) (w : σ → ℕ) (hf : f ≠ 0) (hg : g ≠ 0) :
    orderAt δ w (f*g) = orderAt δ w f + orderAt δ w g := by
  unfold orderAt
  rw [map_mul,lowest_mul w ((map_ne_zero_iff _ (displacement_inj δ)).mpr hf)
    ((map_ne_zero_iff _ (displacement_inj δ)).mpr hg)]
theorem orderAt_iff (hf : f ≠ 0) :
    t ≤ orderAt δ w f ↔ WOrd w (atImage δ) (original L f) t :=
  (WOrd.iff_lowest ((map_ne_zero_iff (original L) (MvPolynomial.map_injective _
    (algebraMap K L).injective)).mpr hf)).symm
theorem orderAt_off (w : σ → ℕ) (h : δ f ≠ 0) : orderAt δ w f = 0 := by
  have h₀ : f ≠ 0 := fun he => h (by simp [he])
  exact Nat.eq_zero_of_not_pos fun ht => h ((image_eval δ f).symm.trans
    (((orderAt_iff (δ:=δ) (w:=w) h₀).mp le_rfl).vanish ht))
variable [Fintype σ]
theorem branch_thick (hw : ∀ i, 0 < w i) :
    branch δ w f ∈ thick 0 t ↔ WOrd w (atImage δ) (original L f) t :=
  spread_thick hw _ _
theorem branch_cost (hw : ∀ i, 0 < w i) (hf : f ≠ 0) :
    branch δ w f ∈ thick 0 t ↔ t ≤ orderAt δ w f :=
  (branch_thick hw).trans (orderAt_iff hf).symm
theorem branch_pos (hw : ∀ i, 0 < w i) (hf : f ≠ 0) :
    0 < orderAt δ w f ↔ δ f = 0 :=
  ((branch_cost (t:=1) hw hf).symm.trans (branch_first hw))
end Atlas71.Multi
end
end

/- AtlasProjectBound71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Koala73.Geometry Module
open scoped Classical
variable {σ τ ι K : Type} [Field K] [Fintype τ] [Fintype ι]
variable (e : (τ ⊕ ι) ≃ σ)
variable {A : ι → ℕ} {F : Set (σ →₀ ℕ)} {H : Set (τ →₀ ℕ)}
variable {V : Submodule K (MvPolynomial σ K)} {f : MvPolynomial σ K}
theorem projection_bound (ord : MonomialOrder τ) [Module.Finite K V]
    (h : ∀ d ∈ F, omitExp e d ∈ cubeSet A) (hv : V ≤ restrictSupport K F) :
    finrank K V ≤ finrank (Param K ι) (liftSystem (Param K ι) (generic e K) V) *
      ∏ i, (A i+1) := by
  let E := Param K ι
  let π := generic e K
  let W := liftSystem (Param K ι) π V
  let S := pivots ord W
  choose f hf hn he using fun j : S => show ∃ p ∈ W, p ≠ 0 ∧ ord.degree p = j.val from j.property
  have : Module.Finite (Param K ι) W := change_finite _ _
  have li : LinearIndependent (Param K ι) (fun i => (⟨f i,hf i⟩ : W)) := (distinct_leaders ord f hn (by
    intro a b hab;simp only [he] at hab;exact Subtype.ext hab)).codRestrict W hf
  have hfin : Finite S := li.finite
  let _ := Fintype.ofFinite S
  let D := (cube K A).map (coeffMap K ι).toLinearMap
  have : Module.Finite K (cube K A) := (cube_good K A).2
  have hD : finrank K D ≤ ∏ i, (A i+1) := by
    rw [← cube_rank K]
    exact Submodule.finrank_map_le _ _
  let r : V →ₗ[K] (S → D) :=
    { toFun := fun p j => ⟨(π p.val).coeff j.val,generic_right_mem e h (hv p.property) _⟩
      map_add' := by intro p q; funext j;apply Subtype.ext;simp
      map_smul' := by intro c p; funext j;apply Subtype.ext;simp }
  have hr : Function.Injective r := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro p hp
    apply Subtype.ext
    change p.val = 0
    by_contra hn'
    have hm := (map_ne_zero_iff π (generic_injective e K)).mpr hn'
    have hs : ord.degree (π p.val) ∈ S := ⟨_,change_mem (Param K ι) π p.property,hm,rfl⟩
    exact ord.coeff_degree_ne_zero_iff.mpr hm
      (congrArg Subtype.val (congrFun hp ⟨_,hs⟩))
  have hu := LinearMap.finrank_le_finrank_of_injective hr
  simpa only [finrank_pi_fintype,sum_const,card_univ,smul_eq_mul] using!
    (show finrank K V ≤ Fintype.card S * finrank K D from by
       simpa [finrank_pi_fintype] using hu).trans (Nat.mul_le_mul li.fintype_card_le_finrank hD)
end Atlas71.Multi
end
end

/- AtlasAligned71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Koala73.Geometry Module
open scoped Classical
variable {σ τ ι κ ν K : Type} [Field K] [Fintype τ] [Fintype κ] [Fintype ν] [Fintype ι]
variable {E : (Fin 3 ⊕ ι) ≃ σ} {F : (Fin 3 ⊕ κ) ≃ τ} {e : (τ ⊕ ν) ≃ σ}
variable {j : (κ ⊕ ν) ≃ ι} {A : ι → ℕ} {D w : ℕ}
variable {V : Submodule K (MvPolynomial σ K)}
structure Aligned (E : (Fin 3 ⊕ ι) ≃ σ) (F : (Fin 3 ⊕ κ) ≃ τ)
    (e : (τ ⊕ ν) ≃ σ) (j : (κ ⊕ ν) ≃ ι) : Prop where
  jet : ∀ i, e (.inl (xSlot F i)) = xSlot E i
  seed : ∀ i, e (.inl (seedSlot F i)) = seedSlot E (j (.inl i))
  param : ∀ i, e (.inr i) = seedSlot E (j (.inr i))
def rest (j : (κ ⊕ ν) ≃ ι) (A : ι → ℕ) := fun i => A (j (.inl i))
def gone (j : (κ ⊕ ν) ≃ ι) (A : ι → ℕ) := fun i => A (j (.inr i))
theorem Aligned.keep_mem (h : Aligned E F e j) (d : σ →₀ ℕ) (hd : d ∈ box E D w A) :
    keep e d ∈ box F D w (rest j A) := by
  simp only [box,Set.mem_setOf_eq,keep_at,h.jet,h.seed,rest]
  exact ⟨hd.1,hd.2.1,fun _ => hd.2.2 _⟩
theorem Aligned.omit_mem (h : Aligned E F e j) (d : σ →₀ ℕ) (hd : d ∈ box E D w A) :
    omitExp e d ∈ cubeSet (gone j A) := by
  intro i
  rw [omit_at,h.param]
  exact hd.2.2 _
theorem Aligned.box_le (h : Aligned E F e j) (hv : V ≤ boxSpace E K D w A) :
    liftSystem (Param K ν) (generic e K) V ≤ boxSpace F (Param K ν) D w (rest j A) :=
  generic_left_le e h.keep_mem hv
theorem Aligned.box_eq (h : Aligned E F e j) (K : Type) [Field K] (D w : ℕ) (A : ι → ℕ) :
    liftSystem (Param K ν) (generic e K) (boxSpace E K D w A) =
    boxSpace F (Param K ν) D w (rest j A) := by
  refine le_antisymm (h.box_le le_rfl) (generic_lift_le e ?_)
  intro a ha
  let _ := Fintype.ofEquiv (τ ⊕ ν) e
  let d : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun x =>
    Sum.elim (fun k => a k) (fun _ => 0) (e.symm x)
  have hl (k : τ) : d (e (.inl k)) = a k := by
    change Sum.elim _ _ (e.symm _) = _
    simp
  have hr (k : ν) : d (e (.inr k)) = 0 := by
    change Sum.elim _ _ (e.symm _) = _
    simp
  refine ⟨d,?_,Finsupp.ext hl,Finsupp.ext hr⟩
  refine ⟨?_,?_,?_⟩
  · simp only [← h.jet,hl];exact ha.1
  · simp only [← h.jet,hl];exact ha.2.1
  · intro i
    obtain ⟨k,rfl⟩ := j.surjective i
    cases k with
    | inl k => rw [← h.seed,hl];exact ha.2.2 _
    | inr k => rw [← h.param,hr];exact Nat.zero_le _
theorem Aligned.rank (h : Aligned E F e j) (ord : MonomialOrder τ)
    [Module.Finite K V] (hv : V ≤ boxSpace E K D w A) :
    finrank K V ≤ (∏ i, (gone j A i+1)) *
      finrank (Param K ν) (liftSystem (Param K ν) (generic e K) V) := by
  rw [mul_comm]
  exact projection_bound e ord h.omit_mem hv
theorem prod_split (j : (κ ⊕ ν) ≃ ι) (A : ι → ℕ) :
    (∏ i, (A i+1)) = (∏ i, (gone j A i+1)) * ∏ i, (rest j A i+1) := by
  rw [← Equiv.prod_comp j (fun i => A i+1),Fintype.prod_sum_type,mul_comm]
  rfl
end Atlas71.Multi
end
end

/- AtlasData71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Koala73.Geometry Module
open scoped Classical
variable {σ ι K : Type} [Field K] [Fintype σ] [Fintype ι]
variable {E : (Fin 3 ⊕ ι) ≃ σ} {A : ι → ℕ} {d : ℕ → ℕ} {n : ℕ} {R : ℚ}
variable {V : Submodule K (MvPolynomial σ K)}
def ratio (d : ℕ → ℕ) (i : ℕ) : ℚ := d i / (d 0 : ℚ)
structure LayerData (E : (Fin 3 ⊕ ι) ≃ σ) (A : ι → ℕ) (V : Submodule K (MvPolynomial σ K))
    (n : ℕ) (R : ℚ) (d : ℕ → ℕ) : Prop where
  size : Fintype.card σ = n
  large : 2 ≤ n
  volume : d 0 = n.factorial * (14448^2*73576*∏ i, (A i+1))
  stage : Stage (paddedBox E K A) (enlarge V) ⊥ n d
  second : IndexTwo (paddedBox E K A) (n-2)
  sub : enlarge V ≤ paddedBox E K A
  pos : enlarge V ≠ ⊥
  step : ∀ i, i+1 ≤ n → ratio d (i+1) ≤ ratio d i
  hodge : ∀ i, i+2 ≤ n → ratio d i * ratio d (i+2) ≤ ratio d (i+1)^2
  bound : R ≤ ratio d n
variable [Infinite K]
theorem data_exists (ord : MonomialOrder σ) (hcard : Fintype.card σ = n)
    (hv : V ≤ boxSpace E K 88021 28892 A) (hn : V ≠ ⊥)
    (hr : R ≤ 6 * (finrank K V : ℚ) / (92151602049024*∏ i, ((A i:ℚ)+1))) :
    ∃ d, LayerData E A V n R d := by
  subst n
  let φ := coeffMap K σ
  have m : RationalModel φ := fraction_model K σ
  let G := geometry E ord m hv hn
  have H := prepared E m hv G rfl
  have hh : 2 ≤ Fintype.card σ := by
    rw [← Fintype.card_congr E,Fintype.card_sum,Fintype.card_fin];omega
  have hs : enlarge V ≤ paddedBox E K A :=
    box_enlarge E hv (by decide) (by decide) (fun _ => le_rfl)
  have := H.good.2
  have := H.finite
  have : Module.Finite K (ambient E φ A) := by
    unfold ambient
    infer_instance
  have : Module.Finite K (scaled φ (enlarge V) G.c) := by unfold scaled; infer_instance
  refine ⟨G.p.d,rfl,hh,G.volume,H,prepared_index E m G (by omega),hs,?_,
    G.p.step,G.p.norm_index,hr.trans G.bound⟩
  intro h
  have h₁ := G.p.sys.oneB
  simp [scaled,h] at h₁
omit [Infinite K] in
theorem LayerData.unit (p : LayerData E A V n R d) : ratio d 0 = 1 :=
  div_self (by exact_mod_cast (p.stage.positive 0 (Nat.zero_le _)).ne')
omit [Infinite K] in
def LayerData.three (p : LayerData E A V 3 R d) : Iris71.Residual3 R where
  r₁ := ratio d 1
  r₂ := ratio d 2
  r₃ := ratio d 3
  bound := (p.step 0 (by decide)).trans_eq p.unit
  step₂ := p.step 1 (by decide)
  step₃ := p.step 2 (by decide)
  rank := p.bound
  hodge₁ := by simpa only [p.unit,one_mul] using p.hodge 0 (by decide)
  hodge₂ := p.hodge 1 (by decide)
omit [Infinite K] in
def LayerData.four (p : LayerData E A V 4 R d) : Iris71.Residual4 R where
  r₁ := ratio d 1
  r₂ := ratio d 2
  r₃ := ratio d 3
  r₄ := ratio d 4
  bound := (p.step 0 (by decide)).trans_eq p.unit
  step₂ := p.step 1 (by decide)
  step₃ := p.step 2 (by decide)
  step₄ := p.step 3 (by decide)
  rank := p.bound.trans (p.step 3 (by decide))
  rank₄ := p.bound
  hodge₁ := by simpa only [p.unit,one_mul] using p.hodge 0 (by decide)
  hodge₂ := p.hodge 1 (by decide)
  hodge₃ := p.hodge 2 (by decide)
end Atlas71.Multi
end
end

/- AtlasFrame71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Koala73.Geometry Module
open scoped Classical
variable {σ τ ι κ ν K : Type} [Field K] [Fintype τ] [Fintype κ] [Fintype ν] [Fintype ι]
variable {E : (Fin 3 ⊕ ι) ≃ σ} {F : (Fin 3 ⊕ κ) ≃ τ} {e : (τ ⊕ ν) ≃ σ}
variable {j : (κ ⊕ ν) ≃ ι} {A : ι → ℕ} {D w : ℕ}
variable {V : Submodule K (MvPolynomial σ K)}
variable [Fintype σ] [Infinite K] {n : ℕ} {R : ℚ}
theorem Aligned.data (h : Aligned E F e j) (ord : MonomialOrder τ)
    (hcard : Fintype.card τ = n) [Module.Finite K V]
    (hv : V ≤ boxSpace E K 88021 28892 A) (hp : 0 < R)
    (hr : R ≤ 6 * (finrank K V : ℚ) / (92151602049024*∏ i, ((A i:ℚ)+1))) :
    ∃ d, LayerData F (rest j A) (liftSystem (Param K ν) (generic e K) V) n R d := by
  have : Infinite (Param K ν) := Infinite.of_injective _ (algebraMap K (Param K ν)).injective
  let W := liftSystem (Param K ν) (generic e K) V
  have hc := h.rank ord hv
  let b := ∏ i, (gone j A i+1)
  have hb : 0 < (b:ℚ) := by exact_mod_cast (show 0 < b from Finset.prod_pos fun i _ => Nat.succ_pos _)
  have he : (∏ i, ((A i:ℚ)+1)) = (b:ℚ) * ∏ i, ((rest j A i:ℚ)+1) := by
    exact_mod_cast prod_split j A
  rw [he] at hr
  have hq : (finrank K V:ℚ) ≤ (b:ℚ) * finrank (Param K ν) W := by exact_mod_cast hc
  have hw : R ≤ 6 * (finrank (Param K ν) W:ℚ) /
      (92151602049024 * ∏ i, ((rest j A i:ℚ)+1)) := by
    refine hr.trans ?_
    rw [mul_left_comm (92151602049024:ℚ),div_mul_eq_div_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply (div_le_iff₀ hb).mpr
    linarith only [hq]
  refine data_exists ord hcard (h.box_le hv) ?_ hw
  intro hz
  change W = ⊥ at hz
  rw [hz,finrank_bot,Nat.cast_zero,mul_zero,zero_div] at hw
  exact not_lt_of_ge hw hp
end Atlas71.Multi
end
end

/- AtlasPass71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
variable {σ K L τ F : Type} [Field K] [Field L] [Algebra K L] [Field F] [Algebra K F]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
local notation "Germ" => MvPolynomial σ L
variable {w : σ → ℕ} {s t : ℕ}
variable {f g : MvPolynomial σ K} {x y : MvPolynomial τ F}
variable {I : Ideal (MvPolynomial σ K)} {J : Ideal (MvPolynomial τ F)}
variable {δ : MvPolynomial σ K →ₐ[K] L} {π : MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable {ρ : MvPolynomial σ K →+* MvPolynomial σ L}
theorem rep_mul (ha : ρ f ∉ thick 0 1) (hb : ρ g ∉ thick 0 1) : ρ (f*g) ∉ thick 0 1 := by
  rw [thick_one] at ha hb ⊢
  rw [map_mul,map_mul]
  exact mul_ne_zero ha hb
def orderIdeal (π : A →+* B) (ρ : A →+* Germ) (hc : ChartAt π ρ J) (t : ℕ) : Ideal B where
  carrier := {x | chartOrder π ρ x t}
  zero_mem' := ⟨0,1,⟨by simp,by rw [thick_one];simp⟩,by simp⟩
  add_mem' := by
    rintro x y ⟨a,b,⟨hx,hb⟩,ha⟩ ⟨c,d,⟨hy,hd⟩,he⟩
    refine ⟨a*d+c*b,b*d,⟨?_,rep_mul hb hd⟩,?_⟩
    · rw [map_add,map_mul,map_mul,hx,hy,map_mul];ring
    · rw [map_add,map_mul,map_mul]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ ha) (Ideal.mul_mem_right _ _ he)
  smul_mem' := by
    rintro y x ⟨a,b,⟨hx,hb⟩,ha⟩
    obtain ⟨c,d,hy,hd⟩ := hc.cover y
    refine ⟨c*a,d*b,⟨?_,rep_mul hd hb⟩,?_⟩
    · rw [smul_eq_mul,map_mul,map_mul,hx,hy];ring
    · rw [map_mul]
      exact Ideal.mul_mem_left _ _ ha
theorem chart_direct (π : A →+* B) (h : ρ f ∈ thick 0 t) : chartOrder π ρ (π f) t :=
  ⟨f,1,⟨by simp,by rw [thick_one];simp⟩,h⟩
theorem chart_onto (hc : ChartAt π.toRingHom ρ J) {V : Submodule K A}
    (hv : ∀ f ∈ V, ρ f ∈ thick 0 t) :
    hull (enlarge (liftSystem F π V)) ≤ orderIdeal π.toRingHom ρ hc t := by
  let S := orderIdeal π.toRingHom ρ hc t
  have h : liftSystem F π V ≤ S.restrictScalars F := by
    apply Submodule.span_le.mpr
    rintro _ ⟨f,hf,rfl⟩
    exact chart_direct π.toRingHom (hv f hf)
  apply Ideal.span_le.mpr
  exact show enlarge (liftSystem F π V) ≤ S.restrictScalars F from
    enlarge_le (fun f hf e _ => S.mul_mem_right _ (h hf))
theorem chart_above (hc : ChartAt π.toRingHom ρ J) (hp : J.IsPrime)
    (h : x ∈ orderIdeal π.toRingHom ρ hc t) (ht : 0 < t) : x ∈ J := by
  obtain ⟨a,b,⟨ha,hb⟩,hx⟩ := h
  have hu := (hc.atPoint a).mpr (show ρ a ∈ thick 0 1 from by
    rw [thick_at_zero] at hx ⊢
    exact Ideal.pow_le_pow_right ht hx)
  rw [ha] at hu
  exact (hp.mem_or_mem hu).resolve_right ((hc.atPoint b).not.mpr hb)
def Restriction (π : A →ₐ[K] B) : Prop :=
  Function.Injective π ∧ ∀ x, ∃ a b, π a = x * π b ∧ IsUnit (π b)
theorem restricted {ι : Type} (e : (τ ⊕ ι) ≃ σ) (K : Type) [Field K] :
    Restriction (generic e K) := ⟨generic_injective e K,generic_cover e⟩
theorem restriction_id (σ K : Type) [Field K] :
    Restriction (AlgHom.id K (MvPolynomial σ K)) :=
  ⟨fun _ _ h => h,fun x => ⟨x,1,by simp⟩⟩
theorem Restriction.chart (h : Restriction π) (hw : ∀ i, 0 < w i) (hj : J.IsPrime)
    (hδ : RingHom.ker δ = J.comap π) :
    ChartAt π.toRingHom (branch δ w) J := by
  have hx (x : A) : π.toRingHom x ∈ J ↔ branch δ w x ∈ thick 0 1 := by
    rw [branch_first hw,← RingHom.mem_ker,hδ]
    rfl
  refine ⟨fun x => ?_,hx⟩
  obtain ⟨a,b,ha,hb⟩ := h.2 x
  exact ⟨a,b,ha,(hx b).not.mp (fun he => hj.ne_top (Ideal.eq_top_of_isUnit_mem _ he hb))⟩
end Atlas71.Multi
end
end

/- AtlasSight71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
variable {σ K L τ F : Type} [Field K] [Field L] [Algebra K L] [Field F] [Algebra K F]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
local notation "Germ" => MvPolynomial σ L
variable {w : σ → ℕ} {s t : ℕ}
variable {f g : MvPolynomial σ K} {x y : MvPolynomial τ F}
variable {I : Ideal (MvPolynomial σ K)} {J : Ideal (MvPolynomial τ F)}
variable {δ : MvPolynomial σ K →ₐ[K] L} {π : MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable {ρ : MvPolynomial σ K →+* MvPolynomial σ L}
variable [Fintype σ] {N : Net K σ}
theorem order_quotient (hπ : Restriction π) (hw : ∀ i, 0 < w i)
    (hc : ChartAt π.toRingHom (branch δ w) J) (hf : f ≠ 0)
    (h : chartOrder π.toRingHom (branch δ w) (π f * x) t) :
    chartOrder π.toRingHom (branch δ w) x (t - orderAt δ w f) := by
  obtain ⟨a,b,hx⟩ := hc.cover x
  refine ⟨a,b,hx,?_⟩
  by_cases ha : a = 0
  · simp [ha]
  obtain ⟨c,d,⟨h₁,h₂⟩,h₃⟩ := h
  have hd : δ d ≠ 0 := (branch_first hw).not.mp h₂
  have hd' : d ≠ 0 := by rintro rfl;exact hd (map_zero _)
  have he : a*f*d = c*b := by
    apply hπ.1
    simp only [AlgHom.toRingHom_eq_coe,RingHom.coe_coe] at hx h₁
    have hx' : π a = x * π b := hx.1
    rw [map_mul,map_mul,map_mul,hx',h₁]
    ring
  have hm : branch δ w (a*f*d) ∈ thick 0 t := by
    rw [he,map_mul];exact Ideal.mul_mem_right _ _ h₃
  rw [branch_cost hw (mul_ne_zero (mul_ne_zero ha hf) hd'),
    orderAt_mul _ _ (mul_ne_zero ha hf) hd',orderAt_mul _ _ ha hf,orderAt_off _ hd] at hm
  rw [branch_cost hw ha];omega
theorem Net.branch_hull (N : Net K σ) (hc : ChartAt π.toRingHom (branch δ N.w) J)
    {p : ℕ} [CharP L p] (ha : N.Valid p) (ht : t ≤ N.T) :
    hull (enlarge (liftSystem F π (N.V t))) ≤
      orderIdeal π.toRingHom (branch δ N.w) hc (t-N.top (RingHom.ker δ)) :=
  chart_onto hc fun _ hf => (branch_thick N.bound).mpr (N.order δ ha ht hf)
theorem Net.branch_discount (N : Net K σ) (hπ : Restriction π)
    (hc : ChartAt π.toRingHom (branch δ N.w) J)
    {p : ℕ} [CharP L p] (ha : N.Valid p) (ht : t ≤ N.T) (hf : f ≠ 0)
    (he : π f = x*y) :
    hull (discount (enlarge (liftSystem F π (N.V t))) x) ≤
      orderIdeal π.toRingHom (branch δ N.w) hc (t-N.top (RingHom.ker δ)-orderAt δ N.w f) := by
  apply Ideal.span_le.mpr
  intro g hg
  apply order_quotient hπ N.bound hc hf
  rw [he,mul_right_comm]
  exact Ideal.mul_mem_right _ _ (N.branch_hull hc ha ht (Ideal.subset_span
    (show x*g ∈ enlarge (liftSystem F π (N.V t)) from hg)))
theorem Net.avoids (N : Net K σ) (hj : J.IsPrime) (ha : N.top (J.comap π) < t)
    (ht : t ≤ N.T) : hull (enlarge (liftSystem F π (N.V t))) ≤ J := by
  have h : liftSystem F π (N.V t) ≤ J.restrictScalars F := by
    apply Submodule.span_le.mpr
    rintro _ ⟨f,hf,rfl⟩
    exact N.vanish ht ha hf
  exact Ideal.span_le.mpr (show enlarge (liftSystem F π (N.V t)) ≤ J.restrictScalars F from
    enlarge_le (fun _ hf _ _ => J.mul_mem_right _ (h hf)))
theorem Net.witness (N : Net K σ) (hj : J.IsPrime) (ha : t ≤ N.top (J.comap π)) :
    ∃ f ∈ N.V t, π f ∉ J := by
  obtain ⟨f,hf,hx⟩ := N.attain (hj.comap π).ne_top
  exact ⟨f,N.nested ha hf,hx⟩
end Atlas71.Multi
end
end

/- AtlasRegularPoint71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
variable {σ K L τ F : Type} [Field K] [Field L] [Algebra K L] [Field F] [Algebra K F]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
local notation "Germ" => MvPolynomial σ L
variable {w : σ → ℕ} {s t : ℕ}
variable {f g : MvPolynomial σ K} {x y : MvPolynomial τ F}
variable {I : Ideal (MvPolynomial σ K)} {J : Ideal (MvPolynomial τ F)}
variable {δ : MvPolynomial σ K →ₐ[K] L} {π : MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable {ρ : MvPolynomial σ K →+* MvPolynomial σ L}
variable [Fintype σ] {N : Net K σ}
variable {p : ℕ} [Fact p.Prime] [CharP K p] [IsAlgClosed K]
omit [Fintype σ] [Fact p.Prime] [CharP K p] [IsAlgClosed K] in
theorem partial_smaller {i : σ} (h : pderiv i f ≠ 0) :
    (pderiv i f).totalDegree < f.totalDegree := by
  obtain ⟨d,hd,he⟩ := (pderiv i f).support.exists_mem_eq_sup (support_nonempty.mpr h)
    (fun a => Finsupp.degree a)
  have hv : (d+Finsupp.single i 1).degree ≤ f.totalDegree :=
    Finset.le_sup (f:=fun a => Finsupp.degree a) (support_partial hd)
  change (pderiv i f).totalDegree = d.degree at he
  rw [he]
  rw [map_add,Finsupp.degree_single] at hv
  exact hv
theorem extract_power (h : ∀ i, pderiv i f = 0) : ∃ g : A, g^p = f := by
  have hp := (Fact.out : Nat.Prime p)
  have hex (a : σ →₀ ℕ) (ha : a ∈ f.support) : ∃ g : A, g^p = monomial a (f.coeff a) := by
    have hd (i : σ) : p ∣ a i := by
      by_cases h₀ : a i = 0
      · rw [h₀];exact dvd_zero _
      apply (CharP.cast_eq_zero_iff K p _).mp
      by_contra hc
      have hh := support_remove ha (Nat.pos_of_ne_zero h₀) hc
      simp [h] at hh
    obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (f.coeff a) hp.pos
    let b : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => a i / p
    have hb : p • b = a := by
      ext i;rw [Finsupp.smul_apply,smul_eq_mul];exact Nat.mul_div_cancel' (hd i)
    exact ⟨monomial b c,by rw [monomial_pow,hb,hc]⟩
  choose! g hg using hex
  refine ⟨∑ d ∈ f.support, g d,?_⟩
  rw [sum_pow_char]
  conv => rhs;rw [as_sum f]
  exact sum_congr rfl hg
theorem regular_element (p : ℕ) [Fact p.Prime] [CharP K p] (hi : I.IsPrime) (hn : I ≠ ⊥) :
    ∃ f ∈ I, ∃ j, pderiv j f ∉ I := by
  have hex : ∃ n, ∃ f ∈ I, f ≠ 0 ∧ f.totalDegree = n := by
    obtain ⟨f,hf,h⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
    exact ⟨_,f,hf,h,rfl⟩
  obtain ⟨f,hf,h₀,hv⟩ := Nat.find_spec hex
  have hm (g : A) (hg : g ∈ I) (hn : g ≠ 0) : f.totalDegree ≤ g.totalDegree := by
    rw [hv]; exact Nat.find_min' hex ⟨g,hg,hn,rfl⟩
  refine ⟨f,hf,?_⟩
  by_contra! hs
  have hu (i : σ) : pderiv i f = 0 := by
    by_contra ht
    exact (partial_smaller ht).not_ge (hm _ (hs i) ht)
  obtain ⟨g,rfl⟩ := extract_power (p:=p) hu
  have hg : g ≠ 0 := by rintro rfl;exact h₀ (zero_pow (Fact.out : Nat.Prime p).ne_zero)
  have hx := hi.mem_of_pow_mem _ hf
  have h₁ : g.totalDegree ≠ 0 := by
    intro h
    have he := totalDegree_eq_zero_iff_eq_C.mp h
    have hc : g.coeff 0 ≠ 0 := fun hc => hg (by rw [he,hc,map_zero])
    exact hi.ne_top (Ideal.eq_top_of_isUnit_mem _ hx (by rw [he];exact hc.isUnit.map C))
  have hpow : (g^p).totalDegree = p*g.totalDegree :=
    wt_pow (w:=fun a => a.degree) (fun a b => map_add _ _ _) hg p
  apply (hm _ hx hg).not_gt
  rw [hpow]
  simpa using Nat.mul_lt_mul_of_pos_right (Fact.out : Nat.Prime p).one_lt (Nat.pos_of_ne_zero h₁)
omit [Fintype σ] [Fact p.Prime] [CharP K p] [IsAlgClosed K] in
theorem outside_var (v : τ → σ) {i : σ} (h : ∀ j, v j ≠ i) (f : MvPolynomial τ K) :
    pderiv i (rename v f) = 0 := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add,map_add,hp,hq,add_zero]
  | mul_X f j hf => rw [map_mul,rename_X,pderiv_mul,hf,pderiv_X_of_ne (h j)];simp
omit [Fact p.Prime] [CharP K p] [IsAlgClosed K] in
theorem coord_relation [Fintype τ] (hi : I.IsPrime) (v : τ → σ) (hd : dim I < Fintype.card τ) :
    I.comap (rename v : MvPolynomial τ K →ₐ[K] A) ≠ ⊥ := by
  intro h
  let φ := (Ideal.Quotient.mkₐ K I).comp (rename v)
  have hinj : Function.Injective φ := by
    apply (injective_iff_map_eq_zero φ).mpr
    intro f hf
    have hg : f ∈ I.comap (rename v : MvPolynomial τ K →ₐ[K] A) :=
      show rename v f ∈ I from Ideal.Quotient.eq_zero_iff_mem.mp hf
    exact Ideal.mem_bot.mp (h ▸ hg)
  have hu := trdeg_le_of_injective φ hinj
  rw [quotient_dimension hi] at hu
  exact (show ¬ (Fintype.card τ : Cardinal.{0}) ≤ (dim I : Cardinal.{0}) by
    exact_mod_cast hd.not_ge) (by simpa using hu)
theorem next_coord (p : ℕ) [Fact p.Prime] [CharP K p]
    (hi : I.IsPrime) (s : Finset σ) (hd : dim I < s.card) :
    ∃ f ∈ I, ∃ j ∈ s, pderiv j f ∉ I ∧ ∀ i ∉ s, pderiv i f = 0 := by
  let v := fun i : s => i.val
  have hh := coord_relation hi v (by simpa using hd)
  obtain ⟨f,hf,j,hj⟩ := regular_element (p:=p) (hi.comap _) hh
  refine ⟨rename v f,hf,v j,j.property,?_,fun i h => outside_var (i:=i) v (fun k he => h (he ▸ (show v k ∈ s from k.property))) f⟩
  rw [pderiv_rename (show Function.Injective v from Subtype.val_injective)]
  exact hj
end Atlas71.Multi
end
end
end Twice
