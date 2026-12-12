import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic
import ProximityPrize.SubmissionLower.Jet4_Low77Marks
import ProximityPrize.SubmissionLower.Jet4_Subcase2bSound24k

set_option Elab.async false

set_option autoImplicit false

namespace Koala6977.Low.Power

/-- A strict price on the coprime remainder is incompatible with the order
lower bound once the factor and remainder receipts share a common denominator. -/
theorem reject_remainder {R G H mass r e den excess scale cost : ℕ}
    (hmass : 0 < mass) (hr : r*mass ≤ R) (hsum : R = e*G + H)
    (hg : den*G ≤ (den+excess)*mass) (hh : scale*H ≤ cost*mass)
    (hstrict : e*(den+excess)*scale + den*cost < r*den*scale) : False := by
  have h₁ := Nat.mul_le_mul_left (den*scale) (hsum ▸ hr)
  have h₂ := Nat.mul_le_mul_left (e*scale) hg
  have h₃ := Nat.mul_le_mul_left den hh
  have h₄ := Nat.mul_lt_mul_of_pos_right hstrict hmass
  nlinarith only [h₁,h₂,h₃,h₄]

/-- Successive quotient tests force an actual E-th power; quotient spaces
from different exponents are never added. -/
theorem power_dvd {A : Type*} [CommMonoid A] {f g : A} (E : ℕ)
    (rule : ∀ e < E, ∀ q, f = g^e*q → ¬g ∣ q → False) : g^E ∣ f := by
  classical
  have h : ∀ n ≤ E, g^n ∣ f := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      obtain ⟨q,hq⟩ := ih (by omega)
      have hd : g ∣ q := by by_contra h; exact rule n (by omega) q hq h
      obtain ⟨b,hb⟩ := hd
      exact ⟨b, by rw [hq,hb,pow_succ,mul_assoc]⟩
  exact h E le_rfl

/-- Apply the selected scalar price to an entire indexed valuation family. -/
theorem fixed_power {A ι : Type*} [CommMonoidWithZero A] [Nontrivial A] [NoZeroDivisors A]
    (U : Finset ι) (w : ι → ℕ) (v : ι → A → ℕ)
    (hprod : ∀ i ∈ U, ∀ a b, a ≠ 0 → b ≠ 0 → v i (a*b) = v i a + v i b)
    {f g : A} (hf : f ≠ 0) (hg : g ≠ 0) (hvpow : ∀ i ∈ U, ∀ e, v i (g^e) = e * v i g)
    {r E den excess : ℕ} (hr : ∀ i ∈ U, r ≤ v i f)
    (hmass : 0 < ∑ i ∈ U, w i)
    (hcharge : den*(∑ i ∈ U, v i g*w i) ≤ (den+excess)*(∑ i ∈ U, w i))
    (facets : ∀ e < E, ∀ q, f = g^e*q → q ≠ 0 → ¬g ∣ q →
      ∃ scale cost, scale*(∑ i ∈ U, v i q*w i) ≤ cost*(∑ i ∈ U, w i) ∧
        e*(den+excess)*scale+den*cost < r*den*scale) : g^E ∣ f := by
  apply power_dvd E
  intro e he q hq hn
  have hq0 : q ≠ 0 := fun h => hf (by rw [hq,h,mul_zero])
  obtain ⟨sc,c,hc,hstrict⟩ := facets e he q hq hq0 hn
  apply reject_remainder hmass (R := ∑ i ∈ U, v i f*w i) (by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => Nat.mul_le_mul_right _ (hr i hi)) _ hcharge hc hstrict
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hq,hprod i hi _ _ (pow_ne_zero _ hg) hq0,hvpow i hi]
  ring

/-- A box of coefficients whose surviving elements are multiples costs only
the dimension of the quotient coefficient space. -/
theorem fixed_box_rank {k V Carrier : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup Carrier] [Module k Carrier] (A B W : Submodule k V) [Module.Finite k A]
    (Q : Submodule k Carrier) [Module.Finite k Q] (mul : Carrier →ₗ[k] V)
    (hWA : W ≤ A) (hBA : B ≤ A) (hres : W ⊓ B ≤ Q.map mul) :
    Module.finrank k W + Module.finrank k B ≤ Module.finrank k A + Module.finrank k Q := by
  let := Module.Finite.of_injective (Submodule.inclusion hWA) (Submodule.inclusion_injective hWA)
  let := Module.Finite.of_injective (Submodule.inclusion hBA) (Submodule.inclusion_injective hBA)
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq W B
  have h2 := Submodule.finrank_mono (sup_le hWA hBA)
  have h3 := Submodule.finrank_mono hres
  have h4 := Submodule.finrank_map_le mul (p := Q)
  omega

end Koala6977.Low.Power
namespace Koala6977.Low.Fixed
open Finset MvPolynomial Koala6977.Low.Mark Koala6977.Low.Power
open Koala6978.Jet4.Subcase2bCore Koala6978.Jet4.Subcase2bCertBase Koala6978.Jet4.Subcase2bCertBase24k
open Koala6978.Jet4.Subcase2bSound Koala6978.Jet4.Subcase2bSound24k
open Koala6978.Jet4.Row4Bank24000 (jetExponents24000 cap24000 cap24000_antitone)
open K1_13_2_2 (gradeWeight oldWeight)

def facet (p : Params) (r ex b j t e : Nat) : Bool :=
  let scale := 4*p.mu*CAP_UNIT
  e*(EX_DEN+ex)*scale + EX_DEN*price p (b-e*p.bl) (j-e*p.jl) (t-e*p.tl) < r*EX_DEN*scale

theorem div_of_box {k ι : Type*} [Field k] [CharP k K1.p] [Infinite k]
    (ctx : Subcase2bCtx k ι) (p : Params) (ha : Applicable ctx p) {r E ex b j t : Nat}
    (hm : 0 < ctx.M)
    (hex : EX_DEN*(∑ i ∈ ctx.T, (ctx.vP i ctx.g0 - 1)*ctx.w i) ≤ ex*ctx.M)
    (hfac : (List.range E).all (facet p r ex b j t) = true)
    {f : MvPolynomial (Fin 4) k} (hf : f ≠ 0) (hV : f ∈ symPowSubmodule ctx.T ctx.P ctx.hP r)
    (hb : f ∈ Box4Submodule k b j t) : ctx.g0^E ∣ f := by
  have hg := ctx.hg0_irred.ne_zero
  have hsum : (∑ i ∈ ctx.T,ctx.vP i ctx.g0*ctx.w i) =
      (∑ i ∈ ctx.T,(ctx.vP i ctx.g0-1)*ctx.w i)+ctx.M := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have hv := ctx.vP_pos_of_mem i hi ctx.g0 (ctx.hg0_mem i hi) hg
    rw [← Nat.succ_mul]
    congr 1; omega
  apply fixed_power ctx.T ctx.w ctx.vP ctx.vP_mul hf hg (fun i hi e => ctx.vP_pow hi hg e)
    (fun i hi => ctx.vP_ge_of_mem_symPow i hi _ _ hf (hV i hi)) hm (den:=EX_DEN) (excess:=ex) ?_
  · intro e he q hq hq0 hnd
    obtain ⟨b0,j0,t0⟩ := mem_box4Submodule_iff.mp hb
    obtain ⟨pb,pj,pt⟩ := shape4_pow_eq hg e
    obtain ⟨mb,mj,mt⟩ := shape4_mul_eq (pow_ne_zero e hg) hq0
    rw [← hq,pb] at mb
    rw [← hq,pj] at mj
    rw [← hq,pt] at mt
    have hb1 := Nat.mul_le_mul_left e ha.lowerB
    have hj1 := Nat.mul_le_mul_left e ha.lowerJ
    have ht1 := Nat.mul_le_mul_left e ha.lowerT
    have hp := (coprime_charge ctx p ha q hq0 hnd).trans (price_mono p
      (b':=b-e*p.bl) (j':=j-e*p.jl) (t':=t-e*p.tl) (by omega) (by omega) (by omega))
    refine ⟨4*p.mu*CAP_UNIT,_,?_,of_decide_eq_true (List.all_eq_true.mp hfac e (List.mem_range.mpr he))⟩
    calc 4*p.mu*CAP_UNIT*(∑ i ∈ ctx.T, ctx.vP i q*ctx.w i) =
        (4*(∑ i ∈ ctx.T, ctx.vP i q*ctx.w i))*(p.mu*CAP_UNIT) := by ring
      _ ≤ _ := Nat.mul_le_mul hp ha.mass
  · change EX_DEN*(∑ i ∈ ctx.T,ctx.vP i ctx.g0*ctx.w i) ≤ (EX_DEN+ex)*ctx.M
    rw [hsum,Nat.mul_add,Nat.add_mul,Nat.add_comm (EX_DEN*ctx.M)]
    exact Nat.add_le_add_right hex _

theorem flat_box_rank {k : Type*} [Field k] {b j t : Nat} (hb : b ≤ 32160)
    (hj : j ≤ 13920) (ht : t ≤ 4320) (hjb : j ≤ b) (hc : j ≤ cap24000 b) :
    Module.finrank k (jetBoxSubmodule24k k b j t) = exact4dO1_8000 b j t := by
  rw [jetBoxSubmodule24k_finrank]
  exact (exact4dO1Raw_eq_ambCount24000 b j t hb hj ht hjb (fun q hq => hc.trans (cap24000_antitone hq))).symm

theorem into_flat {k : Type*} [Field k] {b j t : Nat} (hb : b ≤ 32160)
    (hj : j ≤ 13920) (ht : t ≤ 4320) (hc : j ≤ cap24000 b) :
    Box4Submodule k b j t ≤ jetBoxSubmodule24k k b j t := by
  intro f hf
  apply (mem_restrictSupport_iff k).mpr
  intro n hn
  have hh := (mem_restrictSupport_iff k).mp hf hn
  refine ⟨?_,hh⟩
  obtain ⟨hg,hi,hhT⟩ := hh
  have h1 : n.weight gradeWeight ≤ b := by
    simpa [Finsupp.weight_apply,Finsupp.sum_fintype,gradeWeight] using hg
  have h2 : n.weight oldWeight ≤ j := by
    simpa [Finsupp.weight_apply,Finsupp.sum_fintype,oldWeight,Nat.mul_comm] using hi
  refine ⟨h1.trans hb,h2.trans hj,hhT.trans ht,?_⟩
  have h3 : n 1+n 2+n 3 ≤ n.weight oldWeight := by
    simp [Finsupp.weight_apply,Finsupp.sum_fintype,Fin.sum_univ_four,oldWeight]
    omega
  exact h3.trans (h2.trans (hc.trans (cap24000_antitone h1)))

def check (p : Params) (r E ex b j t fee : Nat) : Bool :=
  let rb := max (b-E*p.bl) (j-E*p.jl)
  let rj := j-E*p.jl
  let rt := t-E*p.tl
  b≤32160 && j≤13920 && t≤4320 && j≤b && j≤cap24000 b &&
    (List.range E).all (facet p r ex b j t) &&
    1911342284634230 + exact4dO1_8000 rb rj rt ≤ fee + exact4dO1_8000 b j t

theorem check_sound {k ι : Type*} [Field k] [CharP k K1.p] [Infinite k]
    (ctx : Subcase2bCtx k ι) (p : Params) (ha : Applicable ctx p) {r E ex b j t fee : Nat} (hm : 0 < ctx.M)
    (hex : EX_DEN*(∑ i ∈ ctx.T, (ctx.vP i ctx.g0 - 1)*ctx.w i) ≤ ex*ctx.M)
    (h : check p r E ex b j t fee = true) :
    Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r) ≤ fee := by
  classical
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hb,hj⟩,ht⟩,hjb⟩,hc⟩,hs⟩,hn⟩ := h
  let ambient := jetSubmodule24000 k
  let V := ambient ⊓ symPowSubmodule ctx.T ctx.P ctx.hP r
  let B := jetBoxSubmodule24k k b j t
  let A := V ⊓ B
  let := jetSubmodule24000_finite (k:=k)
  let g := ctx.g0^E
  have hg : g ≠ 0 := pow_ne_zero E ctx.hg0_irred.ne_zero
  have hd : ∀ f ∈ A, g ∣ f := by
    intro f hf
    by_cases hz : f=0
    · rw [hz];exact dvd_zero _
    exact div_of_box ctx p ha hm hex hs hz hf.1.2 (jetBoxSubmodule24k_le_box4 _ _ _ hf.2)
  let rb := max (b-E*p.bl) (j-E*p.jl)
  let rj := j-E*p.jl
  let rt := t-E*p.tl
  have hrb : rb ≤ b := by dsimp [rb];omega
  have hrj : rj ≤ rb := le_max_right _ _
  have hrc : rj ≤ cap24000 rb := (Nat.sub_le _ _).trans (hc.trans (cap24000_antitone hrb))
  let Q := jetBoxSubmodule24k k rb rj rt
  have hsub : quotientSubmodule A g ≤ Q := by
    have h0 : A ≤ Box4Submodule k b j t := inf_le_right.trans (jetBoxSubmodule24k_le_box4 b j t)
    have h1 := quotientSubmodule_le_box4_sub h0 hg
    have ⟨pb,pj,pt⟩ := shape4_pow_eq ctx.hg0_irred.ne_zero E
    have he1 := Nat.mul_le_mul_left E ha.lowerB
    have he2 := Nat.mul_le_mul_left E ha.lowerJ
    have he3 := Nat.mul_le_mul_left E ha.lowerT
    refine le_trans ?_ (into_flat (hrb.trans hb) ((Nat.sub_le _ _).trans hj) ((Nat.sub_le _ _).trans ht) hrc)
    intro q hq
    obtain ⟨hB,hJ,hT⟩ := mem_box4Submodule_iff.mp (h1 hq)
    apply mem_box4Submodule_iff.mpr
    dsimp [g] at hB hJ hT
    dsimp [rb,rj,rt]; omega
  let := jetBoxSubmodule24k_finite (k:=k) rb rj rt
  have hq := Submodule.finrank_mono hsub
  rw [finrank_quotientSubmodule A hg hd] at hq
  have hgss := grassmann_inf_finrank (show V ≤ ambient from inf_le_left) (jetBoxSubmodule24k_le_jetSubmodule24000 b j t (k:=k))
  have hdimB := flat_box_rank (k:=k) hb hj ht hjb hc
  have hdimQ := flat_box_rank (k:=k) (b:=rb) (j:=rj) (t:=rt) (hrb.trans hb) ((Nat.sub_le _ _).trans hj) ((Nat.sub_le _ _).trans ht) hrj hrc
  change Module.finrank k V ≤ fee
  change Module.finrank k A ≤ Module.finrank k Q at hq
  change Module.finrank k V + Module.finrank k B ≤ Module.finrank k ambient + Module.finrank k A at hgss
  rw [show Module.finrank k ambient = 1911342284634230 from jetSubmodule24000_finrank,show Module.finrank k B = _ from hdimB] at hgss
  rw [show Module.finrank k Q = _ from hdimQ] at hq
  dsimp [rb,rj,rt] at hq
  omega
end Koala6977.Low.Fixed
namespace Koala6977.Low.Fixed
open Koala6977.Low.Mark
structure Entry where
  p : Params
  r : Nat
  e : Nat
  ex : Nat
  b : Nat
  j : Nat
  t : Nat
  fee : Nat
def entryOK (v : Entry) := check v.p v.r v.e v.ex v.b v.j v.t v.fee
end Koala6977.Low.Fixed
