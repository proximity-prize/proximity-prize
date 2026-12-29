import ProximityPrize.SubmissionLower.GapRoll
import ProximityPrize.SubmissionLower.RowBounds
import ProximityPrize.SubmissionLower.Odd107
import ProximityPrize.SubmissionLower.WideRows
import ProximityPrize.SubmissionLower.Band107
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71.Swell

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam


open Clipped Bevel

open Aster71.Contact.Triple
open Aster71.Step14
open Aster71.Contact.Triple.LineEight
variable {f : Info} {x : Bevel.Window} {sheet : Aster71.Step14.Sheet}

def twoSpare14 (ρ : K →+* k) (fam : Family) (E : Type) [Field E]
    [Algebra (Polynomial k) E] (H : Form k) :=
  1 < (fam.labels.filter (fun z =>
    ¬ eval (fieldJet E ρ fam z) (MvPolynomial.map (algebraMap (Polynomial k) E) H) = 0)).card

theorem Trace.twice_floor14 (τ : Trace ρ fam D S) (q : ℕ)
    (hs : twoSpare14 ρ fam E H)
    (hp : ∀ i, Precision (grid ρ i) (word ρ fam i) H (μ i)) :
    2*q*178324-132078 ≤ (∑ i, ((q-μ i)+(q-1-μ i))) +
      (altitude (131071+D.natDegree) H + altitude (131071+D.natDegree) H) := by
  unfold twoSpare14 at hs
  obtain ⟨z,hz,z',hz',hne⟩ := Finset.one_lt_card.mp hs
  obtain ⟨hz,hn⟩ := mem_filter.mp hz
  obtain ⟨hz',hn'⟩ := mem_filter.mp hz'
  obtain ⟨J,hc,hJ⟩ := chosen ρ fam hz
  obtain ⟨V,hc',hV⟩ := chosen ρ fam hz'
  have hf (z : K) (hz : z ∈ fam.labels) :
      ((fam.g z).map ρ).natDegree ≤ 131071+D.natDegree :=
    (Polynomial.natDegree_map_le ..).trans (τ.fits z hz)
  have hpair : (J ∩ V).card ≤ 132078 := by
    have hne' : (fam.g z).map ρ ≠ (fam.g z').map ρ :=
      fun he => fam.distinct hz hz' hne ((Polynomial.map_injective _ ρ.injective) he)
    have hx : (J ∩ V).card ≤ ((fam.g z).map ρ - (fam.g z').map ρ).natDegree := by
      apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero
        (sub_ne_zero.mpr hne') (grid_inj ρ).injOn
      intro i hi
      rw [Polynomial.eval_sub,hJ i (mem_inter.mp hi).1,hV i (mem_inter.mp hi).2,sub_self]
    have hd := hx.trans ((Polynomial.natDegree_sub_le ..).trans (max_le (hf z hz) (hf z' hz')))
    have := τ.tight
    omega
  have short (w : K) (hw : w ∈ fam.labels)
      (hnw : eval (jets w) (toE H) ≠ 0)
      (A : Finset I) (ha : A.card=178324)
      (hsw : ∀ i ∈ A, ((fam.g w).map ρ).eval (grid ρ i) = word ρ fam i) :
      q*178324 ≤ (∑ i ∈ A, (q-μ i)) + altitude (131071+D.natDegree) H := by
    have hn : eval (state ((fam.g w).map ρ)) H ≠ 0 := fun he => hnw (read_zero.mpr he)
    have hr := (roots_bound (J:=A) (μ:=μ) (grid_inj ρ) hn
      (fun i h => read_order (hsw i h) (hp i).divides)).trans (read_degree (hf w hw) H)
    have h := sum_shortfall A μ 1 q
    simp only [ha,one_mul] at h
    exact h.trans (Nat.add_le_add_left hr _)
  have h₁ := short z hz hn J hc hJ
  have h₂ := short z' hz' hn' V hc' hV
  have hU : (∑ i ∈ J ∪ V, (q-μ i)) ≤ ∑ i, (q-μ i) :=
    sum_le_univ_sum_of_nonneg (fun i => Nat.zero_le _)
  have hI : (∑ i ∈ J ∩ V, (q-μ i)) ≤ (∑ i, (q-1-μ i)) + 132078 := by
    refine le_trans (show (∑ i ∈ J ∩ V, (q-μ i)) ≤
      ∑ i ∈ J ∩ V, ((q-1-μ i)+1) from sum_le_sum fun _ _ => by omega) ?_
    rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one]
    exact Nat.add_le_add (sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)) hpair
  have hu := Finset.sum_union_inter (f:=fun i => q-μ i) (s₁:=J) (s₂:=V)
  rw [sum_add_distrib]
  clear * - h₁ h₂ hU hI hu
  omega

structure Means (ρ : K →+* k) (fam : Family) (E : Type) [Field E]
    [Algebra (Polynomial k) E] (H : Form k) (f : Info) : Prop where
  money : Affine.budget (Affine.lane f.lane) H.totalDegree (Raw.index H)<(hits fam (fieldJet E ρ fam) H).card
  spare : f.gap=1 → twoSpare14 ρ fam E H

theorem Trace.grant (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hf : Means ρ fam E H f)
    (hd : 620<D.natDegree) (hb : f.b=H.totalDegree) (hu : f.u=Raw.index H)
    (hs : topSlope H=f.b+j)
    (hD : f.family=2 → Clipped.endWeight H=2)
    (hpair : f.family=2 → Bevel.topPair H=f.r)
    (hL : f.family=1 → Raw.index H=6 ∧ Clipped.endWeight H≤1)
    (hcre : f.family=0 → 3≤f.parity →
      ∃ y∈H.support, Finsupp.weight slope y=topSlope H ∧ y.degree=f.parity)
    (hE : f.parity=1 → f.b≤13 ∧ summit H%2=0)
    (hO : f.parity=2 → f.b≤13 ∧ summit H%2=1)
    (hp : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i)) :
    (f.fund j).met (altitude (131071+D.natDegree) H) D.natDegree μ := by
  intro M
  by_cases h23 : 23≤M
  · simp only [Info.fund,Info.common,Vault.work,Vault.level,if_pos h23]
    split
    next hc =>
      exact (τ.twice_floor14 (Vault.pairOrder M) (hf.spare hc) hp).trans (Nat.le_add_right ..)
    exact Nat.zero_le _
  by_cases h22 : M=22
  · subst M
    simp only [Info.fund, Vault.work, Vault.level, if_neg h23, if_pos rfl, if_true]
    split
    next hc =>
      obtain ⟨hi,ht⟩ := hL hc.1
      obtain ⟨hl,hv⟩ := hO hc.2.1
      rw [show f.depth 22 = 22 from by simp [Info.depth]]
      exact τ.oddTwentyTwo g hh hi ht (by omega) hp hv (by omega) τ.tight
    exact Nat.zero_le _
  by_cases h21 : M=21
  · simp only [Info.fund,Vault.work,Vault.level,if_neg h23,if_neg h22,if_pos h21]
    subst M
    split
    next hc =>
      obtain ⟨hi,ht⟩ := hL hc.1
      obtain ⟨hl,hv⟩ := hE hc.2
      have h8 := plusReserve8' (grid_inj ρ) IRSProfile.card_index hp hi ht (by omega) hv τ.positive
      have h10 := τ.evenTen g hh hi ht (by omega) hp hv
      rw [show f.depth 21 = 12 from by simp [Info.depth], Finset.sum_add_distrib]
      change 3419944 ≤ ((∑ i,(8-μ i)) + ∑ i,(10-μ i)) +
        (altitude (131071+D.natDegree) H + altitude (131071+D.natDegree) H) + 12*(1007-D.natDegree)
      change 1572860+4*D.natDegree ≤ (∑ i,(8-μ i)) + altitude (131071+D.natDegree) H at h8
      clear * - h8 h10
      omega
    exact Nat.zero_le _
  by_cases h20 : M=20
  · simp only [Info.fund,Vault.work,Vault.level,if_neg h23,if_neg h22,if_neg h21,if_pos h20]
    subst M
    split
    next hc =>
      obtain ⟨hi,ht⟩ := hL hc.1
      obtain ⟨hl,hv⟩ := hO hc.2
      have h₀ : 131071 ≤ 131071+D.natDegree := Nat.le_add_right ..
      have h7 := reserve7 (grid_inj ρ) IRSProfile.card_index hp hi ht (by omega) h₀
      have h9 := plusReserve9 (grid_inj ρ) IRSProfile.card_index hp hi ht (by omega) hv h₀
      apply le_trans _ (Nat.le_add_right ..)
      rw [Finset.sum_add_distrib]
      change 3014633 ≤ ((∑ i,(7-μ i)) + ∑ i,(9-μ i)) +
        (altitude (131071+D.natDegree) H + altitude (131071+D.natDegree) H)
      change 1310710 ≤ (∑ i,(7-μ i)) + altitude (131071+D.natDegree) H at h7
      change 1703923 ≤ (∑ i,(9-μ i)) + altitude (131071+D.natDegree) H at h9
      clear * - h7 h9
      omega
    exact Nat.zero_le _
  by_cases h19 : M=19
  · simp only [Info.fund,Vault.work,Vault.level,if_neg h23,if_neg h22,if_neg h21,if_neg h20,if_pos h19]
    subst M
    split
    next hc =>
      have hq : Bevel.topPair H=3 := (hpair hc.1).trans hc.2.2.1
      rw [show f.depth 19 = 22 from by simp [Info.depth]]
      exact τ.quadNineteen (by omega : Raw.index H=6) hq (by omega) hp τ.tight
    exact Nat.zero_le _
  simp only [Info.fund,max_le_iff,Vault.work,Vault.level,if_neg h23,if_neg h22,if_neg h21,if_neg h20,if_neg h19]
  have h₀ : 131071 ≤ 131071+D.natDegree := Nat.le_add_right ..
  constructor
  · apply le_trans _ (Nat.le_add_right ..)
    unfold Info.common
    rw [if_neg h23]
    split
    next hv =>
      have ht := hf.spare hv
      unfold twoSpare14 at ht
      obtain ⟨z,hm,_,_,_⟩ := Finset.one_lt_card.mp ht
      obtain ⟨hz,hz'⟩ := mem_filter.mp hm
      obtain ⟨J,hc,hs'⟩ := chosen ρ fam hz
      exact Bevel.unmarked (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (τ.fits z hz))
        hs' hc hp (fun he => hz' (read_zero.mpr he)) M
    exact Nat.zero_le _
  split
  next h₂ =>
    apply le_trans _ (Nat.le_add_right ..)
    rw [max_le_iff]
    constructor
    · unfold Info.double
      split
      next h =>
        have : M=7 := h.2.2
        subst M
        exact τ.quadSevenReserve g hh (by omega) (hD h₂) hp 7 (by decide) (by decide) (by omega) hd
      split
      next h =>
        have : M=8 := h.2.2
        subst M
        exact τ.quadSevenReserve g hh (by omega) (hD h₂) hp 8 (by decide) (by decide) (by omega) hd
      split
      next h =>
        have : M=7 := h.2.2
        subst M
        exact τ.floor_reserve g hh (by omega) (hD h₂) hp 7 (by decide) (by decide) (by omega) hd
      split
      next h =>
        have : M=8 := h.2.2
        subst M
        exact τ.floor_reserve g hh (by omega) (hD h₂) hp 8 (by decide) (by decide) (by omega) hd
      exact Nat.zero_le _
    split
    next hu₆ =>
      unfold Info.slope
      split
      next hv =>
        have hx := slope_seven (m:=M) (grid_inj ρ) IRSProfile.card_index hp hb.symm
          (by omega) (by omega) hv.1 hv.2.1 (by omega) (131071+D.natDegree) (by have := τ.tight;omega)
        rw [Nat.mul_comm (131071+D.natDegree)] at hx
        have hd' : 131692≤131071+D.natDegree := by omega
        exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hd') _) hx
      exact Nat.zero_le _
    exact Nat.zero_le _
  split
  next h₁ =>
    obtain ⟨hi,ht⟩ := hL h₁
    rw [max_le_iff,max_le_iff]
    refine ⟨?_,?_,?_⟩
    · apply le_trans _ (Nat.le_add_right ..)
      unfold Info.linear
      split_ifs with hl he he' he''
      · subst M
        exact reserve7 (grid_inj ρ) IRSProfile.card_index hp hi ht (by omega) h₀
      · subst M
        exact reserve8 (grid_inj ρ) IRSProfile.card_index hp hi ht (by omega) h₀
      · subst M
        exact reserve9 (grid_inj ρ) IRSProfile.card_index hp hi ht (by omega) h₀
      · exact Nat.zero_le _
      exact Nat.zero_le _
    · unfold Info.summit
      split
      next he =>
        obtain ⟨hl,hv⟩ := hE he
        split_ifs with ha ha'
        · subst M
          have hv' := plusReserve8' (grid_inj ρ) IRSProfile.card_index hp hi ht (by omega) hv τ.positive
          rw [show f.depth 8 = 4 from by simp [Info.depth,h₁,he]]
          apply le_trans _ (Nat.add_le_add_right hv' (4*(1007-D.natDegree)))
          omega
        · subst M
          have hno : ¬(f.family=1 ∧ f.parity=2 ∧ (10:ℕ)=10) := by omega
          rw [Info.depth,if_neg hno,if_pos ⟨h₁,he,rfl⟩]
          exact τ.evenTen g hh hi ht (by omega) hp hv
        exact Nat.zero_le _
      split
      next ho =>
        obtain ⟨hl,hv⟩ := hO ho
        split_ifs with ha ha'
        · subst M
          exact (plusReserve9 (grid_inj ρ) IRSProfile.card_index hp hi ht (by omega) hv h₀).trans (Nat.le_add_right ..)
        · subst M
          rw [Info.depth,if_pos ⟨h₁,ho,rfl⟩]
          exact τ.oddTen g hh hi ht (by omega) hp hv
        exact Nat.zero_le _
      exact Nat.zero_le _
    · apply le_trans _ (Nat.le_add_right ..)
      unfold Info.slope
      split
      next hv =>
        have hx := slope_seven (m:=M) (grid_inj ρ) IRSProfile.card_index hp hb.symm hi
          (by omega) hv.1 hv.2.1 (by omega) (131071+D.natDegree) (by have := τ.tight;omega)
        rw [Nat.mul_comm (131071+D.natDegree)] at hx
        have hd' : 131692≤131071+D.natDegree := by omega
        exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hd') _) hx
      exact Nat.zero_le _
  apply le_trans _ (Nat.le_add_right ..)
  unfold Info.crest
  split
  next hc =>
    obtain ⟨y,hy,ht,hdeg⟩ := hcre hc.1 hc.2.1
    have hzero : y 0<M := by
      have hv := hc.2.2
      clear * - hv ht hs hdeg
      rw [slope_eq,deg_eq] at ht
      rw [deg_eq] at hdeg
      omega
    have hx := crest_bound (grid_inj ρ) IRSProfile.card_index hp hy ht hzero (131071+D.natDegree)
    rw [hdeg,Nat.mul_comm (131071+D.natDegree)] at hx
    exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ h₀) _) hx
  exact Nat.zero_le _
end Aster71.Swell
end
