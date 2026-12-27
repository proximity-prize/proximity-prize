import ProximityPrize.SubmissionLower.Slateord8_17
import ProximityPrize.SubmissionLower.PlaneTrace
import ProximityPrize.SubmissionLower.Slateord9_15
import ProximityPrize.SubmissionLower.OrdinaryBank
set_option Elab.async false
set_option linter.all false

set_option autoImplicit false
section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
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


open Clipped Bevel Aster71.Contact.Triple
local notation "pd" => MvPolynomial.pderiv


theorem Trace.strong_low (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6)
    (ht : Clipped.endWeight H=2) (hz : crest H = 0)
    (hp : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hdeg : (pd 3 (pd 3 H)).totalDegree≤6) :
    1463391 ≤ (∑ i,(8-μ i)) + altitude (131071+D.natDegree) H := by
  let F := pd 3 (pd 3 H)
  suffices ∀ M : ℕ, 7≤M → M≤8 → F.totalDegree≤M-2 →
      2*262144+(M-4)*178363+2*131071 ≤
        (∑ i,(M-μ i)) + altitude (131071+D.natDegree) H from
    le_trans (by decide) (this 8 (by decide) (by decide) hdeg)
  intro M hm hu' hl
  have hn : F ≠ 0 := twice_ne ht
  have hw : Raw.index F ≤ 0 := index_lo 3 (index_lo 3 hu.le)
  have hd : ¬ H ∣ F := by
    intro h
    have := Raw.index_factor hn h
    omega
  obtain ⟨table⟩ := g.table
  have hex : ∃ z∈fam.labels, eval (state ((fam.g z).map ρ)) F ≠ 0 := by
    by_contra! he
    exact hh.high.not_ge (regular_section hh.toRich table.toSetup
      (full_box.mpr ⟨hl.trans (by omega : M-2≤229),hw.trans (by decide : 0≤98)⟩)
      hd (fun z hz _ _ => he z hz)).le
  obtain ⟨z,hz',hne⟩ := hex
  obtain ⟨J,hc,hs⟩ := chosen ρ fam hz'
  have hdeg := read_degree (P:=(fam.g z).map ρ) ((Polynomial.natDegree_map_le ..).trans (τ.fits z hz')) F
  let v := fun i => if i ∈ J then μ i-2 else min (μ i-(M-2)) 2
  have hroot (i : I) : localX (grid ρ i)^v i ∣ eval (state ((fam.g z).map ρ)) F := by
    unfold v
    split
    next hi =>
      apply read_order (hs i hi)
      simpa only [Nat.sub_sub] using partial_drop (partial_drop (hp i).divides)
    have hdiv : lineX (grid ρ i)^min (μ i-(M-2)) 2 ∣ F := by
      by_cases h9 : M ≤ μ i
      · rw [min_eq_right (by omega : 2≤μ i-(M-2))]
        interval_cases M
        · exact crest_twice7 (hp i).divides h9 hu.le hz hl
        exact crest_twice8 (hp i).divides h9 hu.le hz hl
      by_cases h8 : M-1 ≤ μ i
      · rw [show min (μ i-(M-2)) 2 = 1 by omega,pow_one]
        exact crest_flat (hp i).divides (by omega : M-2≤μ i) (by omega) (by omega) hu.le hz hl
      rw [show min (μ i-(M-2)) 2 = 0 by omega,pow_zero]
      exact one_dvd _
    obtain ⟨G,hG⟩ := hdiv
    rw [hG,map_mul,map_pow,lineX,eval_C]
    exact dvd_mul_right _ _
  have hr := (roots_bound (J:=univ) (μ:=v) (grid_inj ρ) hne (fun i _ => hroot i)).trans hdeg
  have hsum : 2*262144+(M-4)*178363 ≤ (∑ i,(M-μ i)) + ∑ i,v i := by
    have hu' : (∑ _ : I,(2:ℕ)) = 2*262144 := by simp [IRSProfile.card_index]
    have hj : (∑ i : I, if i∈J then M-4 else (0:ℕ)) = (M-4)*178363 := by
      rw [←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,hc,smul_eq_mul,mul_comm]
    rw [←hu',←hj,←sum_add_distrib,←sum_add_distrib]
    exact sum_le_sum (fun i _ => by unfold v;split <;> omega)
  have he : altitude (131071+D.natDegree) F + 2*(131071+D.natDegree) ≤
      altitude (131071+D.natDegree) H := twice_height hn _
  omega

theorem Trace.nine_quota (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H = 6)
    (ht : Clipped.endWeight H=2) (hb : H.totalDegree = 9) :
    ∃ χ : ℕ, (χ=0 ∨ χ=3 ∨ χ=5) ∧ (χ=0 → fourth H≠0) ∧
      ∀ μ : I → ℕ, (∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i)) →
      ∀ M, quota χ H.totalDegree M ≤ (∑ i,(M-μ i)) + altitude (131071+D.natDegree) H := by
  let F := pd 3 (pd 3 H)
  have hdeg : F.totalDegree ≤ 7 := degree_step 3 (degree_step 3 hb.le)
  let χ : ℕ := if fourth H ≠ 0 then 0 else if crest H=0 ∧ F.totalDegree=7 then 5 else 3
  have hc : χ=0 ∨ χ=3 ∨ χ=5 := by unfold χ; split_ifs <;> simp
  have live : χ=0 → fourth H≠0 := by unfold χ; split_ifs <;> simp_all
  refine ⟨χ,hc,live,?_⟩
  intro μ hp M
  unfold quota
  split
  next h =>
    split
    next ht' =>
      obtain ⟨hχ,rfl⟩ := ht'
      have hn : crest H = 0 ∧ F.totalDegree = 7 := by
        unfold χ at hχ
        split_ifs at hχ <;> simp_all
      exact le_trans (by omega) (high_floor (grid_inj ρ) IRSProfile.card_index hp hu ht hn.1
        hn.2 (by decide) (by decide) (131071+D.natDegree))
    exact (Nat.add_le_add (le_refl _) (Nat.mul_le_mul_left 2 (Nat.le_add_right _ _))).trans
      (τ.second_reserve g hh hu ht hp M h.2)
  split
  next h =>
    subst M
    split
    · omega
    split
    next h3 =>
      by_cases hz : crest H=0
      · have hd : F.totalDegree≤6 := by
          unfold χ at h3
          split_ifs at h3 <;> simp_all <;> omega
        exact τ.strong_low g hh hu ht hz hp hd
      exact le_trans (by omega) (τ.crest_reserve g hh hu hz hp 8 le_rfl)
    split
    · have hq := τ.floor_reserve g hh hu ht hp 8 (by decide) le_rfl (by omega)
      norm_num at hq
      omega
    exact Nat.zero_le _
  split
  next h =>
    subst M
    split
    next hχ =>
      have hz : fourth H=0 := by
        by_contra hn
        have he : χ=0 := by simp [χ,hn]
        omega
      exact le_trans (by omega) (τ.fourth_low_reserve g hh hu ht hz hdeg hp)
    split
    next hχ =>
      exact le_trans (by omega) (τ.fourth_reserve g hh hu (live hχ) hp 9 le_rfl)
    exact Nat.zero_le _
  exact Nat.zero_le _

end Aster71.Swell
end
end

