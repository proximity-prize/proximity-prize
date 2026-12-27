import ProximityPrize.SubmissionLower.Test963CapCore7110
import ProximityPrize.SubmissionLower.Test963Slateord9_15
import ProximityPrize.SubmissionLower.Test963Slateord6_21
import ProximityPrize.SubmissionLower.Test963BevelCoverage
import ProximityPrize.SubmissionLower.Test963PlaneTrace
import ProximityPrize.SubmissionLower.Test963OrdinaryBank
set_option autoImplicit false

section SpotBalance
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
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

open Aster71.Contact.Triple


local notation "pd" => MvPolynomial.pderiv


open Bevel
section
variable {ι : Type} {pin msg : ι → k} {μ : ι → ℕ} [Fintype ι]
theorem slope_five_full (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hb : H.totalDegree=b) (hu : Raw.index H=6) (hs : b+5 ≤ topSlope H)
    (hl : 8≤b) (hr : b≤11) (hm : b≤m+2) (d : ℕ) (hd : d≤262144) :
    262144 + d*b ≤ (∑ i,(m-μ i)) + altitude d H := by
  have hn : H ≠ 0 := by intro h;rw [h,totalDegree_zero] at hb;omega
  obtain ⟨x,hx,he⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr hn)
    (fun y => Finsupp.weight slope y)
  have ht : Finsupp.weight slope x = topSlope H := he.symm
  have ha : x.degree ≤ b := (le_totalDegree hx).trans hb.le
  have hw : ord x ≤ Raw.index H := Finset.le_sup (f:=fun x : Shape => ord x) hx
  have hz := ht
  rw [slope_eq,deg_eq] at hz
  have he' := deg_eq x
  rw [ord_eq] at hw
  by_cases hdeg : b ≤ x.degree
  · exact (Nat.add_le_add_left (Nat.mul_le_mul_left d hdeg) _).trans
      (crest_bound hi hc hp hx ht (by omega : x 0 < m) _)
  have hx₁ : x 1 = 6 := by omega
  have ht' : topSlope H ≤ (b-7)+12 := by omega
  let v := fun i => if m ≤ μ i then 2 else if m-1 ≤ μ i then 1 else (0:ℕ)
  have hv : 2*262144 ≤ (∑ i,(m-μ i)) + ∑ i,v i := by
    have he : 2*262144 = ∑ _i : ι,(2:ℕ) := by simp [hc]
    rw [←sum_add_distrib,he]
    exact sum_le_sum (fun i _ => by unfold v;split_ifs <;> omega)
  have hh := roots_bound (J:=univ) (μ:=v) hi (mem_support_iff.mp hx) (fun i _ => by
    unfold v
    split
    · exact six_coeff hu.le ht' (by omega) (hp i).divides (by omega) hx₁
    split
    · rw [pow_one];exact peak_zero (hp i).divides hx ht (by omega)
    rw [pow_zero];exact one_dvd _)
  have hh' := Raw.ceiling d H x hx
  rw [show b=x.degree+1 by omega,mul_add,mul_one]
  omega
end

theorem Trace.floor_strong (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6)
    (ht : Clipped.endWeight H=2)
    (hp : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i))
    (M : ℕ) (hm : 7≤M) (hu' : M≤8) (hb : crest H=0 → (pd 3 (pd 3 H)).totalDegree ≤ M) :
    (if M=7 then 1285078+3*D.natDegree else 1463451+3*D.natDegree) ≤
      (∑ i,(M-μ i)) + altitude (131071+D.natDegree) H := by
  have short := τ.short
  by_cases hz : crest H = 0
  case neg =>
    have := τ.crest_reserve g hh hu hz hp M hu'
    split <;> omega
  let F := pd 3 (pd 3 H)
  have hd : F.totalDegree ≤ M := hb hz
  by_cases hm7 : M=8 ∧ F.totalDegree=7
  · obtain ⟨rfl,hn'⟩ := hm7
    have hw : Raw.index F ≤ 0 := index_lo 3 (index_lo 3 hu.le)
    obtain ⟨hn,hlin⟩ := affine_iter (n:=6) hw hn' (by decide)
    refine le_trans (by simp;omega) (τ.linear_eleven g hh hu hp hn hlin ?_ ?_ ?_)
    · have hi := iter_cost 0 hn (131071+D.natDegree)
      have hf := twice_height (twice_ne ht) (131071+D.natDegree)
      unfold F at *
      omega
    · intro α β m hm hv j _
      have hf : lineX α^1 ∣ F := by
        rw [pow_one]
        exact crest_flat hm hv (by omega) (by decide) hu.le hz hn'.le
      simpa only [pow_one] using carries (tube α β) (iter_clean 0 j (iter_clean 0 6 hf))
    · intro α β m hm hv
      exact floor8t hu.le hm hv hz

  by_cases hhigh : M-1≤F.totalDegree
  · have hh' := high_floor (grid_inj ρ) IRSProfile.card_index hp hu ht hz
      (show (pd 3 (pd 3 H)).totalDegree=F.totalDegree by rfl) (by omega) (by omega)
      (131071+D.natDegree)
    have ha := sum_le_sum (s:=univ) (fun i _ => Nat.sub_le_sub_right hd (μ i))
    refine le_trans ?_ (hh'.trans (Nat.add_le_add_right ha _))
    rcases (show M=7 ∨ M=8 by omega) with rfl | rfl
    · have hv := Nat.mul_le_mul_left (131071+D.natDegree) (by omega : 8≤F.totalDegree+2)
      simp only [ite_true]
      omega
    · rw [show F.totalDegree=8 by omega]
      simp
      omega
  have hl : F.totalDegree ≤ M-2 := by omega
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
      (full_box.mpr ⟨hl.trans (by omega : M-2≤220),hw.trans (by decide : 0≤95)⟩)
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
  have hsum : 2*262144+(M-4)*178373 ≤ (∑ i,(M-μ i)) + ∑ i,v i := by
    have hu' : (∑ _ : I,(2:ℕ)) = 2*262144 := by simp [IRSProfile.card_index]
    have hj : (∑ i : I, if i∈J then M-4 else (0:ℕ)) = (M-4)*178373 := by
      rw [←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,hc,smul_eq_mul,mul_comm]
    rw [←hu',←hj,←sum_add_distrib,←sum_add_distrib]
    exact sum_le_sum (fun i _ => by unfold v;split <;> omega)
  have he : altitude (131071+D.natDegree) F + 2*(131071+D.natDegree) ≤
      altitude (131071+D.natDegree) H := twice_height hn _
  split <;> omega

theorem Trace.nine (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6)
    (ht : Clipped.endWeight H=2)
    (hp : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hz : fourth H=0) (hd : (pd 3 (pd 3 H)).totalDegree≤9) :
    1620154+9*D.natDegree ≤ (∑ i,(9-μ i)) + altitude (131071+D.natDegree) H := by
  have short := τ.short
  let F := pd 3 (pd 3 H)
  change F.totalDegree≤9 at hd
  by_cases hl : F.totalDegree≤7
  · exact le_trans (by omega) (τ.fourth_low_reserve g hh hu ht hz hl hp)
  by_cases hn' : F.totalDegree=8
  ·
    have hw : Raw.index F ≤ 0 := index_lo 3 (index_lo 3 hu.le)
    obtain ⟨hn,hlin⟩ := affine_iter (n:=7) hw hn' (by decide)
    refine le_trans (by exact le_rfl) (τ.linear_reserve g hh hu hp hn hlin ?_ ?_ ?_)
    · have hi := iter_cost 0 hn (131071+D.natDegree)
      have hf := twice_height (twice_ne ht) (131071+D.natDegree)
      unfold F at *
      omega
    · intro α β m hm hv j _
      have hf : lineX α^1 ∣ F := by
        rw [pow_one]
        exact fourth_flat hm hv (by omega) (by decide) hu.le hz hn'.le
      simpa only [pow_one] using carries (tube α β) (iter_clean 0 j (iter_clean 0 7 hf))
    · intro α β m hm hv
      exact fourth_row9 hu.le hm hv hz
  exact le_trans (by omega) (fourth_high (grid_inj ρ) IRSProfile.card_index hp hu ht hz
    (by omega : F.totalDegree=9) (by decide) (by decide) (131071+D.natDegree))

theorem Trace.first_order (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6)
    (ht : Clipped.endWeight H=2)
    (hp : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i))
    (M : ℕ) : M*178373-47302 ≤ (∑ i,(M-μ i)) + altitude (131071+D.natDegree) H := by
  let F := pd 3 H
  have hn : F≠0 := by intro h;apply twice_ne ht;change pd 3 F=0;rw [h,map_zero]
  have hb : F.totalDegree ≤ 220 := (degree_step 3 (hh.toAtom.degree g.seed)).trans (by decide)
  have hw : Raw.index F ≤ 3 := index_lo 3 hu.le
  have hd : ¬ H ∣ F := by
    intro h
    have := Raw.index_factor hn h
    omega
  obtain ⟨table⟩ := g.table
  have hex : ∃ z∈fam.labels, eval (state ((fam.g z).map ρ)) F ≠ 0 := by
    by_contra! he
    exact hh.high.not_ge (regular_section hh.toRich table.toSetup
      (full_box.mpr ⟨hb,hw.trans (by decide : 3≤95)⟩)
      hd (fun z hz _ _ => he z hz)).le
  obtain ⟨z,hz',hne⟩ := hex
  obtain ⟨J,hc,hs⟩ := chosen ρ fam hz'
  have hdeg := read_degree (P:=(fam.g z).map ρ) ((Polynomial.natDegree_map_le ..).trans (τ.fits z hz')) F
  have hr := (roots_bound (J:=J) (μ:=fun i => μ i-1) (grid_inj ρ) hne
    (fun i hi => read_order (hs i hi) (partial_drop (hp i).divides))).trans hdeg
  have hsum : (M-1)*178373 ≤ (∑ i∈J,(M-μ i)) + ∑ i∈J,(μ i-1) := by
    rw [←hc,mul_comm (M-1),←smul_eq_mul,←sum_const,←sum_add_distrib]
    exact sum_le_sum (fun i _ => by omega)
  have hfull := sum_le_univ_sum_of_nonneg (s:=J) (f:=fun i => M-μ i) (fun _ => Nat.zero_le _)
  have hf : altitude (131071+D.natDegree) F + (131071+D.natDegree) ≤
      altitude (131071+D.natDegree) H := partial_height 3 hn _
  omega

end Aster71.Swell
end
end SpotBalance
