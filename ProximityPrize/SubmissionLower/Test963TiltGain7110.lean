import ProximityPrize.SubmissionLower.Test963Slateord9_4
import ProximityPrize.SubmissionLower.Test963Slateord7_12

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Swell

open Finset MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical Pointwise

variable {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {fam : Family} {ρ : K →+* k} {R H F : Form k} {D : Polynomial k} {S : Axis k}

local notation "toE" => MvPolynomial.map (σ:=Fin 4) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam

-- Interpolate F with index zero. After adjoining H^99 the required order is
-- 1054 at every site. The two shortfalls give a joint upper bound on the cost.
private theorem cost_zero (j : ℕ) (hj : j≤18) :
    shortCost 206 0 (1054-99*j) ≤ 2080 + 9102*(9-j) + 11286*(10-j) := by
  rw [shortCost, Biv.cost_fast (by decide)]
  have ht : Tests.check (fun i => decide (Biv.costFast 206 0 (1054-99*i) ≤
      2080 + 9102*(9-i) + 11286*(10-i))) 19 = true := by decide +kernel
  exact of_decide_eq_true (Tests.checked ht (Nat.lt_succ_of_le hj))

private theorem enough_columns {μ : I → ℕ} {d L : ℕ}
    (hd : d≤132034) (hl : L≤1636000) (hμ : ∀ i, μ i≤18)
    (h : 9102*((∑ i,(9-μ i))+L) + 11286*((∑ i,(10-μ i))+L) + 105*L < 35556707960) :
    (∑ i,shortCost 206 0 (1054-99*μ i)) < columns 206 0 0 d (1054*178373-99*L) := by
  have hc := sum_le_sum (s:=univ) (fun i _ => cost_zero (μ i) (hμ i))
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,sum_const,card_univ,
    IRSProfile.card_index,smul_eq_mul] at hc
  have hx := Biv.linear_lower 206 0 d (1054*178373-99*L)
  rw [Biv.mass_fast (by decide),Biv.deg_fast (by decide),
      show Biv.massFast 206 0=207 by decide +kernel,
      show Biv.degFast 206 0=21321 by decide +kernel] at hx
  omega

private theorem powered_height {d : ℕ} (hH : H ≠ 0) (hF : F ≠ 0) (e : ℕ) :
    altitude d (H^e*F) = e*altitude d H + altitude d F := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ',mul_assoc,altitude_mul hH (mul_ne_zero (pow_ne_zero _ hH) hF),ih,Nat.succ_mul]
    omega

-- An index-zero F vanishing at all misses can cover at most its degree many
-- labels, because the zeroth jet values are injective on this family.
private theorem few_misses (g : Inlet ρ fam R E) (hF : F ≠ 0) (hu : Raw.index F≤0)
    (hz : ∀ z ∈ fam.labels, eval (jets z) (toE (H^99*F)) = 0) :
    (Raw.rest fam jets H).card ≤ F.totalDegree := by
  obtain ⟨q⟩ := g.table
  have he : locus jets (Raw.rest fam jets H) F = Raw.rest fam jets H := by
    refine filter_true_of_mem fun z h => ?_
    obtain ⟨hx,hn⟩ := mem_filter.mp h
    have hy := hz z hx
    rw [map_mul,map_mul,map_pow,map_pow] at hy
    exact (mul_eq_zero.mp hy).resolve_left (pow_ne_zero _ hn)
  have hs := spread primary hF (T:=Raw.rest fam jets H)
    (q.toSetup.jets.values.mono (filter_subset _ _)) (by
      intro G hG
      exact False.elim (hG.positive.not_ge ((index_factor hF hG.divides).trans hu)))
  rw [he,Nat.eq_zero_of_le_zero hu,Trial.price,mul_zero,zero_mul,add_zero] at hs
  exact hs

theorem Trace.tilt_gain (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hb : H.totalDegree=12)
    (hu : Raw.index H=6) (hsz : D.natDegree≤963)
    {μ : I → ℕ} (hp : ∀ i, Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hl : altitude (131071+D.natDegree) H ≤ 1636000) :
    35556707960 ≤
       9102*((∑ i,(9-μ i))+altitude (131071+D.natDegree) H) +
       11286*((∑ i,(10-μ i))+altitude (131071+D.natDegree) H) +
       105*altitude (131071+D.natDegree) H := by
  by_contra! h
  let d := 131071+D.natDegree
  have hd : d≤132034 := by unfold d; omega
  have hm (i : I) : μ i≤18 := by
    have ht := contact_bound hh.toAtom (hp i).divides
    omega
  obtain ⟨F,ht,hF,hv⟩ := split_right (pin:=grid ρ) (msg:=word ρ fam)
    (r₀:=fun i => 1054-99*μ i) (enough_columns hd hl hm h)
  obtain ⟨hx,hL⟩ := (physical_iff (by omega)).mp ht
  unfold d at hL
  obtain ⟨hdeg,hord⟩ := full_box.mp hx
  have ha : accepts (grid ρ) (word ρ fam) 1054 (H^99*F) :=
    fun i => ((hp i).cancel_power 99).mpr (hv i)
  have hz (z) (hz : z ∈ fam.labels) : eval (jets z) (toE (H^99*F)) = 0 := by
    rw [←aeval_eq_eval,←thick_one]
    exact sample_order (j:=0) (g:=178373-d) hz (τ.fits z hz) (by omega)
      (by rw [powered_height hh.prime.ne_zero hF]; omega) ha
  have hr := (few_misses g hF hord hz).trans hdeg
  have hs := sum_rest fam jets H
  rw [←g.seed.count] at hs
  exact τ.spot g hh hsz (by omega)

end Aster71.Swell
end

#print axioms Aster71.Swell.Trace.tilt_gain
