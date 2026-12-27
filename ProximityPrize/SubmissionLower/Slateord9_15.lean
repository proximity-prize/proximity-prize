-- TripleBudget
import ProximityPrize.SubmissionLower.Slateord9_18
import ProximityPrize.SubmissionLower.Slateord9_20
import ProximityPrize.SubmissionLower.Slateord9_19
import ProximityPrize.SubmissionLower.QuadraticContact
set_option linter.all false

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 420000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

namespace Triple
local notation "pd" => MvPolynomial.pderiv


variable [CharP k 2130706433]

variable {ι : Type} [Fintype ι] {pin msg : ι → k} {μ : ι → ℕ}

theorem high_floor (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hu : Raw.index H=6) (ht : Clipped.endWeight H=2) (hz : crest H=0)
    (hd : (pd 3 (pd 3 H)).totalDegree=n) (hl : 3≤n) (hr : n≤9) (d : ℕ) :
    262144 + d*(n+2) ≤ (∑ i,(n-μ i)) + altitude d H := by
  have hn := twice_ne ht
  obtain ⟨x,hx,he⟩ := (pd 3 (pd 3 H)).support.exists_mem_eq_sup (support_nonempty.mpr hn)
    (fun y => y.degree)
  have hx' : x.degree=n := he.symm.trans hd
  let v := fun i => if n ≤ μ i then 1 else (0:ℕ)
  have hv : 262144 ≤ (∑ i,(n-μ i)) + ∑ i,v i := by
    have he : 262144 = ∑ _i : ι,(1:ℕ) := by simp [hc]
    rw [←sum_add_distrib,he]
    exact sum_le_sum (fun i _ => by unfold v;split <;> omega)
  have bound := roots_bound (J:=univ) (μ:=v) hi (mem_support_iff.mp hx) (fun i _ => by
    unfold v
    split
    next hii =>
      apply line_coeff.mp _ x
      rw [pow_one]
      exact crest_flat (hp i).divides hii (by omega) (by omega) hu.le hz hd.le
    rw [pow_zero];exact one_dvd _)
  have he' := Raw.ceiling d _ x hx
  rw [hx'] at he'
  have hs := twice_height hn d
  rw [mul_add,mul_comm d 2]
  omega

end Triple
end Aster71.Contact
end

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


theorem Trace.floor_reserve (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6)
    (ht : Clipped.endWeight H=2)
    (hp : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i))
    (M : ℕ) (hm : 7≤M) (hu' : M≤8) (hb : H.totalDegree ≤ M+2) :
    (if M=7 then 1285028+3*D.natDegree else 1441783+9*D.natDegree) ≤
      (∑ i,(M-μ i)) + altitude (131071+D.natDegree) H := by
  have short := τ.short
  by_cases hz : crest H = 0
  case neg =>
    have := τ.crest_reserve g hh hu hz hp M hu'
    split <;> omega
  let F := pd 3 (pd 3 H)
  have hd : F.totalDegree ≤ M := (degree_step 3 (degree_step 3 hb)).trans (by omega)
  by_cases hhigh : M-1≤F.totalDegree
  · have hh' := high_floor (grid_inj ρ) IRSProfile.card_index hp hu ht hz
      (show (pd 3 (pd 3 H)).totalDegree=F.totalDegree by rfl) (by omega) (by omega)
      (131071+D.natDegree)
    have ha := sum_le_sum (s:=univ) (fun i _ => Nat.sub_le_sub_right hd (μ i))
    refine le_trans ?_ (hh'.trans (Nat.add_le_add_right ha _))
    have hv := Nat.mul_le_mul (le_refl (131071+D.natDegree))
      (show M+1≤F.totalDegree+2 by omega)
    rw [Nat.mul_add, mul_comm _ M] at hv
    interval_cases M <;> split <;> omega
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
  split <;> omega

end Aster71.Swell
end
