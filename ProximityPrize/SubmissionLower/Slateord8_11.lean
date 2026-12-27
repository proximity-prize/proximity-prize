-- TiltContact
import ProximityPrize.SubmissionLower.Arc177
import ProximityPrize.SubmissionLower.OrdinaryBank
import ProximityPrize.SubmissionLower.Slateord8_17
import ProximityPrize.SubmissionLower.Slateord9_13
set_option linter.all false
set_option Elab.async false

set_option autoImplicit false

section TiltContact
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
open Aster71.Contact.Triple Bevel Sprig
variable {ξ : ℕ}

theorem paid_points (hs : (∑ i∈J,μ i)+δ = n+γ)
    (hr : ξ≠0 → 36449 ≤ (∑ i∈J,(μ i-9))+δ)
    (hb : b+e*(n+γ)=m*J.card+h*a)
    (hc : J.card=178363) (hξe : 5*ξ≤e) :
    b+(e-5*ξ)*δ ≤ h*a+∑ i∈J, payAt m e ξ (μ i) := by
  have hh : 5*ξ*36449 ≤ 5*ξ*((∑ i∈J,(μ i-9))+δ) := by
    by_cases he : ξ=0
    · simp [he]
    exact Nat.mul_le_mul_left _ (hr he)
  have hsum : (∑ _i∈J,(m-ξ))+(∑ i∈J,5*ξ*(μ i-9)) ≤
      (∑ i∈J,payAt m e ξ (μ i))+∑ i∈J,e*μ i := by
    rw [←sum_add_distrib,←sum_add_distrib]
    exact sum_le_sum (fun i _ => by unfold payAt supplement;omega)
  rw [sum_const,smul_eq_mul,hc,Nat.mul_sub,←mul_sum,←mul_sum] at hsum
  rw [mul_add] at hh
  rw [←hs,mul_add,hc] at hb
  rw [Nat.sub_mul]
  have := Nat.mul_le_mul_right δ hξe
  omega

theorem Trace.further_paid (τ : Trace ρ fam D S)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H = 6)
    (hμ : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hφ : principal φ (toE H))
    (ha : Biv.allowed (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e)
    (hy : y ∈ towerSpace φ (grid ρ) (word ρ fam) (fun i => payAt m e ξ (μ i)) H D
      (S.swap l) l a w (131071+D.natDegree)
      (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a) r)
    (hz : z ∈ clearSet (toE H) jets (hits fam jets H))
    (hn : ξ≠0 → eval (jets z) (toE (fourth H))≠0) (hξe : 5*ξ≤e)
    (h₁ : 47292*j+D.natDegree*i≤r) (h₂ : hazard (Raw.index H)*j≤e-5*ξ) :
    y ∈ Sprig.touch φ (jets z) (algebraMap E Φ (lifted E (ρ z))) i (j+1) := by
  obtain ⟨hz',hr⟩ := mem_filter.mp hz
  obtain ⟨hl,hv⟩ := mem_filter.mp hz'
  rw [pderiv_map] at hr
  obtain ⟨J,δ,hc,ctx⟩ := τ.hit hl hμ (read_zero.mp hv) (mt read_zero.mpr hr)
  have hε : hazard (Raw.index H)=1 ∧ Raw.index H≤5 ∨ hazard (Raw.index H)=2 := by
    unfold hazard
    split <;> omega
  have hzero : φ (toE H)=0 := (hφ _).mpr dvd_rfl
  have hne := mul_ne_zero (locator_ne (grid ρ) J) τ.nonzero
  have hh8 : Raw.index H ≤ 8 := by omega
  have hf (hξ : ξ≠0) : 36449 ≤ (∑ i∈J,(μ i-9))+δ := by
    have hn' := mt read_zero.mpr (hn hξ)
    have hd := fourth_height ctx.degree hn'
    have hroot := roots_bound (J:=J) (μ:=fun i => min (μ i) 9-3) (grid_inj ρ) hn'
      (fun i hi => read_order (ctx.hits i hi) (fourth_drop hu.le (hμ i).divides))
    have he := τ.short
    exact excess_count ctx.mass ((Nat.add_le_add_right hroot _).trans hd) hc (by omega) (by omega)
  have hb := paid_points ctx.mass hf (τ.cost_eq ha hc a) hc hξe
  exact ctx.triangle_paid (v:=5*ξ) (σ:=fun i => payAt m e ξ (μ i)) hne hzero hh8 hε τ.nonzero
    (dvd_mul_left ..) (fun i _ => τ.sites i) τ.clean (τ.residue z hl)
    hb h₁ h₂ hy

end Aster71.Swell
end
end TiltContact

section TiltSample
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
open Aster71.Contact.Triple Bevel
variable {ξ : ℕ}

theorem Trace.select_sample (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6)
    (ht : ξ≠0 → 9≤H.totalDegree ∧ H.totalDegree≤14 ∧ fourth H≠0) :
    ∃ A : Finset K, A ⊆ hits fam jets H ∧
      Tilt.budget H.totalDegree (Raw.index H)<A.card ∧
      ∀ z ∈ A, ξ≠0 → eval (jets z) (toE (fourth H))≠0 := by
  by_cases he : ξ=0
  · exact ⟨_,Finset.Subset.refl _,lt_of_le_of_lt (Nat.sub_le ..) hh.large,
      fun z _ hz => (hz he).elim⟩
  obtain ⟨hl,hr,hn⟩ := ht he
  obtain ⟨table⟩ := g.table
  let bad := fun z : K => eval (jets z) (toE (fourth H))=0
  let A := hits fam jets H
  let B := A.filter bad
  have hbad : B.card ≤ 160000000000000 := by
    by_cases hnB : B.Nonempty
    case neg =>
      rw [not_nonempty_iff_eq_empty.mp hnB,card_empty]
      exact Nat.zero_le _
    have hv : toE (fourth H) ∈ flat.frame E 229 0 := by
      rw [flat_mem,base_degree,base_index]
      exact flat_fourth hu.le (hh.toAtom.degree g.seed)
    have hd : ¬toE H ∣ toE (fourth H) := by
      intro hd
      have h := (local_dvd hh.prime hh.degree_pos).mp hd
      have hx := Raw.index_factor hn h
      have := (flat_fourth hu.le (hh.toAtom.degree g.seed)).2
      omega
    have hh' := hh.full.restrict (show B ⊆ A from filter_subset ..) hnB
    have hroot := hh'.intersection table.toSetup hv hd (fun z hz => (mem_filter.mp hz).2)
    rw [hu] at hroot
    have Hpay : Below H.totalDegree 6 229 0 160000000000000 := by
      generalize H.totalDegree = b at hl hr ⊢
      interval_cases b <;> decide
    exact Nat.cast_le.mp (hroot.trans (Below.sound Hpay).le)
  refine ⟨A.filter (fun z => ¬bad z),filter_subset ..,?_,fun z hz _ => (mem_filter.mp hz).2⟩
  have hsum : B.card+(A.filter (fun z => ¬bad z)).card=A.card :=
    card_filter_add_card_filter_not bad
  have hlo : income H.totalDegree (Raw.index H) < A.card := hh.large
  rw [Tilt.budget,hu,if_pos ⟨hl,hr,rfl⟩]
  rw [hu] at hlo
  have hc : 160000000000000 ≤ income H.totalDegree 6 := by
    generalize H.totalDegree = b at hl hr ⊢
    interval_cases b <;> decide
  omega

end Aster71.Swell
end
end TiltSample

