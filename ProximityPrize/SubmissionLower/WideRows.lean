import ProximityPrize.SubmissionLower.Slateord7_10
import ProximityPrize.SubmissionLower.Slateord9_24
set_option Elab.async false
set_option linter.all false
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false

section SpotBalance
set_option autoImplicit false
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
variable {F G : Form k}
structure QBase (H F : Form k) (n : ℕ) : Prop where
  mem : F∈box k 10 0 0
  cost : ∀ (P : Polynomial k) d, P.natDegree≤d → eval (state P) F≠0 →
      (eval (state P) F).natDegree+n*d≤altitude d H

structure HugeStep (H F : Form k) (n w : ℕ) : Prop where
  size : F.totalDegree≤12-n
  index : Raw.index F≤w
  height : ∀ d, F≠0 → altitude d F+n*d≤altitude d H

theorem HugeStep.start (hu : Raw.index H=6) (hb : H.totalDegree≤12) : HugeStep H H 0 6 :=
  ⟨hb,hu.le,fun d _ => by simp⟩

theorem HugeStep.step (h : HugeStep H F n w) (i : Coord) : HugeStep H (pd i F) (n+1) (w-i.val) := by
  refine ⟨(degree_step i h.size).trans (by omega), index_lo i h.index,?_⟩
  intro d hn
  have ht := h.height d (show F ≠ 0 from fun h => hn (by rw [h,map_zero]))
  have := partial_height i hn d
  rw [Nat.add_mul,one_mul];omega

theorem HugeStep.base (h : HugeStep H F (n+2) 0) : QBase H F (n+2) := by
  refine ⟨full_box.mpr ⟨h.size.trans (by omega),h.index⟩,?_⟩
  intro P d hp hn
  have hh := h.height d (show F ≠ 0 from fun h => hn (by rw [h,map_zero]))
  exact (Nat.add_le_add_right (read_degree hp F) _).trans hh

theorem Trace.collectWide (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6)
    (hbase : QBase H F b) (hn : F≠0) (M κ n : ℕ) (hn₁ : n≤M-κ)

    (drop : ∀ i, lineX (grid ρ i)^(min (μ i) M - κ) ∣ tube (grid ρ i) (word ρ fam i) F)
    (extra : ∀ i, ∀ j≤10, lineX (grid ρ i)^(min (μ i) M - κ - n) ∣ tube (grid ρ i) (word ρ fam i) (iter 0 j F)) :
    (M-κ)*178324+(M-κ-n)*83820+b*(131071+D.natDegree) ≤
      (∑ i,(M-μ i)) + altitude (131071+D.natDegree) H := by
  obtain ⟨hdn,hw⟩ := full_box.mp hbase.mem
  have hb : F.totalDegree ≤256 := by omega
  have hd : ¬ H ∣ F := by
    intro h
    have := Raw.index_factor hn h
    omega
  obtain ⟨table⟩ := g.table
  have hex : ∃ z∈fam.labels, eval (state ((fam.g z).map ρ)) F ≠ 0 := by
    by_contra! he
    exact hh.high.not_ge (regular_section hh.toRich table.toSetup
      (full_box.mpr ⟨hb,hw.trans (by decide : 0≤111)⟩) hd (fun z hz _ _ => he z hz)).le
  obtain ⟨z,hz,hne⟩ := hex
  obtain ⟨J,hc,hs⟩ := chosen ρ fam hz
  have hdeg := hbase.cost ((fam.g z).map ρ) (131071+D.natDegree) ((Polynomial.natDegree_map_le ..).trans (τ.fits z hz)) hne
  let val := fun i => min (μ i) M - κ
  let v := fun i => if i∈J then val i else val i-n
  have hroot (i : I) : localX (grid ρ i)^v i ∣ eval (state ((fam.g z).map ρ)) F := by
    unfold v
    split
    next hi => exact read_order (hs i hi) (drop i)
    have hdiv : lineX (grid ρ i)^(val i-n) ∣ F := by
      refine lift_dvd (β:=word ρ fam i) hw hdn (by omega) ?_
      intro j hj
      exact extra i j hj
    obtain ⟨G,hG⟩ := hdiv
    rw [hG,map_mul,map_pow,lineX,eval_C]
    exact dvd_mul_right _ _
  have hr := (roots_bound (J:=univ) (μ:=v) (grid_inj ρ) hne (fun i _ => hroot i)).trans (Nat.le_refl _)
  have hsum : (M-κ)*178324+(M-κ-n)*83820 ≤ (∑ i,(M-μ i)) + ∑ i,v i := by
    have hi : (∑ _ : I,(M-κ-n)) = (M-κ-n)*262144 := by simp [IRSProfile.card_index,mul_comm]
    have hj : (∑ i : I, if i∈J then min (M-κ) n else (0:ℕ)) = min (M-κ) n *178324 := by
      rw [←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,hc,smul_eq_mul,mul_comm]
    rw [show (M-κ)*178324+(M-κ-n)*83820=(M-κ-n)*262144+min (M-κ) n*178324 by omega,
      ←hi,←hj,←sum_add_distrib,←sum_add_distrib]
    exact sum_le_sum (fun i _ => by unfold v val;split <;> omega)
  refine (Nat.add_le_add_right hsum _).trans ?_
  rw [Nat.add_assoc]
  exact Nat.add_le_add_left ((Nat.add_le_add_right hr _).trans hdeg) _

end Aster71.Swell
end
end SpotBalance
end
