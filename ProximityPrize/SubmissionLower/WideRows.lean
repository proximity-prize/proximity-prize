import ProximityPrize.SubmissionLower.QFinal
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
    (M-κ)*178344+(M-κ-n)*83800+b*(131071+D.natDegree) ≤
      (∑ i,(M-μ i)) + altitude (131071+D.natDegree) H := by
  obtain ⟨hdn,hw⟩ := full_box.mp hbase.mem
  have hb : F.totalDegree ≤247 := by omega
  have hd : ¬ H ∣ F := by
    intro h
    have := Raw.index_factor hn h
    omega
  obtain ⟨table⟩ := g.table
  have hex : ∃ z∈fam.labels, eval (state ((fam.g z).map ρ)) F ≠ 0 := by
    by_contra! he
    exact hh.high.not_ge (regular_section hh.toRich table.toSetup
      (full_box.mpr ⟨hb,hw.trans (by decide : 0≤106)⟩) hd (fun z hz _ _ => he z hz)).le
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
  have hsum : (M-κ)*178344+(M-κ-n)*83800 ≤ (∑ i,(M-μ i)) + ∑ i,v i := by
    have hi : (∑ _ : I,(M-κ-n)) = (M-κ-n)*262144 := by simp [IRSProfile.card_index,mul_comm]
    have hj : (∑ i : I, if i∈J then min (M-κ) n else (0:ℕ)) = min (M-κ) n *178344 := by
      rw [←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,hc,smul_eq_mul,mul_comm]
    rw [show (M-κ)*178344+(M-κ-n)*83800=(M-κ-n)*262144+min (M-κ) n*178344 by omega,
      ←hi,←hj,←sum_add_distrib,←sum_add_distrib]
    exact sum_le_sum (fun i _ => by unfold v val;split <;> omega)
  refine (Nat.add_le_add_right hsum _).trans ?_
  rw [Nat.add_assoc]
  exact Nat.add_le_add_left ((Nat.add_le_add_right hr _).trans hdeg) _

end Aster71.Swell
end
end SpotBalance
end

section
set_option linter.all false
section SlopeRows
set_option autoImplicit false
set_option maxHeartbeats 8000000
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
local notation "D000" q:max => pd 0 (pd 0 (pd 0 q))
local notation "D0000" q:max => pd 0 (pd 0 (pd 0 (pd 0 q)))
local notation "Dr5000" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 q))))
local notation "Dr6000" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 q)))))
local notation "Dr7000" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 q))))))
local notation "Dr8000" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 q)))))))
local notation "Dr9000" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 q))))))))
local notation "DrA000" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 q)))))))))
local notation "DrB000" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 q))))))))))
local notation "DrC000" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 q)))))))))))
local notation "DrB100" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 q)))))))))))
local notation "DrB010" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 q)))))))))))
local notation "DrB001" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 q)))))))))))
local notation "DrA100" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 q))))))))))
local notation "DrA200" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 q)))))))))))
local notation "DrA110" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 q)))))))))))
local notation "DrA101" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 q)))))))))))
local notation "DrA010" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 q))))))))))
local notation "DrA020" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 q)))))))))))
local notation "DrA001" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 q))))))))))
local notation "Dr9100" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 q)))))))))
local notation "Dr9200" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 q))))))))))
local notation "Dr9300" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 q)))))))))))
local notation "Dr9210" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 q)))))))))))
local notation "Dr9201" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 q)))))))))))
local notation "Dr9110" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 q))))))))))
local notation "Dr9120" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 q)))))))))))
local notation "Dr9101" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 q))))))))))
local notation "Dr9010" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 q)))))))))
local notation "Dr9020" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 q))))))))))
local notation "Dr9011" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 q))))))))))
local notation "Dr9001" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 q)))))))))
local notation "Dr8100" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 q))))))))
local notation "Dr8200" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 q)))))))))
local notation "Dr8300" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 q))))))))))
local notation "Dr8400" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 q)))))))))))
local notation "Dr8310" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 q)))))))))))
local notation "Dr8301" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 q)))))))))))
local notation "Dr8210" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 q))))))))))
local notation "Dr8220" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 q)))))))))))
local notation "Dr8201" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 q))))))))))
local notation "Dr8110" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 q)))))))))
local notation "Dr8120" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 q))))))))))
local notation "Dr8111" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 q))))))))))
local notation "Dr8101" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 q)))))))))
local notation "Dr8010" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 q))))))))
local notation "Dr8020" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 q)))))))))
local notation "Dr8030" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 q))))))))))
local notation "Dr8011" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 q)))))))))
local notation "Dr8001" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 q))))))))
local notation "Dr7100" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 q)))))))
local notation "Dr7200" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 q))))))))
local notation "Dr7300" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 q)))))))))
local notation "Dr7400" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 q))))))))))
local notation "Dr7500" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 q)))))))))))
local notation "Dr7410" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 q)))))))))))
local notation "Dr7310" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 q))))))))))
local notation "Dr7301" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 q))))))))))
local notation "Dr7210" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 q)))))))))
local notation "Dr7220" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 q))))))))))
local notation "Dr7201" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 q)))))))))
local notation "Dr7110" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 q))))))))
local notation "Dr7120" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 q)))))))))
local notation "Dr7111" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 q)))))))))
local notation "Dr7101" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 q))))))))
local notation "Dr7010" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 q)))))))
local notation "Dr7020" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 q))))))))
local notation "Dr7030" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 q)))))))))
local notation "Dr7011" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 q))))))))
local notation "Dr7001" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 q)))))))
local notation "Dr7002" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 q))))))))
local notation "Dr6100" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 q))))))
local notation "Dr6200" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 q)))))))
local notation "Dr6300" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 q))))))))
local notation "Dr6400" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 q)))))))))
local notation "Dr6500" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 q))))))))))
local notation "Dr6600" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 q)))))))))))
local notation "Dr6410" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 q))))))))))
local notation "Dr6310" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 q)))))))))
local notation "Dr6301" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 q)))))))))
local notation "Dr6210" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 q))))))))
local notation "Dr6220" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 q)))))))))
local notation "Dr6201" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 q))))))))
local notation "Dr6110" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 q)))))))
local notation "Dr6120" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 q))))))))
local notation "Dr6111" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 q))))))))
local notation "Dr6101" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 q)))))))
local notation "Dr6010" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 q))))))
local notation "Dr6020" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 q)))))))
local notation "Dr6030" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 q))))))))
local notation "Dr6011" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 q)))))))
local notation "Dr6001" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 q))))))
local notation "Dr6002" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 q)))))))
local notation "Dr5100" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 q)))))
local notation "Dr5200" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 q))))))
local notation "Dr5300" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 q)))))))
local notation "Dr5400" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 q))))))))
local notation "Dr5500" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 q)))))))))
local notation "Dr5600" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 q))))))))))
local notation "Dr5410" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 q)))))))))
local notation "Dr5310" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 q))))))))
local notation "Dr5301" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 q))))))))
local notation "Dr5210" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 q)))))))
local notation "Dr5220" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 q))))))))
local notation "Dr5201" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 q)))))))
local notation "Dr5110" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 q))))))
local notation "Dr5120" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 q)))))))
local notation "Dr5111" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 q)))))))
local notation "Dr5101" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 q))))))
local notation "Dr5010" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 q)))))
local notation "Dr5020" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 q))))))
local notation "Dr5030" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 q)))))))
local notation "Dr5011" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 q))))))
local notation "Dr5001" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 q)))))
local notation "Dr5002" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 q))))))
local notation "Dr4100" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 1 q))))
local notation "Dr4200" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 q)))))
local notation "Dr4300" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 q))))))
local notation "Dr4400" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 q)))))))
local notation "Dr4500" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 q))))))))
local notation "Dr4600" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 q)))))))))
local notation "Dr4410" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 q))))))))
local notation "Dr4310" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 q)))))))
local notation "Dr4301" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 q)))))))
local notation "Dr4210" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 q))))))
local notation "Dr4220" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 q)))))))
local notation "Dr4201" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 q))))))
local notation "Dr4110" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 q)))))
local notation "Dr4120" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 q))))))
local notation "Dr4111" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 q))))))
local notation "Dr4101" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 q)))))
local notation "Dr4010" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 2 q))))
local notation "Dr4020" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 q)))))
local notation "Dr4030" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 q))))))
local notation "Dr4011" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 q)))))
local notation "Dr4001" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 3 q))))
local notation "Dr4002" q:max => pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 q)))))
local notation "D0001" q:max => pd 0 (pd 0 (pd 0 (pd 1 q)))
local notation "Dr3200" q:max => pd 0 (pd 0 (pd 0 (pd 1 (pd 1 q))))
local notation "Dr3300" q:max => pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 q)))))
local notation "Dr3400" q:max => pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 q))))))
local notation "Dr3500" q:max => pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 q)))))))
local notation "Dr3600" q:max => pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 q))))))))
local notation "Dr3410" q:max => pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 q)))))))
local notation "Dr3310" q:max => pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 q))))))
local notation "Dr3301" q:max => pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 q))))))
local notation "Dr3210" q:max => pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 q)))))
local notation "Dr3220" q:max => pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 q))))))
local notation "Dr3201" q:max => pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 q)))))
local notation "Dr3110" q:max => pd 0 (pd 0 (pd 0 (pd 1 (pd 2 q))))
local notation "Dr3120" q:max => pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 q)))))
local notation "Dr3111" q:max => pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 q)))))
local notation "Dr3101" q:max => pd 0 (pd 0 (pd 0 (pd 1 (pd 3 q))))
local notation "D0002" q:max => pd 0 (pd 0 (pd 0 (pd 2 q)))
local notation "Dr3020" q:max => pd 0 (pd 0 (pd 0 (pd 2 (pd 2 q))))
local notation "Dr3030" q:max => pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 q)))))
local notation "Dr3011" q:max => pd 0 (pd 0 (pd 0 (pd 2 (pd 3 q))))
local notation "D0003" q:max => pd 0 (pd 0 (pd 0 (pd 3 q)))
local notation "Dr3002" q:max => pd 0 (pd 0 (pd 0 (pd 3 (pd 3 q))))
local notation "Dr2500" q:max => pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 q))))))
local notation "Dr2600" q:max => pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 q)))))))
local notation "Dr2410" q:max => pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 q))))))
local notation "Dr2310" q:max => pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 q)))))
local notation "Dr2301" q:max => pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 q)))))
local notation "Dr2220" q:max => pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 q)))))
local notation "Dr2201" q:max => pd 0 (pd 0 (pd 1 (pd 1 (pd 3 q))))
local notation "Dr2120" q:max => pd 0 (pd 0 (pd 1 (pd 2 (pd 2 q))))
local notation "Dr2111" q:max => pd 0 (pd 0 (pd 1 (pd 2 (pd 3 q))))
local notation "D0013" q:max => pd 0 (pd 0 (pd 1 (pd 3 q)))
local notation "D0022" q:max => pd 0 (pd 0 (pd 2 (pd 2 q)))
local notation "Dr2030" q:max => pd 0 (pd 0 (pd 2 (pd 2 (pd 2 q))))
local notation "D0023" q:max => pd 0 (pd 0 (pd 2 (pd 3 q)))
local notation "D0033" q:max => pd 0 (pd 0 (pd 3 (pd 3 q)))

variable [CharP k 2130706433]
open Aster71.Bevel
namespace QuadCut
set_option Elab.async false
variable (α β : k)
local notation "T" => tube α β
local notation "z" => lineX α
local notation "T0000" => T (D0000 H)
local notation "Tr3030" => T (Dr3030 H)
local notation "Tr3111" => T (Dr3111 H)
local notation "Tr3120" => T (Dr3120 H)
local notation "Tr3201" => T (Dr3201 H)
local notation "Tr3210" => T (Dr3210 H)
local notation "Tr3220" => T (Dr3220 H)
local notation "Tr3300" => T (Dr3300 H)
local notation "Tr3301" => T (Dr3301 H)
local notation "Tr3310" => T (Dr3310 H)
local notation "Tr3400" => T (Dr3400 H)
local notation "Tr3410" => T (Dr3410 H)
local notation "Tr3500" => T (Dr3500 H)
local notation "Tr4001" => T (Dr4001 H)
local notation "Tr4010" => T (Dr4010 H)
local notation "Tr4011" => T (Dr4011 H)
local notation "Tr4020" => T (Dr4020 H)
local notation "Tr4030" => T (Dr4030 H)
local notation "Tr4100" => T (Dr4100 H)
local notation "Tr4101" => T (Dr4101 H)
local notation "Tr4110" => T (Dr4110 H)
local notation "Tr4111" => T (Dr4111 H)
local notation "Tr4120" => T (Dr4120 H)
local notation "Tr4200" => T (Dr4200 H)
local notation "Tr4201" => T (Dr4201 H)
local notation "Tr4210" => T (Dr4210 H)
local notation "Tr4220" => T (Dr4220 H)
local notation "Tr4300" => T (Dr4300 H)
local notation "Tr4301" => T (Dr4301 H)
local notation "Tr4310" => T (Dr4310 H)
local notation "Tr4400" => T (Dr4400 H)
local notation "Tr4410" => T (Dr4410 H)
local notation "Tr4500" => T (Dr4500 H)
local notation "Tr5000" => T (Dr5000 H)
local notation "Tr5001" => T (Dr5001 H)
local notation "Tr5010" => T (Dr5010 H)
local notation "Tr5011" => T (Dr5011 H)
local notation "Tr5020" => T (Dr5020 H)
local notation "Tr5030" => T (Dr5030 H)
local notation "Tr5100" => T (Dr5100 H)
local notation "Tr5101" => T (Dr5101 H)
local notation "Tr5110" => T (Dr5110 H)
local notation "Tr5111" => T (Dr5111 H)
local notation "Tr5120" => T (Dr5120 H)
local notation "Tr5200" => T (Dr5200 H)
local notation "Tr5201" => T (Dr5201 H)
local notation "Tr5210" => T (Dr5210 H)
local notation "Tr5300" => T (Dr5300 H)
local notation "Tr5310" => T (Dr5310 H)
local notation "Tr5400" => T (Dr5400 H)
local notation "Tr5600" => T (Dr5600 H)
local notation "Tr6000" => T (Dr6000 H)
local notation "Tr6001" => T (Dr6001 H)
local notation "Tr6010" => T (Dr6010 H)
local notation "Tr6011" => T (Dr6011 H)
local notation "Tr6020" => T (Dr6020 H)
local notation "Tr6100" => T (Dr6100 H)
local notation "Tr6101" => T (Dr6101 H)
local notation "Tr6110" => T (Dr6110 H)
local notation "Tr6200" => T (Dr6200 H)
local notation "Tr6210" => T (Dr6210 H)
local notation "Tr6300" => T (Dr6300 H)
local notation "Tr6500" => T (Dr6500 H)
local notation "Tr7000" => T (Dr7000 H)
local notation "Tr7001" => T (Dr7001 H)
local notation "Tr7010" => T (Dr7010 H)
local notation "Tr7100" => T (Dr7100 H)
local notation "Tr7110" => T (Dr7110 H)
local notation "Tr7200" => T (Dr7200 H)
local notation "Tr7400" => T (Dr7400 H)
local notation "Tr8000" => T (Dr8000 H)
local notation "Tr8010" => T (Dr8010 H)
local notation "Tr8100" => T (Dr8100 H)
local notation "Tr8300" => T (Dr8300 H)
local notation "Tr9000" => T (Dr9000 H)
local notation "Tr9200" => T (Dr9200 H)
local notation "TrA100" => T (DrA100 H)
local notation "TrB000" => T (DrB000 H)
private theorem hFlip10 (F : Form k) : pd 1 (pd 0 F) = pd 0 (pd 1 F) := pderiv_comm _ _ _
private theorem hFlip20 (F : Form k) : pd 2 (pd 0 F) = pd 0 (pd 2 F) := pderiv_comm _ _ _
private theorem hFlip21 (F : Form k) : pd 2 (pd 1 F) = pd 1 (pd 2 F) := pderiv_comm _ _ _
private theorem hFlip30 (F : Form k) : pd 3 (pd 0 F) = pd 0 (pd 3 F) := pderiv_comm _ _ _
private theorem hFlip31 (F : Form k) : pd 3 (pd 1 F) = pd 1 (pd 3 F) := pderiv_comm _ _ _
private theorem hFlip32 (F : Form k) : pd 3 (pd 2 F) = pd 2 (pd 3 F) := pderiv_comm _ _ _
private theorem hDie1111111 (hi : Raw.index H≤6) : (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))=0 :=
  gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 hi)))))) (by decide))
private theorem hDie111112 (hi : Raw.index H≤6) : (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))=0 :=
  gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 2 hi))))) (by decide))
private theorem hDie11122 (hi : Raw.index H≤6) : (pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))=0 :=
  gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 2 (index_lo 2 hi)))) (by decide))
private theorem hDie1222 (hi : Raw.index H≤6) : (pd 1 (pd 2 (pd 2 (pd 2 H))))=0 :=
  gone (lt_of_le_of_lt (index_lo 2 (index_lo 2 (index_lo 2 hi))) (by decide))
private theorem hDie2222 (hi : Raw.index H≤6) : (pd 2 (pd 2 (pd 2 (pd 2 H))))=0 :=
  gone (lt_of_le_of_lt (index_lo 2 (index_lo 2 (index_lo 2 hi))) (by decide))
private theorem hDie11113 (hi : Raw.index H≤6) : (pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0 :=
  gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 3 hi)))) (by decide))
private theorem hDie1123 (hi : Raw.index H≤6) : (pd 1 (pd 1 (pd 2 (pd 3 H))))=0 :=
  gone (lt_of_le_of_lt (index_lo 1 (index_lo 2 (index_lo 3 hi))) (by decide))
private theorem hDie223 (hi : Raw.index H≤6) : (pd 2 (pd 2 (pd 3 H)))=0 :=
  gone (lt_of_le_of_lt (index_lo 2 (index_lo 3 hi)) (by decide))
private theorem hDie133 (hi : Raw.index H≤6) : (pd 1 (pd 3 (pd 3 H)))=0 :=
  gone (lt_of_le_of_lt (index_lo 3 (index_lo 3 hi)) (by decide))
private theorem hDie233 (hi : Raw.index H≤6) : (pd 2 (pd 3 (pd 3 H)))=0 :=
  gone (lt_of_le_of_lt (index_lo 3 (index_lo 3 hi)) (by decide))
private theorem hDie333 (hi : Raw.index H≤6) : (pd 3 (pd 3 (pd 3 H)))=0 :=
  gone (lt_of_le_of_lt (index_lo 3 (index_lo 3 hi)) (by decide))

theorem expand33 (hi : Raw.index H≤6) :
    (pd 3 (pd 3 (T H))) =
    1 * z^8 * T (pd 0 (pd 0 H)) := by
  rw [expand3 α β hi]
  simp only [jet3,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32]
  all_goals ring1

theorem expand222 (hi : Raw.index H≤6) :
    (pd 2 (pd 2 (pd 2 (T H)))) =
    1 * z^9 * T (D000 H) +
    18 * z^6 * T (pd 0 (pd 0 (pd 3 H))) +
    108 * z^3 * T (pd 0 (pd 3 (pd 3 H))) := by
  rw [expand22 α β hi]
  simp only [jet2,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie333 hi]
  all_goals ring1

theorem expand123 (hi : Raw.index H≤6) :
    (pd 1 (pd 2 (pd 3 (T H)))) =
    1 * z^9 * T (D000 H) +
    -2 * z^7 * T (pd 0 (pd 0 (pd 2 H))) +
    6 * z^6 * T (pd 0 (pd 0 (pd 3 H))) +
    -12 * z^4 * T (pd 0 (pd 2 (pd 3 H))) := by
  rw [expand23 α β hi]
  simp only [jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32]
  all_goals ring1

theorem expand223 (hi : Raw.index H≤6) :
    (pd 2 (pd 2 (pd 3 (T H)))) =
    1 * z^10 * T (D000 H) +
    12 * z^7 * T (pd 0 (pd 0 (pd 3 H))) +
    36 * z^4 * T (pd 0 (pd 3 (pd 3 H))) := by
  rw [expand23 α β hi]
  simp only [jet2,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32]
  all_goals ring1

theorem expand033 (hi : Raw.index H≤6) :
    (pd 0 (pd 3 (pd 3 (T H)))) =
    1 * z^9 * T (D000 H) +
    1 * z^8 * T (pd 0 (pd 0 (pd 1 H))) := by
  rw [expand33 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32]
  all_goals ring1

theorem expand133 (hi : Raw.index H≤6) :
    (pd 1 (pd 3 (pd 3 (T H)))) =
    1 * z^10 * T (D000 H) +
    -2 * z^8 * T (pd 0 (pd 0 (pd 2 H))) := by
  rw [expand33 α β hi]
  simp only [jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32]
  all_goals ring1

theorem expand1122 (hi : Raw.index H≤6) :
    (pd 1 (pd 1 (pd 2 (pd 2 (T H))))) =
    1 * z^10 * T0000 +
    -4 * z^8 * T (D0002 H) +
    4 * z^6 * T (D0022 H) +
    12 * z^7 * T (D0003 H) +
    -48 * z^5 * T (D0023 H) +
    36 * z^4 * T (D0033 H) := by
  rw [expand122 α β hi]
  simp only [jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie223 hi,hDie233 hi]
  all_goals ring1

theorem expand0222 (hi : Raw.index H≤6) :
    (pd 0 (pd 2 (pd 2 (pd 2 (T H))))) =
    1 * z^10 * T0000 +
    1 * z^9 * T (D0001 H) +
    18 * z^7 * T (D0003 H) +
    18 * z^6 * T (D0013 H) +
    108 * z^4 * T (D0033 H) := by
  rw [expand222 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie133 hi]
  all_goals ring1

theorem expand1222 (hi : Raw.index H≤6) :
    (pd 1 (pd 2 (pd 2 (pd 2 (T H))))) =
    1 * z^11 * T0000 +
    -2 * z^9 * T (D0002 H) +
    18 * z^8 * T (D0003 H) +
    -36 * z^6 * T (D0023 H) +
    108 * z^5 * T (D0033 H) := by
  rw [expand222 α β hi]
  simp only [jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie233 hi]
  all_goals ring1

theorem expand1113 (hi : Raw.index H≤6) :
    (pd 1 (pd 1 (pd 1 (pd 3 (T H))))) =
    1 * z^10 * T0000 +
    -6 * z^8 * T (D0002 H) +
    12 * z^6 * T (D0022 H) +
    -8 * z^4 * T (pd 0 (pd 2 (pd 2 (pd 2 H)))) := by
  rw [expand113 α β hi]
  simp only [jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32]
  all_goals ring1

theorem expand0123 (hi : Raw.index H≤6) :
    (pd 0 (pd 1 (pd 2 (pd 3 (T H))))) =
    1 * z^10 * T0000 +
    1 * z^9 * T (D0001 H) +
    -2 * z^8 * T (D0002 H) +
    -2 * z^7 * T (pd 0 (pd 0 (pd 1 (pd 2 H)))) +
    6 * z^7 * T (D0003 H) +
    6 * z^6 * T (D0013 H) +
    -12 * z^5 * T (D0023 H) +
    -12 * z^4 * T (pd 0 (pd 1 (pd 2 (pd 3 H)))) := by
  rw [expand123 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32]
  all_goals ring1

theorem expand1123 (hi : Raw.index H≤6) :
    (pd 1 (pd 1 (pd 2 (pd 3 (T H))))) =
    1 * z^11 * T0000 +
    -4 * z^9 * T (D0002 H) +
    4 * z^7 * T (D0022 H) +
    6 * z^8 * T (D0003 H) +
    -24 * z^6 * T (D0023 H) := by
  rw [expand123 α β hi]
  simp only [jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie223 hi]
  all_goals ring1

theorem expand0223 (hi : Raw.index H≤6) :
    (pd 0 (pd 2 (pd 2 (pd 3 (T H))))) =
    1 * z^11 * T0000 +
    1 * z^10 * T (D0001 H) +
    12 * z^8 * T (D0003 H) +
    12 * z^7 * T (D0013 H) +
    36 * z^5 * T (D0033 H) := by
  rw [expand223 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie133 hi]
  all_goals ring1

theorem expand0033 (hi : Raw.index H≤6) :
    (D0033 (T H)) =
    1 * z^10 * T0000 +
    2 * z^9 * T (D0001 H) +
    1 * z^8 * T (pd 0 (pd 0 (pd 1 (pd 1 H)))) := by
  rw [expand033 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32]
  all_goals ring1

theorem expand0133 (hi : Raw.index H≤6) :
    (pd 0 (pd 1 (pd 3 (pd 3 (T H))))) =
    1 * z^11 * T0000 +
    1 * z^10 * T (D0001 H) +
    -2 * z^9 * T (D0002 H) +
    -2 * z^8 * T (pd 0 (pd 0 (pd 1 (pd 2 H)))) := by
  rw [expand133 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32]
  all_goals ring1

theorem expand11112 (hi : Raw.index H≤6) :
    (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 (T H)))))) =
    1 * z^11 * Tr5000 +
    -8 * z^9 * Tr4010 +
    24 * z^7 * T (Dr3020 H) +
    -32 * z^5 * T (Dr2030 H) +
    6 * z^8 * Tr4001 +
    -48 * z^6 * T (Dr3011 H) := by
  rw [expand1112 α β hi]
  simp only [jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie2222 hi,hDie223 hi]
  all_goals ring1

theorem expand01122 (hi : Raw.index H≤6) :
    (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 (T H)))))) =
    1 * z^11 * Tr5000 +
    1 * z^10 * Tr4100 +
    -4 * z^9 * Tr4010 +
    -4 * z^8 * T (Dr3110 H) +
    4 * z^7 * T (Dr3020 H) +
    4 * z^6 * T (Dr2120 H) +
    12 * z^8 * Tr4001 +
    12 * z^7 * T (Dr3101 H) +
    -48 * z^6 * T (Dr3011 H) +
    -48 * z^5 * T (Dr2111 H) +
    36 * z^5 * T (Dr3002 H) := by
  rw [expand1122 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie133 hi]
  all_goals ring1

theorem expand11122 (hi : Raw.index H≤6) :
    (pd 1 (pd 1 (pd 1 (pd 2 (pd 2 (T H)))))) =
    1 * z^12 * Tr5000 +
    -6 * z^10 * Tr4010 +
    12 * z^8 * T (Dr3020 H) +
    -8 * z^6 * T (Dr2030 H) +
    12 * z^9 * Tr4001 +
    -72 * z^7 * T (Dr3011 H) +
    36 * z^6 * T (Dr3002 H) := by
  rw [expand1122 α β hi]
  simp only [jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie223 hi,hDie233 hi]
  all_goals ring1

theorem expand00222 (hi : Raw.index H≤6) :
    (Dr2030 (T H)) =
    1 * z^11 * Tr5000 +
    2 * z^10 * Tr4100 +
    1 * z^9 * T (Dr3200 H) +
    18 * z^8 * Tr4001 +
    36 * z^7 * T (Dr3101 H) +
    18 * z^6 * T (Dr2201 H) +
    108 * z^5 * T (Dr3002 H) := by
  rw [expand0222 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie133 hi]
  all_goals ring1

theorem expand01222 (hi : Raw.index H≤6) :
    (pd 0 (pd 1 (pd 2 (pd 2 (pd 2 (T H)))))) =
    1 * z^12 * Tr5000 +
    1 * z^11 * Tr4100 +
    -2 * z^10 * Tr4010 +
    -2 * z^9 * T (Dr3110 H) +
    18 * z^9 * Tr4001 +
    18 * z^8 * T (Dr3101 H) +
    -36 * z^7 * T (Dr3011 H) +
    -36 * z^6 * T (Dr2111 H) +
    108 * z^6 * T (Dr3002 H) := by
  rw [expand1222 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie133 hi]
  all_goals ring1

theorem expand01113 (hi : Raw.index H≤6) :
    (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 (T H)))))) =
    1 * z^11 * Tr5000 +
    1 * z^10 * Tr4100 +
    -6 * z^9 * Tr4010 +
    -6 * z^8 * T (Dr3110 H) +
    12 * z^7 * T (Dr3020 H) +
    12 * z^6 * T (Dr2120 H) +
    -8 * z^5 * T (Dr2030 H) := by
  rw [expand1113 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie1222 hi]
  all_goals ring1

theorem expand11113 (hi : Raw.index H≤6) :
    (pd 1 (pd 1 (pd 1 (pd 1 (pd 3 (T H)))))) =
    1 * z^12 * Tr5000 +
    -8 * z^10 * Tr4010 +
    24 * z^8 * T (Dr3020 H) +
    -32 * z^6 * T (Dr2030 H) := by
  rw [expand1113 α β hi]
  simp only [jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie2222 hi]
  all_goals ring1

theorem expand00123 (hi : Raw.index H≤6) :
    (Dr2111 (T H)) =
    1 * z^11 * Tr5000 +
    2 * z^10 * Tr4100 +
    1 * z^9 * T (Dr3200 H) +
    -2 * z^9 * Tr4010 +
    -4 * z^8 * T (Dr3110 H) +
    -2 * z^7 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))) +
    6 * z^8 * Tr4001 +
    12 * z^7 * T (Dr3101 H) +
    6 * z^6 * T (Dr2201 H) +
    -12 * z^6 * T (Dr3011 H) +
    -24 * z^5 * T (Dr2111 H) := by
  rw [expand0123 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie1123 hi]
  all_goals ring1

theorem expand01123 (hi : Raw.index H≤6) :
    (pd 0 (pd 1 (pd 1 (pd 2 (pd 3 (T H)))))) =
    1 * z^12 * Tr5000 +
    1 * z^11 * Tr4100 +
    -4 * z^10 * Tr4010 +
    -4 * z^9 * T (Dr3110 H) +
    4 * z^8 * T (Dr3020 H) +
    4 * z^7 * T (Dr2120 H) +
    6 * z^9 * Tr4001 +
    6 * z^8 * T (Dr3101 H) +
    -24 * z^7 * T (Dr3011 H) +
    -24 * z^6 * T (Dr2111 H) := by
  rw [expand1123 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32]
  all_goals ring1

theorem expand00223 (hi : Raw.index H≤6) :
    (pd 0 (pd 0 (pd 2 (pd 2 (pd 3 (T H)))))) =
    1 * z^12 * Tr5000 +
    2 * z^11 * Tr4100 +
    1 * z^10 * T (Dr3200 H) +
    12 * z^9 * Tr4001 +
    24 * z^8 * T (Dr3101 H) +
    12 * z^7 * T (Dr2201 H) +
    36 * z^6 * T (Dr3002 H) := by
  rw [expand0223 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie133 hi]
  all_goals ring1

theorem expand00033 (hi : Raw.index H≤6) :
    (Dr3002 (T H)) =
    1 * z^11 * Tr5000 +
    3 * z^10 * Tr4100 +
    3 * z^9 * T (Dr3200 H) +
    1 * z^8 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))) := by
  rw [expand0033 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32]
  all_goals ring1

theorem expand00133 (hi : Raw.index H≤6) :
    (pd 0 (pd 0 (pd 1 (pd 3 (pd 3 (T H)))))) =
    1 * z^12 * Tr5000 +
    2 * z^11 * Tr4100 +
    1 * z^10 * T (Dr3200 H) +
    -2 * z^10 * Tr4010 +
    -4 * z^9 * T (Dr3110 H) +
    -2 * z^8 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))) := by
  rw [expand0133 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32]
  all_goals ring1

theorem expand011111 (hi : Raw.index H≤6) :
    (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) =
    1 * z^11 * Tr6000 +
    1 * z^10 * Tr5100 +
    -10 * z^9 * Tr5010 +
    -10 * z^8 * Tr4110 +
    40 * z^7 * Tr4020 +
    40 * z^6 * Tr3120 +
    -80 * z^5 * Tr3030 := by
  rw [expand11111 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie1222 hi]
  all_goals ring1

theorem expand111111 (hi : Raw.index H≤6) :
    (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) =
    1 * z^12 * Tr6000 +
    -12 * z^10 * Tr5010 +
    60 * z^8 * Tr4020 +
    -160 * z^6 * Tr3030 := by
  rw [expand11111 α β hi]
  simp only [jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie2222 hi]
  all_goals ring1

theorem expand001112 (hi : Raw.index H≤6) :
    (Dr2310 (T H)) =
    1 * z^11 * Tr6000 +
    2 * z^10 * Tr5100 +
    1 * z^9 * Tr4200 +
    -6 * z^9 * Tr5010 +
    -12 * z^8 * Tr4110 +
    -6 * z^7 * Tr3210 +
    12 * z^7 * Tr4020 +
    24 * z^6 * Tr3120 +
    12 * z^5 * T (Dr2220 H) +
    -8 * z^5 * Tr3030 +
    6 * z^8 * Tr5001 +
    12 * z^7 * Tr4101 +
    6 * z^6 * Tr3201 +
    -36 * z^6 * Tr4011 +
    -72 * z^5 * Tr3111 := by
  rw [expand01112 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie1123 hi,hDie1222 hi]
  all_goals ring1

theorem expand011112 (hi : Raw.index H≤6) :
    (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 (T H))))))) =
    1 * z^12 * Tr6000 +
    1 * z^11 * Tr5100 +
    -8 * z^10 * Tr5010 +
    -8 * z^9 * Tr4110 +
    24 * z^8 * Tr4020 +
    24 * z^7 * Tr3120 +
    -32 * z^6 * Tr3030 +
    6 * z^9 * Tr5001 +
    6 * z^8 * Tr4101 +
    -48 * z^7 * Tr4011 +
    -48 * z^6 * Tr3111 := by
  rw [expand11112 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie1222 hi]
  all_goals ring1

theorem expand111112 (hi : Raw.index H≤6) :
    (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 (T H))))))) =
    1 * z^13 * Tr6000 +
    -10 * z^11 * Tr5010 +
    40 * z^9 * Tr4020 +
    -80 * z^7 * Tr3030 +
    6 * z^10 * Tr5001 +
    -60 * z^8 * Tr4011 := by
  rw [expand11112 α β hi]
  simp only [jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie2222 hi,hDie223 hi]
  all_goals ring1

theorem expand000122 (hi : Raw.index H≤6) :
    (Dr3120 (T H)) =
    1 * z^11 * Tr6000 +
    3 * z^10 * Tr5100 +
    3 * z^9 * Tr4200 +
    1 * z^8 * Tr3300 +
    -2 * z^9 * Tr5010 +
    -6 * z^8 * Tr4110 +
    -6 * z^7 * Tr3210 +
    -2 * z^6 * T (Dr2310 H) +
    12 * z^8 * Tr5001 +
    36 * z^7 * Tr4101 +
    36 * z^6 * Tr3201 +
    12 * z^5 * T (Dr2301 H) +
    -24 * z^6 * Tr4011 +
    -72 * z^5 * Tr3111 +
    36 * z^5 * T (Dr4002 H) := by
  rw [expand00122 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie1123 hi,hDie133 hi]
  all_goals ring1

theorem expand001122 (hi : Raw.index H≤6) :
    (Dr2220 (T H)) =
    1 * z^12 * Tr6000 +
    2 * z^11 * Tr5100 +
    1 * z^10 * Tr4200 +
    -4 * z^10 * Tr5010 +
    -8 * z^9 * Tr4110 +
    -4 * z^8 * Tr3210 +
    4 * z^8 * Tr4020 +
    8 * z^7 * Tr3120 +
    4 * z^6 * T (Dr2220 H) +
    12 * z^9 * Tr5001 +
    24 * z^8 * Tr4101 +
    12 * z^7 * Tr3201 +
    -48 * z^7 * Tr4011 +
    -96 * z^6 * Tr3111 +
    36 * z^6 * T (Dr4002 H) := by
  rw [expand01122 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie1123 hi,hDie133 hi]
  all_goals ring1

theorem expand011122 (hi : Raw.index H≤6) :
    (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 (pd 2 (T H))))))) =
    1 * z^13 * Tr6000 +
    1 * z^12 * Tr5100 +
    -6 * z^11 * Tr5010 +
    -6 * z^10 * Tr4110 +
    12 * z^9 * Tr4020 +
    12 * z^8 * Tr3120 +
    -8 * z^7 * Tr3030 +
    12 * z^10 * Tr5001 +
    12 * z^9 * Tr4101 +
    -72 * z^8 * Tr4011 +
    -72 * z^7 * Tr3111 +
    36 * z^7 * T (Dr4002 H) := by
  rw [expand11122 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie1222 hi,hDie133 hi]
  all_goals ring1

theorem expand000222 (hi : Raw.index H≤6) :
    (Dr3030 (T H)) =
    1 * z^12 * Tr6000 +
    3 * z^11 * Tr5100 +
    3 * z^10 * Tr4200 +
    1 * z^9 * Tr3300 +
    18 * z^9 * Tr5001 +
    54 * z^8 * Tr4101 +
    54 * z^7 * Tr3201 +
    18 * z^6 * T (Dr2301 H) +
    108 * z^6 * T (Dr4002 H) := by
  rw [expand00222 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie133 hi]
  all_goals ring1

theorem expand001222 (hi : Raw.index H≤6) :
    (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 (pd 2 (T H))))))) =
    1 * z^13 * Tr6000 +
    2 * z^12 * Tr5100 +
    1 * z^11 * Tr4200 +
    -2 * z^11 * Tr5010 +
    -4 * z^10 * Tr4110 +
    -2 * z^9 * Tr3210 +
    18 * z^10 * Tr5001 +
    36 * z^9 * Tr4101 +
    18 * z^8 * Tr3201 +
    -36 * z^8 * Tr4011 +
    -72 * z^7 * Tr3111 +
    108 * z^7 * T (Dr4002 H) := by
  rw [expand01222 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie1123 hi,hDie133 hi]
  all_goals ring1

theorem expand000113 (hi : Raw.index H≤6) :
    (Dr3201 (T H)) =
    1 * z^11 * Tr6000 +
    3 * z^10 * Tr5100 +
    3 * z^9 * Tr4200 +
    1 * z^8 * Tr3300 +
    -4 * z^9 * Tr5010 +
    -12 * z^8 * Tr4110 +
    -12 * z^7 * Tr3210 +
    -4 * z^6 * T (Dr2310 H) +
    4 * z^7 * Tr4020 +
    12 * z^6 * Tr3120 +
    12 * z^5 * T (Dr2220 H) := by
  rw [expand00113 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie11122 hi]
  all_goals ring1

theorem expand001113 (hi : Raw.index H≤6) :
    (Dr2301 (T H)) =
    1 * z^12 * Tr6000 +
    2 * z^11 * Tr5100 +
    1 * z^10 * Tr4200 +
    -6 * z^10 * Tr5010 +
    -12 * z^9 * Tr4110 +
    -6 * z^8 * Tr3210 +
    12 * z^8 * Tr4020 +
    24 * z^7 * Tr3120 +
    12 * z^6 * T (Dr2220 H) +
    -8 * z^6 * Tr3030 := by
  rw [expand01113 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie1222 hi]
  all_goals ring1

theorem expand011113 (hi : Raw.index H≤6) :
    (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 3 (T H))))))) =
    1 * z^13 * Tr6000 +
    1 * z^12 * Tr5100 +
    -8 * z^11 * Tr5010 +
    -8 * z^10 * Tr4110 +
    24 * z^9 * Tr4020 +
    24 * z^8 * Tr3120 +
    -32 * z^7 * Tr3030 := by
  rw [expand11113 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie1222 hi]
  all_goals ring1

theorem expand000023 (hi : Raw.index H≤6) :
    (Dr4011 (T H)) =
    1 * z^11 * Tr6000 +
    4 * z^10 * Tr5100 +
    6 * z^9 * Tr4200 +
    4 * z^8 * Tr3300 +
    1 * z^7 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) +
    6 * z^8 * Tr5001 +
    24 * z^7 * Tr4101 +
    36 * z^6 * Tr3201 +
    24 * z^5 * T (Dr2301 H) := by
  rw [expand00023 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie11113 hi]
  all_goals ring1

theorem expand000123 (hi : Raw.index H≤6) :
    (Dr3111 (T H)) =
    1 * z^12 * Tr6000 +
    3 * z^11 * Tr5100 +
    3 * z^10 * Tr4200 +
    1 * z^9 * Tr3300 +
    -2 * z^10 * Tr5010 +
    -6 * z^9 * Tr4110 +
    -6 * z^8 * Tr3210 +
    -2 * z^7 * T (Dr2310 H) +
    6 * z^9 * Tr5001 +
    18 * z^8 * Tr4101 +
    18 * z^7 * Tr3201 +
    6 * z^6 * T (Dr2301 H) +
    -12 * z^7 * Tr4011 +
    -36 * z^6 * Tr3111 := by
  rw [expand00123 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie1123 hi]
  all_goals ring1

theorem expand001123 (hi : Raw.index H≤6) :
    (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 3 (T H))))))) =
    1 * z^13 * Tr6000 +
    2 * z^12 * Tr5100 +
    1 * z^11 * Tr4200 +
    -4 * z^11 * Tr5010 +
    -8 * z^10 * Tr4110 +
    -4 * z^9 * Tr3210 +
    4 * z^9 * Tr4020 +
    8 * z^8 * Tr3120 +
    4 * z^7 * T (Dr2220 H) +
    6 * z^10 * Tr5001 +
    12 * z^9 * Tr4101 +
    6 * z^8 * Tr3201 +
    -24 * z^8 * Tr4011 +
    -48 * z^7 * Tr3111 := by
  rw [expand01123 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie1123 hi]
  all_goals ring1

theorem expand000223 (hi : Raw.index H≤6) :
    (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 3 (T H))))))) =
    1 * z^13 * Tr6000 +
    3 * z^12 * Tr5100 +
    3 * z^11 * Tr4200 +
    1 * z^10 * Tr3300 +
    12 * z^10 * Tr5001 +
    36 * z^9 * Tr4101 +
    36 * z^8 * Tr3201 +
    12 * z^7 * T (Dr2301 H) +
    36 * z^7 * T (Dr4002 H) := by
  rw [expand00223 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie133 hi]
  all_goals ring1

theorem expand000033 (hi : Raw.index H≤6) :
    (Dr4002 (T H)) =
    1 * z^12 * Tr6000 +
    4 * z^11 * Tr5100 +
    6 * z^10 * Tr4200 +
    4 * z^9 * Tr3300 +
    1 * z^8 * T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) := by
  rw [expand00033 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32]
  all_goals ring1

theorem expand000133 (hi : Raw.index H≤6) :
    (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (pd 3 (T H))))))) =
    1 * z^13 * Tr6000 +
    3 * z^12 * Tr5100 +
    3 * z^11 * Tr4200 +
    1 * z^10 * Tr3300 +
    -2 * z^11 * Tr5010 +
    -6 * z^10 * Tr4110 +
    -6 * z^9 * Tr3210 +
    -2 * z^8 * T (Dr2310 H) := by
  rw [expand00133 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32]
  all_goals ring1

theorem expand0011111 (hi : Raw.index H≤6) :
    (Dr2500 (T H)) =
    1 * z^12 * Tr7000 +
    2 * z^11 * Tr6100 +
    1 * z^10 * Tr5200 +
    -10 * z^10 * Tr6010 +
    -20 * z^9 * Tr5110 +
    -10 * z^8 * Tr4210 +
    40 * z^8 * Tr5020 +
    80 * z^7 * Tr4120 +
    40 * z^6 * Tr3220 +
    -80 * z^6 * Tr4030 := by
  rw [expand011111 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie1222 hi]
  all_goals ring1

theorem expand0111111 (hi : Raw.index H≤6) :
    (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))))) =
    1 * z^13 * Tr7000 +
    1 * z^12 * Tr6100 +
    -12 * z^11 * Tr6010 +
    -12 * z^10 * Tr5110 +
    60 * z^9 * Tr5020 +
    60 * z^8 * Tr4120 +
    -160 * z^7 * Tr4030 := by
  rw [expand111111 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie1222 hi]
  all_goals ring1

theorem expand1111111 (hi : Raw.index H≤6) :
    (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))))) =
    1 * z^14 * Tr7000 +
    -14 * z^12 * Tr6010 +
    84 * z^10 * Tr5020 +
    -280 * z^8 * Tr4030 := by
  rw [expand111111 α β hi]
  simp only [jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie2222 hi]
  all_goals ring1

theorem expand0001112 (hi : Raw.index H≤6) :
    (Dr3310 (T H)) =
    1 * z^12 * Tr7000 +
    3 * z^11 * Tr6100 +
    3 * z^10 * Tr5200 +
    1 * z^9 * Tr4300 +
    -6 * z^10 * Tr6010 +
    -18 * z^9 * Tr5110 +
    -18 * z^8 * Tr4210 +
    -6 * z^7 * Tr3310 +
    12 * z^8 * Tr5020 +
    36 * z^7 * Tr4120 +
    36 * z^6 * Tr3220 +
    -8 * z^6 * Tr4030 +
    6 * z^9 * Tr6001 +
    18 * z^8 * Tr5101 +
    18 * z^7 * Tr4201 +
    6 * z^6 * Tr3301 +
    -36 * z^7 * Tr5011 +
    -108 * z^6 * Tr4111 := by
  rw [expand001112 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie11122 hi,hDie1123 hi,hDie1222 hi]
  all_goals ring1

theorem expand0011112 (hi : Raw.index H≤6) :
    (Dr2410 (T H)) =
    1 * z^13 * Tr7000 +
    2 * z^12 * Tr6100 +
    1 * z^11 * Tr5200 +
    -8 * z^11 * Tr6010 +
    -16 * z^10 * Tr5110 +
    -8 * z^9 * Tr4210 +
    24 * z^9 * Tr5020 +
    48 * z^8 * Tr4120 +
    24 * z^7 * Tr3220 +
    -32 * z^7 * Tr4030 +
    6 * z^10 * Tr6001 +
    12 * z^9 * Tr5101 +
    6 * z^8 * Tr4201 +
    -48 * z^8 * Tr5011 +
    -96 * z^7 * Tr4111 := by
  rw [expand011112 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie1123 hi,hDie1222 hi]
  all_goals ring1

theorem expand0111112 (hi : Raw.index H≤6) :
    (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 (T H)))))))) =
    1 * z^14 * Tr7000 +
    1 * z^13 * Tr6100 +
    -10 * z^12 * Tr6010 +
    -10 * z^11 * Tr5110 +
    40 * z^10 * Tr5020 +
    40 * z^9 * Tr4120 +
    -80 * z^8 * Tr4030 +
    6 * z^11 * Tr6001 +
    6 * z^10 * Tr5101 +
    -60 * z^9 * Tr5011 +
    -60 * z^8 * Tr4111 := by
  rw [expand111112 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie1222 hi]
  all_goals ring1

theorem expand0000122 (hi : Raw.index H≤6) :
    (Dr4120 (T H)) =
    1 * z^12 * Tr7000 +
    4 * z^11 * Tr6100 +
    6 * z^10 * Tr5200 +
    4 * z^9 * Tr4300 +
    1 * z^8 * Tr3400 +
    -2 * z^10 * Tr6010 +
    -8 * z^9 * Tr5110 +
    -12 * z^8 * Tr4210 +
    -8 * z^7 * Tr3310 +
    -2 * z^6 * T (Dr2410 H) +
    12 * z^9 * Tr6001 +
    48 * z^8 * Tr5101 +
    72 * z^7 * Tr4201 +
    48 * z^6 * Tr3301 +
    -24 * z^7 * Tr5011 +
    -96 * z^6 * Tr4111 +
    36 * z^6 * T (Dr5002 H) := by
  rw [expand000122 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie11113 hi,hDie1123 hi,hDie133 hi]
  all_goals ring1

theorem expand0001122 (hi : Raw.index H≤6) :
    (Dr3220 (T H)) =
    1 * z^13 * Tr7000 +
    3 * z^12 * Tr6100 +
    3 * z^11 * Tr5200 +
    1 * z^10 * Tr4300 +
    -4 * z^11 * Tr6010 +
    -12 * z^10 * Tr5110 +
    -12 * z^9 * Tr4210 +
    -4 * z^8 * Tr3310 +
    4 * z^9 * Tr5020 +
    12 * z^8 * Tr4120 +
    12 * z^7 * Tr3220 +
    12 * z^10 * Tr6001 +
    36 * z^9 * Tr5101 +
    36 * z^8 * Tr4201 +
    12 * z^7 * Tr3301 +
    -48 * z^8 * Tr5011 +
    -144 * z^7 * Tr4111 +
    36 * z^7 * T (Dr5002 H) := by
  rw [expand001122 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie11122 hi,hDie1123 hi,hDie133 hi]
  all_goals ring1

theorem expand0011122 (hi : Raw.index H≤6) :
    (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 (pd 2 (T H)))))))) =
    1 * z^14 * Tr7000 +
    2 * z^13 * Tr6100 +
    1 * z^12 * Tr5200 +
    -6 * z^12 * Tr6010 +
    -12 * z^11 * Tr5110 +
    -6 * z^10 * Tr4210 +
    12 * z^10 * Tr5020 +
    24 * z^9 * Tr4120 +
    12 * z^8 * Tr3220 +
    -8 * z^8 * Tr4030 +
    12 * z^11 * Tr6001 +
    24 * z^10 * Tr5101 +
    12 * z^9 * Tr4201 +
    -72 * z^9 * Tr5011 +
    -144 * z^8 * Tr4111 +
    36 * z^8 * T (Dr5002 H) := by
  rw [expand011122 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie1123 hi,hDie1222 hi,hDie133 hi]
  all_goals ring1

theorem expand0000222 (hi : Raw.index H≤6) :
    (Dr4030 (T H)) =
    1 * z^13 * Tr7000 +
    4 * z^12 * Tr6100 +
    6 * z^11 * Tr5200 +
    4 * z^10 * Tr4300 +
    1 * z^9 * Tr3400 +
    18 * z^10 * Tr6001 +
    72 * z^9 * Tr5101 +
    108 * z^8 * Tr4201 +
    72 * z^7 * Tr3301 +
    108 * z^7 * T (Dr5002 H) := by
  rw [expand000222 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie11113 hi,hDie133 hi]
  all_goals ring1

theorem expand0001222 (hi : Raw.index H≤6) :
    (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 (pd 2 (T H)))))))) =
    1 * z^14 * Tr7000 +
    3 * z^13 * Tr6100 +
    3 * z^12 * Tr5200 +
    1 * z^11 * Tr4300 +
    -2 * z^12 * Tr6010 +
    -6 * z^11 * Tr5110 +
    -6 * z^10 * Tr4210 +
    -2 * z^9 * Tr3310 +
    18 * z^11 * Tr6001 +
    54 * z^10 * Tr5101 +
    54 * z^9 * Tr4201 +
    18 * z^8 * Tr3301 +
    -36 * z^9 * Tr5011 +
    -108 * z^8 * Tr4111 +
    108 * z^8 * T (Dr5002 H) := by
  rw [expand001222 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie1123 hi,hDie133 hi]
  all_goals ring1

theorem expand0000113 (hi : Raw.index H≤6) :
    (Dr4201 (T H)) =
    1 * z^12 * Tr7000 +
    4 * z^11 * Tr6100 +
    6 * z^10 * Tr5200 +
    4 * z^9 * Tr4300 +
    1 * z^8 * Tr3400 +
    -4 * z^10 * Tr6010 +
    -16 * z^9 * Tr5110 +
    -24 * z^8 * Tr4210 +
    -16 * z^7 * Tr3310 +
    -4 * z^6 * T (Dr2410 H) +
    4 * z^8 * Tr5020 +
    16 * z^7 * Tr4120 +
    24 * z^6 * Tr3220 := by
  rw [expand000113 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie11122 hi]
  all_goals ring1

theorem expand0001113 (hi : Raw.index H≤6) :
    (Dr3301 (T H)) =
    1 * z^13 * Tr7000 +
    3 * z^12 * Tr6100 +
    3 * z^11 * Tr5200 +
    1 * z^10 * Tr4300 +
    -6 * z^11 * Tr6010 +
    -18 * z^10 * Tr5110 +
    -18 * z^9 * Tr4210 +
    -6 * z^8 * Tr3310 +
    12 * z^9 * Tr5020 +
    36 * z^8 * Tr4120 +
    36 * z^7 * Tr3220 +
    -8 * z^7 * Tr4030 := by
  rw [expand001113 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie11122 hi,hDie1222 hi]
  all_goals ring1

theorem expand0011113 (hi : Raw.index H≤6) :
    (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 3 (T H)))))))) =
    1 * z^14 * Tr7000 +
    2 * z^13 * Tr6100 +
    1 * z^12 * Tr5200 +
    -8 * z^12 * Tr6010 +
    -16 * z^11 * Tr5110 +
    -8 * z^10 * Tr4210 +
    24 * z^10 * Tr5020 +
    48 * z^9 * Tr4120 +
    24 * z^8 * Tr3220 +
    -32 * z^8 * Tr4030 := by
  rw [expand011113 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie1222 hi]
  all_goals ring1

theorem expand0000023 (hi : Raw.index H≤6) :
    (Dr5011 (T H)) =
    1 * z^12 * Tr7000 +
    5 * z^11 * Tr6100 +
    10 * z^10 * Tr5200 +
    10 * z^9 * Tr4300 +
    5 * z^8 * Tr3400 +
    1 * z^7 * T (Dr2500 H) +
    6 * z^9 * Tr6001 +
    30 * z^8 * Tr5101 +
    60 * z^7 * Tr4201 +
    60 * z^6 * Tr3301 := by
  rw [expand000023 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie11113 hi]
  all_goals ring1

theorem expand0000123 (hi : Raw.index H≤6) :
    (Dr4111 (T H)) =
    1 * z^13 * Tr7000 +
    4 * z^12 * Tr6100 +
    6 * z^11 * Tr5200 +
    4 * z^10 * Tr4300 +
    1 * z^9 * Tr3400 +
    -2 * z^11 * Tr6010 +
    -8 * z^10 * Tr5110 +
    -12 * z^9 * Tr4210 +
    -8 * z^8 * Tr3310 +
    -2 * z^7 * T (Dr2410 H) +
    6 * z^10 * Tr6001 +
    24 * z^9 * Tr5101 +
    36 * z^8 * Tr4201 +
    24 * z^7 * Tr3301 +
    -12 * z^8 * Tr5011 +
    -48 * z^7 * Tr4111 := by
  rw [expand000123 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie11113 hi,hDie1123 hi]
  all_goals ring1

theorem expand0001123 (hi : Raw.index H≤6) :
    (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 3 (T H)))))))) =
    1 * z^14 * Tr7000 +
    3 * z^13 * Tr6100 +
    3 * z^12 * Tr5200 +
    1 * z^11 * Tr4300 +
    -4 * z^12 * Tr6010 +
    -12 * z^11 * Tr5110 +
    -12 * z^10 * Tr4210 +
    -4 * z^9 * Tr3310 +
    4 * z^10 * Tr5020 +
    12 * z^9 * Tr4120 +
    12 * z^8 * Tr3220 +
    6 * z^11 * Tr6001 +
    18 * z^10 * Tr5101 +
    18 * z^9 * Tr4201 +
    6 * z^8 * Tr3301 +
    -24 * z^9 * Tr5011 +
    -72 * z^8 * Tr4111 := by
  rw [expand001123 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie11122 hi,hDie1123 hi]
  all_goals ring1

theorem expand0000223 (hi : Raw.index H≤6) :
    (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 3 (T H)))))))) =
    1 * z^14 * Tr7000 +
    4 * z^13 * Tr6100 +
    6 * z^12 * Tr5200 +
    4 * z^11 * Tr4300 +
    1 * z^10 * Tr3400 +
    12 * z^11 * Tr6001 +
    48 * z^10 * Tr5101 +
    72 * z^9 * Tr4201 +
    48 * z^8 * Tr3301 +
    36 * z^8 * T (Dr5002 H) := by
  rw [expand000223 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie11113 hi,hDie133 hi]
  all_goals ring1

theorem expand0000033 (hi : Raw.index H≤6) :
    (Dr5002 (T H)) =
    1 * z^13 * Tr7000 +
    5 * z^12 * Tr6100 +
    10 * z^11 * Tr5200 +
    10 * z^10 * Tr4300 +
    5 * z^9 * Tr3400 +
    1 * z^8 * T (Dr2500 H) := by
  rw [expand000033 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32]
  all_goals ring1

theorem expand0000133 (hi : Raw.index H≤6) :
    (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (pd 3 (T H)))))))) =
    1 * z^14 * Tr7000 +
    4 * z^13 * Tr6100 +
    6 * z^12 * Tr5200 +
    4 * z^11 * Tr4300 +
    1 * z^10 * Tr3400 +
    -2 * z^12 * Tr6010 +
    -8 * z^11 * Tr5110 +
    -12 * z^10 * Tr4210 +
    -8 * z^9 * Tr3310 +
    -2 * z^8 * T (Dr2410 H) := by
  rw [expand000133 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32]
  all_goals ring1

theorem expand00011111 (hi : Raw.index H≤6) :
    (Dr3500 (T H)) =
    1 * z^13 * Tr8000 +
    3 * z^12 * Tr7100 +
    3 * z^11 * Tr6200 +
    1 * z^10 * Tr5300 +
    -10 * z^11 * Tr7010 +
    -30 * z^10 * Tr6110 +
    -30 * z^9 * Tr5210 +
    -10 * z^8 * Tr4310 +
    40 * z^9 * Tr6020 +
    120 * z^8 * Tr5120 +
    120 * z^7 * Tr4220 +
    -80 * z^7 * Tr5030 := by
  rw [expand0011111 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie11122 hi,hDie1222 hi]
  all_goals ring1

theorem expand00111111 (hi : Raw.index H≤6) :
    (Dr2600 (T H)) =
    1 * z^14 * Tr8000 +
    2 * z^13 * Tr7100 +
    1 * z^12 * Tr6200 +
    -12 * z^12 * Tr7010 +
    -24 * z^11 * Tr6110 +
    -12 * z^10 * Tr5210 +
    60 * z^10 * Tr6020 +
    120 * z^9 * Tr5120 +
    60 * z^8 * Tr4220 +
    -160 * z^8 * Tr5030 := by
  rw [expand0111111 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie1222 hi]
  all_goals ring1

theorem expand01111111 (hi : Raw.index H≤6) :
    (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))))) =
    1 * z^15 * Tr8000 +
    1 * z^14 * Tr7100 +
    -14 * z^13 * Tr7010 +
    -14 * z^12 * Tr6110 +
    84 * z^11 * Tr6020 +
    84 * z^10 * Tr5120 +
    -280 * z^9 * Tr5030 := by
  rw [expand1111111 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie1222 hi]
  all_goals ring1

theorem expand00001112 (hi : Raw.index H≤6) :
    (Dr4310 (T H)) =
    1 * z^13 * Tr8000 +
    4 * z^12 * Tr7100 +
    6 * z^11 * Tr6200 +
    4 * z^10 * Tr5300 +
    1 * z^9 * Tr4400 +
    -6 * z^11 * Tr7010 +
    -24 * z^10 * Tr6110 +
    -36 * z^9 * Tr5210 +
    -24 * z^8 * Tr4310 +
    -6 * z^7 * Tr3410 +
    12 * z^9 * Tr6020 +
    48 * z^8 * Tr5120 +
    72 * z^7 * Tr4220 +
    -8 * z^7 * Tr5030 +
    6 * z^10 * Tr7001 +
    24 * z^9 * Tr6101 +
    36 * z^8 * Tr5201 +
    24 * z^7 * Tr4301 +
    -36 * z^8 * Tr6011 +
    -144 * z^7 * Tr5111 := by
  rw [expand0001112 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie11113 hi,hDie11122 hi,hDie1123 hi,hDie1222 hi]
  all_goals ring1

theorem expand00011112 (hi : Raw.index H≤6) :
    (Dr3410 (T H)) =
    1 * z^14 * Tr8000 +
    3 * z^13 * Tr7100 +
    3 * z^12 * Tr6200 +
    1 * z^11 * Tr5300 +
    -8 * z^12 * Tr7010 +
    -24 * z^11 * Tr6110 +
    -24 * z^10 * Tr5210 +
    -8 * z^9 * Tr4310 +
    24 * z^10 * Tr6020 +
    72 * z^9 * Tr5120 +
    72 * z^8 * Tr4220 +
    -32 * z^8 * Tr5030 +
    6 * z^11 * Tr7001 +
    18 * z^10 * Tr6101 +
    18 * z^9 * Tr5201 +
    6 * z^8 * Tr4301 +
    -48 * z^9 * Tr6011 +
    -144 * z^8 * Tr5111 := by
  rw [expand0011112 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie11122 hi,hDie1123 hi,hDie1222 hi]
  all_goals ring1

theorem expand00111112 (hi : Raw.index H≤6) :
    (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 (T H))))))))) =
    1 * z^15 * Tr8000 +
    2 * z^14 * Tr7100 +
    1 * z^13 * Tr6200 +
    -10 * z^13 * Tr7010 +
    -20 * z^12 * Tr6110 +
    -10 * z^11 * Tr5210 +
    40 * z^11 * Tr6020 +
    80 * z^10 * Tr5120 +
    40 * z^9 * Tr4220 +
    -80 * z^9 * Tr5030 +
    6 * z^12 * Tr7001 +
    12 * z^11 * Tr6101 +
    6 * z^10 * Tr5201 +
    -60 * z^10 * Tr6011 +
    -120 * z^9 * Tr5111 := by
  rw [expand0111112 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie1123 hi,hDie1222 hi]
  all_goals ring1

theorem expand00000122 (hi : Raw.index H≤6) :
    (Dr5120 (T H)) =
    1 * z^13 * Tr8000 +
    5 * z^12 * Tr7100 +
    10 * z^11 * Tr6200 +
    10 * z^10 * Tr5300 +
    5 * z^9 * Tr4400 +
    1 * z^8 * Tr3500 +
    -2 * z^11 * Tr7010 +
    -10 * z^10 * Tr6110 +
    -20 * z^9 * Tr5210 +
    -20 * z^8 * Tr4310 +
    -10 * z^7 * Tr3410 +
    12 * z^10 * Tr7001 +
    60 * z^9 * Tr6101 +
    120 * z^8 * Tr5201 +
    120 * z^7 * Tr4301 +
    -24 * z^8 * Tr6011 +
    -120 * z^7 * Tr5111 +
    36 * z^7 * T (Dr6002 H) := by
  rw [expand0000122 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie111112 hi,hDie11113 hi,hDie1123 hi,hDie133 hi]
  all_goals ring1

theorem expand00001122 (hi : Raw.index H≤6) :
    (Dr4220 (T H)) =
    1 * z^14 * Tr8000 +
    4 * z^13 * Tr7100 +
    6 * z^12 * Tr6200 +
    4 * z^11 * Tr5300 +
    1 * z^10 * Tr4400 +
    -4 * z^12 * Tr7010 +
    -16 * z^11 * Tr6110 +
    -24 * z^10 * Tr5210 +
    -16 * z^9 * Tr4310 +
    -4 * z^8 * Tr3410 +
    4 * z^10 * Tr6020 +
    16 * z^9 * Tr5120 +
    24 * z^8 * Tr4220 +
    12 * z^11 * Tr7001 +
    48 * z^10 * Tr6101 +
    72 * z^9 * Tr5201 +
    48 * z^8 * Tr4301 +
    -48 * z^9 * Tr6011 +
    -192 * z^8 * Tr5111 +
    36 * z^8 * T (Dr6002 H) := by
  rw [expand0001122 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie11113 hi,hDie11122 hi,hDie1123 hi,hDie133 hi]
  all_goals ring1

theorem expand00011122 (hi : Raw.index H≤6) :
    (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 (pd 2 (T H))))))))) =
    1 * z^15 * Tr8000 +
    3 * z^14 * Tr7100 +
    3 * z^13 * Tr6200 +
    1 * z^12 * Tr5300 +
    -6 * z^13 * Tr7010 +
    -18 * z^12 * Tr6110 +
    -18 * z^11 * Tr5210 +
    -6 * z^10 * Tr4310 +
    12 * z^11 * Tr6020 +
    36 * z^10 * Tr5120 +
    36 * z^9 * Tr4220 +
    -8 * z^9 * Tr5030 +
    12 * z^12 * Tr7001 +
    36 * z^11 * Tr6101 +
    36 * z^10 * Tr5201 +
    12 * z^9 * Tr4301 +
    -72 * z^10 * Tr6011 +
    -216 * z^9 * Tr5111 +
    36 * z^9 * T (Dr6002 H) := by
  rw [expand0011122 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie11122 hi,hDie1123 hi,hDie1222 hi,hDie133 hi]
  all_goals ring1

theorem expand00000222 (hi : Raw.index H≤6) :
    (Dr5030 (T H)) =
    1 * z^14 * Tr8000 +
    5 * z^13 * Tr7100 +
    10 * z^12 * Tr6200 +
    10 * z^11 * Tr5300 +
    5 * z^10 * Tr4400 +
    1 * z^9 * Tr3500 +
    18 * z^11 * Tr7001 +
    90 * z^10 * Tr6101 +
    180 * z^9 * Tr5201 +
    180 * z^8 * Tr4301 +
    108 * z^8 * T (Dr6002 H) := by
  rw [expand0000222 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie11113 hi,hDie133 hi]
  all_goals ring1

theorem expand00001222 (hi : Raw.index H≤6) :
    (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 (pd 2 (T H))))))))) =
    1 * z^15 * Tr8000 +
    4 * z^14 * Tr7100 +
    6 * z^13 * Tr6200 +
    4 * z^12 * Tr5300 +
    1 * z^11 * Tr4400 +
    -2 * z^13 * Tr7010 +
    -8 * z^12 * Tr6110 +
    -12 * z^11 * Tr5210 +
    -8 * z^10 * Tr4310 +
    -2 * z^9 * Tr3410 +
    18 * z^12 * Tr7001 +
    72 * z^11 * Tr6101 +
    108 * z^10 * Tr5201 +
    72 * z^9 * Tr4301 +
    -36 * z^10 * Tr6011 +
    -144 * z^9 * Tr5111 +
    108 * z^9 * T (Dr6002 H) := by
  rw [expand0001222 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie11113 hi,hDie1123 hi,hDie133 hi]
  all_goals ring1

theorem expand00000113 (hi : Raw.index H≤6) :
    (Dr5201 (T H)) =
    1 * z^13 * Tr8000 +
    5 * z^12 * Tr7100 +
    10 * z^11 * Tr6200 +
    10 * z^10 * Tr5300 +
    5 * z^9 * Tr4400 +
    1 * z^8 * Tr3500 +
    -4 * z^11 * Tr7010 +
    -20 * z^10 * Tr6110 +
    -40 * z^9 * Tr5210 +
    -40 * z^8 * Tr4310 +
    -20 * z^7 * Tr3410 +
    4 * z^9 * Tr6020 +
    20 * z^8 * Tr5120 +
    40 * z^7 * Tr4220 := by
  rw [expand0000113 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie111112 hi,hDie11122 hi]
  all_goals ring1

theorem expand00001113 (hi : Raw.index H≤6) :
    (Dr4301 (T H)) =
    1 * z^14 * Tr8000 +
    4 * z^13 * Tr7100 +
    6 * z^12 * Tr6200 +
    4 * z^11 * Tr5300 +
    1 * z^10 * Tr4400 +
    -6 * z^12 * Tr7010 +
    -24 * z^11 * Tr6110 +
    -36 * z^10 * Tr5210 +
    -24 * z^9 * Tr4310 +
    -6 * z^8 * Tr3410 +
    12 * z^10 * Tr6020 +
    48 * z^9 * Tr5120 +
    72 * z^8 * Tr4220 +
    -8 * z^8 * Tr5030 := by
  rw [expand0001113 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie11122 hi,hDie1222 hi]
  all_goals ring1

theorem expand00011113 (hi : Raw.index H≤6) :
    (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 3 (T H))))))))) =
    1 * z^15 * Tr8000 +
    3 * z^14 * Tr7100 +
    3 * z^13 * Tr6200 +
    1 * z^12 * Tr5300 +
    -8 * z^13 * Tr7010 +
    -24 * z^12 * Tr6110 +
    -24 * z^11 * Tr5210 +
    -8 * z^10 * Tr4310 +
    24 * z^11 * Tr6020 +
    72 * z^10 * Tr5120 +
    72 * z^9 * Tr4220 +
    -32 * z^9 * Tr5030 := by
  rw [expand0011113 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie11122 hi,hDie1222 hi]
  all_goals ring1

theorem expand00000023 (hi : Raw.index H≤6) :
    (Dr6011 (T H)) =
    1 * z^13 * Tr8000 +
    6 * z^12 * Tr7100 +
    15 * z^11 * Tr6200 +
    20 * z^10 * Tr5300 +
    15 * z^9 * Tr4400 +
    6 * z^8 * Tr3500 +
    1 * z^7 * T (Dr2600 H) +
    6 * z^10 * Tr7001 +
    36 * z^9 * Tr6101 +
    90 * z^8 * Tr5201 +
    120 * z^7 * Tr4301 := by
  rw [expand0000023 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie11113 hi]
  all_goals ring1

theorem expand00000123 (hi : Raw.index H≤6) :
    (Dr5111 (T H)) =
    1 * z^14 * Tr8000 +
    5 * z^13 * Tr7100 +
    10 * z^12 * Tr6200 +
    10 * z^11 * Tr5300 +
    5 * z^10 * Tr4400 +
    1 * z^9 * Tr3500 +
    -2 * z^12 * Tr7010 +
    -10 * z^11 * Tr6110 +
    -20 * z^10 * Tr5210 +
    -20 * z^9 * Tr4310 +
    -10 * z^8 * Tr3410 +
    6 * z^11 * Tr7001 +
    30 * z^10 * Tr6101 +
    60 * z^9 * Tr5201 +
    60 * z^8 * Tr4301 +
    -12 * z^9 * Tr6011 +
    -60 * z^8 * Tr5111 := by
  rw [expand0000123 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie111112 hi,hDie11113 hi,hDie1123 hi]
  all_goals ring1

theorem expand00001123 (hi : Raw.index H≤6) :
    (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 3 (T H))))))))) =
    1 * z^15 * Tr8000 +
    4 * z^14 * Tr7100 +
    6 * z^13 * Tr6200 +
    4 * z^12 * Tr5300 +
    1 * z^11 * Tr4400 +
    -4 * z^13 * Tr7010 +
    -16 * z^12 * Tr6110 +
    -24 * z^11 * Tr5210 +
    -16 * z^10 * Tr4310 +
    -4 * z^9 * Tr3410 +
    4 * z^11 * Tr6020 +
    16 * z^10 * Tr5120 +
    24 * z^9 * Tr4220 +
    6 * z^12 * Tr7001 +
    24 * z^11 * Tr6101 +
    36 * z^10 * Tr5201 +
    24 * z^9 * Tr4301 +
    -24 * z^10 * Tr6011 +
    -96 * z^9 * Tr5111 := by
  rw [expand0001123 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie11113 hi,hDie11122 hi,hDie1123 hi]
  all_goals ring1

theorem expand00000223 (hi : Raw.index H≤6) :
    (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 3 (T H))))))))) =
    1 * z^15 * Tr8000 +
    5 * z^14 * Tr7100 +
    10 * z^13 * Tr6200 +
    10 * z^12 * Tr5300 +
    5 * z^11 * Tr4400 +
    1 * z^10 * Tr3500 +
    12 * z^12 * Tr7001 +
    60 * z^11 * Tr6101 +
    120 * z^10 * Tr5201 +
    120 * z^9 * Tr4301 +
    36 * z^9 * T (Dr6002 H) := by
  rw [expand0000223 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie11113 hi,hDie133 hi]
  all_goals ring1

theorem expand00000033 (hi : Raw.index H≤6) :
    (Dr6002 (T H)) =
    1 * z^14 * Tr8000 +
    6 * z^13 * Tr7100 +
    15 * z^12 * Tr6200 +
    20 * z^11 * Tr5300 +
    15 * z^10 * Tr4400 +
    6 * z^9 * Tr3500 +
    1 * z^8 * T (Dr2600 H) := by
  rw [expand0000033 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32]
  all_goals ring1

theorem expand00000133 (hi : Raw.index H≤6) :
    (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (pd 3 (T H))))))))) =
    1 * z^15 * Tr8000 +
    5 * z^14 * Tr7100 +
    10 * z^13 * Tr6200 +
    10 * z^12 * Tr5300 +
    5 * z^11 * Tr4400 +
    1 * z^10 * Tr3500 +
    -2 * z^13 * Tr7010 +
    -10 * z^12 * Tr6110 +
    -20 * z^11 * Tr5210 +
    -20 * z^10 * Tr4310 +
    -10 * z^9 * Tr3410 := by
  rw [expand0000133 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie111112 hi]
  all_goals ring1

theorem expand000011111 (hi : Raw.index H≤6) :
    (Dr4500 (T H)) =
    1 * z^14 * Tr9000 +
    4 * z^13 * Tr8100 +
    6 * z^12 * Tr7200 +
    4 * z^11 * Tr6300 +
    1 * z^10 * Tr5400 +
    -10 * z^12 * Tr8010 +
    -40 * z^11 * Tr7110 +
    -60 * z^10 * Tr6210 +
    -40 * z^9 * Tr5310 +
    -10 * z^8 * Tr4410 +
    40 * z^10 * T (Dr7020 H) +
    160 * z^9 * T (Dr6120 H) +
    240 * z^8 * T (Dr5220 H) +
    -80 * z^8 * T (Dr6030 H) := by
  rw [expand00011111 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie11122 hi,hDie1222 hi]
  all_goals ring1

theorem expand000111111 (hi : Raw.index H≤6) :
    (Dr3600 (T H)) =
    1 * z^15 * Tr9000 +
    3 * z^14 * Tr8100 +
    3 * z^13 * Tr7200 +
    1 * z^12 * Tr6300 +
    -12 * z^13 * Tr8010 +
    -36 * z^12 * Tr7110 +
    -36 * z^11 * Tr6210 +
    -12 * z^10 * Tr5310 +
    60 * z^11 * T (Dr7020 H) +
    180 * z^10 * T (Dr6120 H) +
    180 * z^9 * T (Dr5220 H) +
    -160 * z^9 * T (Dr6030 H) := by
  rw [expand00111111 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie11122 hi,hDie1222 hi]
  all_goals ring1

theorem expand000001112 (hi : Raw.index H≤6) :
    (Dr5310 (T H)) =
    1 * z^14 * Tr9000 +
    5 * z^13 * Tr8100 +
    10 * z^12 * Tr7200 +
    10 * z^11 * Tr6300 +
    5 * z^10 * Tr5400 +
    1 * z^9 * Tr4500 +
    -6 * z^12 * Tr8010 +
    -30 * z^11 * Tr7110 +
    -60 * z^10 * Tr6210 +
    -60 * z^9 * Tr5310 +
    -30 * z^8 * Tr4410 +
    12 * z^10 * T (Dr7020 H) +
    60 * z^9 * T (Dr6120 H) +
    120 * z^8 * T (Dr5220 H) +
    -8 * z^8 * T (Dr6030 H) +
    6 * z^11 * T (Dr8001 H) +
    30 * z^10 * T (Dr7101 H) +
    60 * z^9 * T (Dr6201 H) +
    60 * z^8 * T (Dr5301 H) +
    -36 * z^9 * T (Dr7011 H) +
    -180 * z^8 * T (Dr6111 H) := by
  rw [expand00001112 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie111112 hi,hDie11113 hi,hDie11122 hi,hDie1123 hi,hDie1222 hi]
  all_goals ring1

theorem expand000011112 (hi : Raw.index H≤6) :
    (Dr4410 (T H)) =
    1 * z^15 * Tr9000 +
    4 * z^14 * Tr8100 +
    6 * z^13 * Tr7200 +
    4 * z^12 * Tr6300 +
    1 * z^11 * Tr5400 +
    -8 * z^13 * Tr8010 +
    -32 * z^12 * Tr7110 +
    -48 * z^11 * Tr6210 +
    -32 * z^10 * Tr5310 +
    -8 * z^9 * Tr4410 +
    24 * z^11 * T (Dr7020 H) +
    96 * z^10 * T (Dr6120 H) +
    144 * z^9 * T (Dr5220 H) +
    -32 * z^9 * T (Dr6030 H) +
    6 * z^12 * T (Dr8001 H) +
    24 * z^11 * T (Dr7101 H) +
    36 * z^10 * T (Dr6201 H) +
    24 * z^9 * T (Dr5301 H) +
    -48 * z^10 * T (Dr7011 H) +
    -192 * z^9 * T (Dr6111 H) := by
  rw [expand00011112 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie11113 hi,hDie11122 hi,hDie1123 hi,hDie1222 hi]
  all_goals ring1

theorem expand000000122 (hi : Raw.index H≤6) :
    (Dr6120 (T H)) =
    1 * z^14 * Tr9000 +
    6 * z^13 * Tr8100 +
    15 * z^12 * Tr7200 +
    20 * z^11 * Tr6300 +
    15 * z^10 * Tr5400 +
    6 * z^9 * Tr4500 +
    1 * z^8 * T (Dr3600 H) +
    -2 * z^12 * Tr8010 +
    -12 * z^11 * Tr7110 +
    -30 * z^10 * Tr6210 +
    -40 * z^9 * Tr5310 +
    -30 * z^8 * Tr4410 +
    12 * z^11 * T (Dr8001 H) +
    72 * z^10 * T (Dr7101 H) +
    180 * z^9 * T (Dr6201 H) +
    240 * z^8 * T (Dr5301 H) +
    -24 * z^9 * T (Dr7011 H) +
    -144 * z^8 * T (Dr6111 H) +
    36 * z^8 * T (Dr7002 H) := by
  rw [expand00000122 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie111112 hi,hDie11113 hi,hDie1123 hi,hDie133 hi]
  all_goals ring1

theorem expand000001122 (hi : Raw.index H≤6) :
    (Dr5220 (T H)) =
    1 * z^15 * Tr9000 +
    5 * z^14 * Tr8100 +
    10 * z^13 * Tr7200 +
    10 * z^12 * Tr6300 +
    5 * z^11 * Tr5400 +
    1 * z^10 * Tr4500 +
    -4 * z^13 * Tr8010 +
    -20 * z^12 * Tr7110 +
    -40 * z^11 * Tr6210 +
    -40 * z^10 * Tr5310 +
    -20 * z^9 * Tr4410 +
    4 * z^11 * T (Dr7020 H) +
    20 * z^10 * T (Dr6120 H) +
    40 * z^9 * T (Dr5220 H) +
    12 * z^12 * T (Dr8001 H) +
    60 * z^11 * T (Dr7101 H) +
    120 * z^10 * T (Dr6201 H) +
    120 * z^9 * T (Dr5301 H) +
    -48 * z^10 * T (Dr7011 H) +
    -240 * z^9 * T (Dr6111 H) +
    36 * z^9 * T (Dr7002 H) := by
  rw [expand00001122 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie111112 hi,hDie11113 hi,hDie11122 hi,hDie1123 hi,hDie133 hi]
  all_goals ring1

theorem expand000000222 (hi : Raw.index H≤6) :
    (Dr6030 (T H)) =
    1 * z^15 * Tr9000 +
    6 * z^14 * Tr8100 +
    15 * z^13 * Tr7200 +
    20 * z^12 * Tr6300 +
    15 * z^11 * Tr5400 +
    6 * z^10 * Tr4500 +
    1 * z^9 * T (Dr3600 H) +
    18 * z^12 * T (Dr8001 H) +
    108 * z^11 * T (Dr7101 H) +
    270 * z^10 * T (Dr6201 H) +
    360 * z^9 * T (Dr5301 H) +
    108 * z^9 * T (Dr7002 H) := by
  rw [expand00000222 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie11113 hi,hDie133 hi]
  all_goals ring1

theorem expand000000113 (hi : Raw.index H≤6) :
    (Dr6201 (T H)) =
    1 * z^14 * Tr9000 +
    6 * z^13 * Tr8100 +
    15 * z^12 * Tr7200 +
    20 * z^11 * Tr6300 +
    15 * z^10 * Tr5400 +
    6 * z^9 * Tr4500 +
    1 * z^8 * T (Dr3600 H) +
    -4 * z^12 * Tr8010 +
    -24 * z^11 * Tr7110 +
    -60 * z^10 * Tr6210 +
    -80 * z^9 * Tr5310 +
    -60 * z^8 * Tr4410 +
    4 * z^10 * T (Dr7020 H) +
    24 * z^9 * T (Dr6120 H) +
    60 * z^8 * T (Dr5220 H) := by
  rw [expand00000113 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie111112 hi,hDie11122 hi]
  all_goals ring1

theorem expand000001113 (hi : Raw.index H≤6) :
    (Dr5301 (T H)) =
    1 * z^15 * Tr9000 +
    5 * z^14 * Tr8100 +
    10 * z^13 * Tr7200 +
    10 * z^12 * Tr6300 +
    5 * z^11 * Tr5400 +
    1 * z^10 * Tr4500 +
    -6 * z^13 * Tr8010 +
    -30 * z^12 * Tr7110 +
    -60 * z^11 * Tr6210 +
    -60 * z^10 * Tr5310 +
    -30 * z^9 * Tr4410 +
    12 * z^11 * T (Dr7020 H) +
    60 * z^10 * T (Dr6120 H) +
    120 * z^9 * T (Dr5220 H) +
    -8 * z^9 * T (Dr6030 H) := by
  rw [expand00001113 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie111112 hi,hDie11122 hi,hDie1222 hi]
  all_goals ring1

theorem expand000000023 (hi : Raw.index H≤6) :
    (Dr7011 (T H)) =
    1 * z^14 * Tr9000 +
    7 * z^13 * Tr8100 +
    21 * z^12 * Tr7200 +
    35 * z^11 * Tr6300 +
    35 * z^10 * Tr5400 +
    21 * z^9 * Tr4500 +
    7 * z^8 * T (Dr3600 H) +
    6 * z^11 * T (Dr8001 H) +
    42 * z^10 * T (Dr7101 H) +
    126 * z^9 * T (Dr6201 H) +
    210 * z^8 * T (Dr5301 H) := by
  rw [expand00000023 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie1111111 hi,hDie11113 hi]
  all_goals ring1

theorem expand000000123 (hi : Raw.index H≤6) :
    (Dr6111 (T H)) =
    1 * z^15 * Tr9000 +
    6 * z^14 * Tr8100 +
    15 * z^13 * Tr7200 +
    20 * z^12 * Tr6300 +
    15 * z^11 * Tr5400 +
    6 * z^10 * Tr4500 +
    1 * z^9 * T (Dr3600 H) +
    -2 * z^13 * Tr8010 +
    -12 * z^12 * Tr7110 +
    -30 * z^11 * Tr6210 +
    -40 * z^10 * Tr5310 +
    -30 * z^9 * Tr4410 +
    6 * z^12 * T (Dr8001 H) +
    36 * z^11 * T (Dr7101 H) +
    90 * z^10 * T (Dr6201 H) +
    120 * z^9 * T (Dr5301 H) +
    -12 * z^10 * T (Dr7011 H) +
    -72 * z^9 * T (Dr6111 H) := by
  rw [expand00000123 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie111112 hi,hDie11113 hi,hDie1123 hi]
  all_goals ring1

theorem expand000000033 (hi : Raw.index H≤6) :
    (Dr7002 (T H)) =
    1 * z^15 * Tr9000 +
    7 * z^14 * Tr8100 +
    21 * z^13 * Tr7200 +
    35 * z^12 * Tr6300 +
    35 * z^11 * Tr5400 +
    21 * z^10 * Tr4500 +
    7 * z^9 * T (Dr3600 H) := by
  rw [expand00000033 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie1111111 hi]
  all_goals ring1

theorem expand0000011111 (hi : Raw.index H≤6) :
    (Dr5500 (T H)) =
    1 * z^15 * T (DrA000 H) +
    5 * z^14 * T (Dr9100 H) +
    10 * z^13 * T (Dr8200 H) +
    10 * z^12 * T (Dr7300 H) +
    5 * z^11 * T (Dr6400 H) +
    1 * z^10 * T (Dr5500 H) +
    -10 * z^13 * T (Dr9010 H) +
    -50 * z^12 * T (Dr8110 H) +
    -100 * z^11 * T (Dr7210 H) +
    -100 * z^10 * T (Dr6310 H) +
    -50 * z^9 * T (Dr5410 H) +
    40 * z^11 * T (Dr8020 H) +
    200 * z^10 * T (Dr7120 H) +
    400 * z^9 * T (Dr6220 H) +
    -80 * z^9 * T (Dr7030 H) := by
  rw [expand000011111 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie111112 hi,hDie11122 hi,hDie1222 hi]
  all_goals ring1

theorem expand0000001112 (hi : Raw.index H≤6) :
    (Dr6310 (T H)) =
    1 * z^15 * T (DrA000 H) +
    6 * z^14 * T (Dr9100 H) +
    15 * z^13 * T (Dr8200 H) +
    20 * z^12 * T (Dr7300 H) +
    15 * z^11 * T (Dr6400 H) +
    6 * z^10 * T (Dr5500 H) +
    1 * z^9 * T (Dr4600 H) +
    -6 * z^13 * T (Dr9010 H) +
    -36 * z^12 * T (Dr8110 H) +
    -90 * z^11 * T (Dr7210 H) +
    -120 * z^10 * T (Dr6310 H) +
    -90 * z^9 * T (Dr5410 H) +
    12 * z^11 * T (Dr8020 H) +
    72 * z^10 * T (Dr7120 H) +
    180 * z^9 * T (Dr6220 H) +
    -8 * z^9 * T (Dr7030 H) +
    6 * z^12 * T (Dr9001 H) +
    36 * z^11 * T (Dr8101 H) +
    90 * z^10 * T (Dr7201 H) +
    120 * z^9 * T (Dr6301 H) +
    -36 * z^10 * T (Dr8011 H) +
    -216 * z^9 * T (Dr7111 H) := by
  rw [expand000001112 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie111112 hi,hDie11113 hi,hDie11122 hi,hDie1123 hi,hDie1222 hi]
  all_goals ring1

theorem expand0000000122 (hi : Raw.index H≤6) :
    (Dr7120 (T H)) =
    1 * z^15 * T (DrA000 H) +
    7 * z^14 * T (Dr9100 H) +
    21 * z^13 * T (Dr8200 H) +
    35 * z^12 * T (Dr7300 H) +
    35 * z^11 * T (Dr6400 H) +
    21 * z^10 * T (Dr5500 H) +
    7 * z^9 * T (Dr4600 H) +
    -2 * z^13 * T (Dr9010 H) +
    -14 * z^12 * T (Dr8110 H) +
    -42 * z^11 * T (Dr7210 H) +
    -70 * z^10 * T (Dr6310 H) +
    -70 * z^9 * T (Dr5410 H) +
    12 * z^12 * T (Dr9001 H) +
    84 * z^11 * T (Dr8101 H) +
    252 * z^10 * T (Dr7201 H) +
    420 * z^9 * T (Dr6301 H) +
    -24 * z^10 * T (Dr8011 H) +
    -168 * z^9 * T (Dr7111 H) +
    36 * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))))))) := by
  rw [expand000000122 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie1111111 hi,hDie111112 hi,hDie11113 hi,hDie1123 hi,hDie133 hi]
  all_goals ring1

theorem expand0000000113 (hi : Raw.index H≤6) :
    (Dr7201 (T H)) =
    1 * z^15 * T (DrA000 H) +
    7 * z^14 * T (Dr9100 H) +
    21 * z^13 * T (Dr8200 H) +
    35 * z^12 * T (Dr7300 H) +
    35 * z^11 * T (Dr6400 H) +
    21 * z^10 * T (Dr5500 H) +
    7 * z^9 * T (Dr4600 H) +
    -4 * z^13 * T (Dr9010 H) +
    -28 * z^12 * T (Dr8110 H) +
    -84 * z^11 * T (Dr7210 H) +
    -140 * z^10 * T (Dr6310 H) +
    -140 * z^9 * T (Dr5410 H) +
    4 * z^11 * T (Dr8020 H) +
    28 * z^10 * T (Dr7120 H) +
    84 * z^9 * T (Dr6220 H) := by
  rw [expand000000113 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie1111111 hi,hDie111112 hi,hDie11122 hi]
  all_goals ring1

theorem expand0000000023 (hi : Raw.index H≤6) :
    (Dr8011 (T H)) =
    1 * z^15 * T (DrA000 H) +
    8 * z^14 * T (Dr9100 H) +
    28 * z^13 * T (Dr8200 H) +
    56 * z^12 * T (Dr7300 H) +
    70 * z^11 * T (Dr6400 H) +
    56 * z^10 * T (Dr5500 H) +
    28 * z^9 * T (Dr4600 H) +
    6 * z^12 * T (Dr9001 H) +
    48 * z^11 * T (Dr8101 H) +
    168 * z^10 * T (Dr7201 H) +
    336 * z^9 * T (Dr6301 H) := by
  rw [expand000000023 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie1111111 hi,hDie11113 hi]
  all_goals ring1

theorem expand00000000000 (hi : Raw.index H≤6) :
    (DrB000 (T H)) =
    1 * z^11 * TrB000 +
    11 * z^10 * TrA100 +
    55 * z^9 * Tr9200 +
    165 * z^8 * Tr8300 +
    330 * z^7 * Tr7400 +
    462 * z^6 * Tr6500 +
    462 * z^5 * Tr5600 := by
  rw [expand0000000000 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie1111111 hi]
  all_goals ring1

theorem expand00000000001 (hi : Raw.index H≤6) :
    (DrA100 (T H)) =
    1 * z^12 * TrB000 +
    10 * z^11 * TrA100 +
    45 * z^10 * Tr9200 +
    120 * z^9 * Tr8300 +
    210 * z^8 * Tr7400 +
    252 * z^7 * Tr6500 +
    210 * z^6 * Tr5600 +
    -2 * z^10 * T (DrA010 H) +
    -20 * z^9 * T (Dr9110 H) +
    -90 * z^8 * T (Dr8210 H) +
    -240 * z^7 * T (Dr7310 H) +
    -420 * z^6 * T (Dr6410 H) := by
  rw [expand0000000001 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie1111111 hi,hDie111112 hi]
  all_goals ring1

theorem expand00000000011 (hi : Raw.index H≤6) :
    (Dr9200 (T H)) =
    1 * z^13 * TrB000 +
    9 * z^12 * TrA100 +
    36 * z^11 * Tr9200 +
    84 * z^10 * Tr8300 +
    126 * z^9 * Tr7400 +
    126 * z^8 * Tr6500 +
    84 * z^7 * Tr5600 +
    -4 * z^11 * T (DrA010 H) +
    -36 * z^10 * T (Dr9110 H) +
    -144 * z^9 * T (Dr8210 H) +
    -336 * z^8 * T (Dr7310 H) +
    -504 * z^7 * T (Dr6410 H) +
    4 * z^9 * T (Dr9020 H) +
    36 * z^8 * T (Dr8120 H) +
    144 * z^7 * T (Dr7220 H) := by
  rw [expand0000000011 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie1111111 hi,hDie111112 hi,hDie11122 hi]
  all_goals ring1

theorem expand00000000111 (hi : Raw.index H≤6) :
    (Dr8300 (T H)) =
    1 * z^14 * TrB000 +
    8 * z^13 * TrA100 +
    28 * z^12 * Tr9200 +
    56 * z^11 * Tr8300 +
    70 * z^10 * Tr7400 +
    56 * z^9 * Tr6500 +
    28 * z^8 * Tr5600 +
    -6 * z^12 * T (DrA010 H) +
    -48 * z^11 * T (Dr9110 H) +
    -168 * z^10 * T (Dr8210 H) +
    -336 * z^9 * T (Dr7310 H) +
    -420 * z^8 * T (Dr6410 H) +
    12 * z^10 * T (Dr9020 H) +
    96 * z^9 * T (Dr8120 H) +
    336 * z^8 * T (Dr7220 H) +
    -8 * z^8 * T (Dr8030 H) := by
  rw [expand0000000111 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie1111111 hi,hDie111112 hi,hDie11122 hi,hDie1222 hi]
  all_goals ring1

theorem expand00000001111 (hi : Raw.index H≤6) :
    (Dr7400 (T H)) =
    1 * z^15 * TrB000 +
    7 * z^14 * TrA100 +
    21 * z^13 * Tr9200 +
    35 * z^12 * Tr8300 +
    35 * z^11 * Tr7400 +
    21 * z^10 * Tr6500 +
    7 * z^9 * Tr5600 +
    -8 * z^13 * T (DrA010 H) +
    -56 * z^12 * T (Dr9110 H) +
    -168 * z^11 * T (Dr8210 H) +
    -280 * z^10 * T (Dr7310 H) +
    -280 * z^9 * T (Dr6410 H) +
    24 * z^11 * T (Dr9020 H) +
    168 * z^10 * T (Dr8120 H) +
    504 * z^9 * T (Dr7220 H) +
    -32 * z^9 * T (Dr8030 H) := by
  rw [expand0000001111 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie1111111 hi,hDie111112 hi,hDie11122 hi,hDie1222 hi]
  all_goals ring1

theorem expand00000000002 (hi : Raw.index H≤6) :
    (DrA010 (T H)) =
    1 * z^13 * TrB000 +
    10 * z^12 * TrA100 +
    45 * z^11 * Tr9200 +
    120 * z^10 * Tr8300 +
    210 * z^9 * Tr7400 +
    252 * z^8 * Tr6500 +
    210 * z^7 * Tr5600 +
    6 * z^10 * T (DrA001 H) +
    60 * z^9 * T (Dr9101 H) +
    270 * z^8 * T (Dr8201 H) +
    720 * z^7 * T (Dr7301 H) := by
  rw [expand0000000002 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie1111111 hi,hDie11113 hi]
  all_goals ring1

theorem expand00000000012 (hi : Raw.index H≤6) :
    (Dr9110 (T H)) =
    1 * z^14 * TrB000 +
    9 * z^13 * TrA100 +
    36 * z^12 * Tr9200 +
    84 * z^11 * Tr8300 +
    126 * z^10 * Tr7400 +
    126 * z^9 * Tr6500 +
    84 * z^8 * Tr5600 +
    -2 * z^12 * T (DrA010 H) +
    -18 * z^11 * T (Dr9110 H) +
    -72 * z^10 * T (Dr8210 H) +
    -168 * z^9 * T (Dr7310 H) +
    -252 * z^8 * T (Dr6410 H) +
    6 * z^11 * T (DrA001 H) +
    54 * z^10 * T (Dr9101 H) +
    216 * z^9 * T (Dr8201 H) +
    504 * z^8 * T (Dr7301 H) +
    -12 * z^9 * T (Dr9011 H) +
    -108 * z^8 * T (Dr8111 H) := by
  rw [expand0000000012 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie1111111 hi,hDie111112 hi,hDie11113 hi,hDie1123 hi]
  all_goals ring1

theorem expand00000000112 (hi : Raw.index H≤6) :
    (Dr8210 (T H)) =
    1 * z^15 * TrB000 +
    8 * z^14 * TrA100 +
    28 * z^13 * Tr9200 +
    56 * z^12 * Tr8300 +
    70 * z^11 * Tr7400 +
    56 * z^10 * Tr6500 +
    28 * z^9 * Tr5600 +
    -4 * z^13 * T (DrA010 H) +
    -32 * z^12 * T (Dr9110 H) +
    -112 * z^11 * T (Dr8210 H) +
    -224 * z^10 * T (Dr7310 H) +
    -280 * z^9 * T (Dr6410 H) +
    4 * z^11 * T (Dr9020 H) +
    32 * z^10 * T (Dr8120 H) +
    112 * z^9 * T (Dr7220 H) +
    6 * z^12 * T (DrA001 H) +
    48 * z^11 * T (Dr9101 H) +
    168 * z^10 * T (Dr8201 H) +
    336 * z^9 * T (Dr7301 H) +
    -24 * z^10 * T (Dr9011 H) +
    -192 * z^9 * T (Dr8111 H) := by
  rw [expand0000000112 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie1111111 hi,hDie111112 hi,hDie11113 hi,hDie11122 hi,hDie1123 hi]
  all_goals ring1

theorem expand00000000022 (hi : Raw.index H≤6) :
    (Dr9020 (T H)) =
    1 * z^15 * TrB000 +
    9 * z^14 * TrA100 +
    36 * z^13 * Tr9200 +
    84 * z^12 * Tr8300 +
    126 * z^11 * Tr7400 +
    126 * z^10 * Tr6500 +
    84 * z^9 * Tr5600 +
    12 * z^12 * T (DrA001 H) +
    108 * z^11 * T (Dr9101 H) +
    432 * z^10 * T (Dr8201 H) +
    1008 * z^9 * T (Dr7301 H) +
    36 * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))))))) := by
  rw [expand0000000022 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie1111111 hi,hDie11113 hi,hDie133 hi]
  all_goals ring1

theorem expand00000000003 (hi : Raw.index H≤6) :
    (DrA001 (T H)) =
    1 * z^14 * TrB000 +
    10 * z^13 * TrA100 +
    45 * z^12 * Tr9200 +
    120 * z^11 * Tr8300 +
    210 * z^10 * Tr7400 +
    252 * z^9 * Tr6500 +
    210 * z^8 * Tr5600 := by
  rw [expand0000000003 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie1111111 hi]
  all_goals ring1

theorem expand00000000013 (hi : Raw.index H≤6) :
    (Dr9101 (T H)) =
    1 * z^15 * TrB000 +
    9 * z^14 * TrA100 +
    36 * z^13 * Tr9200 +
    84 * z^12 * Tr8300 +
    126 * z^11 * Tr7400 +
    126 * z^10 * Tr6500 +
    84 * z^9 * Tr5600 +
    -2 * z^13 * T (DrA010 H) +
    -18 * z^12 * T (Dr9110 H) +
    -72 * z^11 * T (Dr8210 H) +
    -168 * z^10 * T (Dr7310 H) +
    -252 * z^9 * T (Dr6410 H) := by
  rw [expand0000000013 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie1111111 hi,hDie111112 hi]
  all_goals ring1

theorem expand000000000000 (hi : Raw.index H≤6) :
    (DrC000 (T H)) =
    1 * z^12 * T (DrC000 H) +
    12 * z^11 * T (DrB100 H) +
    66 * z^10 * T (DrA200 H) +
    220 * z^9 * T (Dr9300 H) +
    495 * z^8 * T (Dr8400 H) +
    792 * z^7 * T (Dr7500 H) +
    924 * z^6 * T (Dr6600 H) := by
  rw [expand00000000000 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie1111111 hi]
  all_goals ring1

theorem expand000000000001 (hi : Raw.index H≤6) :
    (DrB100 (T H)) =
    1 * z^13 * T (DrC000 H) +
    11 * z^12 * T (DrB100 H) +
    55 * z^11 * T (DrA200 H) +
    165 * z^10 * T (Dr9300 H) +
    330 * z^9 * T (Dr8400 H) +
    462 * z^8 * T (Dr7500 H) +
    462 * z^7 * T (Dr6600 H) +
    -2 * z^11 * T (DrB010 H) +
    -22 * z^10 * T (DrA110 H) +
    -110 * z^9 * T (Dr9210 H) +
    -330 * z^8 * T (Dr8310 H) +
    -660 * z^7 * T (Dr7410 H) := by
  rw [expand00000000001 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie1111111 hi,hDie111112 hi]
  all_goals ring1

theorem expand000000000011 (hi : Raw.index H≤6) :
    (DrA200 (T H)) =
    1 * z^14 * T (DrC000 H) +
    10 * z^13 * T (DrB100 H) +
    45 * z^12 * T (DrA200 H) +
    120 * z^11 * T (Dr9300 H) +
    210 * z^10 * T (Dr8400 H) +
    252 * z^9 * T (Dr7500 H) +
    210 * z^8 * T (Dr6600 H) +
    -4 * z^12 * T (DrB010 H) +
    -40 * z^11 * T (DrA110 H) +
    -180 * z^10 * T (Dr9210 H) +
    -480 * z^9 * T (Dr8310 H) +
    -840 * z^8 * T (Dr7410 H) +
    4 * z^10 * T (DrA020 H) +
    40 * z^9 * T (Dr9120 H) +
    180 * z^8 * T (Dr8220 H) := by
  rw [expand00000000011 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie1111111 hi,hDie111112 hi,hDie11122 hi]
  all_goals ring1

theorem expand000000000111 (hi : Raw.index H≤6) :
    (Dr9300 (T H)) =
    1 * z^15 * T (DrC000 H) +
    9 * z^14 * T (DrB100 H) +
    36 * z^13 * T (DrA200 H) +
    84 * z^12 * T (Dr9300 H) +
    126 * z^11 * T (Dr8400 H) +
    126 * z^10 * T (Dr7500 H) +
    84 * z^9 * T (Dr6600 H) +
    -6 * z^13 * T (DrB010 H) +
    -54 * z^12 * T (DrA110 H) +
    -216 * z^11 * T (Dr9210 H) +
    -504 * z^10 * T (Dr8310 H) +
    -756 * z^9 * T (Dr7410 H) +
    12 * z^11 * T (DrA020 H) +
    108 * z^10 * T (Dr9120 H) +
    432 * z^9 * T (Dr8220 H) +
    -8 * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))))))) := by
  rw [expand00000000111 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie1111111 hi,hDie111112 hi,hDie11122 hi,hDie1222 hi]
  all_goals ring1

theorem expand000000000002 (hi : Raw.index H≤6) :
    (DrB010 (T H)) =
    1 * z^14 * T (DrC000 H) +
    11 * z^13 * T (DrB100 H) +
    55 * z^12 * T (DrA200 H) +
    165 * z^11 * T (Dr9300 H) +
    330 * z^10 * T (Dr8400 H) +
    462 * z^9 * T (Dr7500 H) +
    462 * z^8 * T (Dr6600 H) +
    6 * z^11 * T (DrB001 H) +
    66 * z^10 * T (DrA101 H) +
    330 * z^9 * T (Dr9201 H) +
    990 * z^8 * T (Dr8301 H) := by
  rw [expand00000000002 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie1111111 hi,hDie11113 hi]
  all_goals ring1

theorem expand000000000012 (hi : Raw.index H≤6) :
    (DrA110 (T H)) =
    1 * z^15 * T (DrC000 H) +
    10 * z^14 * T (DrB100 H) +
    45 * z^13 * T (DrA200 H) +
    120 * z^12 * T (Dr9300 H) +
    210 * z^11 * T (Dr8400 H) +
    252 * z^10 * T (Dr7500 H) +
    210 * z^9 * T (Dr6600 H) +
    -2 * z^13 * T (DrB010 H) +
    -20 * z^12 * T (DrA110 H) +
    -90 * z^11 * T (Dr9210 H) +
    -240 * z^10 * T (Dr8310 H) +
    -420 * z^9 * T (Dr7410 H) +
    6 * z^12 * T (DrB001 H) +
    60 * z^11 * T (DrA101 H) +
    270 * z^10 * T (Dr9201 H) +
    720 * z^9 * T (Dr8301 H) +
    -12 * z^10 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 H)))))))))))) +
    -120 * z^9 * T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))) := by
  rw [expand00000000012 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie1111111 hi,hDie111112 hi,hDie11113 hi,hDie1123 hi]
  all_goals ring1

theorem expand000000000003 (hi : Raw.index H≤6) :
    (DrB001 (T H)) =
    1 * z^15 * T (DrC000 H) +
    11 * z^14 * T (DrB100 H) +
    55 * z^13 * T (DrA200 H) +
    165 * z^12 * T (Dr9300 H) +
    330 * z^11 * T (Dr8400 H) +
    462 * z^10 * T (Dr7500 H) +
    462 * z^9 * T (Dr6600 H) := by
  rw [expand00000000003 α β hi]
  simp only [jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,hFlip10,hFlip20,hFlip21,hFlip30,hFlip31,hFlip32,hDie1111111 hi]
  all_goals ring1
end QuadCut
end Triple
end Aster71.Contact
end
end SlopeRows
end
