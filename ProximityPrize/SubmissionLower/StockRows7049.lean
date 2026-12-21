import ProximityPrize.SubmissionLower.Menu7049

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7049
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.MiddleBanks (WindowCert BankRow)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7000.Cascade26A
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open Koala7014.ReverseCheck
open Koala7024
open Koala7024.Contact
open scoped Classical BigOperators

noncomputable section

open Koala7014.CascadePair Koala7014.CascadePair.Surface Koala7039
open Koala7000.FloorBeforeFrob (IsResidualSurf)
variable {u del} {M : P1.ModelAt 35309 u del} {Γ : Finset K} {F : P1.FamilyAt T7000 M Γ}
  {A B C : Finset K} {W : WindowCert} {J : Marks} {f g : ℕ} {σ : Share}
  {prop : Poly4 → Prop} {b : Boundary} {xs : List Lot}

open Lift (roof Slab Regular)
open MvPolynomial
variable {d r i a k b₀ s lo hi : ℕ} {x : Class4} {p : Poly4}

variable {S : Finset Poly4} {v : Class4} {G : Fin 10 → Poly4}

private lemma rare_dvd_row {z : BankRow} {H : Poly4}
    (x : Covers A J (lotOf z) H) (hfin : leClass4 (rowClass4 z) finalBank)
    (hn : Rare A J p) (hp : Irreducible p) (h3 : 1 ≤ p.degreeOf 3) (hu : p.degreeOf 3 < p7000) :
    p ^ (lotOf z).num ∣ H := by
  apply pow_dvd_of_forall_hasseZ4_dvd hp h3 hu z.g H
  intro j hj
  by_contra he
  apply hn.2
  refine ⟨hasseZ4 j H,1,by simpa using he,?_,by simpa using hasCap4_C otherBank 1,?_⟩
  · apply hasCap4_mono hfin
    exact hasCap4_mono (c1 := ((rowClass4 z).1,(rowClass4 z).2-j))
      ⟨leCap4_refl _,Nat.sub_le _ _⟩ (hasCap4_hasseZ4 j x.cap)
  · intro γ hγ _
    simpa using x.van γ hγ j hj

lemma stock_rows (h : Roster (Powers W G) S) (hrare : ∀ p ∈ S, Rare A J p)
    (c : Census A J (Powers W G))
    (hsh : ∀ i : Fin 3, leClass4 (rowClass4 (W.ones ⟨i.1, by omega⟩)) finalBank)
    (hv : leClass4 v (volume S))
    (hj : ∀ γ, (J γ).IsPrime) (src : ∀ i, Covers A J (lotOf (W.ones i)) (G i))
    (base : ∀ i, Origin A J (b7000 + W.hi)
      (smallCost (b7000 + W.hi) (rowClass4 (W.ones i))) (G i)) :
    ∃ P Q, Backing (isolate A J S) J (Powers W G) (b7000 + W.hi) (rowSet W v) P Q := by
  rw [vol_id] at hv
  have step (i : Fin 10) (h4 : 4 ≤ i) :=
    ((src i).restrict (isolate_sub (S:=S))).shrink hj (z:=product S)
      (Powers.group h i h4) hv (isolate_avoid hj)
  have step_sh (i : Fin 3) :
      let j : Fin 10 := ⟨i.1, by omega⟩
      ∃ q, Covers (isolate A J S) J ((lotOf (W.ones j)).shrink v) q ∧
        Origin (isolate A J S) J (b7000 + W.hi) (smallCost (b7000 + W.hi) (rowClass4 (W.ones j))) q := by
    let j : Fin 10 := ⟨i.1, by omega⟩
    have hdvd : product S ^ (lotOf (W.ones j)).num ∣ G j := by
      refine h.pow _ fun p hpS => ?_
      have hupp := c.bound {p} (lone (h.irr p hpS) (h.held p hpS) (h.pos p hpS) (h.seed p hpS))
      rw [single_vol] at hupp
      exact rare_dvd_row (src j) (hsh i) (hrare p hpS) (h.irr p hpS) (h.seed p hpS)
        (lt_of_le_of_lt hupp.2 (by change 800 < p7000; decide))
    obtain ⟨q,hqd,hqc⟩ := ((src j).restrict (isolate_sub (S:=S))).shrink hj (z:=product S)
      hdvd hv (isolate_avoid hj)
    exact ⟨q,hqc,(base j).reduce isolate_sub hqd⟩
  obtain ⟨q4,d4,c4⟩ := step 4 (by decide)
  obtain ⟨q5,d5,c5⟩ := step 5 (by decide)
  obtain ⟨q6,d6,c6⟩ := step 6 (by decide)
  obtain ⟨q7,d7,c7⟩ := step 7 (by decide)
  obtain ⟨q8,d8,c8⟩ := step 8 (by decide)
  obtain ⟨q9,d9,c9⟩ := step 9 (by decide)
  refine ⟨q4,q5,c4,c5,(base 4).reduce isolate_sub d4,(base 5).reduce isolate_sub d5,?_,step_sh⟩
  change Lots _ _ [_,_,_,_] _
  rw [Lots]
  refine ⟨q6,c6,?_⟩
  rw [Lots]
  refine ⟨q7,c7,?_⟩
  rw [Lots]
  refine ⟨q8,c8,?_⟩
  rw [Lots]
  refine ⟨q9,c9,?_⟩
  rw [Lots]
  intro p h9 h8 h7 h6 h4 h5 i hi
  fin_cases i
  · exact False.elim ((by decide : ¬(4 : Fin 10) ≤ 0) hi)
  · exact False.elim ((by decide : ¬(4 : Fin 10) ≤ 1) hi)
  · exact False.elim ((by decide : ¬(4 : Fin 10) ≤ 2) hi)
  · exact False.elim ((by decide : ¬(4 : Fin 10) ≤ 3) hi)
  · exact h4.trans d4
  · exact h5.trans d5
  · exact h6.trans d6
  · exact h7.trans d7
  · exact h8.trans d8
  · exact h9.trans d9


end
end Koala7049
