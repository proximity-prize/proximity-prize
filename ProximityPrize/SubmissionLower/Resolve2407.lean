import ProximityPrize.SubmissionLower.Replay2407
import ProximityPrize.SubmissionLower.Paid2407
import ProximityPrize.SubmissionLower.Interval2407
import ProximityPrize.SubmissionLower.MarkedPair

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 25000
namespace Koala6980.Quick
open Finset Polynomial
open K1 (I K p)
open K1_14 (L Jet jetAt)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open _root_.Lower6960 _root_.Research6969 Research6966
open Far6969RescueGeometry (Model Family word)
open Koala6978.Band78.RescueCore (NormalPiece)
open Koala6978.Band78A1.HelperForbid (IsHeavy IsDeep)
open Koala6978.Band78A1.PairBanks (PairEdgeDD)
open Koala6978.Band78A1.RescueTables
open Koala6978.Band78.CaseI2Core
open Koala6980.Marked
open Koala6980.Filtration
open scoped Classical
noncomputable section

abbrev zeros {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ) (G : Jet) : Finset K :=
  Γ.filter (fun γ => jetAt G (M.label γ) (F.scalar γ) = 0)

variable {u : P1.Words} {del : Finset I} {M : Model u del} {Γ : Finset K}
  (F : Family M Γ) {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
  (lo : 2394 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2619)
  (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
  (res : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))

include lo hi noPole res in
theorem buy {G : Jet} (pr : Prime G) (sl : G.natDegree = 1)
    {c : Cell} (paid : Paid c) (ha : jetDegree G = c.a)
    (hl : c.l ≤ seedDegree G) (hs : seedDegree G ≤ c.s)
    (t : Tier) (p : Plan ProfId) (i : ℕ) (b : Box)
    (availability : p.bad.testBit i = false → HasRows (M := M) Crt G t)
    (bound : BoxLe (feeAt p t i c) b) :
    Nonempty (NormalPiece F Crt env (zeros F G) b.f b.e b.v) := by
  have sub : zeros F G ⊆ Γ := Finset.filter_subset _ _
  have roots : ∀ γ ∈ zeros F G, jetAt G (M.label γ) (F.scalar γ) = 0 :=
    fun _ h => (Finset.mem_filter.mp h).2
  obtain ⟨ha2,ha7,hs1,hs78,hcard,cert⟩ := paid
  have direct : Nonempty (NormalPiece F Crt env (zeros F G) c.direct 0 0) := by
    rw [← hcard]
    exact ⟨NormalPiece.ofCard F Crt env
      (direct2407 F sub Crt lo hi noPole res ha2 ha7 hs1 hs78 pr sl ha hs roots)⟩
  have step : ∀ b' : Box, b' = feeAt p t i c →
      Nonempty (NormalPiece F Crt env (zeros F G) b'.f b'.e b'.v) := by
    intro b' he
    subst b'
    unfold feeAt
    split
    · let q : Tier := if p.bad.testBit i then none else t
      have rows : HasRows (M := M) Crt G q := by
        unfold q
        split
        · simp [HasRows, more]
        · exact availability (Bool.eq_false_iff.mpr (by assumption))
      obtain ⟨k,hk⟩ := cert q
      change Nonempty (NormalPiece F Crt env (zeros F G) (c.fee q).f (c.fee q).e (c.fee q).v)
      rw [coversCost, Bool.or_eq_true, decide_eq_true_eq] at hk
      rcases hk with h|h
      · rw [h]; exact direct
      exact Marked.piece F Crt lo hi noPole res pr sl sub roots (okPlus _) _ h ha hl hs rows
    · exact direct
  obtain ⟨v⟩ := step _ rfl
  exact ⟨v.mono Subset.rfl bound.1 bound.2.1 bound.2.2⟩

include lo hi noPole res in
theorem resolve (part : List ℕ) (h d : ℕ) (cert : Solved part)
    (hh : h < 2^part.length) (hd : d < 2^part.length) (dh : d &&& h = d)
    (valid : ∀ sm ∈ part, 1 ≤ sm ∧ sm ≤ 31)
    (G : ℕ → Jet)
    (phys : ∀ i, i < part.length → HelperPhysicalModel.Model Crt (G i))
    (spec : ∀ i (hi : i < part.length),
       Prime (G i) ∧ (G i).natDegree = 1 ∧
       2 ≤ jetDegree (G i) ∧ jetDegree (G i) ≤ 7 ∧ 1 ≤ seedDegree (G i) ∧
       seedDegree (G i) ≤ smaxMask (part[i]'hi) (jetDegree (G i)) ∧
       jetDegree (G i)*128452-1 ≤ RawPhysicalDegree.weight
         (131071-M.overhead.toNat) (131071-M.overhead.toNat-1) (phys i hi).raw)
    (apart : ∀ i, i < part.length → ∀ j, j < part.length → i ≠ j → ¬ Associated (G i) (G j))
    (heavy : ∀ i, i < part.length → (IsHeavy (jetDegree (G i)) (seedDegree (G i)) ↔ h.testBit i = true))
    (deep : ∀ i, i < part.length → (IsDeep (jetDegree (G i)) (seedDegree (G i)) ↔ d.testBit i = true)) :
    ∃ p : Plan ProfId, (input part h d).allowed p.who = true ∧ p.bills.length = part.length ∧
      fits ((input part h d).prof p.who) (total p.bills) (input part h d).books = true ∧
      ∀ i, i < part.length → live part ((input part h d).prof p.who) i = true →
      Nonempty (NormalPiece F Crt env (zeros F (G i))
        (atD p.bills i zero).f (atD p.bills i zero).e (atD p.bills i zero).v) := by
  obtain ⟨tr,ok⟩ := solve cert hh hd dh
  have coverage : ∀ i, i < part.length → ∃ c ∈ atD (domain part h d) i [],
      jetDegree (G i) = c.a ∧ c.l ≤ seedDegree (G i) ∧ seedDegree (G i) ≤ c.s ∧ Paid c := by
    intro i hi
    obtain ⟨_,_,ja,jb,sa,sb,_⟩ := spec i hi
    obtain ⟨l,u⟩ := valid _ (List.getElem_mem hi)
    obtain ⟨c,mem,hc,lw,up⟩ :=
      band_cover _ _ _ _ _ l u ja jb sa sb (heavy i hi) (deep i hi)
    refine ⟨c,?_,hc,lw,up,band_paid _ _ l u (by split_ifs <;> decide) _ mem⟩
    simpa [domain,atD,List.getElem?_eq_getElem,hi] using mem
  choose f hf using coverage
  let x := fun i => if hi : i < part.length then f i hi else c0
  have rows : ∀ i, i < part.length → x i ∈ atD (domain part h d) i [] ∧
      jetDegree (G i) = (x i).a ∧ (x i).l ≤ seedDegree (G i) ∧
      seedDegree (G i) ≤ (x i).s ∧ Paid (x i) := by
    intro i hi
    simpa only [x,dite_eq_left hi] using hf i hi
  have sel : Selected part.length (domain part h d) x :=
    ⟨by simp [domain],fun i hi => (rows i hi).1⟩
  have masks : ∀ t : Tier, ∃ bad : ℕ, bad < 2^part.length ∧
      (∀ i, i < part.length → bad.testBit i = false → HasRows (M:=M) Crt (G i) t) ∧
      ∀ i j, i < part.length → j < part.length → i ≠ j →
        bad.testBit i = true → bad.testBit j = true → edge (input part h d) t (x i) (x j) = false := by
    intro t
    cases t with
    | none => exact ⟨0,by positivity,by simp [HasRows,more],by simp [edge]⟩
    | some t =>
      obtain ⟨bad,lt,haveRows,ind⟩ := markedPair F Crt lo hi part.length (fun i _ => G i) phys
        (smax := fun i hi => smaxMask (part[i]'hi) (jetDegree (G i))) spec apart t
      refine ⟨bad,lt,haveRows,?_⟩
      intro i j hi hj ne bi bj
      have a := rows i hi
      have b := rows j hj
      change Nat.ble (seed t ((x i).a + (x j).a)) ((x i).l + (x j).l) = false
      rw [seed_eq,← a.2.1,← b.2.1]
      apply Bool.eq_false_iff.mpr
      intro he
      exact ind i j hi hj ne bi bj ((Nat.ble_eq.mp he).trans (Nat.add_le_add a.2.2.1 b.2.2.1))
  choose bad hb using masks
  obtain ⟨t,p,al,len,fit,pay⟩ := sound ok sel
    (show Independent (input part h d) x bad from fun t => ⟨(hb t).1,(hb t).2.2⟩)
  refine ⟨p,al,len,fit,?_⟩
  intro i hi' live
  obtain ⟨_,a,l,s,paid⟩ := rows i hi'
  obtain ⟨inc,cover⟩ := pay i hi' live
  apply buy F Crt lo hi noPole res (spec i hi').1 (spec i hi').2.1 paid a l s t p i _ _ cover
  intro hbad
  exact (hb t).2.1 i hi' (Bool.eq_false_iff.mpr (fun he => by have k := inc he; rw [hbad] at k; contradiction))
#print axioms resolve
end
end Koala6980.Quick
