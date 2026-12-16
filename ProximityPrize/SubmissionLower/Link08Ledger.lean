import ProximityPrize.SubmissionLower.Link08Rescue

/-!
On the complement of the first exceptional divisor we keep the price of
the surviving parents. The second projection bound can then use the sum of the surviving widths, even when the two groups share parents.
-/
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 20000
set_option maxSynthPendingDepth 20
set_option backward.isDefEq.respectTransparency false

namespace Koala6980.Link08
noncomputable section
open Finset
open scoped Classical
open K1 (I K p)
open K1_14_1 (evaluated)
open K1_14_2_2 (Active dual Fits fits_mono mass mass_mono dot)
open K1_14_3 (Surface)
open Part29 (Chart word)
open Part32 (Paid origins origins_mono Pool group price middle extra carry)
open Join04 (off off_sub afterLate jointCap regFee regCap excCap CutCheck cut_checked
  Selection Chain initial dot_eq terminal_count graphFee mark)

variable {u:P1.Words} {del:Finset I} {M:P1.ModelAt 34163 u del}
  {Γ Δ:Finset K} {F:P1.FamilyAt 179526 M Γ} {c:Chart F}

abbrev gradeCredit:ℕ:=35127207095200
abbrev credit:ℕ:=1228171817645
abbrev mainLimit:ℕ:=118495266904855601
abbrev net:ℕ:=99619871573197391
def ceiling (d:ℕ):ℕ:=mainLimit + net + directLimit d

/-- Charge the maximum subgroup width once, and the grade of the union once.
Both charges come from the same payment on the surviving origins. -/
def Ledger (c:Chart F) (Δ:Finset K):Prop:=
  ∃ (P:Finset K) («X» «Y» :Finset Surface),
    Paid F (evaluated c.crt (word M)) middle Δ P («X» ∪ «Y») ∧
    mass (origins «X») 1 ≤ 5132 ∧ mass (origins «Y») 1 ≤ 3563 ∧
    P.card + credit * max (mass (origins «X») 1) (mass (origins «Y») 1) +
      gradeCredit * mass (origins («X» ∪ «Y»)) 0 ≤ mainLimit

private theorem regular:CutCheck middle.env regCap 126684964 3094795:=by
  decide +kernel

/-- Apply the final test once on the union. The resulting origins are
the actual keep set, so the unspent price controls both subgroup widths. -/
theorem ledger (c:Chart F) (hi:M.overhead.toNat ≤ 3017)
    {s:Selection F} {A:Pool} (start:Chain s initial A) :
    Ledger c (off F s.early):=by
  obtain ⟨B,ch,last⟩:=Join04.through_eight start hi
  obtain ⟨U,V,a,lo,top,x,y,h⟩:=ch.late_split hi last
  obtain ⟨width,α,β,check,budget⟩:=Join04.joint_check lo top
  let fee:Part32.Box:=fun k => max (regFee k) (price middle.env α β k)
  have charged:Part32.Priced middle middle.env (U ∪ V) fee:=
    (cut_checked x regular).union (cut_checked y check)
  have height:131071 + M.overhead.toNat ≤ middle.deg:=by
    change 131071 + M.overhead.toNat ≤ 134088
    omega
  have live: ∀ J ∈ U ∪ V,Active J ∧ dual J:=
    fun J m => ⟨(h.live J m).1,(h.live J m).2.1⟩
  obtain ⟨paid,cov,bal⟩:=h.balance
  obtain ⟨P,S,done,eq,_,_,bill⟩:=Part32.terminal (F:=F) middle c.crt c.regular
    c.residues height (off_sub F s.early) live cov (show Fits (U ∪ V) (jointCap a)
      from h.fit) afterLate.old charged
  have limit:P.card + dot (carry afterLate.old fee) (mass (origins S)) ≤ mainLimit:=by
    rw [dot_eq (extra afterLate.old fee) (jointCap a)] at bill
    exact bill.trans ((Nat.add_le_add bal le_rfl).trans budget)
  let «X» :=group S U
  let «Y» :=group S V
  have all: «X» ∪ «Y» = S:=Part32.group_union eq
  have sx: «X» ⊆ S:=filter_subset _ _
  have sy: «Y» ⊆ S:=filter_subset _ _
  refine ⟨P,«X»,«Y»,by rw [all]; exact done,?_,?_,?_⟩
  · unfold «X»
    rw [(done.toReady.group_pool eq (show U ⊆ U ∪ V from subset_union_left)).2]
    exact fits_mono (filter_subset ..) x 1
  · unfold «Y»
    rw [(done.toReady.group_pool eq (show V ⊆ U ∪ V from subset_union_right)).2]
    exact (fits_mono (filter_subset ..) y 1).trans width
  · let w:=carry afterLate.old fee
    let m:=mass (origins S)
    let v:=max (mass (origins «X») 1) (mass (origins «Y») 1)
    have rate (i:Fin 4):regFee i ≤ w i:=
      (le_max_left (regFee i) (price middle.env α β i)).trans
        (le_max_right (afterLate.old i) (fee i))
    have widthRate:credit ≤ w 1 + w 2:=
      (show credit ≤ regFee 1 + regFee 2 by decide).trans (Nat.add_le_add (rate 1) (rate 2))
    have gradeRate:gradeCredit ≤ w 0:=
      (show gradeCredit ≤ regFee 0 by decide).trans (rate 0)
    have mixed:m 1 ≤ m 2:=
      Research6969.MixedSectionCredit.mass_le (origins S) (fun J hJ =>
        (done.toReady.live J hJ).1)
    have ws:v ≤ m 1:=
      max_le (mass_mono (origins_mono sx) 1) (mass_mono (origins_mono sy) 1)
    have widthBill:credit * v ≤ w 1 * m 1 + w 2 * m 2:=by
      refine (Nat.mul_le_mul widthRate ws).trans ?_
      rw [Nat.add_mul]
      exact Nat.add_le_add le_rfl (Nat.mul_le_mul_left (w 2) mixed)
    have retained:gradeCredit * m 0 + credit * v ≤ dot w m:=by
      rw [dot_eq]
      unfold Join04.sum4
      refine le_trans ?_ (Nat.le_add_right _ _)
      rw [Nat.add_assoc (w 0 * m 0)]
      exact Nat.add_le_add (Nat.mul_le_mul_right (m 0) gradeRate) widthBill
    rw [all]
    change P.card + credit * v + gradeCredit * m 0 ≤ mainLimit
    rw [Nat.add_assoc,Nat.add_comm (credit * v)]
    exact (Nat.add_le_add_left retained P.card).trans limit

/-- Only the short projection uses the grade credit. The graph price
is covered by the width credit and the net allowance alone. -/
theorem net_price (v:ℕ) (cap:v ≤ 5132) :
    mark 33 v ≤ net + credit*v + gradeCredit*33 ∧ graphFee (v+min v 3563) ≤ net + credit*v:=by
  change 9698*(2130706434*v) + 1056 ≤ 99619871573197391 + 1228171817645*v + 35127207095200*33 ∧
    max (12705700012479301 + (698*(2130706434*(v+min v 3563)) + 72))
      (99410456716763928 + (302*(2130706434*(v+min v 3563)) + 30)) ≤
    99619871573197391 + 1228171817645*v
  constructor
  · omega
  · by_cases h:v ≤ 3563
    · rw [min_eq_left h]; apply max_le <;> omega
    · rw [min_eq_right (by omega : 3563 ≤ v)]; apply max_le <;> omega

theorem residual {n e v:ℕ} (cap:v ≤ 5132) (grade:e ≤ 33)
    (price:33*n ≤ e * mark 33 v):n ≤ net + credit*v + gradeCredit*e:=by
  refine Nat.le_of_mul_le_mul_left ?_ (by decide:0 < 33)
  calc
    33*n ≤ e * (net + credit*v + gradeCredit*33):=
      price.trans (Nat.mul_le_mul_left e (net_price v cap).1)
    _ = e * (net + credit*v) + e * (gradeCredit*33):=Nat.mul_add _ _ _
    _ ≤ 33 * (net + credit*v) + 33 * (gradeCredit*e):=
      Nat.add_le_add (Nat.mul_le_mul_right (net + credit*v) grade)
        (show e * (gradeCredit*33) = 33 * (gradeCredit*e) by ac_rfl).le
    _ = _:= (Nat.mul_add _ _ _).symm

/-- The price on the original complement already includes every paid
mark. Only the uncovered labels need a projected root. -/
theorem Ledger.count (h:Ledger c Δ) (lo:2620 ≤ M.overhead.toNat)
    (hi:M.overhead.toNat ≤ 3017) (sub:Δ ⊆ Γ) :
    Δ.card ≤ mainLimit + net:=by
  obtain ⟨P,«X»,«Y»,done,wx,wy,bill⟩:=h
  let v:=max (mass (origins «X») 1) (mass (origins «Y») 1)
  have vx:mass (origins «X») 1 ≤ v:=le_max_left ..
  have vy:mass (origins «Y») 1 ≤ v:=le_max_right ..
  have cap:v ≤ 5132:=max_le wx (wy.trans (by decide))
  have empty:mass (origins ∅) 1 = 0:=by simp [mass,origins]
  have ready:Join04.ReadyAt M c.crt («X» ∪ «Y» ∪ ∅):=by
    rw [union_empty]
    exact done.toReady
  have hits: ∀ x ∈ Δ \ P,∃ q ∈ «X» ∪ «Y» ∪ ∅,Part34.Incident F q x:=by
    rw [union_empty]
    intro x hx
    exact (done.cover x (mem_sdiff.mp hx).1).resolve_left (mem_sdiff.mp hx).2
  have tight:mass (origins «Y») 1 ≤ min v 3563:=le_min vy wy
  have price:=terminal_count (V:=v) (v:=v+min v 3563) F lo hi c.crt
    ((sdiff_subset:Δ \ P ⊆ Δ).trans sub) ready hits vx vy
    (empty.le.trans (Nat.zero_le v))
    (by rw [empty,Nat.add_zero]; exact Nat.add_le_add vx tight)
    (by change 65*v < 2130706433; omega)
    (by
      have bound := min_le_left v 3563
      change 17*(v+min v 3563) < 2130706433
      omega)
  change P.card + credit*v + gradeCredit * mass (origins («X» ∪ «Y»)) 0 ≤ mainLimit at bill
  have rest: (Δ \ P).card ≤ net + credit*v + gradeCredit * mass (origins («X» ∪ «Y»)) 0:=by
    rcases price with ⟨e,grade,used,short⟩ | graph
    · rw [union_empty] at used
      exact (residual cap grade short).trans (Nat.add_le_add_left
        (Nat.mul_le_mul_left gradeCredit used) _)
    · exact (graph.trans (net_price v cap).2).trans (Nat.le_add_right ..)
  have split:=card_sdiff_add_card_inter Δ P
  have paid:=card_le_card (show Δ ∩ P ⊆ P from inter_subset_right)
  calc
    Δ.card = (Δ \ P).card + (Δ ∩ P).card:=split.symm
    _ ≤ net + credit*v + gradeCredit * mass (origins («X» ∪ «Y»)) 0 + P.card:=
      Nat.add_le_add rest paid
    _ = P.card + credit*v + gradeCredit * mass (origins («X» ∪ «Y»)) 0 + net:=by ac_rfl
    _ ≤ mainLimit + net:=Nat.add_le_add bill le_rfl

/-- A reserved cut can leave a third pool. Its supports and those of
the main payment share a single terminal product on the given chart. -/
theorem Ledger.with_rescue (h:Ledger c Δ) (lo:2620 ≤ M.overhead.toNat)
    (hi:M.overhead.toNat ≤ 3017) (sub:Δ ⊆ Γ)
    (r:Closed c (Γ \ Δ)):Γ.card ≤ 272329411943286583:=by
  obtain ⟨P,«X»,«Y»,m,wx,wy,bill⟩:=h
  obtain ⟨Q,«Z»,t,q,z⟩:=r
  have partition:Δ ∪ (Γ \ Δ) = Γ:=by
    ext x
    simp only [mem_union,mem_sdiff]
    refine ⟨fun h => h.elim (fun hx => sub hx) And.left,?_⟩
    intro hx
    by_cases m:x ∈ Δ
    · exact Or.inl m
    exact Or.inr ⟨hx,m⟩
  have done:=m.union t
  rw [partition] at done
  have hits: ∀ x ∈ Γ \ (P ∪ Q),∃ q ∈ «X» ∪ «Y» ∪ «Z»,Part34.Incident F q x:=by
    intro x hx
    exact (done.cover x (mem_sdiff.mp hx).1).resolve_left (mem_sdiff.mp hx).2
  have split:=card_sdiff_add_card_inter Γ (P ∪ Q)
  have bound:= (card_le_card (show Γ ∩ (P ∪ Q) ⊆ P ∪ Q from inter_subset_right)).trans
    (card_union_le P Q)
  have pay:P.card ≤ mainLimit:=
    (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans bill)
  have inside:Γ \ (P ∪ Q) ⊆ Γ:=sdiff_subset
  have count:=terminal_count (V:=5173) (v:=13868) F lo hi c.crt inside
    done.toReady hits (wx.trans (by decide)) (wy.trans (by decide)) z
    (Nat.add_le_add (Nat.add_le_add wx wy) z) (by decide) (by decide)
  have cost: (Γ \ (P ∪ Q)).card ≤ 108334145038430982:=by
    rcases count with ⟨e,grade,_,short⟩ | graph
    · have fee:=short.trans (Nat.mul_le_mul_right (mark 33 5173) grade)
      exact (Nat.le_of_mul_le_mul_left fee (by decide:0 < 33)).trans (by decide)
    · exact graph.trans (by decide)
  calc
    Γ.card = (Γ \ (P ∪ Q)).card + (Γ ∩ (P ∪ Q)).card:=split.symm
    _ ≤ 108334145038430982 + (mainLimit + rescueLimit):=
      Nat.add_le_add cost (bound.trans (Nat.add_le_add pay q))
    _ = _:=by decide

end
end Koala6980.Link08
