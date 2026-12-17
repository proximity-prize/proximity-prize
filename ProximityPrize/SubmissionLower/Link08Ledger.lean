import ProximityPrize.SubmissionLower.Link08Rows
import ProximityPrize.SubmissionLower.Link08Price

section MergedLink08Rescue

/-!
Use only the two actual cuts of each new schedule. In particular the
last cap is the coordinatewise minimum of the first cap and the divided
intersection bound. Its credit is recomputed, never assumed.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6500000
set_option maxSynthPendingDepth 20
set_option backward.isDefEq.respectTransparency false

namespace Koala6980.Link08
noncomputable section
open Finset
open scoped Classical
open K1 (I K p)
open K1_14 (Jet jetAt)
open K1_14_1 (evaluated)
open K1_14_2_2 (mass)
open K1_14_2_2_4 (pairCap)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open K1_14_3 (Surface)
open P1_7 (Bank)
open Part29 (Chart word)
open Part32 (Box Paid middle origins carry extra price)
open Join04 (Band Context Avoid Book startBook graphShape sum4 CutCheck cut_checked)

abbrev rescueLimit:ℕ:=48600000000000000
abbrev rescueWidth:ℕ:=5173

variable {u:P1.Words} {del:Finset I} {M:P1.ModelAt 34221 u del}
  {Γ Δ:Finset K} {F:P1.FamilyAt 179497 M Γ} {c:Chart F}
  {G:Jet} {a x y r:ℕ}

def Closed (c:Chart F) (Δ:Finset K):Prop:=
  ∃ (P:Finset K) (S:Finset Surface),
    Paid F (evaluated c.crt (word M)) middle Δ P S ∧
    P.card ≤ rescueLimit ∧ mass (origins S) 1 ≤ rescueWidth

/-- Exact cap, rates and expenditure after the reserved cut. -/
def nextBook (a y:ℕ) (b t:Bank) (r α β:ℕ):Book:=
  let prior:=startBook (graphShape a y) b.shape
  let cut:=price t.shape α β
  ⟨fun k => min (prior.cap k) (pairCap (graphShape a y) t.shape k / (r+1)),
    carry prior.old cut,prior.bill + sum4 (extra prior.old cut) prior.cap⟩

abbrev Valid (a y:ℕ) (b t:Bank) (r α β α' β' :ℕ):Prop:=
  let prior:=startBook (graphShape a y) b.shape
  let next:=nextBook a y b t r α β
  (∀ k,prior.cap k ≤ 15000000) ∧
  CutCheck t.shape prior.cap α β ∧
  CutCheck middle.env next.cap α' β' ∧
  next.bill + sum4 (extra next.old (price middle.env α' β')) next.cap ≤ rescueLimit ∧
  next.cap 1 ≤ rescueWidth

theorem two_rows (ctx:Context c Δ G) (g:Band G a x y)
    {b t:Bank} (first:Avoid a x b 0) (second:Avoid a x t r)
    (α β α' β' :ℕ) (check:Valid a y b t r α β α' β'):Closed c Δ:=by
  obtain ⟨small,rate,finalRate,budget,width⟩:=check
  have st:=ctx.start g first small
  let book:=nextBook a y b t r α β
  have after:=ctx.shrink g st second book α β rate
    ⟨fun _ => le_rfl,le_rfl⟩ (fun _ => le_rfl)
  obtain ⟨A,h,_⟩:=after
  obtain ⟨P,S,done,_,fit,bill⟩:=
    h.parents c ctx.hi ctx.sub (cut_checked h.fit finalRate) budget
  exact ⟨P,S,done,bill,(fit 1).trans width⟩

/-- Split the quadratic and cubic cases before charging the first
intersection. This prevents paying the broadest width at the smallest
forced-power exclusion. -/
theorem quad_low (ctx:Context c Δ G) (g:Band G 2 37 55):Closed c Δ:=
  two_rows ctx g q39 t39 181007088 2114052 100000000 3981993 (by decide +kernel)

theorem quad_high (ctx:Context c Δ G) (g:Band G 2 56 78):Closed c Δ:=
  two_rows ctx g q56 t56 100000000 3981993 100000000 3981993 (by decide +kernel)

theorem cubic_low (ctx:Context c Δ G) (g:Band G 3 27 29):Closed c Δ:=
  two_rows ctx g q30 t30 169591138 2256644 134260665 2915794 (by decide +kernel)

theorem cubic_mid (ctx:Context c Δ G) (g:Band G 3 30 46):Closed c Δ:=
  two_rows ctx g q31 t31 174264732 2195917 114675315 3439333 (by decide +kernel)

theorem cubic_high (ctx:Context c Δ G) (g:Band G 3 47 70):Closed c Δ:=
  two_rows ctx g q47 t47 100000000 3981993 100000000 3981993 (by decide +kernel)

theorem quartic (ctx:Context c Δ G) (g:Band G 4 22 60):Closed c Δ:=
  two_rows ctx g q23 t23 149087345 2599903 100000000 3981993 (by decide +kernel)

theorem quintic (ctx:Context c Δ G) (g:Band G 5 18 56):Closed c Δ:=
  two_rows ctx g q20 t20 100000000 3981993 100000000 3981993 (by decide +kernel)

theorem sextic (ctx:Context c Δ G) (g:Band G 6 16 56):Closed c Δ:=
  two_rows ctx g q17 t17 100000000 3981993 100000000 3981993 (by decide +kernel)

theorem septic (ctx:Context c Δ G) (g:Band G 7 14 56):Closed c Δ:=
  two_rows ctx g q15 t15 100000000 3981993 100000000 3981993 (by decide +kernel)

def upperWidth:ℕ → ℕ
  | 1 => 109
  | 2 => 78
  | 3 => 70
  | 4 => 60
  | 5 => 56
  | 6 => 56
  | 7 => 56
  | _ => 0

def singleWidth:ℕ → ℕ
  | 2 => 36
  | 3 => 26
  | 4 => 21
  | 5 => 17
  | 6 => 15
  | 7 => 13
  | _ => 0

def Eligible (G:Jet):Prop:=
  G = 1 ∨ Prime G ∧ G.natDegree = 1 ∧ 1 ≤ jetDegree G ∧ jetDegree G ≤ 7 ∧
    seedDegree G ≤ upperWidth (jetDegree G)

private theorem early_width {n:ℕ} (lo:1 ≤ n) (hi:n ≤ 7) :
    Join04.mhMax n ≤ upperWidth n:=by
  interval_cases n <;> decide

private theorem widths {n:ℕ} (lo:2 ≤ n) (hi:n ≤ 7) :
    56 ≤ upperWidth n ∧ 1 ≤ singleWidth n ∧ singleWidth n ≤ 55:=by
  interval_cases n <;> decide

theorem eligible_early (h:Join04.Except Join04.mhMax G):Eligible G:=by
  rcases h with unit | ⟨pr,sl,lo,hi,_,seeds⟩
  · exact Or.inl unit
  exact Or.inr ⟨pr,sl,lo,hi,seeds.trans (early_width lo hi)⟩

theorem eligible_band (pr:Prime G) (sl:G.natDegree = 1)
    (lo:2 ≤ jetDegree G) (hi:jetDegree G ≤ 7) (seeds:seedDegree G ≤ 56) :
    Eligible G:=
  Or.inr ⟨pr,sl,by omega,hi,seeds.trans (widths lo hi).1⟩

def Light (G:Jet):Prop:=
  G = 1 ∨ (Prime G ∧ G.natDegree = 1 ∧ jetDegree G = 1 ∧ seedDegree G ≤ 109) ∨
    ∃ a,Graph G a (singleWidth a)

theorem resolve (ctx:Context c Δ G) (kind:Eligible G):Light G ∨ Closed c Δ:=by
  rcases kind with unit | ⟨pr,sl,lo,hi,upper⟩
  · exact Or.inl (Or.inl unit)
  by_cases one:jetDegree G = 1
  · rw [one] at upper
    exact Or.inl (Or.inr (Or.inl ⟨pr,sl,one,upper⟩))
  have low:2 ≤ jetDegree G:=by omega
  by_cases cheap:seedDegree G ≤ singleWidth (jetDegree G)
  · have size:= (widths low hi).2
    exact Or.inl (Or.inr (Or.inr ⟨jetDegree G,pr,sl,rfl,cheap,low,hi,size.1,size.2⟩))
  right
  have row {n l t:ℕ} (eq:jetDegree G = n) (pos:1 ≤ l)
      (min:l ≤ seedDegree G) (max:seedDegree G ≤ t):Band G n l t:=
    ⟨pr,sl,eq,by omega,pos,min,max⟩
  generalize e:jetDegree G = n at low hi upper cheap
  interval_cases n
  · change ¬ seedDegree G ≤ 36 at cheap
    by_cases half:seedDegree G ≤ 55
    · exact quad_low ctx (row e (by decide) (by omega) half)
    exact quad_high ctx (row e (by decide) (by omega) upper)
  · change ¬ seedDegree G ≤ 26 at cheap
    by_cases half:seedDegree G ≤ 29
    · exact cubic_low ctx (row e (by decide) (by omega) half)
    by_cases nxt:seedDegree G ≤ 46
    · exact cubic_mid ctx (row e (by decide) (by omega) nxt)
    exact cubic_high ctx (row e (by decide) (by omega) upper)
  · exact quartic ctx (row e (by decide) (Nat.lt_of_not_ge cheap) upper)
  · exact quintic ctx (row e (by decide) (Nat.lt_of_not_ge cheap) upper)
  · exact sextic ctx (row e (by decide) (Nat.lt_of_not_ge cheap) upper)
  · exact septic ctx (row e (by decide) (Nat.lt_of_not_ge cheap) upper)

def directLimit (d:ℕ):ℕ:=
  if d = 133513 then 57210000000000000 else 57210000000000000

def Endpoint (d:ℕ):Prop:=d = 133513 ∨ d = 134201

theorem light_fee {d:ℕ} (e:Endpoint d) (lo:2 ≤ a) (hi:a ≤ 7) :
    fee d a (singleWidth a) ≤ directLimit d:=by
  rcases e with rfl | rfl <;> interval_cases a <;> decide

theorem Light.count {d:ℕ} (h:Light G) (ctx:Context c Δ G)
    (e:Endpoint d) (deg:FitsDegree M d):Δ.card ≤ directLimit d:=by
  rcases h with unit | ⟨pr,sl,a1,s⟩ | ⟨a,g⟩
  · have empty:Δ = ∅ :=by
      apply eq_empty_iff_forall_notMem.mpr
      intro z m
      have zero:=ctx.zero z m
      simp [unit,jetAt] at zero
    rw [empty,card_empty]
    exact Nat.zero_le _
  · have price:=Join04.affine_graph F ctx.sub ctx.hi (by decide:109 < p)
      pr sl a1 s ctx.zero
    exact price.trans (by rcases e with rfl | rfl <;> decide)
  exact (direct (F:=F) g deg ctx.lo ctx.hi ctx.sub ctx.zero).trans (light_fee e g.low g.high)

end
end Koala6980.Link08

end MergedLink08Rescue

section MergedLink08Ledger

/-!
On the complement of the first exceptional divisor we keep the price of
the surviving parents. The second projection bound can then use twice
the surviving width, even when the two groups share parents.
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

variable {u:P1.Words} {del:Finset I} {M:P1.ModelAt 34221 u del}
  {Γ Δ:Finset K} {F:P1.FamilyAt 179497 M Γ} {c:Chart F}

abbrev gradeCredit:ℕ:=35020253267200
abbrev credit:ℕ:=1227716964360
abbrev mainLimit:ℕ:=118860000000000000
abbrev net:ℕ:=98405000000000000
def ceiling (d:ℕ):ℕ:=mainLimit + net + directLimit d

/-- Charge the maximum subgroup width once, and the grade of the union once.
Both charges come from the same payment on the surviving origins. -/
def Ledger (c:Chart F) (Δ:Finset K):Prop:=
  ∃ (P:Finset K) («X» «Y» :Finset Surface),
    Paid F (evaluated c.crt (word M)) middle Δ P («X» ∪ «Y») ∧
    mass (origins «X») 1 ≤ 5079 ∧ mass (origins «Y») 1 ≤ 3563 ∧
    P.card + credit * max (mass (origins «X») 1) (mass (origins «Y») 1) +
      gradeCredit * mass (origins («X» ∪ «Y»)) 0 ≤ mainLimit

private theorem regular:CutCheck middle.env regCap 126299239 3108761:=by
  decide +kernel

/-- Apply the final test once on the union. The resulting origins are
the actual keep set, so the unspent price controls both subgroup widths. -/
theorem ledger (c:Chart F) (hi:M.overhead.toNat ≤ 3130)
    {s:Selection F} {A:Pool} (start:Chain s initial A) :
    Ledger c (off F s.early):=by
  obtain ⟨B,ch,last⟩:=Join04.through_eight start hi
  obtain ⟨U,V,a,lo,top,x,y,h⟩:=ch.late_split hi last
  obtain ⟨width,α,β,check,budget⟩:=Join04.joint_check lo top
  let fee:Part32.Box:=fun k => max (regFee k) (price middle.env α β k)
  have charged:Part32.Priced middle middle.env (U ∪ V) fee:=
    (cut_checked x regular).union (cut_checked y check)
  have height:131071 + M.overhead.toNat ≤ middle.deg:=by
    change 131071 + M.overhead.toNat ≤ 134201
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
theorem net_price (v:ℕ) (cap:v ≤ 5079) :
    mark 33 v ≤ net + credit*v + gradeCredit*33 ∧ graphFee (2*v) ≤ net + credit*v:=by
  change 9698*(2130706434*v) + 1056 ≤ 98405000000000000 + 1227716964360*v + 35020253267200*33 ∧
    max (12844867998383986 + (698*(2130706434*(2*v)) + 72))
      (98100000000000000 + (302*(2130706434*(2*v)) + 30)) ≤
    98405000000000000 + 1227716964360*v
  constructor
  · omega
  · apply max_le <;> omega

theorem residual {n e v:ℕ} (cap:v ≤ 5079) (grade:e ≤ 33)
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
theorem Ledger.count (h:Ledger c Δ) (lo:2704 ≤ M.overhead.toNat)
    (hi:M.overhead.toNat ≤ 3130) (sub:Δ ⊆ Γ) :
    Δ.card ≤ mainLimit + net:=by
  obtain ⟨P,«X»,«Y»,done,wx,wy,bill⟩:=h
  let v:=max (mass (origins «X») 1) (mass (origins «Y») 1)
  have vx:mass (origins «X») 1 ≤ v:=le_max_left ..
  have vy:mass (origins «Y») 1 ≤ v:=le_max_right ..
  have cap:v ≤ 5079:=max_le wx (wy.trans (by decide))
  have empty:mass (origins ∅) 1 = 0:=by simp [mass,origins]
  have ready:Join04.ReadyAt M c.crt («X» ∪ «Y» ∪ ∅):=by
    rw [union_empty]
    exact done.toReady
  have hits: ∀ x ∈ Δ \ P,∃ q ∈ «X» ∪ «Y» ∪ ∅,Part34.Incident F q x:=by
    rw [union_empty]
    intro x hx
    exact (done.cover x (mem_sdiff.mp hx).1).resolve_left (mem_sdiff.mp hx).2
  have price:=terminal_count (V:=v) (v:=2*v) F lo hi c.crt
    ((sdiff_subset:Δ \ P ⊆ Δ).trans sub) ready hits vx vy
    (empty.le.trans (Nat.zero_le v))
    (by rw [empty,Nat.add_zero,Nat.two_mul]; exact Nat.add_le_add vx vy)
    (by change 65*v < 2130706433; omega)
    (by change 17*(2*v) < 2130706433; omega)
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
theorem Ledger.with_rescue (h:Ledger c Δ) (lo:2704 ≤ M.overhead.toNat)
    (hi:M.overhead.toNat ≤ 3130) (sub:Δ ⊆ Γ)
    (r:Closed c (Γ \ Δ)):Γ.card ≤ 274450000000000000:=by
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
  have count:=terminal_count (V:=5173) (v:=13815) F lo hi c.crt inside
    done.toReady hits (wx.trans (by decide)) (wy.trans (by decide)) z
    (Nat.add_le_add (Nat.add_le_add wx wy) z) (by decide) (by decide)
  have cost: (Γ \ (P ∪ Q)).card ≤ 106990000000000000:=by
    rcases count with ⟨e,grade,_,short⟩ | graph
    · have fee:=short.trans (Nat.mul_le_mul_right (mark 33 5173) grade)
      exact (Nat.le_of_mul_le_mul_left fee (by decide:0 < 33)).trans (by decide)
    · exact graph.trans (by decide)
  calc
    Γ.card = (Γ \ (P ∪ Q)).card + (Γ ∩ (P ∪ Q)).card:=split.symm
    _ ≤ 106990000000000000 + (mainLimit + rescueLimit):=
      Nat.add_le_add cost (bound.trans (Nat.add_le_add pay q))
    _ = _:=by decide

end
end Koala6980.Link08

end MergedLink08Ledger
