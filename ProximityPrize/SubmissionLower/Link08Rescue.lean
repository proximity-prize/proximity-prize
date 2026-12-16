import ProximityPrize.SubmissionLower.Link08Rows
import ProximityPrize.SubmissionLower.Link08Price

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

variable {u:P1.Words} {del:Finset I} {M:P1.ModelAt 34085 u del}
  {Γ Δ:Finset K} {F:P1.FamilyAt 179565 M Γ} {c:Chart F}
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
theorem quad_low (ctx:Context c Δ G) (g:Band G 2 39 55):Closed c Δ:=
  two_rows ctx g q39 t39 181007088 2110165 100000000 3974671 (by decide +kernel)

theorem quad_high (ctx:Context c Δ G) (g:Band G 2 56 78):Closed c Δ:=
  two_rows ctx g q56 t56 100000000 3974671 100000000 3974671 (by decide +kernel)

theorem cubic_low (ctx:Context c Δ G) (g:Band G 3 28 30):Closed c Δ:=
  two_rows ctx g q30 t30 175428300 2177778 130026017 3003746 (by decide +kernel)

theorem cubic_mid (ctx:Context c Δ G) (g:Band G 3 31 46):Closed c Δ:=
  two_rows ctx g q31 t31 174264732 2191880 114675315 3433010 (by decide +kernel)

theorem cubic_high (ctx:Context c Δ G) (g:Band G 3 47 70):Closed c Δ:=
  two_rows ctx g q47 t47 100000000 3974671 100000000 3974671 (by decide +kernel)

theorem quartic (ctx:Context c Δ G) (g:Band G 4 23 60):Closed c Δ:=
  two_rows ctx g q23 t23 149087345 2595123 100000000 3974671 (by decide +kernel)

theorem quintic (ctx:Context c Δ G) (g:Band G 5 19 56):Closed c Δ:=
  two_rows ctx g q20 t20 100000000 3974671 100000000 3974671 (by decide +kernel)

theorem sextic (ctx:Context c Δ G) (g:Band G 6 17 56):Closed c Δ:=
  two_rows ctx g q17 t17 100000000 3974671 100000000 3974671 (by decide +kernel)

theorem septic (ctx:Context c Δ G) (g:Band G 7 15 56):Closed c Δ:=
  two_rows ctx g q15 t15 100000000 3974671 100000000 3974671 (by decide +kernel)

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
  | 2 => 38
  | 3 => 27
  | 4 => 22
  | 5 => 18
  | 6 => 16
  | 7 => 14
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
  · change ¬ seedDegree G ≤ 38 at cheap
    by_cases half:seedDegree G ≤ 55
    · exact quad_low ctx (row e (by decide) (by omega) half)
    exact quad_high ctx (row e (by decide) (by omega) upper)
  · change ¬ seedDegree G ≤ 27 at cheap
    by_cases half:seedDegree G ≤ 30
    · exact cubic_low ctx (row e (by decide) (by omega) half)
    by_cases nxt:seedDegree G ≤ 46
    · exact cubic_mid ctx (row e (by decide) (by omega) nxt)
    exact cubic_high ctx (row e (by decide) (by omega) upper)
  · exact quartic ctx (row e (by decide) (Nat.lt_of_not_ge cheap) upper)
  · exact quintic ctx (row e (by decide) (Nat.lt_of_not_ge cheap) upper)
  · exact sextic ctx (row e (by decide) (Nat.lt_of_not_ge cheap) upper)
  · exact septic ctx (row e (by decide) (Nat.lt_of_not_ge cheap) upper)

def directLimit (d:ℕ):ℕ:=
  if d = 133513 then 58195000000000000 else 58195000000000000

def Endpoint (d:ℕ):Prop:=d = 133513 ∨ d = 134005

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
