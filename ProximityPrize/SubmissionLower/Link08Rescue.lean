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

abbrev rescueLimit:ℕ:=46002922436038166
abbrev rescueWidth:ℕ:=4759

variable {u:P1.Words} {del:Finset I} {M:P1.ModelAt 34183 u del}
  {Γ Δ:Finset K} {F:P1.FamilyAt 179516 M Γ} {c:Chart F}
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

theorem close0 (ctx:Context c Δ G) (g:Band G 2 41 55):Closed c Δ:=
  two_rows ctx g q0 t0 170143155 2245641 100000000 3978871 (by decide +kernel)

theorem close1 (ctx:Context c Δ G) (g:Band G 2 56 78):Closed c Δ:=
  two_rows ctx g q1 t1 100000000 3978871 100000000 3978871 (by decide +kernel)

theorem close2 (ctx:Context c Δ G) (g:Band G 3 31 33):Closed c Δ:=
  two_rows ctx g q2 t2 133594765 2928197 161823050 2384821 (by decide +kernel)

theorem close3 (ctx:Context c Δ G) (g:Band G 3 34 46):Closed c Δ:=
  two_rows ctx g q3 t3 143566116 2708239 100000000 3978871 (by decide +kernel)

theorem close4 (ctx:Context c Δ G) (g:Band G 3 47 70):Closed c Δ:=
  two_rows ctx g q4 t4 100000000 3978871 100000000 3978871 (by decide +kernel)

theorem close5 (ctx:Context c Δ G) (g:Band G 4 24 40):Closed c Δ:=
  two_rows ctx g q5 t5 140713880 2771156 116750811 3374876 (by decide +kernel)

theorem close6 (ctx:Context c Δ G) (g:Band G 4 41 60):Closed c Δ:=
  two_rows ctx g q6 t6 100000000 3978871 100000000 3978871 (by decide +kernel)

theorem close7 (ctx:Context c Δ G) (g:Band G 5 20 48):Closed c Δ:=
  two_rows ctx g q7 t7 100000000 3978871 100000000 3978871 (by decide +kernel)

theorem close8 (ctx:Context c Δ G) (g:Band G 6 17 30):Closed c Δ:=
  two_rows ctx g q8 t8 100000000 3978871 100000000 3978871 (by decide +kernel)

def upperWidth:ℕ → ℕ
  | 1 => 109
  | 2 => 78
  | 3 => 70
  | 4 => 60
  | 5 => 48
  | 6 => 30
  | 7 => 9
  | _ => 0

def singleWidth:ℕ → ℕ
  | 2 => 40
  | 3 => 30
  | 4 => 23
  | 5 => 19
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
    1 ≤ singleWidth n ∧ singleWidth n ≤ 55:=by
  interval_cases n <;> decide

theorem eligible_early (h:Join04.Except Join04.mhMax G):Eligible G:=by
  rcases h with unit | ⟨pr,sl,lo,hi,_,seeds⟩
  · exact Or.inl unit
  exact Or.inr ⟨pr,sl,lo,hi,seeds.trans (early_width lo hi)⟩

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
  · have size:= widths low hi
    exact Or.inl (Or.inr (Or.inr ⟨jetDegree G,pr,sl,rfl,cheap,low,hi,size.1,size.2⟩))
  right
  have row {n l t:ℕ} (eq:jetDegree G = n) (pos:1 ≤ l)
      (min:l ≤ seedDegree G) (max:seedDegree G ≤ t):Band G n l t:=
    ⟨pr,sl,eq,by omega,pos,min,max⟩
  generalize e:jetDegree G = n at low hi upper cheap
  interval_cases n
  · change ¬ seedDegree G ≤ 40 at cheap
    change seedDegree G ≤ 78 at upper
    by_cases b0:seedDegree G ≤ 55
    · exact close0 ctx (row e (by decide) (by omega) b0)
    exact close1 ctx (row e (by decide) (by omega) (by omega))
  · change ¬ seedDegree G ≤ 30 at cheap
    change seedDegree G ≤ 70 at upper
    by_cases b2:seedDegree G ≤ 33
    · exact close2 ctx (row e (by decide) (by omega) b2)
    by_cases b3:seedDegree G ≤ 46
    · exact close3 ctx (row e (by decide) (by omega) b3)
    exact close4 ctx (row e (by decide) (by omega) (by omega))
  · change ¬ seedDegree G ≤ 23 at cheap
    change seedDegree G ≤ 60 at upper
    by_cases b5:seedDegree G ≤ 40
    · exact close5 ctx (row e (by decide) (by omega) b5)
    exact close6 ctx (row e (by decide) (by omega) (by omega))
  · change ¬ seedDegree G ≤ 19 at cheap
    change seedDegree G ≤ 48 at upper
    exact close7 ctx (row e (by decide) (by omega) (by omega))
  · change ¬ seedDegree G ≤ 16 at cheap
    change seedDegree G ≤ 30 at upper
    exact close8 ctx (row e (by decide) (by omega) (by omega))
  · change ¬ seedDegree G ≤ 14 at cheap
    change seedDegree G ≤ 9 at upper
    omega

def directLimit (d:ℕ):ℕ:=
  if d = 133513 then 69642670374182228 else 69642670374182228

def Endpoint (d:ℕ):Prop:=d = 133513 ∨ d = 134110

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
