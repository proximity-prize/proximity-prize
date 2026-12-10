import ProximityPrize.SubmissionLower.Jet4_Subcase2bSound24k

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 50000

namespace Koala6978.Jet4.Subcase2bTables24k_B0

open Koala6978.Jet4.Subcase2bCertBase Koala6978.Jet4.Subcase2bCertBase24k Koala6978.Jet4.Subcase2bSound24k
open Koala6978.Jet4.Row4Bank24000 (cap24000)

def denom3Diff (M q : ℕ) : ℕ :=
  let d := cap24000 q
  denomSub M (d + 1) + denomSub M (d + 2) + denomSub M (d + 3)

def denom3SumGo (M q0 : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | fuel + 1, acc => denom3SumGo M (q0 + 1) fuel (acc + denom3Diff M q0)

theorem denom3SumGo_eq (M : ℕ) :
    ∀ fuel q0 acc, denom3SumGo M q0 fuel acc = acc + ∑ q ∈ Finset.Ico q0 (q0 + fuel), denom3Diff M q := by
  intro fuel; induction fuel with
  | zero => intro q0 acc; simp [denom3SumGo]
  | succ f ih =>
    intro q0 acc; unfold denom3SumGo
    rw [ih (q0 + 1) (acc + denom3Diff M q0)]
    have hsp : Finset.Ico q0 (q0 + (f + 1)) = insert q0 (Finset.Ico (q0 + 1) (q0 + 1 + f)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsp, Finset.sum_insert (by simp)]; omega

def checkDenom3Segs (M : ℕ) (segs : List (ℕ × ℕ × ℕ)) : Bool :=
  segs.all fun s => decide (s.1 ≤ s.2.1) && (s.2.2 == denom3SumGo M s.1 (s.2.1 - s.1) 0)

def sumSegsGo (segs : List (ℕ × ℕ × ℕ)) (cur hi acc : ℕ) : Option ℕ :=
  if cur == hi then some acc
  else match segs with
    | [] => none
    | (a, b, v) :: rest =>
      if a == cur && b ≤ hi then sumSegsGo rest b hi (acc + v)
      else sumSegsGo rest cur hi acc

theorem sumSegsGo_sound (M : ℕ) :
    ∀ segs cur hi acc out,
      (∀ s ∈ segs, s.1 ≤ s.2.1 ∧ s.2.2 = ∑ q ∈ Finset.Ico s.1 s.2.1, denom3Diff M q) →
      sumSegsGo segs cur hi acc = some out →
      cur ≤ hi ∧ out = acc + ∑ q ∈ Finset.Ico cur hi, denom3Diff M q := by
  intro segs; induction segs with
  | nil =>
    intro cur hi acc out _ h; unfold sumSegsGo at h
    by_cases hch : cur = hi
    · subst hch; simp at h; subst h; simp
    · simp [hch] at h
  | cons s rest ih =>
    intro cur hi acc out hall h; rcases s with ⟨a, b, v⟩; unfold sumSegsGo at h
    by_cases hch : cur = hi
    · subst hch; simp at h; subst h; simp
    · simp only [beq_iff_eq, ite_eq_right hch] at h
      have hhead := hall (a, b, v) (List.mem_cons_self ..); dsimp only at hhead
      have hrest : ∀ x ∈ rest, x.1 ≤ x.2.1 ∧ x.2.2 = ∑ q ∈ Finset.Ico x.1 x.2.1, denom3Diff M q :=
        fun x hx => hall x (List.mem_cons_of_mem _ hx)
      by_cases hab : (a == cur && decide (b ≤ hi)) = true
      · rw [ite_eq_left hab] at h
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hab
        obtain ⟨hbhi, hout⟩ := ih b hi (acc + v) out hrest h
        rcases hab with ⟨rfl, _⟩
        refine ⟨hhead.1.trans hbhi, ?_⟩
        have hsp : Finset.Ico a hi = Finset.Ico a b ∪ Finset.Ico b hi := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_union]; omega
        have hdisj : Disjoint (Finset.Ico a b) (Finset.Ico b hi) := by
          rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Ico] at h1 h2; omega
        rw [hsp, Finset.sum_union hdisj, ← hhead.2, hout]; omega
      · rw [ite_eq_right hab] at h
        exact ih cur hi acc out hrest h

private def d3Segs_0 : List (ℕ × ℕ × ℕ) := [(28800,28945,0), (28945,29909,0), (29909,30617,0), (30617,31582,0), (31582,31839,0), (31839,32032,0), (32032,32161,4006015)]
private def d3Segs_12 : List (ℕ × ℕ × ℕ) := [(28800,28945,0), (28945,29909,0), (29909,30617,0), (30617,31164,145687940), (31164,31582,5442113594), (31582,31839,13969550608), (31839,32032,21257549639), (32032,32161,21658707059)]
private def d3Segs_22 : List (ℕ × ℕ × ℕ) := [(28800,28945,0), (28945,29909,0), (29909,30617,5328036732), (30617,31164,49634792224), (31164,31582,121070766091), (31582,31839,137499261170), (31839,32032,147037032313), (32032,32161,123676192504)]
private def d3Segs_31 : List (ℕ × ℕ × ℕ) := [(28800,28945,0), (28945,29909,7756044205), (29909,30617,100628027188), (30617,31164,276783449791), (31164,31582,433942179453), (31582,31839,405188022249), (31839,32032,391256854095), (32032,32161,309320558094)]
private def d3Segs_40 : List (ℕ × ℕ × ℕ) := [(28800,28945,1343092554), (28945,29909,115206928772), (29909,30617,434921299026), (30617,31164,788308984638), (31164,31582,1020231884230), (31582,31839,864329730194), (31839,32032,790661875477), (32032,32161,604058099705)]
private def d3Segs_48 : List (ℕ × ℕ × ℕ) := [(28800,31164,2667453560374)]
private def d3Segs_56 : List (ℕ × ℕ × ℕ) := [(28800,31582,8819588098574), (31582,31839,2277393328719), (31839,32032,1975698944412), (32032,32161,1458211723616)]
private def d3Segs_1 : List (ℕ × ℕ × ℕ) := [(28800,29909,0), (29909,31164,0), (31164,31582,0), (31582,31839,297074), (31839,32032,95164102), (32032,32161,401671330)]
private def d3Segs_13 : List (ℕ × ℕ × ℕ) := [(29871,29909,0), (29909,30617,0), (30617,31164,182689877), (31164,31582,5946587865), (31582,31839,14800683051), (31839,32032,22258022439)]
private def d3Segs_19 : List (ℕ × ℕ × ℕ) := [(28800,28945,0), (28945,29909,0), (29909,30617,572400923), (30617,31164,17906215008), (31164,31582,61768927810), (31582,31839,80096005484), (31839,32032,91358471467), (32032,32161,79782870535)]
private def d3Segs_27 : List (ℕ × ℕ × ℕ) := [(28800,28945,0), (28945,29909,1353320580), (29909,30617,46951953612), (30617,31164,169091114924), (31164,31839,586634503473), (31839,32032,288810133541), (32032,32161,232302811660)]
private def d3Segs_35 : List (ℕ × ℕ × ℕ) := [(28800,28945,13884544), (28945,29909,36863672937), (29909,30617,224809708116), (30617,31164,483950632873), (31164,31582,680476723745), (31582,31839,601892604139), (31839,32032,564123129797), (32032,32161,437706418820)]
private def d3Segs_45 : List (ℕ × ℕ × ℕ) := [(28800,28945,5762785091), (28945,29909,227457071249), (29909,30617,667669411756), (30617,31164,1096759686518), (31164,31582,1349890064839), (31582,31839,1113190072028), (31839,32032,1002717888484), (32032,32161,758488323519)]
private def d3Segs_54 : List (ℕ × ℕ × ℕ) := [(28800,28945,44140253721), (28945,29909,803311169609), (29909,30617,1593064344876), (30617,31164,2207452704648), (31164,31582,2477400349099), (31582,31839,1940826237638), (31839,32032,1696700984194), (32032,32161,1258644379949)]
private def d3Segs_2 : List (ℕ × ℕ × ℕ) := [(28800,28945,0), (28945,29909,0), (29909,31164,0), (31164,31582,0), (31582,31839,1259439), (31839,32032,139915038), (32032,32161,505668179)]
private def d3Segs_14 : List (ℕ × ℕ × ℕ) := [(28800,28945,0), (28945,29909,0), (29909,30617,0), (30617,31164,641492886), (31164,31582,10201459531), (31582,31839,21247041146), (31839,32032,29791192561), (32032,32161,29114223616)]
private def d3Segs_23 : List (ℕ × ℕ × ℕ) := [(28800,28945,0), (28945,30617,6653002560), (30617,31164,55655341153), (31164,31582,131101389644), (31582,31839,146785076689), (31839,32032,155850281402), (32032,32161,130535830246)]
private def d3Segs_32 : List (ℕ × ℕ × ℕ) := [(28934,32161,2058559575622)]
private def d3Segs_39 : List (ℕ × ℕ × ℕ) := [(28800,30617,535352596568)]
private def d3Segs_43 : List (ℕ × ℕ × ℕ) := [(28800,28945,3120956885), (28945,29909,166942613965), (29909,30617,547554524982), (30617,31164,940168113939), (31164,31582,1183925591321), (31582,31839,988465831600), (31839,32032,896712063818), (32032,32161,681417285719)]
private def d3Segs_53 : List (ℕ × ℕ × ℕ) := [(28800,31582,6917184888460), (31582,31839,1898375278846), (31839,32032,1661404715444), (32032,32161,1233346741629)]
private def d3Segs_3 : List (ℕ × ℕ × ℕ) := [(31209,32161,993438742)]
private def d3Segs_8 : List (ℕ × ℕ × ℕ) := [(31209,32161,8964611296)]
private def d3Segs_9 : List (ℕ × ℕ × ℕ) := [(28800,28945,0), (28945,29909,0), (29909,30617,0), (30617,31164,0), (31164,31582,128018089), (31582,31839,1705363479), (31839,32032,4529926932), (32032,32161,5919753656)]
private def d3Segs_18 : List (ℕ × ℕ × ℕ) := [(28800,28945,0), (28945,29909,0), (29909,30617,468891090), (30617,31164,16546854613), (31164,31582,58789321380), (31582,31839,77047201269), (31839,32032,88323829302), (32032,32161,77354795730)]
private def d3Segs_26 : List (ℕ × ℕ × ℕ) := [(28934,29909,1210681292), (29909,31839,785080412114)]
private def d3Segs_34 : List (ℕ × ℕ × ℕ) := [(28934,28945,581), (28945,29909,21330172361), (29909,30617,167469633510), (30617,31164,392555598661), (31164,31582,573900845001), (31582,31839,517720684422), (31839,32032,490565478156), (32032,32161,383268862181)]
private def d3Segs_42 : List (ℕ × ℕ × ℕ) := [(28800,28945,2335075210), (28945,29909,145914028321), (29909,30617,503172394036), (30617,31164,880996343143), (31164,31582,1120499352909), (31582,31839,940510760049), (31839,32032,855813359847), (32032,32161,651616003686)]
private def d3Segs_51 : List (ℕ × ℕ × ℕ) := [(28800,28945,24655815989), (28945,29909,540545544857), (29909,30617,1199822461036), (30617,31164,1750157606428), (31164,31582,2021224998515), (31582,31839,1609258059274), (31839,32032,1420273918382), (32032,32161,1060173119065)]
private def d3Segs_60 : List (ℕ × ℕ × ℕ) := [(28800,28945,130024305474), (28945,29909,1788750050817), (29909,30617,2905247065396), (30617,31164,3654202225743), (31164,31582,3877991085725), (31582,31839,2941603459129), (31839,32032,2522707629887), (32032,32161,1847801025150)]
def d3Ch_0 : List (ℕ × List (ℕ × ℕ × ℕ)) := [(8314, d3Segs_0), (9524, d3Segs_12), (10519, d3Segs_22), (11326, d3Segs_31), (12092, d3Segs_40), (12634, d3Segs_48), (13400, d3Segs_56)]
private theorem d3_chk_0 : (d3Ch_0.all fun p => checkDenom3Segs p.1 p.2) = true := by decide +kernel
def d3Ch_1 : List (ℕ × List (ℕ × ℕ × ℕ)) := [(8592, d3Segs_1), (9541, d3Segs_13), (10212, d3Segs_19), (11047, d3Segs_27), (11702, d3Segs_35), (12394, d3Segs_45), (13154, d3Segs_54)]
private theorem d3_chk_1 : (d3Ch_1.all fun p => checkDenom3Segs p.1 p.2) = true := by decide +kernel
def d3Ch_2 : List (ℕ × List (ℕ × ℕ × ℕ)) := [(8619, d3Segs_2), (9655, d3Segs_14), (10560, d3Segs_23), (11379, d3Segs_32), (12075, d3Segs_39), (12249, d3Segs_43), (13121, d3Segs_53)]
private theorem d3_chk_2 : (d3Ch_2.all fun p => checkDenom3Segs p.1 p.2) = true := by decide +kernel
def d3Ch_3 : List (ℕ × List (ℕ × ℕ × ℕ)) := [(8667, d3Segs_3), (9013, d3Segs_8), (9080, d3Segs_9), (10192, d3Segs_18), (11033, d3Segs_26), (11553, d3Segs_34), (12190, d3Segs_42), (12882, d3Segs_51), (13822, d3Segs_60)]
private theorem d3_chk_3 : (d3Ch_3.all fun p => checkDenom3Segs p.1 p.2) = true := by decide +kernel
def d3SegsTable_B0 : List (ℕ × List (ℕ × ℕ × ℕ)) := d3Ch_0 ++ d3Ch_1 ++ d3Ch_2 ++ d3Ch_3
theorem d3_taper_B0 : d3SegsTable_B0.all (fun p => checkDenom3Segs p.1 p.2) = true := by
  simp only [d3SegsTable_B0, List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨d3_chk_0, d3_chk_1⟩, d3_chk_2⟩, d3_chk_3⟩

end Koala6978.Jet4.Subcase2bTables24k_B0
