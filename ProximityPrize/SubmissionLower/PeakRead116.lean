import ProximityPrize.SubmissionLower.PeakKernel7114
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
namespace Iris71.Certificate.Corridor.Auction.Peak
open Iris71.Dual Iris71.Certificate.Corridor.Auction
namespace Program

private def bind115 {α : Type} (x : Nat) (f : Nat → α) : α :=
  Nat.casesOn x (f 0) (fun n => f n.succ)

private theorem bind115_eq {α : Type} (x : Nat) (f : Nat → α) : bind115 x f = f x := by
  cases x <;> rfl

private theorem ble_false {x y : Nat} (h : ¬ x ≤ y) : Nat.ble x y = false :=
  Bool.eq_false_iff.mpr fun hh => h (Nat.ble_eq.mp hh)
private theorem blt_false {x y : Nat} (h : ¬ x < y) : Nat.blt x y = false :=
  Bool.eq_false_iff.mpr fun hh => h (Nat.blt_eq.mp hh)
private theorem beq_false {x y : Nat} (h : x ≠ y) : Nat.beq x y = false :=
  Bool.eq_false_iff.mpr fun hh => h (Nat.beq_eq.mp hh)
private theorem dec_and (p q : Prop) [Decidable p] [Decidable q] :
    (decide p && decide q) = decide (p ∧ q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
private theorem dec_or (p q : Prop) [Decidable p] [Decidable q] :
    (decide p || decide q) = decide (p ∨ q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

private def earnFast115 (time size r0 r1 r2 r3 r4 o0 o1 o4 : Nat) (a : Lot) : Nat :=
  let unpaid := Nat.sub a.stop time
  if Nat.blt a.steps 100 then
    if Nat.beq a.steps 0 then
      let r := match a.slot with | 0 => r0 | 1 => r1 | 2 => r2 | 4 => r4 | _ => r3
      Nat.mul (Nat.div (Nat.mul a.weight unpaid) 100000000) r
    else
      let o := match a.slot with | 0 => o0 | 1 => o1 | 4 => o4 | _ => 0
      let n := Nat.sub (Nat.mul o (Nat.mul (Nat.add a.steps 1) unpaid)) 1
      Nat.div (Nat.mul (Nat.mul size a.weight) (minNF a.steps (Nat.div n a.denom))) a.steps
  else
    let o := match a.slot with | 0 => o0 | 1 => o1 | 4 => o4 | _ => 0
    let segment := Nat.mul o unpaid
    let t := Nat.sub a.steps 100
    let amount :=
      if Nat.blt (Nat.mul (Nat.sub 100 t) a.denom) (Nat.mul 100 segment) then a.denom
      else if Nat.blt (Nat.mul t a.denom) (Nat.mul 100 segment) then segment else 0
    Nat.div (Nat.mul (Nat.mul size a.weight) amount) a.denom

private theorem earnFast115_eq (x : Price) (hi z Z : Nat) (a : Lot) :
    earnFast115 x.time (x.size hi) x.g x.h x.direct x.other z x.jet x.front Z a =
      earned (extend (x.quote hi) z Z) a := by
  unfold earnFast115 earned Quote.earned Quote.steps pct extend Price.quote
  simp only [Nat.blt_eq, Nat.beq_eq, minNF_eq]
  rcases a with ⟨slot, stop, steps, weight, denom⟩
  rcases slot with _ | _ | _ | _ | _ | n <;> simp only [] <;> rfl

private def totalFast115 (time size r0 r1 r2 r3 r4 o0 o1 o4 : Nat) : List Lot → Nat
  | [] => 0
  | a :: l =>
    Nat.add (earnFast115 time size r0 r1 r2 r3 r4 o0 o1 o4 a)
      (totalFast115 time size r0 r1 r2 r3 r4 o0 o1 o4 l)

private theorem totalFast115_eq (x : Price) (hi z Z : Nat) (l : List Lot) :
    totalFast115 x.time (x.size hi) x.g x.h x.direct x.other z x.jet x.front Z l =
      (l.map (earned (extend (x.quote hi) z Z))).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [totalFast115, earnFast115_eq, ih, List.map_cons, List.sum_cons]; rfl

private def scoreExt115 (m : Program) (x : Price) (z Z : Nat) : Bool :=
  match x with
  | ⟨tm, q, g, h, dir, oth, jet, fr, fee, f1, f2⟩ =>
    bind115 tm fun tm => bind115 q fun q =>
    bind115 (maxNF (maxNF (portionNF 100000000 fee) (portionNF q (Nat.mul m.sheet.law.hi 500000)))
                   (maxNF (portionNF g f1) (portionNF h f2))) fun sz =>
    bind115 g fun r0 => bind115 h fun r1 => bind115 dir fun r2 => bind115 oth fun r3 =>
    bind115 z fun r4 => bind115 jet fun o0 => bind115 fr fun o1 => bind115 Z fun o4 =>
    Nat.ble 10000000000000000
      (Nat.add (Nat.mul m.sheet.rate.main q)
        (totalFast115 tm sz r0 r1 r2 r3 r4 o0 o1 o4 m.sheet.rate.lots))

private theorem scoreExt115_eq (m : Program) (x : Price) (z Z : Nat) :
    scoreExt115 m x z Z =
      decide (10000000000000000 ≤ score (extend (x.quote m.sheet.law.hi) z Z) m.sheet.rate) := by
  cases x with
  | mk tm q g h dir oth jet fr fee f1 f2 =>
    unfold scoreExt115 score
    simp only [bind115_eq, maxNF_eq]
    have hsz : max (max (portionNF 100000000 fee) (portionNF q (Nat.mul m.sheet.law.hi 500000)))
                   (max (portionNF g f1) (portionNF h f2)) =
               Price.size ⟨tm, q, g, h, dir, oth, jet, fr, fee, f1, f2⟩ m.sheet.law.hi := rfl
    have htot := totalFast115_eq ⟨tm, q, g, h, dir, oth, jet, fr, fee, f1, f2⟩
      m.sheet.law.hi z Z m.sheet.rate.lots
    dsimp only at htot
    rw [hsz, htot, ble_eq_decide]; rfl

private def adj911F (law : Tariff) (k lo u : Nat) : Price → Price
  | ⟨tm, aq, g, _, dir, oth, jet, fr, _, f1, f2⟩ =>
    let fee := if Nat.beq k 9 then 417619641 else 26500000000
    bind115 (maxNF (portionNF 100000000 fee) (portionNF aq (Nat.mul law.hi 500000))) fun sz =>
    bind115 (maxNF dir (Nat.add u (timesNF (Nat.div lo 2) sz))) fun b =>
    ⟨tm, aq, g, if Nat.beq k 9 then 0 else b, b, oth, jet, fr, fee, f1, f2⟩

private theorem adj911F_eq (law : Tariff) (k lo u : Nat) (a : Price) :
    adj911F law k lo u a =
      let fee := if k = 9 then 417619641 else 265 * unit
      let sz := max (portion unit fee) (portion a.q (law.hi * 500000))
      let b := max a.direct (u + times (lo / 2) sz)
      {a with direct := b, h := if k = 9 then 0 else b, fee := fee} := by
  cases a
  unfold adj911F
  simp only [bind115_eq, maxNF_eq, Nat.beq_eq]; rfl

private def price911F (law : Tariff) (w : Span) (k lo d : Nat) : Price :=
  let f := law.tax
  bind115 (lowDegNF d) fun ld =>
  bind115 (overNF (Nat.mul (Nat.add f.low (if Nat.beq k 10 then 419 else 1025))
                   (recipNF (Nat.mul f.L₀ ld))) ld) fun u =>
  bind115 (law.projectF w.rF ld w.C) fun q =>
  adj911F law k lo u (law.directF w k lo u
    (if Nat.beq k 9 then w.C else if Nat.beq k 10 then minNF w.C w.h else if Nat.beq k 11 then w.jF else w.H)
    (if Nat.beq k 9 then 417619641 else 26500000000) q)

private theorem price911F_eq (m : Program) (p : Part) (k v y : Nat)
    (h9 : 9 ≤ k) (h11 : k ≤ 11) :
    price911F m.sheet.law (m.sheet.window p) k p.lo (min p.hi ((m.sheet.window p).cap k)) =
      m.price p k v y := by
  have hk3 : ¬ k ≤ 3 := by omega
  have hk9 : ¬ k < 9 := by omega
  unfold price911F Program.price Sheet.ticket Sheet.top Tariff.curvePrice Tax.lowAt
  simp only [hk3, hk9, h9, h11, and_self, ite_false, ite_true,
    bind115_eq, adj911F_eq, lowDegNF_eq, recipNF_eq, Tariff.projectF_eq, Span.rF_eq,
    Tariff.directF_eq, Span.jF_eq, minNF_eq, Nat.beq_eq]
  all_goals rfl

private def leaf115 (m : Program) (p : Part) (k v y : Nat) : Bool :=
  match m.sheet.window p with
  | ⟨st, tm, G, H, g, h, C, rev⟩ =>
    let w : Span := ⟨st, tm, G, H, g, h, C, rev⟩
    if Nat.ble k 3 then
      scoreExt115 m (m.sheet.law.fixedF k w) 0 0
    else if Nat.blt k 9 then
      match m.sheet.book p.tag with
      | ⟨bl, br, md, bG, bH, bJ, bg, bh, bj, bz, brt, btk, bfe, bfi⟩ =>
        let b : Bounds := ⟨bl, br, md, bG, bH, bJ, bg, bh, bj, bz, brt, btk, bfe, bfi⟩
        if !b.possibleF w then true
        else
          bind115 (m.flags p.tag) fun c =>
          if (c.testBit 3 && m.screened && Nat.ble tm 900001) ||
             (c.testBit 1 && Nat.blt w.jF bJ) ||
             (c.testBit 2 && Nat.blt w.jF bH) then true
          else
            bind115 (Nat.mod v 16) fun vm =>
            bind115 (Nat.div v 16) fun vd =>
            if (Nat.beq vm 0 && Nat.beq vd 0) ||
              (Nat.blt 0 vm && Nat.ble vm 10 &&
                Nat.ble (Nat.mul bfi bfi) (Nat.mul (Nat.mul 4 (m.sheet.law.tax.A 0)) bz) &&
                Nat.ble (Nat.mul vd vd) (Nat.mul (Nat.mul 4 (m.sheet.law.tax.A vm)) bz) &&
                Nat.ble (Nat.mul w.rF btk) m.sheet.law.tax.C) then
              match m.sheet.law.axisPriceF w b vm vd with
              | ⟨ptm, pq, pg, ph, pdir, poth, pjet, pfr, pfee, pf1, pf2⟩ =>
                bind115 pq fun pq =>
                scoreExt115 m ⟨ptm, pq, pg, ph, pdir, poth, pjet, pfr, pfee, pf1, pf2⟩
                  (maxNF bg (overNF (timesNF bG pq) (Nat.mul m.sheet.law.hi 500000))) bG
            else false
    else
      bind115 (minNF p.hi (w.capF k)) fun d =>
      if Nat.blt d p.lo then true
      else if m.sheet.law.rootsF w k p.lo d v y then
        if Nat.ble k 11 then
          let a := price911F m.sheet.law w k p.lo d
          if Nat.beq k 10 then
            match a with
            | ⟨ptm, pq, pg, ph, pdir, poth, _, pfr, pfee, pf1, pf2⟩ =>
              scoreExt115 m ⟨ptm, pq, 0, ph, pdir, poth, 0, pfr, pfee, pf1, pf2⟩ pg p.lo
          else scoreExt115 m a 0 0
        else
          match m.sheet.law.curvePriceF w k p.lo d v y with
          | ⟨ptm, pq, pg, ph, pdir, poth, pjet, pfr, pfee, pf1, pf2⟩ =>
            bind115 pg fun pg =>
            scoreExt115 m ⟨ptm, pq, pg, ph, pdir, poth, pjet, pfr, pfee, pf1, pf2⟩ pg p.lo
      else false

private theorem leaf115_eq (m : Program) (p : Part) (k v y : Nat) :
    m.leaf115 p k v y = m.leaf p k v y := by
  unfold leaf115 leaf vacant Sheet.vacant Sheet.legal bid
  cases hw : m.sheet.window p with
  | mk st tm G H g h C rev =>
    by_cases hk3 : k ≤ 3
    · have hk3b : Nat.ble k 3 = true := Nat.ble_eq.mpr hk3
      have h3k : ¬ (3 < k ∧ k < 9) := by omega
      have h10 : ¬ (k = 10 ∨ 12 ≤ k) := by omega
      have h911 : ¬ (9 ≤ k ∧ k ≤ 11) := by omega
      simp only [hk3b, hk3, h3k, h10, ite_true, ite_false,
        decide_false, Bool.false_and, Bool.false_or, Bool.true_and,
        scoreExt115_eq, Tariff.fixedF_eq, Program.price, Sheet.ticket, h911, hw]
    · have hk3b : Nat.ble k 3 = false := ble_false hk3
      by_cases hk9 : k < 9
      · have hk9b : Nat.blt k 9 = true := Nat.blt_eq.mpr hk9
        have h39 : 3 < k ∧ k < 9 := ⟨by omega, hk9⟩
        have h911 : ¬ (9 ≤ k ∧ k ≤ 11) := by omega
        simp only [hk3b, hk9b, hk3, hk9, h39, Bool.false_eq_true, ite_false, ite_true,
          decide_true, Bool.true_and]
        cases hb : m.sheet.book p.tag with
        | mk bl br md bG bH bJ bg bh bj bz brt btk bfe bfi =>
          simp only [Bounds.possibleF_eq, bind115_eq, Span.jF_eq, ble_eq_decide, blt_eq_decide, hb]
          cases hp : (Bounds.mk bl br md bG bH bJ bg bh bj bz brt btk bfe bfi).possible
              (Span.mk st tm G H g h C rev)
          · simp
          · simp only [Bool.not_true, Bool.false_eq_true, ite_false, Bool.false_or]
            cases hvac2 :
              (((m.flags p.tag).testBit 3 && m.screened && decide (tm ≤ 900001)) ||
               ((m.flags p.tag).testBit 1 && decide (Span.J ⟨st, tm, G, H, g, h, C, rev⟩ < bJ)) ||
               ((m.flags p.tag).testBit 2 && decide (Span.J ⟨st, tm, G, H, g, h, C, rev⟩ < bH)))
            · simp only [Bool.false_eq_true, ite_false, Bool.false_or]
              have hleg : ((Nat.beq (Nat.mod v 16) 0 && Nat.beq (Nat.div v 16) 0) ||
                  (decide (0 < Nat.mod v 16) && decide (Nat.mod v 16 ≤ 10) &&
                    decide (Nat.mul bfi bfi ≤ Nat.mul (Nat.mul 4 (m.sheet.law.tax.A 0)) bz) &&
                    decide (Nat.mul (Nat.div v 16) (Nat.div v 16) ≤
                      Nat.mul (Nat.mul 4 (m.sheet.law.tax.A (Nat.mod v 16))) bz) &&
                    decide (Nat.mul (Span.mk st tm G H g h C rev).rF btk ≤ m.sheet.law.tax.C))) =
                  decide ((v % 16 = 0 ∧ v / 16 = 0) ∨
                    (0 < v % 16 ∧ v % 16 ≤ 10 ∧
                      bfi ^ 2 ≤ 4 * m.sheet.law.tax.A 0 * bz ∧
                      (v / 16) ^ 2 ≤ 4 * m.sheet.law.tax.A (v % 16) * bz ∧
                      (Span.mk st tm G H g h C rev).r * btk ≤ m.sheet.law.tax.C)) := by
                simp only [beq_eq_decide, Span.rF_eq,
                  show ∀ a : Nat, a ^ 2 = a * a from fun a => Nat.pow_two a,
                  dec_and, dec_or, and_assoc]; rfl
              rw [hleg]
              cases hlg : decide ((v % 16 = 0 ∧ v / 16 = 0) ∨
                (0 < v % 16 ∧ v % 16 ≤ 10 ∧
                  bfi ^ 2 ≤ 4 * m.sheet.law.tax.A 0 * bz ∧
                  (v / 16) ^ 2 ≤ 4 * m.sheet.law.tax.A (v % 16) * bz ∧
                  (Span.mk st tm G H g h C rev).r * btk ≤ m.sheet.law.tax.C))
              · simp
              · simp only [ite_true, Bool.true_and]
                have hax : m.sheet.law.axisPriceF ⟨st, tm, G, H, g, h, C, rev⟩
                    ⟨bl, br, md, bG, bH, bJ, bg, bh, bj, bz, brt, btk, bfe, bfi⟩ (Nat.mod v 16) (Nat.div v 16) =
                    m.price p k v y := by
                  rw [Tariff.axisPriceF_eq]
                  unfold Program.price Sheet.ticket
                  simp only [hk3, hk9, h911, ite_false, ite_true, hw, hb]; rfl
                rw [hax]
                cases hp2 : m.price p k v y with
                | mk ptm pq pg ph pdir poth pjet pfr pfee pf1 pf2 =>
                  simp only [bind115_eq, scoreExt115_eq, maxNF_eq]; rfl
            · simp
      · have hk9b : Nat.blt k 9 = false := blt_false hk9
        have h39 : ¬ (3 < k ∧ k < 9) := by omega
        have hge9 : 9 ≤ k := by omega
        simp only [hk3b, hk9b, hk3, hk9, and_false, h39, Bool.false_eq_true, ite_false,
          decide_false, Bool.false_and, Bool.or_false,
          bind115_eq, minNF_eq, Span.capF_eq, blt_eq_decide, Tariff.rootsF_eq, Sheet.top, hw]
        cases hvac : decide (min p.hi ((Span.mk st tm G H g h C rev).cap k) < p.lo)
        · simp only [Bool.false_eq_true, ite_false, Bool.false_or]
          cases hrt : m.sheet.law.roots ⟨st, tm, G, H, g, h, C, rev⟩ k p.lo
              (min p.hi ((Span.mk st tm G H g h C rev).cap k)) v y
          · simp
          · simp only [ite_true, Bool.true_and]
            by_cases hk11 : k ≤ 11
            · have hk11b : Nat.ble k 11 = true := Nat.ble_eq.mpr hk11
              simp only [hk11b, ite_true]
              have hp911 : price911F m.sheet.law ⟨st, tm, G, H, g, h, C, rev⟩ k p.lo
                  (min p.hi ((Span.mk st tm G H g h C rev).cap k)) = m.price p k v y := by
                have := price911F_eq m p k v y hge9 hk11
                rwa [hw] at this
              rw [hp911]
              by_cases hk10 : k = 10
              · subst hk10
                simp only [Nat.beq_refl, ite_true, true_or]
                cases hp2 : m.price p 10 v y with
                | mk ptm pq pg ph pdir poth pjet pfr pfee pf1 pf2 =>
                  simp only [scoreExt115_eq, ordinaryPrice, ite_true]
              · have hk10b : Nat.beq k 10 = false := beq_false hk10
                have hnot : ¬ (k = 10 ∨ 12 ≤ k) := by omega
                simp only [hk10b, hnot, Bool.false_eq_true, ite_false, scoreExt115_eq]
            · have hk11b : Nat.ble k 11 = false := ble_false hk11
              have hge12 : 12 ≤ k := by omega
              have h1012 : k = 10 ∨ 12 ≤ k := Or.inr hge12
              have hne10 : k ≠ 10 := by omega
              have hnot911 : ¬ (9 ≤ k ∧ k ≤ 11) := by omega
              simp only [hk11b, h1012, Bool.false_eq_true, ite_false, ite_true]
              have hcp : m.sheet.law.curvePriceF ⟨st, tm, G, H, g, h, C, rev⟩ k p.lo
                  (min p.hi ((Span.mk st tm G H g h C rev).cap k)) v y = m.price p k v y := by
                rw [Tariff.curvePriceF_eq]
                unfold Program.price Sheet.ticket Sheet.top
                simp only [hk3, hk9, hnot911, ite_false, hw]
              rw [hcp]
              cases hp2 : m.price p k v y with
              | mk ptm pq pg ph pdir poth pjet pfr pfee pf1 pf2 =>
                simp only [bind115_eq, scoreExt115_eq, ordinaryPrice, hne10, ite_false]
        · simp

def run115 (m : Program) (s : Script) : Nat → Part → Nat → Bool
  | 0, _, _ => false
  | n+1, p, i =>
    bind115 i fun i => bind115 (s.op i) fun c =>
    let t := Nat.mod c 4
    if Nat.beq t 0 then m.leaf115 p s.kind (Nat.div c 4) (s.root i)
    else if Nat.beq t 1 then
      bind115 (Nat.div (Nat.add p.i p.j) 2) fun a =>
      m.run115 s n {p with j := a} (Nat.add i 1) &&
      m.run115 s n {p with i := a} (Nat.add i (Nat.div c 4))
    else if Nat.blt s.kind 9 then
      if Nat.ble s.kind 3 then false
      else
        match m.sheet.book p.tag with
        | ⟨bl, br, _, _, _, _, _, _, _, _, _, _, _, _⟩ =>
          bind115 bl fun bl =>
          if Nat.beq bl 0 then false
          else
            m.run115 s n {p with tag := bl} (Nat.add i 1) &&
            bind115 br fun br =>
            m.run115 s n {p with tag := br} (Nat.add i (Nat.div c 4))
    else
      bind115 (minNF p.hi ((m.sheet.window p).capF s.kind)) fun h =>
      bind115 (Nat.div (Nat.add p.lo h) 2) fun a =>
      m.run115 s n {p with hi := a} (Nat.add i 1) &&
      m.run115 s n {p with lo := a, hi := h} (Nat.add i (Nat.div c 4))

theorem run115_eq (m : Program) (s : Script) (n : Nat) (p : Part) (i : Nat) :
    m.run115 s n p i = m.run s n p i := by
  induction n generalizing p i with
  | zero => rfl
  | succ n ih =>
    unfold run115 run
    simp only [bind115_eq]
    by_cases ht0 : s.op i % 4 = 0
    · have ht0b : Nat.beq (Nat.mod (s.op i) 4) 0 = true := Nat.beq_eq.mpr ht0
      simp only [ht0b, ht0, ite_true, leaf115_eq]; rfl
    · have ht0b : Nat.beq (Nat.mod (s.op i) 4) 0 = false := beq_false ht0
      simp only [ht0b, ht0, Bool.false_eq_true, ite_false]
      by_cases ht1 : s.op i % 4 = 1
      · have ht1b : Nat.beq (Nat.mod (s.op i) 4) 1 = true := Nat.beq_eq.mpr ht1
        simp only [ht1b, ht1, ite_true, Sheet.child, bind115_eq, ih, true_or, decide_true, Bool.true_and]; rfl
      · have ht1b : Nat.beq (Nat.mod (s.op i) 4) 1 = false := beq_false ht1
        simp only [ht1b, ht1, Bool.false_eq_true, ite_false]
        by_cases hk9 : s.kind < 9
        · have hk9b : Nat.blt s.kind 9 = true := Nat.blt_eq.mpr hk9
          have hnk9 : ¬ 9 ≤ s.kind := by omega
          simp only [hk9b, ite_true, hnk9, false_or]
          by_cases hk3 : s.kind ≤ 3
          · have hk3b : Nat.ble s.kind 3 = true := Nat.ble_eq.mpr hk3
            have hnk3 : ¬ 3 < s.kind := by omega
            simp only [hk3b, ite_true, hnk3, false_and, decide_false, Bool.false_and]
          · have hk3b : Nat.ble s.kind 3 = false := ble_false hk3
            have hk3' : 3 < s.kind := by omega
            simp only [hk3b, Bool.false_eq_true, ite_false, hk3', true_and]
            cases hb : m.sheet.book p.tag with
            | mk bl br _ _ _ _ _ _ _ _ _ _ _ _ =>
              simp only [bind115_eq]
              by_cases hbl : bl = 0
              · subst hbl; simp [Nat.beq_refl, hb]
              · have hblb : Nat.beq bl 0 = false := beq_false hbl
                have hbl' : decide (bl ≠ 0) = true := decide_eq_true hbl
                simp only [hblb, Bool.false_eq_true, ite_false, hbl', ite_true,
                  Bool.true_and, ih, Sheet.child, ht1, hk9, hb]; rfl
        · have hk9b : Nat.blt s.kind 9 = false := blt_false hk9
          have hk9' : 9 ≤ s.kind := by omega
          simp only [hk9b, Bool.false_eq_true, ite_false, bind115_eq, minNF_eq, Span.capF_eq,
            hk9', true_or, decide_true, Bool.true_and, ih, Sheet.child, ht1, hk9, Sheet.top]; rfl

def fits115 (m : Program) (s : Script) : Bool :=
  let p := m.sheet.beginAt s
  bind115 p.i fun a => bind115 p.j fun b =>
  bind115 p.lo fun l => bind115 p.hi fun h => bind115 p.tag fun g =>
  m.run115 s 30 ⟨a, b, l, h, g⟩ 0

theorem via115 {m : Program} {s : Script} (h : m.fits115 s = true) : m.fits s = true := by
  unfold fits115 at h
  simp only [bind115_eq] at h
  rw [run115_eq] at h
  exact h

end Program
end Iris71.Certificate.Corridor.Auction.Peak
