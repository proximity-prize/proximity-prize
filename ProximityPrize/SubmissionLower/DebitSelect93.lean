/- Adapted for Koala6993 (A = 179506, window 2412..2669) from the 69.92
   middle-window proof (Codex GPT-6 math lane) and gunjoh001's Apache-2.0
   sources (8991a39f, d4cc60c3, e02d44a6, c11d6c77). -/
import ProximityPrize.SubmissionLower.DebitRows93
import ProximityPrize.SubmissionLower.DebitPrice93

/- Select the affordable band by projected grade. This uses the same
   Leaf86 selection theorem as Tail92, from gunjoh001 8991a39f (Apache-2.0).
   Codex GPT-6 private middle-window proof. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option Elab.async false
namespace Research6966.Leaf93
noncomputable section
open K1_14 (Equation L)
open K1_14_3 (Parent ProjectedProduct SeedField Surface)
open K1_14_1 (PoleData CRTLift)
open PadeNativeQuotient (Native axis)
open scoped Classical
theorem boundAt {h a t y q r:ℕ} (lo:2412≤h) (hi:h≤2669)
    {D:PoleData h} (Crt:CRTLift D) (word:K1.I→L)
    {parents:Finset Surface} (live:parents.Nonempty) (geo:∀ q∈parents,Parent q)
    (pass:∀ q∈parents,TerminalBanks.Pass Crt word 179506 Research6966.AxisNarrow93.envelope q)
    {f:Equation} (pr:ProjectedProduct parents f) (deg:q≤f.natDegree) (left:55≤q) (room:r+Research6966.Five93.limit 55 a≤q+a) (deep:2*a-1<r)
    {G:Pade.Row SeedField} (gp:G.primitive) (ga:G.graphDegree=a) (cap:a≤6)
    (ctl:Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets parents)
      (Research6966.Five93.limit (min f.natDegree 55) a)) (N:Native G) (phys:HelperPhysicalModel.Model Crt N.poly)
    (side:y≤460000) (test:check (fixed a t y) r 0 2412 2669 = true) :
    ∀ z,axis N.poly z≤t := by
  let e := min f.natDegree 55
  let c := Research6966.Five93.limit e a
  have ap:1≤a:=ga ▸ (show 1≤G.graphDegree from (Nat.succ_le_succ (Nat.zero_le _)).trans (le_max_left ..))
  have sc:a≤c:=by
    have z:=ctl ∅ (fun _=>0) (by simp)
    rw [Pade.Row.degree_map,ga,Finset.card_empty,zero_add] at z
    exact z
  have keep:r+c≤q+a:=by
    have eq:e=55:=by unfold e;omega
    unfold c;rw [eq];exact room
  have ctl' : Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets parents)
      ((c-a)+a) := by rw [Nat.sub_add_cancel sc];exact ctl
  obtain ⟨n,low,high,take⟩:=Leaf86Select.select parents live geo pr deg ga ctl'
  have need:r ≤ n := by omega
  obtain ⟨s,o,v,ns,no,dis,hit,away⟩:=take r 0 need (Nat.zero_le _)
  have good:Good (fixed a t y) r 0 2412 2669:=by
    simpa only [check,Good,Bool.and_eq_true,Nat.blt_eq] using test
  intro z
  by_contra! big
  have above:(fixed a t y).stepSeed≤axis N.poly 0 ∨ (fixed a t y).stepSeed≤axis N.poly 1 := by
    change (2*t+1+1)/2≤axis N.poly 0 ∨ (2*t+1+1)/2≤axis N.poly 1
    have zz : z = 0 ∨ z = 1 := by fin_cases z <;> decide
    rcases zz with rfl | rfl <;> omega
  exact excluded_axis (fixed a t y) (by omega) lo hi (by decide)
    (by change 900<131071-2669;decide) (by change 4104*(131071-2412)≤2953*179506;decide)
    (by change 2953*179506<K1.p;decide) (by change 0<2953*179506;decide)
    rank (by change 460000-y+y≤460000;omega) (by change 0<40;decide) good
    Crt word (env:=Research6966.AxisNarrow93.envelope) (by unfold TerminalBanks.inside;simp only [fixed,bank,Case.shape];decide)
    geo pass pr (show 40≤f.natDegree by omega) gp ga N phys (Nat.zero_le _) above s o v ns no dis
    deep hit away

#print axioms boundAt
end
end Research6966.Leaf93

namespace Research6966.Debit93
open K1_14 (Jet Shape Equation L)
open K1_14_3 (Parent ProjectedProduct SeedField Surface)
open K1_14_1 (PoleData CRTLift)
open PadeNativeQuotient (Native axis)
open K1_14_2_2_2_1 (seedDegree)
open Koala6993.Middle93
open _root_.Research6969
open scoped Classical
noncomputable section
set_option maxHeartbeats 15000000
set_option maxRecDepth 24000

def smallSeed (a e:ℕ) :=
  if a=5 then if e<55 then 49 else 50 else if a=6 then 45 else 55

def earlyMax (a:ℕ) : ℕ :=
  match a with | 2 => 17 | 3 => 14 | 4 => 11 | 5 => 9 | _ => 7

theorem early_le {a e:ℕ} (ap:2≤a) (top:a≤6) (lo:40≤e) :
    Research6966.Five93.limit (min e 55) a-a≤earlyMax a := by
  have check : ∀ i:Fin 7,∀ j:Fin 56, 2 ≤ i.val → 40 ≤ j.val →
      Research6966.Five93.limit j.val i.val - i.val ≤ earlyMax i.val := by decide +kernel
  exact check ⟨a,by omega⟩ ⟨min e 55,by omega⟩ ap (by dsimp;omega)

variable {h:ℕ} {D:PoleData h} {Crt:CRTLift D} {word:K1.I→L}
    {G:Pade.Row SeedField} {N:Native G} {parents:Finset Surface}
    {H:Equation} {env:Shape}

theorem dispatch (ctx:Context Crt word N parents H env)
    (phys:HelperPhysicalModel.Model Crt N.poly)
    {a e j:ℕ} (ga:G.graphDegree=a) (nl:2≤a) (ac:a≤6) (lo:40≤e) (hi:e≤222)
    (big:smallSeed a (min e 55)<seedDegree N.poly)
    (away:j≤Research6966.Five93.limit (min e 55) a-a)
    (upper:∀ z,axis N.poly z≤Research6966.Leaf93.capAxis a)
    (bound:∀ (q:ℕ) {r t y:ℕ}, q≤e → 55≤q → r+Research6966.Five93.limit 55 a≤q+a → 2*a-1<r →
      y≤460000 → Research6966.Leaf93.check (Research6966.Leaf93.fixed a t y) r 0 2412 2669 = true → ∀ z,axis N.poly z≤t)
    {goal:Prop}
    (pay:∀ {l w b o c:ℕ} {ts:List (ℕ×ℕ)}, Cover N.poly H l w (l-w) ts → Fair a b o c ts →
      l≤seedDegree N.poly → (∀ z,axis N.poly z≤w) → e≤b → j≤o →
      (∀ s∈ts,(2*a-1)*max 1 s.1<K1.p) → goal) :
    goal := by
  have early := away.trans (early_le nl ac lo)
  have late : 55≤e → j≤Research6966.Five93.limit 55 a-a := by
    intro ge; rwa [min_eq_right ge] at away
  interval_cases a
  · change 55<seedDegree N.poly at big
    change j≤17 at early
    change 55≤e → j≤15 at late
    by_cases h0:e≤54
    · exact pay (use2_40 ctx phys ga) check2_40 big upper h0 early (by decide)
    have off:=late (by omega)
    by_cases h1:e≤84
    · exact pay (use2_55 ctx phys ga) check2_55 big
        (bound 55 (by omega) (by decide) (by decide) (by decide) (by decide) leaf2_55)
        h1 off (by decide)
    by_cases h2:e≤140
    · exact pay (use2_85 ctx phys ga) check2_85 big
        (bound 85 (by omega) (by decide) (by decide) (by decide) (by decide) leaf2_85)
        h2 off (by decide)
    exact pay (use2_141 ctx phys ga) check2_141 big
      (bound 141 (by omega) (by decide) (by decide) (by decide) (by decide) leaf2_141)
      hi off (by decide)
  · change 55<seedDegree N.poly at big
    change j≤14 at early
    change 55≤e → j≤10 at late
    by_cases h0:e≤54
    · exact pay (use3_40 ctx phys ga) check3_40 big upper h0 early (by decide)
    have off:=late (by omega)
    by_cases h1:e≤72
    · exact pay (use3_55 ctx phys ga) check3_55 big
        (bound 55 (by omega) (by decide) (by decide) (by decide) (by decide) leaf3_55)
        h1 off (by decide)
    by_cases h2:e≤105
    · exact pay (use3_73 ctx phys ga) check3_73 big
        (bound 73 (by omega) (by decide) (by decide) (by decide) (by decide) leaf3_73)
        h2 off (by decide)
    by_cases h3:e≤155
    · exact pay (use3_106 ctx phys ga) check3_106 big
        (bound 106 (by omega) (by decide) (by decide) (by decide) (by decide) leaf3_106)
        h3 off (by decide)
    exact pay (use3_156 ctx phys ga) check3_156 big
      (bound 156 (by omega) (by decide) (by decide) (by decide) (by decide) leaf3_156)
      hi off (by decide)
  · change 55<seedDegree N.poly at big
    change j≤11 at early
    change 55≤e → j≤7 at late
    by_cases h0:e≤54
    · exact pay (use4_40 ctx phys ga) (show Fair 4 54 11 2187 bands4_40 by decide +kernel) big upper h0 early (by decide)
    have off:=late (by omega)
    by_cases h1:e≤72
    · exact pay (use4_55 ctx phys ga) check4_55 big
        (bound 55 (by omega) (by decide) (by decide) (by decide) (by decide) leaf4_55)
        h1 off (by decide)
    by_cases h2:e≤105
    · exact pay (use4_73 ctx phys ga) check4_73 big
        (bound 73 (by omega) (by decide) (by decide) (by decide) (by decide) leaf4_73)
        h2 off (by decide)
    by_cases h3:e≤155
    · exact pay (use4_106 ctx phys ga) check4_106 big
        (bound 106 (by omega) (by decide) (by decide) (by decide) (by decide) leaf4_106)
        h3 off (by decide)
    exact pay (use4_156 ctx phys ga) check4_156 big
      (bound 156 (by omega) (by decide) (by decide) (by decide) (by decide) leaf4_156)
      hi off (by decide)
  · change j≤9 at early
    change 55≤e → j≤4 at late
    change (if min e 55 < 55 then 49 else 50)<seedDegree N.poly at big
    by_cases h0:e≤57
    · exact pay (use5_40 ctx phys ga) check5_40 (by split at big <;> omega) upper h0 early (by decide)
    rw [if_neg (by omega)] at big
    have off:=late (by omega)
    by_cases h1:e≤67
    · exact pay (use5_58 ctx phys ga) check5_58 big
        (bound 58 (by omega) (by decide) (by decide) (by decide) (by decide) leaf5_58)
        h1 off (by decide)
    by_cases h2:e≤84
    · exact pay (use5_68 ctx phys ga) check5_68 big
        (bound 68 (by omega) (by decide) (by decide) (by decide) (by decide) leaf5_68)
        h2 off (by decide)
    by_cases h3:e≤115
    · exact pay (use5_85 ctx phys ga) check5_85 big
        (bound 85 (by omega) (by decide) (by decide) (by decide) (by decide) leaf5_85)
        h3 off (by decide)
    by_cases h4:e≤148
    · exact pay (use5_116 ctx phys ga) check5_116 big
        (bound 116 (by omega) (by decide) (by decide) (by decide) (by decide) leaf5_116)
        h4 off (by decide)
    exact pay (use5_149 ctx phys ga) check5_149 big
      (bound 149 (by omega) (by decide) (by decide) (by decide) (by decide) leaf5_149)
      hi off (by decide)
  · change 45<seedDegree N.poly at big
    change j≤7 at early
    change 55≤e → j≤1 at late
    by_cases h0:e≤54
    · exact pay (use6_40 ctx phys ga) check6_40 big upper h0 early (by decide)
    have off:=late (by omega)
    by_cases h1:e≤63
    · exact pay (use6_55 ctx phys ga) check6_55 big
        (bound 55 (by omega) (by decide) (by decide) (by decide) (by decide) leaf6_55)
        h1 off (by decide)
    by_cases h2:e≤84
    · exact pay (use6_64 ctx phys ga) check6_64 big
        (bound 64 (by omega) (by decide) (by decide) (by decide) (by decide) leaf6_64)
        h2 off (by decide)
    exact pay (use6_85 ctx phys ga) check6_85 big
      (bound 85 (by omega) (by decide) (by decide) (by decide) (by decide) leaf6_85)
      hi off (by decide)

#print axioms dispatch
end
end Research6966.Debit93
