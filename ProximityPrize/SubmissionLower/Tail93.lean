/- Adapted for Koala6993 (A = 179506, window 2412..2669) from the 69.92
   middle-window proof (Codex GPT-6 math lane) and gunjoh001's Apache-2.0
   sources (8991a39f, d4cc60c3, e02d44a6, c11d6c77). -/
import ProximityPrize.SubmissionLower.AxisLeaf93

/- At least 200 on-graph ordinates remove the large-seed branch altogether
in the nonlinear tail. Codex GPT-6 math lane using Leaf86, gunjoh001
8991a39f (Apache-2.0). -/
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
theorem bound200 {h a t y:ℕ} (lo:2412≤h) (hi:h≤2669)
    {D:PoleData h} (Crt:CRTLift D) (word:K1.I→L)
    {parents:Finset Surface} (live:parents.Nonempty) (geo:∀ q∈parents,Parent q)
    (pass:∀ q∈parents,TerminalBanks.Pass Crt word 179506 Research6966.AxisNarrow93.envelope q)
    {f:Equation} (pr:ProjectedProduct parents f) (deg:223≤f.natDegree)
    {G:Pade.Row SeedField} (gp:G.primitive) (ga:G.graphDegree=a) (cap:a≤6)
    (ctl:Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets parents)
      (Research6966.Five93.limit (min f.natDegree 55) a)) (N:Native G) (phys:HelperPhysicalModel.Model Crt N.poly)
    (side:y≤460000) (test:check (fixed a t y) 200 0 2412 2669 = true) :
    ∀ z,axis N.poly z≤t := by
  let e := min f.natDegree 55
  let c := Research6966.Five93.limit e a
  have ap:1≤a:=ga ▸ (show 1≤G.graphDegree from (Nat.succ_le_succ (Nat.zero_le _)).trans (le_max_left ..))
  have sc:a≤c:=by
    have z:=ctl ∅ (fun _=>0) (by simp)
    rw [Pade.Row.degree_map,ga,Finset.card_empty,zero_add] at z
    exact z
  have keep:c≤24:=by
    have test : ∀ i:Fin 7, Research6966.Five93.limit 55 i.val ≤ 24 := by decide +kernel
    have eq:e=55:=by unfold e;omega
    unfold c;rw [eq];exact test ⟨a,by omega⟩
  have ctl' : Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets parents)
      ((c-a)+a) := by rw [Nat.sub_add_cancel sc];exact ctl
  obtain ⟨n,low,high,take⟩:=Leaf86Select.select parents live geo pr deg ga ctl'
  have need:200 ≤ n := by omega
  obtain ⟨s,o,v,ns,no,dis,hit,away⟩:=take 200 0 need (Nat.zero_le _)
  have good:Good (fixed a t y) 200 0 2412 2669:=by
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
    (by change 2*a-1<200;omega) hit away

def farY (a:ℕ) : ℕ := match a with
  | 2 => 10000 | 3 => 10750 | 4 => 12250 | 5 => 14500 | _ => 230000
def farAxis (a:ℕ) : ℕ := match a with
  | 2 => 26 | 3 => 26 | 4 => 25 | 5 => 23 | _ => 0

private theorem paid2 : check (fixed 2 26 10000) 200 0 2412 2669 = true := by decide +kernel
private theorem paid3 : check (fixed 3 26 10750) 200 0 2412 2669 = true := by decide +kernel
private theorem paid4 : check (fixed 4 25 12250) 200 0 2412 2669 = true := by decide +kernel
private theorem paid5 : check (fixed 5 23 14500) 200 0 2412 2669 = true := by decide +kernel
private theorem paid6 : check (fixed 6 0 230000) 200 0 2412 2669 = true := by decide +kernel

theorem cap200 {h:ℕ} (lo:2412≤h) (hi:h≤2669)
    {D:PoleData h} (Crt:CRTLift D) (word:K1.I→L)
    {parents:Finset Surface} (live:parents.Nonempty) (geo:∀ q∈parents,Parent q)
    (pass:∀ q∈parents,TerminalBanks.Pass Crt word 179506 Research6966.AxisNarrow93.envelope q)
    {f:Equation} (pr:ProjectedProduct parents f) (deg:223≤f.natDegree)
    {G:Pade.Row SeedField} (gp:G.primitive) (ap:2≤G.graphDegree) (cap:G.graphDegree≤6)
    (ctl:Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets parents)
      (Research6966.Five93.limit (min f.natDegree 55) G.graphDegree)) (N:Native G) (phys:HelperPhysicalModel.Model Crt N.poly) :
    ∀ z,axis N.poly z≤farAxis G.graphDegree := by
  refine bound200 (y:=farY G.graphDegree) lo hi Crt word live geo pass pr deg gp rfl cap ctl N phys ?_ ?_
  · generalize G.graphDegree=a;unfold farY;split <;> decide
  · generalize G.graphDegree=a at ap cap ⊢
    interval_cases a
    · exact paid2
    · exact paid3
    · exact paid4
    · exact paid5
    · exact paid6
#print axioms cap200
end
end Research6966.Leaf93
