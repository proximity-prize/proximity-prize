import ProximityPrize.SubmissionLower.AxisMenu90
import ProximityPrize.SubmissionLower.AxisSmall89

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Research6966.AxisWitness89.Ray90.Mirror
open Finset Polynomial Module
open K1_14 (Shape Equation L Jet FX Seeds)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (SeedField SeedClosure Surface Parent ProjectedProduct OnSeedFibre OrderAt fibreRow)
open PadeNativeQuotient (Native axis axis_le axis_mul)
open KoalaRect (axisDegree axisDegree_le_iff axisDegree_mul axisDegree_pow)
open scoped Classical
variable {parents:Finset Surface} {H F : Equation} {P Q : Jet} {G:Pade.Row SeedField} {i k t:ℕ}
open K1_14_2_2_2_1 (jetDegree jetDegree_le jetDegree_mul jetDegree_C)
open KoalaRect (rectPower rectEvaluated)

open NativeGraphExceptional (den rhs den_ne)
open NativeProjectedWitness (graph_eq axis_clear)
open TerminalProjection (cleared)

variable {s:Slice} {N:Native G}

structure Ready (s:Slice) (N:Native G) (H:Equation) : Prop where
  degree : G.graphDegree=s.c
  first : s.a≤axis N.poly 1
  second : s.d≤axis N.poly 0
  order : s.n≤H.natDegree
  axisH : s.e≤axisDegree H 0

structure Within (s:Slice) (N:Native G) : Prop where
  first : axis N.poly 1≤s.p
  second : axis N.poly 0≤s.q

structure Held (s:Slice) (parents:Finset Surface) (k:ℕ) (P:Jet) : Prop where
  shape : Rows P s.width 900 s.uy s.ux
  ord : ∀ q∈parents,OrderAt q P k

def Uses (s:Slice) (parents:Finset Surface) (N:Native G) (k t:ℕ) (V:Submodule FX Jet) : Prop :=
  ∀ P∈V,Held s parents k (N.poly^t*P)

theorem shrink90 (gp:G.primitive) (r:Ready s N H)
    (u:Held s parents k (N.poly^t*P)) (pn:P≠0) :
    s.active t=true ∧ Rows P (s.b t) (s.j t) (s.y t) (s.x t) := by
  have full:=u.shape
  have m:=reduced N gp t full rfl pn
  have f:=full.fst
  have g:=full.snd
  rw [axis_mul (pow_ne_zero _ N.primitive.ne_zero) pn,
     PadeNativeQuotient.axis_pow N.primitive.ne_zero] at f g
  have m0:=Nat.mul_le_mul_left t r.first
  have m1:=Nat.mul_le_mul_left t r.second
  rw [r.degree] at m
  have top: P.natDegree ≤ s.b t := by
    have := m.2.2.2.cap P.natDegree (by simpa using pn)
    unfold Slice.b
    omega
  rw [s.on]
  exact ⟨⟨m.1,m.2.1,by omega,by omega⟩,
    m.2.2.2.tot, le_min m.2.2.2.top top, by unfold Slice.y;omega,by unfold Slice.x;omega⟩

theorem zone (gp:G.primitive) (r:Ready s N H)
    (u:Held s parents k (N.poly^t*P)) :
    Rows P (s.b t) (s.j t) (s.y t) (s.x t) := by
  by_cases pn:P=0
  · rw [pn]; exact Rows.zero
  exact (shrink90 gp r u pn).2

theorem slot_cap (gp:G.primitive) (r:Ready s N H) {V:Submodule FX Jet}
    (u:Uses s parents N k t V) : finrank FX V ≤ s.edge t := by
  unfold Slice.edge
  cases h:s.active t with
  | false=>
    have empty:∀ P∈V, P=0:=by
      intro P p
      by_contra pn
      have:=(shrink90 gp r (u P p) pn).1
      simp [h] at this
    simp [done_zero empty]
  | true=>
    simp only [Bool.cond_true]
    unfold Slice.full
    rw [mul_comm (s.x t+1)]
    have cap (P:Jet) (p:P∈V):=zone gp r (u P p)
    refine grade_bound V cap _ le_rfl (fun i=>s.b t+1-i) ?_
    intro P p i _ nz
    have:=(cap P p).cap i nz
    omega

theorem proj_upper (gp:G.primitive) (r:Ready s N H)
    (u:Held s parents k (N.poly^t*P)) :
    (proj N (s.j t) P).natDegree < s.ordinate t := by
  have sh:=zone gp r u
  have info:=NativeGraphMarks.equation_degrees N gp
  have width:=TerminalProjection.ordinate_width (den N) (rhs N) P (s.j t) G.graphDegree (s.b t)
    sh.top (by unfold Pade.Row.graphDegree;omega) info.1 info.2
    (fun i hi=>sh.cap i (mem_support_iff.mp hi))
  rw [r.degree] at width
  exact Nat.lt_succ_of_le width

theorem proj_dvd (gp:G.primitive) (r:Ready s N H)
    (wh:NativeWitnessBank.witnessed N parents H)
    (u:Held s parents k (N.poly^t*P)) :
    H^(k-t)∣proj N (s.j t) P := by
  exact wh.2 P (s.j t) (k-t) (zone gp r u).top
    (fun q hq=>N.remaining_order gp t k rfl (u.ord q hq))

theorem proj_bound (gp:G.primitive) (r:Ready s N H)
    (wh:NativeWitnessBank.witnessed N parents H) (hi:Within s N)
    {V:Submodule FX Jet} (u:Uses s parents N k t V) :
    finrank FX ((proj N (s.j t)).comp V.subtype).range ≤ s.earlier t (k-t) := by
  let U:=![s.y t+s.j t*s.q,s.x t+s.j t*s.p]
  let spent:=![s.e*(k-t),0]
  have pay:∀ z,spent z≤axisDegree (H^(k-t)) z:=by
    intro z
    rw [axisDegree_pow wh.1.primitive.ne_zero]
    fin_cases z
    · change s.e*(k-t)≤(k-t)*axisDegree H 0
      rw [mul_comm s.e]
      exact Nat.mul_le_mul_left _ r.axisH
    · exact Nat.zero_le _
  have lower:s.n*(k-t)≤(H^(k-t)).natDegree:= by
    rw [natDegree_pow,mul_comm s.n]
    exact Nat.mul_le_mul_left _ r.order
  have z:=KoalaRect.rank_rect_multiples_le ((proj N (s.j t)).comp V.subtype).range
    (g:=H^(k-t)) (pow_ne_zero _ wh.1.primitive.ne_zero) (a:=s.ordinate t)
    (yspent:=s.n*(k-t)) (U:=U) (spent:=spent) lower pay ?_
  · rw [Slice.earlier,mul_right_comm]
    simpa only [Slice.earlier,Slice.left,Slice.right,U,spent,
      Matrix.cons_val_zero,Matrix.cons_val_one,Nat.sub_zero] using Module.finrank_le_of_rank_le z
  · rintro w ⟨⟨P,pv⟩,rfl⟩ _
    have sh:=zone gp r (u P pv)
    have sx:=axis_clear N P 1 (s.j t) (s.x t) s.p sh.top
      ((axis_le ..).mp sh.snd) ((axis_le ..).mp hi.first)
    have sy:=axis_clear N P 0 (s.j t) (s.y t) s.q sh.top
      ((axis_le ..).mp sh.fst) ((axis_le ..).mp hi.second)
    refine ⟨proj_upper gp r (u P pv),?_,proj_dvd gp r wh (u P pv)⟩
    intro i a
    fin_cases a
    · exact (axisDegree_le_iff ..).mp sy i
    · exact (axisDegree_le_iff ..).mp sx i

end Research6966.AxisWitness89.Ray90.Mirror
end

