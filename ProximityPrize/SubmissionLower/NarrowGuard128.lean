import ProximityPrize.SubmissionLower.NarrowRun126

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Layer89.Ax.Narrow126.Refine128

open Finset Polynomial
open K1_14 (Shape Jet L)
open K1_14_1 (PoleData CRTLift)
open K1_14_2 (Ambient toJet)
open K1_14_2_2 (orderOn)
open P1_7_4_1 (own_J_le_B caps_iff)
open K1_14_2_2_2_1 (jetDegree)
open Koala6978.ShaveS2Core
open Koala6978.ShaveS2Weighted
open Research6966
open PadeNativeQuotient (axis)
open Oct86
open Dir
open scoped Classical
variable {P f G H : Jet} {S : Finset (Ideal Ambient)} {u : Bank} {b : ℕ} {i : Fin 2}
variable {h:ℕ} {D:PoleData h} {Crt:CRTLift D} {word:K1.I→L}

def Guarded (e : Point) (u : Bank) (b : ℕ) (x : Row) (ps : List Entry) : Prop :=
  0 < x.caps.length ∧
  ∀ d ∈ List.range x.caps.length,
    ∃ p∈ps, Above p.cut e ∧ p.seen.b ≤ d+1 ∧ p.seen.j ≤ d+1 ∧
      (p.seen.u = 0 ∨ (d+1 < x.caps.length ∧
       (p.seen.u-1)*u.shape.J + b*(d+1) ≤ x.caps.getD (d+1) 0))

instance (e : Point) (u : Bank) (b : ℕ) (x : Row) (ps : List Entry) : Decidable (Guarded e u b x ps) := by
  unfold Guarded
  infer_instance

def Quote (es : List Point) (u : Bank) (b : ℕ) (x : Row) : Prop :=
  ∃ ps : List Entry, Entries u b x.q 81 ps ∧ (∀e∈es,Guarded e u b x ps) ∧ u.Fit x.q ∧ 81 ≤ x.q

theorem charge {x : Row} {e : Point} {E : Jet}
    (a : Given P Crt word u (byAxis i b u.side) 81 e E)
    (low : 81 ≤ x.q) (fit : u.Fit x.q) (dv : G∣P)
    (fg : (Dir.moving P Crt word u.shape (ceiling u.shape x.q h) (byAxis i b u.side)).forced G)
    {ps : List Entry} (valid : Entries u b x.q 81 ps) (guard : Guarded e u b x ps)
    :
    G.natDegree < x.caps.length ∧ fee (sideBank u b) i G ≤ x.caps.getD G.natDegree 0 := by
  obtain ⟨force,gc⟩:=fg
  obtain ⟨pos,all⟩:=guard
  rcases gc with rfl | ⟨gn,jn,_⟩
  · simpa [fee,wid] using pos
  let d:=min x.caps.length G.natDegree
  have hx := all (d-1) (List.mem_range.mpr (by unfold d;omega))
  rw [show d-1+1=d by unfold d;omega] at hx
  rcases hx with ⟨p,hp,ec,b0,j,fu⟩
  · have bx:p.seen.b≤jetDegree G:=b0.trans ((min_le_right ..).trans (own_J_le_B gn))
    have jx:p.seen.j≤G.natDegree:=j.trans (min_le_right ..)
    have lowx:axis G i < p.seen.u:=by
      by_contra! h
      apply Dir.hit a low fit dv gn force (valid p hp) ec ⟨bx,jx,h.trans (upper_seed _ _)⟩
      exact (valid p hp).2.2.2.2.1.trans h
    obtain ⟨ds,bill⟩:=fu.resolve_left (by omega)
    have eq : d=G.natDegree := by unfold d at *;omega
    rw [eq] at ds bill
    have ax:wid G i≤p.seen.u-1:=(upper G i).trans (by omega)
    exact ⟨ds,(Nat.add_le_add_right (Nat.mul_le_mul_right u.shape.J ax) (b*G.natDegree)).trans bill⟩

theorem good {es : List Point} (z : AxHolds S P Crt word u i b 81 es H)
    {x : Row} (cert : Quote es u b x) : Good S P (sideBank u b) i x := by
  obtain ⟨e,he,E,ge⟩ := z.use
  obtain ⟨ps,valid,guard,fit,pq⟩ := cert
  have sq := fit.2.2.1
  have rp : 0 < x.q := by omega
  let V:=Dir.band Crt word u.shape (ceiling u.shape x.q h) (byAxis i b u.side)
  have test:Pass S (sideBank u b) i x.q V:=by
    intro Q mem
    refine ⟨axisRowMap_caps i Q (fun j t=>?_) ((caps_iff ..).mp (Dir.reserve_caps mem) 1),
      reserve_order z.all rp sq mem⟩
    simpa [byAxis,sideBank] using KoalaRect.rectEvaluated_axis Crt word mem j t i
  have dm:0<h:=by have:=ge.lo;omega
  refine ⟨rp,sq,?_⟩
  intro G dv fg
  exact charge ge pq fit dv (fg.force z.st z.nz rp sq test (Dir.moving_test dm fit.2.1) dv)
    valid (guard e he)

theorem finish {es: List Point} {s : Shape} {c N : ℕ} (z : AxHolds S P Crt word u i b 81 es H)
    (sx : wid P i ≤ s.U) (sj : P.natDegree ≤ s.J) (on : ∀ I∈S, orderOn I P mult)
    (jbig : 81 ≤ u.shape.J)
    (xs : List Row) (valid : ∀ x∈xs,Quote es u b x)
    (test : meter (s.U*u.shape.J+b*s.J) 81 c xs = true)
    (le : unitScale ≤ c*81)
    (cheap : fuel (s.U*u.shape.J+b*s.J) 0 0 c xs < mult*unitScale*(N+1)) :
    (∑ I∈S, axisLength i I) ≤ N := by
  have st : Stage S P (sideBank u b) := ⟨z.st.live,z.st.narrow,z.st.compat,z.st.small,z.st.seed⟩
  have first := primary z.st z.nz (by decide : 0 < 81) jbig z.avoid z.hp z.pass
  exact limit (r:=81) (s:=s) z.nz st sx sj on N c xs first (fun _ hx=>good z (valid _ hx)) test le cheap

end Layer89.Ax.Narrow126.Refine128
end
