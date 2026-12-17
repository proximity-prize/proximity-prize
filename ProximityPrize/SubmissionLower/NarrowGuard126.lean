import ProximityPrize.SubmissionLower.NarrowRun126

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Layer89.Ax.Narrow126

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

def Guarded (u : Bank) (b : ℕ) (x : Row) (ps : List Entry) : Prop :=
  0 < x.caps.length ∧
  ∀ d ∈ List.range x.caps.length,
    (d+1 < x.caps.length ∧ x.q < 81 ∧
       x.q * ((145000-b)*(d+1)) ≤ (81-x.q)*x.caps.getD (d+1) 0) ∨
    ∃ p∈ps, Above p.cut ⟨0,0,0⟩ ∧ p.seen.b ≤ d+1 ∧ p.seen.j ≤ d+1 ∧
      (p.seen.u = 0 ∨ (d+1 < x.caps.length ∧
       (p.seen.u-1)*u.shape.J + b*(d+1) ≤ x.caps.getD (d+1) 0))

instance (u : Bank) (b : ℕ) (x : Row) (ps : List Entry) : Decidable (Guarded u b x ps) := by
  unfold Guarded
  infer_instance

def Quote (u : Bank) (b : ℕ) (x : Row) : Prop :=
  ∃ ps : List Entry, Entries u b x.q 1 ps ∧ Guarded u b x ps ∧ u.Fit x.q ∧ 1 ≤ x.q

theorem charge {x : Row}
    (a : Given P Crt word u (byAxis i b u.side) 1 ⟨0,0,0⟩ 1)
    (low : 1 ≤ x.q) (fit : u.Fit x.q) (dv : G∣P)
    (fg : (Dir.moving P Crt word u.shape (ceiling u.shape x.q h) (byAxis i b u.side)).forced G)
    {ps : List Entry} (valid : Entries u b x.q 1 ps) (guard : Guarded u b x ps)
    (sm : b ≤ 145000)
    (rate : 81 * fee (sideBank u b) i G ≤ x.q * fee (sideBank u 145000) i G) :
    G.natDegree < x.caps.length ∧ fee (sideBank u b) i G ≤ x.caps.getD G.natDegree 0 := by
  obtain ⟨force,gc⟩:=fg
  obtain ⟨pos,all⟩:=guard
  rcases gc with rfl | ⟨gn,jn,_⟩
  · simpa [fee,wid] using pos
  let d:=min x.caps.length G.natDegree
  have hx := all (d-1) (List.mem_range.mpr (by unfold d;omega))
  rw [show d-1+1=d by unfold d;omega] at hx
  rcases hx with ⟨ds,q81,pr⟩|⟨p,hp,ec,b0,j,fu⟩
  · have eq : d=G.natDegree := by unfold d at *;omega
    rw [eq] at ds pr
    refine ⟨ds,?_⟩
    have e : fee (sideBank u 145000) i G = fee (sideBank u b) i G +
        (145000-b)*G.natDegree := by
      unfold fee sideBank
      dsimp
      rw [add_assoc, ← Nat.add_mul, Nat.add_sub_of_le sm]
    rw [e,mul_add] at rate
    apply le_of_mul_le_mul_left _ (Nat.sub_pos_of_lt q81)
    have add : 81 * fee (sideBank u b) i G =
        x.q * fee (sideBank u b) i G + (81-x.q)*fee (sideBank u b) i G := by
      rw [← Nat.add_mul,Nat.add_sub_of_le q81.le]
    omega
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

theorem good {es : List Point} (z : AxHolds S P Crt word u i 145000 81 es H)
    (sm : b ≤ 145000) (jbig : 81 ≤ u.shape.J)
    {x : Row} (cert : Quote u b x) : Good S P (sideBank u b) i x := by
  obtain ⟨e,he,E,ge⟩ := z.use
  obtain ⟨ps,valid,guard,fit,pq⟩ := cert
  have sq := fit.2.2.1
  let V:=Dir.band Crt word u.shape (ceiling u.shape x.q h) (byAxis i b u.side)
  have test:Pass S (sideBank u b) i x.q V:=by
    intro Q mem
    refine ⟨axisRowMap_caps i Q (fun j t=>?_) ((caps_iff ..).mp (Dir.reserve_caps mem) 1),
      reserve_order z.all pq sq mem⟩
    simpa [byAxis,sideBank] using KoalaRect.rectEvaluated_axis Crt word mem j t i
  have dm:0<h:=by have:=ge.lo;omega
  have first := primary z.st z.nz (by decide : 0 < 81) jbig z.avoid z.hp z.pass
  have st : Stage S P (sideBank u b) := ⟨z.st.live,z.st.narrow,z.st.compat,z.st.small,z.st.seed⟩
  have a : Given P Crt word u (byAxis i b u.side) 1 ⟨0,0,0⟩ 1 := by
    refine ⟨ge.good,ge.lo,ge.hi,by decide,one_ne_zero,isRelPrime_one_left,
      ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩,?_⟩
    intro U sub W lt R hR
    simp
  refine ⟨pq,sq,?_⟩
  intro G dv fg
  exact charge a pq fit dv (fg.force st z.nz pq sq test (Dir.moving_test dm fit.2.1) dv)
    valid guard sm (fg.press (by decide : 0 < 81) first)

theorem finish {es: List Point} {s : Shape} {r c N : ℕ} (z : AxHolds S P Crt word u i 145000 81 es H)
    (sx : wid P i ≤ s.U) (sj : P.natDegree ≤ s.J) (on : ∀ I∈S, orderOn I P mult)
    (sm : b ≤ 145000) (jbig : 81 ≤ u.shape.J) (rs : r ≤ 81) (ok : r*145000 ≤ 81*b)
    (xs : List Row) (valid : ∀ x∈xs,Quote u b x)
    (test : meter (s.U*u.shape.J+b*s.J) r c xs = true)
    (le : unitScale ≤ c*r)
    (cheap : fuel (s.U*u.shape.J+b*s.J) 0 0 c xs < mult*unitScale*(N+1)) :
    (∑ I∈S, axisLength i I) ≤ N := by
  have st : Stage S P (sideBank u b) := ⟨z.st.live,z.st.narrow,z.st.compat,z.st.small,z.st.seed⟩
  have first := primary z.st z.nz (by decide : 0 < 81) jbig z.avoid z.hp z.pass
  refine limit (r:=r) (s:=s) z.nz st sx sj on N c xs ?_ (fun x hx=>good z sm jbig (valid x hx)) test le cheap
  intro I hi f ir dvd hit
  apply pay_scale (first I hi f ir dvd hit) (by decide : 0<81)
  change r * (wid f i * u.shape.J + 145000 * f.natDegree) ≤ 81 * (wid f i * u.shape.J + b*f.natDegree)
  rw [mul_add,mul_add,←mul_assoc r 145000,←mul_assoc 81 b]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ rs) (Nat.mul_le_mul_right _ ok)

end Layer89.Ax.Narrow126
end
