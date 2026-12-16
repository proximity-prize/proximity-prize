import ProximityPrize.SubmissionLower.Layer89Ledger
import ProximityPrize.SubmissionLower.Layer90Dir
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Layer89.Ninety
open Finset Polynomial
open K1_14 (Shape Jet Seeds FX Equation)
open K1_14_2 (Ambient toJet UsesSeed)
open K1_14_2_2 (RowCaps Active dual orderOn FixedPart fixedOn mass sectionDegree)
open K1_14_2_2R (chainCompatible)
open K1_14_3 (NoMovingCommon)
open P1_7_4_1 (factorDegree own_J_le_B own_caps irreducible_cut caps_iff factorDegree_add ownShape)
open K1_14_2_2_4 (pairCap)
open K1_14_2_2_2_1 (divisor_caps jetDegree seedDegree)
open scoped Classical
variable {I:Ideal Ambient} {P Q f:Jet} {s t b:Shape} {S:Finset (Ideal Ambient)} {k:Fin 4} {q:ℕ}
open K1_14 (L)
open K1_14_1 (PoleData CRTLift)
open Research6969.PhysicalWindow (Request agreement Cover covered)
open Lower6960.HelperSource (cutoffCount WidthGuard)
open Research6966
open Oct86
variable {h:ℕ} {D:PoleData h} {Crt:CRTLift D} {word:K1.I→L}


open HelperBankRank (cells)
open HelperAvoidance (power debitAt)
open PadeNativeQuotient (axis)
open KoalaRect (rectComplete rectEvaluated)
open K1_14_1 (centerEval)
open K1_14_2_2_2_1 (jetDegree_mul seedDegree_mul)
open Module


namespace Dir
structure Entry where
  cut:Point
  seen:Point
  xs:ℕ
  l:ℕ
  s:ℕ
  ends:List ℕ

abbrev Entry.tile (u:Bank) (q r:ℕ) (p:Entry) : Tile:=
  ⟨u,q,r,p.cut,p.seen,p.xs,p.l,p.s⟩

def Entry.Valid (u:Bank) (sideX q r:ℕ) (p:Entry):Prop:=
  p.l≤sideX ∧ p.s≤u.side ∧ (p.tile u q r).Valid p.ends
instance (u:Bank) (sideX q r:ℕ) (p:Entry):Decidable (Entry.Valid u sideX q r p):=by
  unfold Entry.Valid
  infer_instance

variable {G E:Jet} {q0:ℕ} {u:Bank} {e g:Point} {v:ℕ} {i:Fin 2} {sideX:ℕ}

theorem hit (a:Given P Crt word u (byAxis i sideX u.side) q0 e E) (low:q0≤q)
    (fit:u.Fit q) (dv:G∣P) (gn:G≠0)
    (force:Force Crt word u.shape (ceiling u.shape q h) (byAxis i sideX u.side) G)
    {p:Entry}
    (valid:Entry.Valid u sideX q q0 p)
    (ec:Above p.cut e) (gc:Above p.seen (grade G)) (ax:p.xs≤axis G i):False:=by
  have sm:Given P Crt word u (byAxis i sideX u.side) q0 p.cut E:=
    {a with bound:=⟨ec.1.trans a.bound.1,ec.2.1.trans a.bound.2.1,ec.2.2.trans a.bound.2.2⟩}
  apply sm.block low fit dv gn force _ valid.2.2 gc ax
  intro z; unfold byAxis;split
  · exact valid.1
  · exact valid.2.1

def Entries (u:Bank) (sideX q r:ℕ) (ps:List Entry):Prop:=∀p∈ps,Entry.Valid u sideX q r p
instance (u:Bank) (sideX q r:ℕ) (ps:List Entry):Decidable (Entries u sideX q r ps):=by
  unfold Entries;infer_instance

def Guard (u:Bank) (sideX L D:ℕ) (ps:List Entry) (e:Point):Prop:=
  0<D∧L<sideX*D∧∀ d∈List.range D,∃p∈ps,Above p.cut e∧p.seen.b≤d+1∧p.seen.j≤d+1∧
    (p.seen.u=0 ∨ (p.seen.u-1)*u.shape.J+sideX*(d+1)≤L)

instance (u:Bank) (sideX L D:ℕ) (ps:List Entry) (e:Point):Decidable (Guard u sideX L D ps e):=by
  unfold Guard
  infer_instance

theorem upper_seed (G:Jet) (i:Fin 2):axis G i≤seedDegree G:=by
  apply (PadeNativeQuotient.axis_le ..).mpr
  exact fun j p=>(MvPolynomial.degreeOf_le_totalDegree _ _).trans
    ((K1_14_2_2_2_1.seedDegree_le ..).mp le_rfl j p)

theorem Given.axis_fee (a:Given P Crt word u (byAxis i sideX u.side) q0 e E) (low:q0≤q)
    (fit:u.Fit q) (dv:G∣P)
    (fg:(moving P Crt word u.shape (ceiling u.shape q h) (byAxis i sideX u.side)).forced G)
    {ps:List Entry} {L D:ℕ}
    (valid:Entries u sideX q q0 ps) (guard:Guard u sideX L D ps e):
    Ax.fee {u.shape with U:=sideX} i G≤L:=by
  obtain ⟨force,gc⟩:=fg
  rcases gc with rfl | ⟨gn,jn,_⟩
  · simp [Ax.fee,Ax.wid]
  obtain ⟨dp,gt,all⟩:=guard
  let d:=min D G.natDegree
  obtain ⟨p,hp,ec,b,j,fu⟩:=all (d-1) (List.mem_range.mpr (by unfold d;omega))

  rw [show d-1+1=d by unfold d;omega] at b j fu
  have bx:p.seen.b≤jetDegree G:=b.trans ((min_le_right ..).trans (own_J_le_B gn))
  have jx:p.seen.j≤G.natDegree:=j.trans (min_le_right ..)
  have lowx:axis G i < p.seen.u:=by
    by_contra! h
    apply hit a low fit dv gn force (valid p hp) ec ⟨bx,jx,h.trans (upper_seed _ _)⟩
    exact (valid p hp).2.2.2.2.1.trans h
  have bill:=fu.resolve_left (by omega)
  have dsmall:G.natDegree < D:=by
    by_contra! h
    rw [show d=D from min_eq_left h] at bill
    omega
  rw [show d=G.natDegree from min_eq_right dsmall.le] at bill
  have ax:Ax.wid G i≤p.seen.u-1:=(Ax.upper G i).trans (by omega)
  exact (Nat.add_le_add_right (Nat.mul_le_mul_right u.shape.J ax) (sideX*G.natDegree)).trans bill

end Dir
end Layer89.Ninety
end
