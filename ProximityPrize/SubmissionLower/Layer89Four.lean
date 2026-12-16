import ProximityPrize.SubmissionLower.Layer89AxisRound
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Layer89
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

structure Four where
  x:ℕ
  y:ℕ
  z:ℕ
  w:ℕ
def Four.get (r:Four) : Fin 4→ℕ:=![r.x,r.y,r.z,r.w]

def Within (u:Bank) (r:Four) (a d v:ℕ):Prop :=
  a*u.shape.J+u.shape.B*d-d*u.shape.J≤r.x ∧
  v*u.shape.J+u.shape.U*d≤r.y ∧
  v*u.shape.B+u.shape.U*a≤r.z ∧ v*u.shape.U≤r.w

instance (u:Bank) (r:Four) (a d v:ℕ):Decidable (Within u r a d v):=by
  unfold Within;infer_instance

def Guard4 (u:Bank) (r:Four) (A J:ℕ) (ps:List Entry) (e:Point):Prop:=
  0<A ∧ 0<J ∧ J≤A ∧ ∀d∈List.range J, ∀a∈List.range A,
    d≤a → ∃p∈ps,Above p.cut e∧p.seen.b≤a+1∧p.seen.j≤d+1∧
      (p.seen.u≤1 ∨ (a+1<A ∧ d+1<J ∧ Within u r (a+1) (d+1) (p.seen.u-1)))

instance (u:Bank) (r:Four) (A J:ℕ) (ps:List Entry) (e:Point):
    Decidable (Guard4 u r A J ps e):=by
  unfold Guard4;infer_instance

def Entries4 (u:Bank) (q r:ℕ) (ps:List Entry):Prop:=
  Entries u u.side q r ps ∧ ∀p∈ps, p.xs≤(p.seen.u+1)/2

instance (u:Bank) (q r:ℕ) (ps:List Entry):Decidable (Entries4 u q r ps):=by
  unfold Entries4;infer_instance

variable {G E:Jet} {q0:ℕ} {u:Bank} {e g:Point} {v:ℕ} {i:Fin 2} {sideX:ℕ}

theorem Given.four_fee (a:Given P Crt word u (fun _=>u.side) q0 e E) (low:q0≤q)
    (fit:u.Fit q) (dv:G∣P)
    (fg:(moving P Crt word u.shape (ceiling u.shape q h) (fun _=>u.side)).forced G)
    {ps:List Entry} {A J:ℕ} {r:Four}
    (valid:Entries4 u q q0 ps) (guard:Guard4 u r A J ps e):
    fee u.shape k G ≤ r.get k:=by
  obtain ⟨force,gc⟩:=fg
  rcases gc with rfl | ⟨gn,jn,un⟩
  · have jj:=jetDegree_mul (show (1:Jet)≠0 from one_ne_zero) (show (1:Jet)≠0 from one_ne_zero)
    have ss:=seedDegree_mul (show (1:Jet)≠0 from one_ne_zero) (show (1:Jet)≠0 from one_ne_zero)
    rw [one_mul] at jj ss
    have jz:jetDegree (1:Jet)=0:=by omega
    have sz:seedDegree (1:Jet)=0:=by omega
    fin_cases k <;> simp [fee,pairCap,ownShape,factorDegree,jz,sz]
  obtain ⟨ap,jp,ja,all⟩:=guard
  let d:=min J G.natDegree
  let b:=min A (jetDegree G)
  have bd:G.natDegree≤jetDegree G:=own_J_le_B gn
  have pbd:0<b:=by dsimp [b];omega
  have pd:0<d:=by dsimp [d];omega
  · have db:d≤b:=by dsimp [b,d];omega
    obtain ⟨p,hp,ec,bx,jx,fu⟩:=all (d-1) (List.mem_range.mpr (by unfold d;omega))
      (b-1) (List.mem_range.mpr (by unfold b;omega)) (by omega)
    rw [show b-1+1=b by omega] at bx fu
    rw [show d-1+1=d by omega] at jx fu
    have ux:seedDegree G < p.seen.u:=by
      by_contra! h
      obtain ⟨i,ax⟩:∃i:Fin 2,p.xs≤axis G i:=by
        have := seedDegree_le_axis_sum G
        have pe:=valid.2 p hp
        by_cases ok:p.xs≤axis G 0
        · exact ⟨0,ok⟩
        · exact ⟨1,by omega⟩
      have xi : (fun _:Fin 2=>u.side)=byAxis i u.side u.side:=by
        ext z; simp [byAxis]
      rw [xi] at force a
      exact hit a low fit dv gn force (valid.1 p hp) ec
        ⟨bx.trans (min_le_right ..),jx.trans (min_le_right ..),h⟩ ax

    obtain ⟨cb,cd,hx,hy,hz,hw⟩:=fu.resolve_left (by omega)
    have rb:b=jetDegree G:=by dsimp [b] at cb ⊢;omega
    have rd:d=G.natDegree:=by dsimp [d] at cd ⊢;omega
    rw [rb] at hx hz
    rw [rd] at hx hy
    have ub:seedDegree G ≤ p.seen.u-1:=by omega
    fin_cases k
    · exact hx
    · exact (Nat.add_le_add_right (Nat.mul_le_mul_right _ ub) _).trans hy
    · exact (Nat.add_le_add_right (Nat.mul_le_mul_right _ ub) _).trans hz
    · exact (Nat.mul_le_mul_right _ ub).trans hw

end Dir

end Layer89
end
