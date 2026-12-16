import ProximityPrize.SubmissionLower.Layer89AxisBill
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
variable {I:Ideal Ambient} {P Q f:Jet} {s t b:Shape} {S:Finset (Ideal Ambient)}  {q:ℕ}

theorem avoid {H:Jet} (safe:NoMovingCommon P H) (ir:Irreducible f) (dvd:f∣P) (us:UsesSeed f)
    (pn:0<f.natDegree):¬ f∣H:=by
  intro div
  obtain ⟨R,rfl⟩:=safe f ir dvd div pn
  obtain ⟨j,i,u⟩:=us
  simp [K1_14_3.fixedEmbedding] at u

namespace Ax
variable {k:Fin 2} {V:Jet→Prop}

def Pass (S:Finset (Ideal Ambient)) (t:Shape) (k:Fin 2) (q:ℕ) (V:Jet→Prop):Prop:=
  ∀Q:Jet,V Q→Fit Q t k∧∀I∈S,orderOn I Q q
theorem stage_test_paid (st:Stage S P t) (nz:P≠0) (pos:0<q) (small:q≤t.J)
    (test:Pass S t k q V)
    (ir:Irreducible f) (dvd:f∣P) (hit:∃I∈S,toJet f∈I) (neg:¬Paid S t k q f):
    UsesSeed f∧0<f.natDegree∧∀Q:Jet,V Q→f∣Q:=by
  obtain ⟨I,hi,on⟩:=hit
  obtain ⟨act,du⟩:=st.live I hi
  have us:=st.seed f ir dvd I hi on
  have jd:=ordinary_pos act ir on
  have all:∀Q:Jet,V Q→f∣Q:=by
    intro Q v
    by_contra nf
    exact neg (paid_of_cut st.live ir nf (test Q v).1 pos (fun I hi _=>(test Q v).2 I hi))
  refine ⟨us,?_,all⟩
  by_contra! hz
  have z:=Nat.eq_zero_of_le_zero hz
  have ls:(ownShape f).B<K1.p:=
    Nat.lt_of_le_of_lt ((caps_iff ..).mp (divisor_caps nz (own_caps P) dvd) 0) st.small
  exact neg (paid_chain st.live st.compat ir dvd z ls small)

theorem stage_first (st:Stage S P t) (nz:P≠0) (pos:0<q) (small:q≤t.J)
    (test:Pass S t k q V)
    (base:∀ f:Jet,Irreducible f→f∣P→UsesSeed f→0<f.natDegree→∃Q:Jet,V Q∧¬f∣Q):
    ∀I∈S, AllPaid S t k P I q:=by
  intro I hi f ir dvd on
  by_contra neg
  obtain ⟨us,hp,all⟩:=stage_test_paid st nz pos small test ir dvd ⟨I,hi,on⟩ neg
  obtain ⟨Q,hQ,nQ⟩:=base f ir dvd us hp
  exact nQ (all Q hQ)

theorem stage_step (st:Stage S P t) (nz:P≠0) (pos:0<q) (small:q≤t.J)
    (test:Pass S t k q V)
    {bag:Stock P} (src:Stage.Test P bag V) {L:ℕ} (limit:∀G:Jet,G∣P→bag.forced G→fee t k G≤L):
    Bound S P t k q L:=by
  obtain ⟨G,dv,fg,maxi⟩:=bag.maximal nz
  refine ⟨G,dv,limit G dv fg,?_⟩
  intro I hi fail
  unfold AllPaid at fail
  push Not at fail
  obtain ⟨f,ir,dvd,on,neg⟩:=fail
  obtain ⟨us,hp,all⟩:=stage_test_paid st nz pos small test ir dvd ⟨I,hi,on⟩ neg
  have fd:=maxi f ir dvd (ordinary_pos (st.live I hi).1 ir on) (src f ir dvd us hp all)
  exact I.mem_of_dvd (map_dvd toJet fd) on


theorem primary (st:Stage S P t) (nz:P≠0) (pos:0<q) (small:q≤t.J)
    {H:Jet} (safe:NoMovingCommon P H) (fit:Fit H t k)
    (pass:∀I∈S,orderOn I H q): ∀I∈S,AllPaid S t k P I q:=by
  apply stage_first st nz pos small (V:=fun Q=>Q=H)
  · rintro Q rfl
    exact ⟨fit,pass⟩
  · intro f ir dv us pn
    exact ⟨H,rfl,avoid safe ir dv us pn⟩

end Ax
end Layer89
end
