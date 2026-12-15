import ProximityPrize.SubmissionBinaryLower.GroupOfFourthExpMiss47
import ProximityPrize.SubmissionBinaryLower.GroupOfSquarePayment6430
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthBundle47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthLinearJet47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthChartGuard47

-- Source unit FourthExpPencil47.lean
section UnitOfFourthExpPencil47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix
open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6300
local notation (priority := high) "X" => Polynomial.X

variable {L:Type*} [Field L] [CharP L 2]

noncomputable section
namespace Exception47

def pencil (p:BiPoly L) (α:L) := p*(X-C (X*C α))
theorem pencil_deg {p:BiPoly L} (d:p.natDegree=4) (α:L) :
    (pencil p α).natDegree=5 := by
  have n:p≠0 := by intro e;rw [e,natDegree_zero] at d;contradiction
  rw [pencil,natDegree_mul n (X_sub_C_ne_zero _),natDegree_X_sub_C,d]

theorem pencil_blow {p V:BiPoly L} {m:ℕ} (e:blow p=C (X:L[X])^m*V) (α:L) :
    blow (pencil p α)=C (X:L[X])^(m+1)*(V*(X-C (C α))) := by
  rw [pencil,map_mul,e]
  have z:blow (X-C (X*C α))=C (X:L[X])*(X-C (C α)) := by
    simp only [blow,coe_compRingHom,sub_comp,X_comp,C_comp,mul_comp,map_mul]
    ring
  rw [z]
  ring

theorem pencil_res {p q H:BiPoly L} {e m:ℕ} {α:L}
    (d:p.natDegree=4) (v:q.natDegree≤ e)
    (b:blow q=C (X:L[X])^m*H) (u:(residue H).eval α≠0) (rn:resultant p q 4 e≠0) :
    resultant (pencil p α) q 5 e≠0 ∧
    ord (resultant (pencil p α) q 5 e)=ord (resultant p q 4 e)+m := by
  have n:p≠0 := by intro z;rw [z,natDegree_zero] at d;contradiction
  have k:=padded_resultant_mul_linear p q 4 e n d.le v (X*C α) 1
  rw [pow_one,pow_one,blown_eval b (C α)] at k
  have unit:(H.eval (C α)).eval 0≠0 := by rw [eval_residue,eval_C];exact u
  have un:H.eval (C α)≠0 := by intro z;rw [z,eval_zero] at unit;contradiction
  have nn:=mul_ne_zero (pow_ne_zero m (X_ne_zero (R:=L))) un
  change resultant (pencil p α) q 5 e=_ at k
  rw [k]
  exact ⟨mul_ne_zero rn nn,by rw [ord_mul rn nn,ord_mul (pow_ne_zero _ X_ne_zero) un,
    ord_pow X_ne_zero,ord_X,ord_unit unit,mul_one,add_zero]⟩

namespace Site
variable {f h:BiPoly L} (s:Site f h)

theorem wn : s.W≠0 := by
  intro u
  have b:=s.Wb
  rw [u,mul_zero] at b
  have k:s.Kb=0 := by
    apply Polynomial.ext
    intro j
    have e:=congrArg (fun p:BiPoly L=>p.coeff j) b
    rw [blow_coeff,coeff_zero,mul_eq_zero] at e
    rw [coeff_zero]
    exact e.resolve_left (pow_ne_zero _ X_ne_zero)
  apply s.rn
  rw [←s.res_kh,k,resultant_zero_right];simp

theorem good [Infinite L] {H:BiPoly L} (u:residue H≠0) :
    ∃α:L,s.W.eval (C α)≠0 ∧ (residue H).eval α≠0 := by
  have t:= (finite_setOfPred_isRoot u).union ((finite_setOfPred_isRoot s.wn).preimage
    (C_injective (R:=L)).injOn)
  obtain ⟨α,h⟩:=t.exists_notMem
  exact ⟨α,fun z=>h (Or.inr z),fun z=>h (Or.inl z)⟩

theorem sep (dn:s.d.eval 0≠0) : residue s.W≠0 ∧ residue s.Kb≠0 := by
  refine ⟨?_,?_⟩
  · intro z
    rw [s.W0] at z
    have e:=congrArg (fun q:L[X]=>q.coeff 4) z
    apply dn
    simpa [coeff_add,coeff_C_mul_X_pow,coeff_C_mul,coeff_X,coeff_C] using e
  rw [s.kr]
  exact mul_ne_zero (C_ne_zero.mpr dn) (pow_ne_zero _ X_ne_zero)

theorem lead (α:L) : (pencil h α).coeff 5=X*s.a := by
  rw [pencil,mul_sub,coeff_sub,coeff_mul_X,coeff_mul_C,coeff_eq_zero_of_natDegree_lt
    (show h.natDegree<5 by rw [s.hd];decide),zero_mul,sub_zero]
  have eq:=congrArg (fun p:BiPoly L=>p.coeff 4) s.hh
  simp only [coeff_add,coeff_C_mul_X_pow,coeff_C] at eq
  simpa using eq

end Site

end Exception47

end
end ProximityPrize.SubmissionBinaryLower.B6407Prefix
end UnitOfFourthExpPencil47

-- Source unit FourthExpTrim47.lean
section UnitOfFourthExpTrim47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix
open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6300
local notation (priority := high) "X" => Polynomial.X

variable {L:Type*} [Field L] [CharP L 2]

noncomputable section
namespace Exception47

namespace Site
variable {f h:BiPoly L} (s:Site f h)

def trim (α:L) : BiPoly L := C s.a*s.Kb + pencil h α * C s.a.derivative
def cap (α:L) : BiPoly L := C s.a*s.W+s.V*(X-C (C α))*C s.a.derivative

theorem trim_deg (α:L) : (s.trim α).natDegree≤4 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j past
  rw [trim,coeff_add,coeff_C_mul,coeff_mul_C]
  by_cases e:j=5
  · subst j
    rw [s.lead]
    have c:s.Kb.coeff 5=X*s.a.derivative := by
      rw [s.explicit]
      simp only [coeff_add,coeff_C_mul_X_pow,coeff_C_mul,coeff_X,coeff_C]
      norm_num
    rw [c]
    linear_combination X*s.a*s.a.derivative*CharTwo.two_eq_zero (R:=L[X])
  rw [coeff_eq_zero_of_natDegree_lt (show s.Kb.natDegree< j from lt_of_le_of_lt s.kd (by omega)),
    coeff_eq_zero_of_natDegree_lt (show (pencil h α).natDegree< j by rw [pencil_deg s.hd];omega)]
  simp

theorem trim_blow (α:L) : blow (s.trim α)=C (X:L[X])^4*s.cap α := by
  rw [trim,map_add,map_mul,map_mul,s.Wb,pencil_blow s.hb]
  have z (a:L[X]):blow (C a)=C a := by simp [blow]
  rw [z,z,cap]
  norm_num
  ring

theorem trim_prim (α:L) (an:s.a.eval 0≠0) (dn:s.d.eval 0≠0) : residue (s.trim α)≠0 := by
  have p:residue (pencil h α)=0 := by
    have hr:=s.hr
    unfold residue at hr
    rw [pencil,residue,Polynomial.map_mul,hr,zero_mul]
  unfold residue at p
  rw [trim,residue,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,p,zero_mul,
    add_zero,Polynomial.map_C,coe_evalRingHom]
  exact mul_ne_zero (C_ne_zero.mpr an) (s.sep dn).2

theorem cap_unit {α:L} (an:s.a.eval 0≠0) (u:(residue s.W).eval α≠0) :
    (residue (s.cap α)).eval α≠0 := by
  simp only [cap,residue,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_sub,
    Polynomial.map_X,coe_evalRingHom,eval_C,eval_add,eval_mul,eval_sub,eval_X,
    sub_self,mul_zero,zero_mul,add_zero]
  exact mul_ne_zero an u

theorem trim_res {α:L} (an:s.a.eval 0≠0) (u:(residue s.W).eval α≠0) :
    resultant (pencil h α) (s.trim α) 5 4≠0 ∧
    ord (resultant (pencil h α) (s.trim α) 5 4)=ord (resultant f h 5 4)+3 := by
  obtain ⟨pn,r⟩:=pencil_res s.hd s.kd s.Wb u (by rw [s.res_kh];exact s.rn)
  have e:=resultant_add_right_deg (pencil h α) (s.trim α) 5 4 1 (s.trim_deg α)
  rw [s.lead,pow_one] at e
  have l:resultant (pencil h α) (s.trim α) 5 5=s.a^5*resultant (pencil h α) s.Kb 5 5 := by
    rw [trim,resultant_add_mul_right _ _ _ _ _ (by simp) (pencil_deg s.hd α).le,
      resultant_C_mul_right]
  rw [←show (5:ℕ)=4+1 from rfl] at e
  rw [l] at e
  have n:=mul_ne_zero (pow_ne_zero 5 s.an) pn
  rw [e] at n
  have nn:=right_ne_zero_of_mul n
  refine ⟨nn,?_⟩
  have v:=congrArg ord e
  rw [ord_mul (pow_ne_zero 5 s.an) pn,ord_mul (mul_ne_zero X_ne_zero s.an) nn,
    ord_mul X_ne_zero s.an,ord_X,ord_pow s.an,ord_unit an] at v
  rw [s.res_kh] at r
  omega

end Site

end Exception47

end
end ProximityPrize.SubmissionBinaryLower.B6407Prefix
end UnitOfFourthExpTrim47

-- Source unit FourthExpSeparate47.lean
section UnitOfFourthExpSeparate47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix
open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6300
local notation (priority := high) "X" => Polynomial.X

variable {L:Type*} [Field L] [CharP L 2]

noncomputable section
namespace Exception47

namespace Site
variable {f h:BiPoly L} (s:Site f h)

theorem separated [Infinite L] (B:ℕ) (d:s.d.eval 0≠0) : Goal B f h := by
  obtain ⟨e,o,c⟩:=s.simple B d
  obtain ⟨α,w,u⟩:=s.good (s.sep d).1
  by_cases a:s.a.eval 0=0
  · obtain ⟨t,fit⟩:=s.clip (by decide : 0<4) (by decide) (pencil_blow s.hb α) s.Wb w u
      (fun j k=>⟨j.derivative,k⟩) B
    obtain ⟨pn,r⟩:=pencil_res s.hd s.kd s.Wb u (by rw [s.res_kh];exact s.rn)
    have z:=t.budget (Pack.nil _ _ _) 5 5 (by decide) (by decide) (pencil_deg s.hd α).le s.kd pn
      (Or.inr ⟨(s.sep d).2,by simp [Pack.nil,Pack.mass]⟩)
    rw [s.res_kh] at r
    rw [if_pos a] at c
    change t.tree.squareMass+0 ≤ ord _ at z
    apply t.cover o (Or.inr rfl) fit
    rw [if_neg (show (4:ℕ)≠3 by decide)]
    omega
  obtain ⟨t,fit⟩:=s.clip (by decide : 0<4) (by decide) (pencil_blow s.hb α) (s.trim_blow α)
    w (s.cap_unit a u) (by
      intro J eq
      rw [cap,eval_add,eval_mul,eval_mul,eval_mul,eq]
      exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
        (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)) B
  obtain ⟨pn,r⟩:=s.trim_res a u
  have z:=t.budget (Pack.nil _ _ _) 5 4 (by decide) (by decide) (pencil_deg s.hd α).le
    (s.trim_deg α) pn (Or.inr ⟨s.trim_prim α a d,by simp [Pack.nil,Pack.mass]⟩)
  rw [if_neg a] at c
  change t.tree.squareMass+0 ≤ ord _ at z
  apply t.cover o (Or.inr rfl) fit
  rw [if_neg (show (4:ℕ)≠3 by decide)]
  omega

end Site

end Exception47

end
end ProximityPrize.SubmissionBinaryLower.B6407Prefix
end UnitOfFourthExpSeparate47

-- Source unit FourthExpAngular47.lean
section UnitOfFourthExpAngular47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix
open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6300
local notation (priority := high) "X" => Polynomial.X

variable {L:Type*} [Field L] [CharP L 2]

noncomputable section
namespace Exception47

theorem order_blow {p:BiPoly L} {m:ℕ} (dv:C (X:L[X])^m∣blow p) :
    OrdinaryOrder p m := by
  rw [←map_pow,C_dvd_iff_dvd_coeff] at dv
  intro i j ij
  have v:=dv j
  rw [blow_coeff] at v
  have u:=X_pow_dvd_iff.mp v (i+j) (by omega)
  rwa [coeff_X_pow_mul] at u

theorem dvd_residue {p:BiPoly L} (z:residue p=0) : C (X:L[X])∣p := by
  rw [C_dvd_iff_dvd_coeff]
  intro j
  have k:=congrArg (fun q:L[X]=>q.coeff j) z
  simp only [residue,coeff_map,coe_evalRingHom,coeff_zero] at k
  rw [X_dvd_iff,coeff_zero_eq_eval_zero]
  exact k

theorem dvd_two {v:L[X]} (z:v.eval 0=0) (d:v.derivative.eval 0=0) :
    X^2∣v := by
  obtain ⟨p,h⟩:X∣v := by rw [X_dvd_iff,coeff_zero_eq_eval_zero];exact z
  rw [h,derivative_mul,derivative_X,one_mul,eval_add,eval_mul,eval_X,zero_mul,add_zero] at d
  rw [h,sq]
  exact mul_dvd_mul dvd_rfl (by rw [X_dvd_iff,coeff_zero_eq_eval_zero];exact d)

namespace Site
variable {f h:BiPoly L} (s:Site f h)

theorem joint : residue s.W≠0 ∨ residue s.V≠0 := by
  by_contra! h0
  obtain ⟨w,v⟩:=h0
  have b:s.b.eval 0=0 := by
    rw [s.V0] at v
    simpa [coeff_add,coeff_C_mul_X_pow,coeff_C] using
      congrArg (fun q:L[X]=>q.coeff 2) v
  have c:s.c.eval 0=0 := by
    rw [s.V0,b,map_zero,zero_mul,zero_add] at v
    exact C_eq_zero.mp v
  have db:s.b.derivative.eval 0=0 := by
    rw [s.W0] at w
    simpa [coeff_add,coeff_C_mul_X_pow,coeff_C_mul,coeff_X,coeff_C] using
      congrArg (fun q:L[X]=>q.coeff 3) w
  have dc:s.c.derivative.eval 0=0 := by
    rw [s.W0] at w
    simpa [coeff_add,coeff_C_mul_X_pow,coeff_C_mul,coeff_X,coeff_C] using
      congrArg (fun q:L[X]=>q.coeff 1) w
  have d:C (X:L[X])^2∣s.V := by
    obtain ⟨u,eu⟩:=dvd_two b db
    obtain ⟨r,er⟩:=dvd_two c dc
    refine ⟨C s.a*X^4+C u*X^2+C r,?_⟩
    rw [V,eu,er]
    simp only [map_mul,map_pow]
    ring
  have f5:OrdinaryOrder f 5 := by
    apply order_blow
    have d1:C (X:L[X])^5∣blow s.Kb := by
      rw [s.Wb,show (5:ℕ)=4+1 from rfl,pow_add,pow_one]
      exact mul_dvd_mul dvd_rfl (dvd_residue w)
    have d2:C (X:L[X])^5∣blow (X*s.A) := by
      obtain ⟨u,eu⟩:=d
      rw [map_mul,s.Vb,eu]
      have bx:blow (X:BiPoly L)=C (X:L[X])*X := by simp [blow]
      exact ⟨X*u,by rw [bx];ring⟩
    rw [Kb,map_add] at d1
    exact (dvd_add_left d2).mp d1
  have h5:OrdinaryOrder h 5 := by
    apply order_blow
    rw [s.hb,show (5:ℕ)=3+2 from rfl,pow_add]
    exact mul_dvd_mul dvd_rfl d
  exact s.ex.elim (fun n=>n f5) (fun n=>n h5)

def angular (τ:L) : BiPoly L := s.W+s.V*(C (C τ)*X)
theorem angular_reg : ∃τ:L,residue (s.angular τ)≠0 := by
  by_cases z:residue s.W=0
  · have u:=s.joint.resolve_left (not_not.mpr z)
    refine ⟨1,?_⟩
    unfold residue at z
    rw [angular,map_one,map_one,one_mul,residue,Polynomial.map_add,z,zero_add,
      Polynomial.map_mul,Polynomial.map_X]
    exact mul_ne_zero u X_ne_zero
  exact ⟨0,by simpa only [angular,map_zero,zero_mul,mul_zero,add_zero]⟩

end Site

end Exception47

end
end ProximityPrize.SubmissionBinaryLower.B6407Prefix
end UnitOfFourthExpAngular47

-- Source unit FourthExpFlat47.lean
section UnitOfFourthExpFlat47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix
open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6300
local notation (priority := high) "X" => Polynomial.X

variable {L:Type*} [Field L] [CharP L 2]

noncomputable section
namespace Exception47

namespace Site
variable {f h:BiPoly L} (s:Site f h)

structure Flat where
  d : s.d.eval 0=0
  l : BiPoly L
  eq : s.Kb=C (X:L[X])*l
  τ : L
  reg : residue (s.angular τ)≠0
  α : L
  edge : s.W.eval (C α)≠0
  unit : (residue (s.angular τ)).eval α≠0

theorem flat [Infinite L] (d:s.d.eval 0=0) : Nonempty s.Flat := by
  obtain ⟨τ,r⟩:=s.angular_reg
  obtain ⟨α,e,u⟩:=s.good r
  have z:=s.kr
  rw [d,map_zero,zero_mul] at z
  obtain ⟨l,w⟩:=dvd_residue z
  exact ⟨⟨d,l,w,τ,r,α,e,u⟩⟩

namespace Flat
variable {s:Site f h} (g:s.Flat)
def p : BiPoly L := pencil s.A g.α
def q : BiPoly L := g.l+s.A*(C (C g.τ)*X)
theorem pd : g.p.natDegree=5 := pencil_deg s.Adeg _
theorem ld : g.l.natDegree≤5 := by
  by_cases z:g.l=0
  · rw [z,natDegree_zero];omega
  have v:=s.kd
  rw [g.eq,natDegree_mul (C_ne_zero.mpr X_ne_zero) z,natDegree_C,zero_add] at v
  exact v
theorem qd : g.q.natDegree≤5 := by
  exact (natDegree_add_le _ _).trans (max_le g.ld (natDegree_mul_le.trans
    (by
      have u: (C (C g.τ)*X:BiPoly L).natDegree≤1:=natDegree_mul_le.trans (by simp)
      rw [s.Adeg]
      omega)))

theorem prim : residue g.p≠0 := by
  rw [p,pencil,residue,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
  exact mul_ne_zero (s.prim g.d) (X_sub_C_ne_zero _)

theorem qb : blow g.q=C (X:L[X])^3*s.angular g.τ := by
  have v:=s.Wb
  have z (P:L[X]):blow (C P)=C P := by simp [blow]
  have x:blow (X:BiPoly L)=C (X:L[X])*X := by simp [blow]
  rw [g.eq,map_mul,z] at v
  rw [q,map_add,map_mul,s.Vb,map_mul,z,x,angular]
  apply mul_left_cancel₀ (C_ne_zero.mpr (X_ne_zero (R:=L)))
  linear_combination v

theorem res : resultant g.p g.q 5 5≠0 ∧
    ord (resultant g.p g.q 5 5)+6=ord (resultant f h 5 4) := by
  have e:X^9*resultant s.A g.q 4 5=resultant f h 5 4 := by
    refine Eq.trans ?_ s.res_A
    rw [q,resultant_add_mul_right _ _ _ _ _ (by
      have u: (C (C g.τ)*X:BiPoly L).natDegree≤1:=natDegree_mul_le.trans (by simp)
      omega) s.Adeg.le,g.eq,resultant_C_mul_right]
    ring
  have n:=s.rn
  rw [←e] at n
  have an:=right_ne_zero_of_mul n
  obtain ⟨pn,r⟩:=pencil_res s.Adeg g.qd g.qb g.unit an
  refine ⟨pn,?_⟩
  rw [p,r,←e,ord_mul (pow_ne_zero _ X_ne_zero) an,ord_pow X_ne_zero,ord_X]
  omega

theorem earn (B:ℕ) :
    ∃ t:Trunk (B+4) g.p g.q 3 3,∀P:L[X], Sol B f h P→ P.eval 0=0→
      t.tree.reward P+3=3+ord (h.eval P) := by
  refine s.clip (by decide : 0<3) (by decide) (pencil_blow s.Vb g.α) g.qb g.edge g.unit ?_ B
  intro J e
  rw [angular,eval_add,eval_mul,e]
  exact dvd_add (dvd_mul_right _ _) (dvd_mul_right _ _)

end Flat

end Site

end Exception47

end
end ProximityPrize.SubmissionBinaryLower.B6407Prefix
end UnitOfFourthExpFlat47

-- Source unit FourthExpTangents47.lean
section UnitOfFourthExpTangents47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix
open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6300
local notation (priority := high) "X" => Polynomial.X

variable {L:Type*} [Field L] [CharP L 2]

noncomputable section
namespace Exception47

theorem square {R:Type*} [CommRing R] [CharP R 2] (u:R[X]) :
    derivative (u^2)=0 := by
  rw [sq,derivative_mul,mul_comm u,CharTwo.add_self_eq_zero]

theorem fourth {R:Type*} [CommRing R] [CharP R 2] (u:R[X]) :
    derivative (u^4)=0 := by
  rw [show (4:ℕ)=2*2 from rfl,pow_mul,square]

theorem der_loss {P:L[X]} {n:ℕ} (dv:X^(n+1)∣P) : X^n∣P.derivative := by
  obtain ⟨U,h⟩:=dv
  rw [h,derivative_mul,derivative_pow]
  refine dvd_add (dvd_mul_of_dvd_left ?_ _) (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)
  simp

namespace Site
variable {f h:BiPoly L} (s:Site f h)

theorem Aflat : s.A.derivative=0 := by
  simp only [A,derivative_add,derivative_mul,derivative_C,fourth,square,zero_mul,mul_zero,
    add_zero]

theorem tangent (P:L[X]) : s.Kb.derivative.eval P=X*(s.A.eval P).derivative := by
  rw [s.explicit,A,show (X:BiPoly L)^5=X^4*X by ring,show (X:BiPoly L)^3=X^2*X by ring]
  simp only [derivative_add,derivative_mul,derivative_C,derivative_X,fourth,square,
    zero_mul,mul_zero,add_zero,zero_add,mul_one,eval_add,eval_mul,eval_C,eval_pow,eval_X]
  ring

namespace Flat
variable {s:Site f h} (g:s.Flat)
def slopeUnit (P:L[X]) := P+X*P.derivative+X*(C g.τ*P)

theorem slopeZero (P:L[X]) : (g.slopeUnit P).eval 0=P.eval 0 := by simp [slopeUnit]

theorem eqP {B:ℕ} {P:L[X]} (sol:Sol B f h P) :
    X*g.q.eval P=s.A.eval P*g.slopeUnit P := by
  have v:=s.ksol sol
  rw [g.eq,eval_mul,eval_C] at v
  rw [q,eval_add,eval_mul,eval_mul,eval_C,eval_X,slopeUnit]
  linear_combination v

theorem qprime (P:L[X]) :
    g.q.derivative.eval P=(s.A.eval P).derivative+s.A.eval P*C g.τ := by
  have e:=s.tangent P
  rw [g.eq,derivative_mul,derivative_C,zero_mul,zero_add,eval_mul,eval_C] at e
  have a:=mul_left_cancel₀ X_ne_zero e
  rw [q,derivative_add,derivative_mul,s.Aflat,zero_mul,zero_add,derivative_mul,
    derivative_C,zero_mul,zero_add,derivative_X,mul_one,eval_add,a,eval_mul,eval_C]

theorem pprime (P:L[X]) : g.p.derivative.eval P=s.A.eval P := by
  rw [p,pencil,derivative_mul,s.Aflat,zero_mul,zero_add,derivative_sub,derivative_X,
    derivative_C,sub_zero,mul_one]

theorem prep {B m:ℕ} {P:L[X]} (sol:Sol B f h P)
    (le:m+2≤ ord (h.eval P)) :
    Meets P m g.p ∧ Meets P m g.q := by
  obtain ⟨an,_,r⟩:=s.hsol sol
  have a: X^(m+1)∣s.A.eval P := (ord_iff an _).mp (by omega)
  have b: X^m∣s.A.eval P := (pow_dvd_pow _ (by omega : m≤ m+1)).trans a
  refine ⟨meets _ ?_ ?_,meets _ ?_ ?_⟩
  · rw [p,pencil,eval_mul];exact dvd_mul_of_dvd_left b _
  · rw [g.pprime];exact b
  · have c:=dvd_mul_of_dvd_left a (g.slopeUnit P)
    rw [←g.eqP sol,pow_succ',mul_dvd_mul_iff_left X_ne_zero] at c
    exact c
  rw [g.qprime]
  exact dvd_add (der_loss a) (dvd_mul_of_dvd_left b _)

end Flat

end Site

end Exception47

end
end ProximityPrize.SubmissionBinaryLower.B6407Prefix
end UnitOfFourthExpTangents47

-- Source unit FourthExpNeighbor47.lean
section UnitOfFourthExpNeighbor47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix
open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6300
local notation (priority := high) "X" => Polynomial.X

variable {L:Type*} [Field L] [CharP L 2]

noncomputable section
namespace Exception47

theorem ord_close {u v:L[X]} (un:u≠0) (vn:v≠0) (qn:v-u≠0)
    (lt:ord u< ord (v-u)) : ord v=ord u := by
  apply le_antisymm
  · by_contra! h
    have d : X^(ord u+1)∣v := (ord_iff vn _).mp h
    have e : X^(ord u+1)∣v-u := (ord_iff qn _).mp lt
    have f: X^(ord u+1)∣u := by simpa using dvd_sub d e
    have :=(ord_iff un _).mpr f
    omega
  have d:X^ord u∣u:=(ord_iff un _).mp le_rfl
  have e:X^ord u∣v-u:=(ord_iff qn _).mp lt.le
  exact (ord_iff vn _).mpr (by simpa using dvd_add e d)

theorem Meets.close {P Q:L[X]} {d:ℕ} (dv:X^d∣Q-P) (dp:0< d) {q:BiPoly L}
    (m:Meets P (2*d-1) q) : X^(2*d)∣q.eval Q-q.eval P := by
  obtain ⟨U,V,rfl⟩:=m
  have vd: X∣V.eval Q-V.eval P := by
    obtain ⟨T,e⟩:=X_sub_C_dvd_sub_C_eval (p:=V) (a:=P)
    have r:=congrArg (fun p:BiPoly L=>p.eval Q) e
    simp only [eval_sub,eval_C,eval_mul,eval_X] at r
    rw [r]
    exact dvd_mul_of_dvd_left ((dvd_pow_self _ dp.ne').trans dv) _
  simp only [eval_add,eval_mul,eval_pow,eval_sub,eval_X,eval_C,sub_self,zero_pow (by decide : 2≠0),
    zero_mul,zero_add,add_sub_assoc,←mul_sub]
  apply dvd_add
  · apply dvd_mul_of_dvd_left
    rw [mul_comm 2 d,pow_mul]
    exact pow_dvd_pow_of_dvd dv 2
  have z:=mul_dvd_mul (dvd_refl ((X:L[X])^(2*d-1))) vd
  rw [←pow_succ,show 2*d-1+1=2*d by omega] at z
  exact z

theorem unit_nonzero {p:L[X]} (n:p.eval 0≠0) : p≠0 := by
  intro z;rw [z,eval_zero] at n;contradiction

namespace Site
variable {f h:BiPoly L} (s:Site f h)

namespace Flat
variable {s:Site f h} (g:s.Flat)

theorem same {B:ℕ} {P Q:L[X]} (sol:Sol B f h P) (nz:P.eval 0≠0)
    (toq:Sol B f h Q) (qz:Q.eval 0≠0) (d:s.d.eval 0=0) :
    Q.eval 0=P.eval 0 := by
  have an:=(s.bad d sol nz).1
  have r:=(s.miss sol nz).2
  have u:=(s.miss toq qz).2
  rw [d,zero_mul,add_zero] at r u
  have eq:=mul_left_cancel₀ an (add_right_cancel (u.trans r.symm))
  have vv : (Q.eval 0-P.eval 0)^2=0 := by
    rw [sub_eq_add_neg,CharTwo.neg_eq,add_pow_char _ _ 2,eq,CharTwo.add_self_eq_zero]
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero vv)

theorem Achange (P Q:L[X]) (z:(Q-P).eval 0=0) (n:Q-P≠0) (b:s.b.eval 0≠0) :
    s.A.eval Q-s.A.eval P≠0 ∧ ord (s.A.eval Q-s.A.eval P)=2*ord (Q-P) := by
  have a:s.A.eval Q-s.A.eval P=(Q-P)^2*(s.a*(Q-P)^2+s.b) := by
    simp only [A,eval_add,eval_mul,eval_C,eval_pow,eval_X]
    have e:(Q-P)^2=Q^2+P^2 := by rw [sub_eq_add_neg,CharTwo.neg_eq,add_pow_char _ _ 2]
    rw [e]
    simp only [sub_eq_add_neg,CharTwo.neg_eq]
    linear_combination -(s.a*Q^2*P^2-X^2*s.c)*CharTwo.two_eq_zero (R:=L[X])
  have u:(s.a*(Q-P)^2+s.b).eval 0≠0 := by simpa [z] using b
  rw [a,ord_mul (pow_ne_zero _ n) (unit_nonzero u),ord_pow n,ord_unit u,add_zero]
  exact ⟨mul_ne_zero (pow_ne_zero _ n) (unit_nonzero u),rfl⟩

end Flat

end Site

end Exception47

end
end ProximityPrize.SubmissionBinaryLower.B6407Prefix
end UnitOfFourthExpNeighbor47

-- Source unit FourthExpPrefix47.lean
section UnitOfFourthExpPrefix47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix
open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6300
local notation (priority := high) "X" => Polynomial.X

variable {L:Type*} [Field L] [CharP L 2]

noncomputable section
namespace Exception47

namespace Site
variable {f h:BiPoly L} (s:Site f h)

namespace Flat
variable {s:Site f h} (g:s.Flat)

include g in
theorem jointPrefix {B:ℕ} {P Q:L[X]} (sol:Sol B f h P) (nz:P.eval 0≠0)
    (toq:Sol B f h Q) (qz:Q.eval 0≠0) :
    X^((ord (h.eval P)+1)/2)∣Q-P ∧ ord (h.eval Q)=ord (h.eval P) := by
  by_cases n:Q-P=0
  · have :=sub_eq_zero.mp n
    exact ⟨by rw [n];exact dvd_zero _,by rw [this]⟩
  have sm:=same sol nz toq qz g.d
  have z:(Q-P).eval 0=0 := by rw [eval_sub,sm,sub_self]
  have dp:0< ord (Q-P) := (ord_iff n 1).mpr
    (by rw [pow_one,X_dvd_iff,coeff_zero_eq_eval_zero];exact z)
  have dv:X^ord (Q-P)∣Q-P := (ord_iff n _).mp le_rfl
  obtain ⟨cn,r⟩:=Achange P Q z n (s.bad g.d sol nz).2.1
  obtain ⟨an,_,u⟩:=s.hsol sol
  obtain ⟨bn,_,v⟩:=s.hsol toq
  have lt:ord (s.A.eval P)< ord (s.A.eval Q-s.A.eval P) := by
    by_contra! h
    obtain ⟨_,me⟩:=g.prep (m:=2*ord (Q-P)-1) sol (by omega)
    have d1:=mul_dvd_mul (dvd_refl (X:L[X])) (me.close dv dp)
    rw [←pow_succ',mul_sub,g.eqP toq,g.eqP sol] at d1
    have d2:X^(2*ord (Q-P)+1)∣s.A.eval P*(g.slopeUnit Q-g.slopeUnit P) := by
      rw [pow_succ]
      apply mul_dvd_mul ((ord_iff an _).mp (by omega))
      rw [X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,g.slopeZero,g.slopeZero,sm,sub_self]
    have w:(g.slopeUnit Q).eval 0≠0 := by rw [g.slopeZero];exact qz
    have dn:=(mul_ne_zero cn (unit_nonzero w))
    have d3:X^(2*ord (Q-P)+1)∣(s.A.eval Q-s.A.eval P)*g.slopeUnit Q := by
      convert dvd_sub d1 d2 using 1
      ring
    have le:=(ord_iff dn _).mpr d3
    rw [ord_mul cn (unit_nonzero w),ord_unit w] at le
    omega
  exact ⟨(pow_dvd_pow _ (show (ord (h.eval P)+1)/2≤ ord (Q-P) by omega)).trans dv,
    by rw [v,u,ord_close an bn cn lt]⟩

theorem pack {B:ℕ} {P:L[X]} (sol:Sol B f h P) (nz:P.eval 0≠0) :
    ∃a:Pack (B+4) g.p g.q,a.mass≤2 ∧
    a.sq+4+ord (h.eval P)%2=2*ord (h.eval P) := by
  have le:=(s.bad g.d sol nz).2.2
  by_cases eq:ord (h.eval P)=2
  · exact ⟨Pack.nil _ _ _,by simp [Pack.nil,Pack.mass],by simp [Pack.nil,Pack.sq,eq]⟩
  obtain ⟨t,c,m,v,ad,st⟩:=tower (B+4+1) P (ord (h.eval P)-2) (by omega)
    (by have :=sol.cap;omega)
  obtain ⟨p,q⟩:=g.prep (m:=ord (h.eval P)-2) sol (by omega)
  let a:Pack (B+4) g.p g.q := Pack.one ad (st _ p) (st _ q) (by rw [c];exact nz)
  refine ⟨a,?_,?_⟩
  · simpa only [a,Pack.mass,Pack.one,List.map_singleton,List.sum_singleton] using m
  simp only [a,Pack.sq,Pack.one,List.map_singleton,List.sum_singleton]
  omega

theorem off (B:ℕ) :
    ∃a:Pack (B+4) g.p g.q,∃e:Deck L,a.mass≤2 ∧ Off B f h e ∧ e.cost≤9425^2*(a.sq+4) := by
  by_cases bad:∃P:L[X],Sol B f h P ∧ P.eval 0≠0
  · obtain ⟨P,sol,nz⟩:=bad
    obtain ⟨a,m,v⟩:=g.pack sol nz
    obtain ⟨e,c,k,w,_⟩:=rope_deck P (ord (h.eval P))
    refine ⟨a,e,m,⟨?_,?_⟩,by omega⟩
    · intro j hj r eq
      obtain ⟨_,h⟩:=k _ hj
      exact nz (List.cons.inj (h.symm.trans eq)).1
    intro Q toq qz
    obtain ⟨d,r⟩:=g.jointPrefix sol nz toq qz
    obtain ⟨u,b⟩:=w Q d
    rw [r,u]
    omega
  obtain ⟨e,c,k,_⟩:=bare (∅:Finset L) (by simp)
  refine ⟨Pack.nil _ _ _,e,by simp [Pack.nil,Pack.mass],
    ⟨k,fun P sol nz=>False.elim (bad ⟨P,sol,nz⟩)⟩,?_⟩
  rw [c,Finset.card_empty,mul_zero]
  exact Nat.zero_le _

include g in
theorem solve [Infinite L] (B:ℕ) : Goal B f h := by
  obtain ⟨t,fit⟩:=g.earn B
  obtain ⟨a,e,m,o,c⟩:=g.off B
  have u:=t.budget a 5 5 (by decide) (by decide) g.pd.le g.qd g.res.1
    (Or.inl ⟨g.prim,by omega⟩)
  apply t.cover o (Or.inl rfl) fit
  rw [if_pos rfl]
  change t.tree.squareMass+a.sq≤ ord _ at u
  have :=g.res.2
  omega
end Flat

include s in
theorem solve [Infinite L] (B:ℕ) : Goal B f h := by
  by_cases h:s.d.eval 0=0
  · obtain ⟨g⟩:=s.flat h
    exact g.solve B
  exact s.separated B h

end Site

end Exception47

end
end ProximityPrize.SubmissionBinaryLower.B6407Prefix
end UnitOfFourthExpPrefix47

-- Source unit FourthExpRecenter47.lean
section UnitOfFourthExpRecenter47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix
open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6300
local notation (priority := high) "X" => Polynomial.X

variable {L:Type*} [Field L] [CharP L 2]

noncomputable section
namespace Exception47

def relabel (y:L) : List L→ List L
  | []=>[]
  | a::r=>(a+y)::r

theorem relabel_inv (y:L) (r:List L) : relabel (-y) (relabel y r)=r := by
  cases r <;> simp [relabel]

theorem relabel_match (y:L) (r:List L) (P:L[X]) :
    keyMatches (relabel y r) P ↔ keyMatches r (P-C y) := by
  cases r with
  | nil => exact iff_of_true (fun i=>Fin.elim0 i) (fun i=>Fin.elim0 i)
  | cons a r =>
    have e:sectionTail (P-C y)=sectionTail P := by
      apply Polynomial.ext
      intro i
      rw [sectionTail_coeff,sectionTail_coeff,coeff_sub,coeff_C]
      simp
    rw [relabel,matches_cons,matches_cons,e,eval_sub,eval_C,eq_sub_iff_add_eq]

theorem translate (d:Deck L) (y:L) :
    ∃e:Deck L,e.cost=d.cost ∧
    ∀P:L[X],e.reward P=d.reward (P-C y) ∧ e.count P=d.count (P-C y) := by
  let e:Deck L:=⟨d.keys.image (relabel y),fun k=>d.wt (relabel (-y) k),by
    intro k hk
    obtain ⟨r,h,rfl⟩:=Finset.mem_image.mp hk
    have :=d.pos r h
    cases r
    · contradiction
    exact List.cons_ne_nil _ _,by
    intro k hk
    obtain ⟨r,h,rfl⟩:=Finset.mem_image.mp hk
    rw [relabel_inv]
    exact d.unit _ h⟩
  have inj:Function.Injective (relabel y):=Function.LeftInverse.injective (relabel_inv y)
  refine ⟨e,?_,?_⟩
  · simp only [Deck.cost,e,Finset.sum_image inj.injOn,relabel_inv]
  intro P
  simp only [Deck.reward,Deck.count,e,Finset.sum_image inj.injOn,relabel_inv,relabel_match,and_self]

theorem order_shift {P:L[X]} (pn:P≠0) (x:L) : ord (taylor x P)=rootMultiplicity x P := by
  have tn : taylor x P≠0 := fun z => pn ((taylorEquiv x).injective (by simpa using z))
  have e (m : ℕ) : m≤ ord (taylor x P) ↔ m≤ rootMultiplicity x P := by
    rw [ord_iff tn,le_rootMultiplicity_iff pn]
    exact taylor_power_dvd _ _ _
  exact le_antisymm ((e _).mp le_rfl) ((e _).mpr le_rfl)

theorem swap (f h:BiPoly L) : resultant h f 4 5=resultant f h 5 4 := by
  simpa only [show (-1 : L[X])^(4*5:ℕ)=1 by norm_num,one_mul] using
    (resultant_comm h f 4 5)

theorem shift_res (f h:BiPoly L) (x y:L) (fc:f.natDegree≤5) (hc:h.natDegree=4) :
    resultant (shiftBi x y f) (shiftBi x y h) 5 4=taylor x (resultant f h 5 4) := by
  rw [←swap,shift_resultant_exact_left h f x y 4 5 hc fc,swap]
  simp [taylor_apply,add_comm]

end Exception47

end
end ProximityPrize.SubmissionBinaryLower.B6407Prefix
end UnitOfFourthExpRecenter47

-- Source unit FourthException47.lean
section UnitOfFourthException47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix
open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6300
local notation (priority := high) "X" => Polynomial.X

variable {L:Type*} [Field L] [CharP L 2]

noncomputable section

open Exception47

theorem exception_sharp47 [Infinite L] (B:ℕ) (f h:BiPoly L) (x y:L)
    (fc:f.natDegree≤5) (hc:h.natDegree=4) (rn:resultant f h 5 4≠0)
    (hr:residue (shiftBi x y h)=0) (fr:residue (shiftBi x y f)≠0)
    (fo:OrdinaryOrder (shiftBi x y f) 3) (ho:OrdinaryOrder (shiftBi x y h) 3)
    (ko:OrdinaryOrder (corrected (shiftBi x y f) (shiftBi x y h)) 5)
    (ex:¬OrdinaryOrder (shiftBi x y f) 5 ∨ ¬OrdinaryOrder (shiftBi x y h) 5)
    (he:∀j,j%2=1 → (shiftBi x y h).coeff j=0)
    (fe:∀j,(shiftBi x y f).coeff (2*j+1)=((shiftBi x y h).coeff (2*j)).derivative)
    (ec:∀j,((shiftBi x y f).coeff (2*j)).derivative=0) :
    ∃(d:Deck L)(c:ℕ), c≤20000 ∧
      d.cost + 2*9425^2 ≤ 9425^2*rootMultiplicity x (resultant f h 5 4)+42256^2+
        6*42256*9425+2*100000*c ∧
      ∀P:L[X],h.eval P≠0 → f.eval P=h.eval P*P.derivative → rootMultiplicity x (h.eval P)≤ B → 
      9425*rootMultiplicity x (h.eval P)+(if P.eval x=y then 42256 else 0)+c≤ d.reward (taylor x P) ∧
      d.count (taylor x P)≤ rootMultiplicity x (h.eval P)+2 := by

  have er:=shift_res f h x y fc hc
  have n:resultant (shiftBi x y f) (shiftBi x y h) 5 4≠0 := by
    rw [er]
    exact fun z=>rn ((taylorEquiv x).injective (by simpa using z))
  obtain ⟨s⟩:=site _ _ ((shift_degree f x y).le.trans fc) ((shift_degree h x y).trans hc)
    n hr fr fo ho ko ex he fe ec
  obtain ⟨d,c,r⟩:=s.solve B
  obtain ⟨e,co,eq⟩:=translate d y
  refine ⟨e,0,Nat.zero_le _,?_,?_⟩
  · rw [co,mul_zero,add_zero]
    rw [er,order_shift rn] at c
    exact c
  intro P hn graph le
  have a:=shifted_eval P h x y
  have un:(shiftBi x y h).eval (taylor x P-C y)≠0 := by
    rw [a]
    exact fun z=>hn ((taylorEquiv x).injective (by simpa using z))
  have b:=shifted_eval P f x y
  have sl:Sol B (shiftBi x y f) (shiftBi x y h) (taylor x P-C y) := by
    refine ⟨un,?_,by rw [a,order_shift hn];exact le⟩
    rw [a,b,graph,taylor_mul,taylor_derivative,derivative_sub,derivative_C,sub_zero]
  have z:=r _ sl
  have y0:(taylor x P-C y).eval 0=0 ↔ P.eval x=y := by
    simp [taylor_apply,eval_comp,sub_eq_zero]
  rw [a,order_shift hn,if_congr y0 rfl rfl] at z
  rw [add_zero,(eq _).1,(eq _).2]
  exact z

theorem exception_deck47 [Infinite L] (B:ℕ) (f h:BiPoly L) (x y:L)
    (fc:f.natDegree≤5) (hc:h.natDegree=4) (rn:resultant f h 5 4≠0)
    (hr:residue (shiftBi x y h)=0) (fr:residue (shiftBi x y f)≠0)
    (fo:OrdinaryOrder (shiftBi x y f) 3) (ho:OrdinaryOrder (shiftBi x y h) 3)
    (ko:OrdinaryOrder (corrected (shiftBi x y f) (shiftBi x y h)) 5)
    (ex:¬OrdinaryOrder (shiftBi x y f) 5 ∨ ¬OrdinaryOrder (shiftBi x y h) 5)
    (he:∀j,j%2=1 → (shiftBi x y h).coeff j=0)
    (fe:∀j,(shiftBi x y f).coeff (2*j+1)=((shiftBi x y h).coeff (2*j)).derivative)
    (ec:∀j,((shiftBi x y f).coeff (2*j)).derivative=0) :
    ∃(d:Deck L)(c:ℕ), c≤20000 ∧
      d.cost + 2*9425^2 ≤ 9425^2*rootMultiplicity x (resultant f h 5 4)+42256^2+
        6*42256*9425+2*100000*c + 13500000 ∧
      ∀P:L[X],h.eval P≠0 → f.eval P=h.eval P*P.derivative → rootMultiplicity x (h.eval P)≤ B → 
      9425*rootMultiplicity x (h.eval P)+(if P.eval x=y then 42256 else 0)+c≤ d.reward (taylor x P) ∧
      d.count (taylor x P)≤ rootMultiplicity x (h.eval P)+2 := by

  obtain ⟨d,c,u,v,r⟩:=exception_sharp47 B f h x y fc hc rn hr fr fo ho ko ex he fe ec
  exact ⟨d,c,u,le_trans v (Nat.le_add_right _ _),r⟩

end
end ProximityPrize.SubmissionBinaryLower.B6407Prefix
end UnitOfFourthException47

-- Source unit FourthSphereScalar47.lean
section UnitOfFourthSphereScalar47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
open Polynomial B6401ContactKerD B6401KerDOrders B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X

variable {D:KerD45Data}

theorem ex_ready47 (ct:ChartNative47 D) : ExceptionReady47 D := by
  intro i two az
  obtain ⟨fib,fo,ho,ko,ex⟩:=ct.two i two
  have hr : residue (sh D i)=0 := by rw [fib,az,map_zero]
  obtain ⟨d,c,_,sc,r⟩:=exception_deck47 (H D) (f D) (h D) (x i) (y D i)
    ct.fc ct.hc ct.rn hr (ct.fr i hr) fo ho ko ex (ct.hodd i) (ct.fe i) (ct.ec i)
  have zz : zero D i=0:=by simp [zero,flag,two]
  have oo : one D i=0:=by simp [one,flag,two]
  have tt : three D i=0:=by simp [three,flag,two]
  have ee : exceptional D i=1:=by simp [exceptional,flag,two,az]
  refine ⟨d,c,?_,?_,?_⟩
  · rw [zz,oo,tt,ee]
    unfold resultant47
    omega
  · intro hm; exact ((Finset.mem_filter.mp hm).2.2 az).elim
  · rintro P ⟨_,pn,eq⟩ cap
    obtain ⟨g,b⟩:=r P pn eq cap
    rw [zz,oo,tt,ee]
    unfold hit flag
    split_ifs at * <;> omega


theorem scalar47 (ct:ChartNative47 D) (kcap:∀i,D.k i≤3) (ar:Area D)
    (S:Finset (L[X])) (deg:∀P∈S,P.natDegree≤1048575)
    (graph:∀P∈S,(f D).eval P=(h D).eval P*P.derivative)
    (hn:∀P∈S,(h D).eval P≠0)
    (many:∀P∈S,1479141≤(Finset.univ.filter fun i=>P.eval (x i)=y D i).card) :
    S.card≤90000010000 :=
  scalarReady47 ct (ex_ready47 ct) kcap ar S deg graph hn many

theorem scalarK47 (ct:ChartNative47 D) (kcap:∀i,D.k i≤3) (ar:Area D)
    (S:Finset (K[X])) (deg:∀P∈S,P.natDegree≤1048575)
    (graph:∀P∈S,D.f0.eval P=D.f1.eval P*P.derivative)
    (hn:∀P∈S,D.f1.eval P≠0)
    (many:∀P∈S,1479141≤(Finset.univ.filter fun i=>P.eval (BinaryIRSProfile.domain i)=D.y i).card) :
    S.card≤90000010000 :=
  scalarKReady47 ct (ex_ready47 ct) kcap ar S deg graph hn many

end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
end UnitOfFourthSphereScalar47

-- Source unit FourthCaseData47.lean
section UnitOfFourthCaseData47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}


attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
namespace Family47
variable {S : Finset K} {q : ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}

def Route47 (D:KerD45Data) := ∃s : KerD45Syzygy D, GTame47 s ∨ AbInput47 s

structure Pin (f:Family47 S q) (w:f.Rich) (g:Model u₀ u₁ q) (P:K→ K[X]) (Az:K→ Finset I) where
  d : ∀z∈S, NativeAt g z (P z) (Az z)
  route : ∀z h, Route47 (d z h).D
  side : (∀z h, ∃s : KerD45Syzygy (d z h).D, GTame47 s) ∨
    (∀z h, ∃s : KerD45Syzygy (d z h).D, AbInput47 s)
  chart : ∀z h, ChartNative47 (d z h).D
  area : ∀z h, Sphere47.Area (d z h).D
  kcap : ∀z h i,(d z h).D.k i ≤ 3
  a : ∀z h, f.a z=(d z h).D.gj 2
  b : ∀z h, f.H*f.b z=(d z h).D.gj 1
  c : ∀z h, f.c z=(d z h).D.gj 0
  m0 : ∀z h, w.M0 z=Mi (d z h).D 0
  m1 : ∀z h, w.M1 z=Mi (d z h).D 1
  m2 : ∀z h, w.M2 z=Mi (d z h).D 2
  msg : ∀z h, w.P z=(d z h).D.P
  high : ∀z h, f.H=loc (nativeHighSites (d z h).D)

def Pin.restrict (x:Pin f w g P Az) {U:Finset K} (sub:U⊆S) :
    Pin (f.restrict sub) (w.restrict sub) g P Az :=
  ⟨fun z h => x.d z (sub h),fun z h => x.route z (sub h),
    x.side.imp (fun t z h => t z (sub h)) (fun t z h => t z (sub h)),
    fun z h => x.chart z (sub h),fun z h => x.area z (sub h),fun z h => x.kcap z (sub h),
    fun z h => x.a z (sub h),fun z h => x.b z (sub h),fun z h => x.c z (sub h),
    fun z h => x.m0 z (sub h),fun z h => x.m1 z (sub h),fun z h => x.m2 z (sub h),
    fun z h => x.msg z (sub h),fun z h => x.high z (sub h)⟩

theorem Pin.eq (x:Pin f w g P Az) (z:K) (h:z∈S) : w.P z = P z :=
  (x.msg z h).trans (x.d z h).message

theorem pinned (hq:q=1∨q=2) (win:ResidualWindow g) (hs:S.Nonempty)
    (clean : ∀z∈S,N47.Clean g z)
    (lab : (∀z∈S,Labels47 g P Az (@GTame47) z) ∨ (∀z∈S,Labels47 g P Az (@AbInput47) z)) :
    ∃f:Family47 S q,f.Hard∧f.Wider∧(f.GHard47∨f.AbHard47)∧∃w:f.Rich, Nonempty (Pin f w g P Az) := by
  have start : ∃ T:KerD45Data → Prop, ((∀D,T D→∃s:KerD45Syzygy D,GTame47 s) ∨
      (∀D,T D→∃s:KerD45Syzygy D,AbInput47 s)) ∧ ∃ f : Family47 S q, f.Hard ∧ f.Wider ∧ (f.GHard47∨f.AbHard47) ∧
      ∃ r : f.Rich,∀z∈S,∃d:NativeAt g z (P z) (Az z),
      T d.D ∧ f.a z=d.D.gj 2 ∧ f.H*f.b z=d.D.gj 1 ∧ f.c z=d.D.gj 0 ∧
      r.M0 z=Mi d.D 0 ∧ r.M1 z=Mi d.D 1 ∧ r.M2 z=Mi d.D 2 ∧ r.P z=d.D.P ∧
      f.H=loc (nativeHighSites d.D) := by
    rcases lab with gl|al
    · obtain ⟨f,h,b,l,r,m⟩:=nativeHardG47 (g:=g) (P:=P) (Az:=Az) hq win.height hs (fun D=>∃s:KerD45Syzygy D, GTame47 s)
        (fun z hz => by obtain ⟨d,s,t⟩:=gl z hz; exact ⟨d,s,t.1,s,t⟩)
      exact ⟨(fun D=>∃s:KerD45Syzygy D, GTame47 s), .inl (fun _ x=>x),f,h,b,.inl l,r,m⟩
    · obtain ⟨f,h,b,l,r,m⟩:=nativeHardAb47 (g:=g) (P:=P) (Az:=Az) hq win.height hs (fun D=>∃s:KerD45Syzygy D, AbInput47 s)
        (fun z hz => by obtain ⟨d,s,t⟩:=al z hz; exact ⟨d,s,t,s,t⟩)
      exact ⟨(fun D=>∃s:KerD45Syzygy D, AbInput47 s), .inr (fun _ x=>x),f,h,b,.inr l,r,m⟩
  obtain ⟨T,side,f,hard,wide,l,w,pp⟩:=start
  choose d tag a b c m0 m1 m2 msg high using pp
  have route (z:K) (h:z∈S) : Route47 (d z h).D := by
    rcases side with a|b
    · obtain ⟨s,t⟩:=a _ (tag z h)
      exact ⟨s,.inl t⟩
    · obtain ⟨s,t⟩:=b _ (tag z h)
      exact ⟨s,.inr t⟩
  refine ⟨f,hard,wide,l,w,⟨d,route,side.imp (fun t z h=>t _ (tag z h)) (fun t z h=>t _ (tag z h)),
    fun z h=>N47.chart47 (d z h) (clean z h),?_,?_,
    a,b,c,m0,m1,m2,msg,high⟩⟩
  · intro z hz
    obtain ⟨s,t|l⟩:=route z hz
    · exact Sphere47.Area.g47 t.1 t.2
    · exact Sphere47.Area.ab47 l
  · intro z hz i
    rw [(d z hz).orders]
    exact BinaryOrderCap.order_le_three (by decide) _ _ g.fc g.F g.eq g.irreducible g.slope g.degree (g.ord i)

end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthCaseData47

-- Source unit FourthLinearImage47.lean
section UnitOfFourthLinearImage47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}


attribute [local irreducible] Ndom
set_option maxHeartbeats 1300000
namespace Family47
open Matrix
variable {S : Finset K} {q : ℕ} (f : Family47 S q)

noncomputable section
namespace LinearJet
variable {f} (j : f.LinearJet)

namespace Pencil
variable {j} (p : j.Pencil)

open Twin
namespace Reduced
variable {p} (v:p.Reduced)


namespace Equiv
variable {v} {w:f.Rich} (u:v.Equiv w)

def numer (y:K) := p.r u.z*v.t*w.P y+v.u u.z y

def denom (_u:v.Equiv w) (y:K) := p.r y*v.t

theorem dn {y:K} (hy:y∈u.V) : u.denom y≠0 := mul_ne_zero (u.good y hy).rn v.tn
theorem dn0 : u.denom u.z≠0 := mul_ne_zero u.hz.rn v.tn

theorem cohort (y:K) (hy:y∈u.V) :
    ∃R D E:K[X], R≠0 ∧ ∀a∈u.V, u.numer a*u.denom y=u.numer y*u.denom a →
      R*w.P a=D+C (a^q)*E := by
  let R:=p.r u.z*v.t
  let D:=u.numer y*v.t*p.r₀-u.denom y*C (u.z^q)*v.V
  let E:=u.numer y*v.t*p.r₁-u.denom y*v.V
  refine ⟨R*u.denom y,D,E,mul_ne_zero u.dn0 (u.dn hy),?_⟩
  intro a _ e
  change (R*w.P a+(C (u.z^q)+C (a^q))*v.V)*u.denom y=
      u.numer y*((p.r₀+C (a^q)*p.r₁)*v.t) at e
  unfold D E
  linear_combination e

theorem den_degree (wide:f.Wider) {y:K} (hy:y∈u.V) :
    (u.denom y).natDegree≤99290 := by
  exact natDegree_mul_le.trans (Nat.add_le_add (p.rr y (u.good y hy)) (v.td wide u.hz))

theorem num_degree (wide:f.Wider) {y:K} (hy:y∈u.V) :
    (u.numer y).natDegree≤(u.denom y).natDegree+1058576 := by
  have ud:=v.ud wide u.hz (u.good y hy) (u.same y hy)
  have pd:=w.pd y (u.good y hy).mem
  have t:=natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le (p:=p.r u.z) (q:=v.t))
    (le_refl (w.P y).natDegree))
  unfold numer denom
  rw [natDegree_mul (u.good y hy).rn v.tn,←u.same y hy]
  exact (natDegree_add_le _ _).trans (by omega)

end Equiv
end Reduced
end Pencil
end LinearJet
end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthLinearImage47

-- Source unit FourthPencilData47.lean
section UnitOfFourthPencilData47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}



attribute [local irreducible] Ndom
set_option maxHeartbeats 900000
namespace Family47
open Matrix
variable {S : Finset K} {q : ℕ} (f : Family47 S q)

noncomputable section
namespace LinearJet
variable {f} (j : f.LinearJet)

namespace Pencil
variable {j} (p : j.Pencil)

open Twin
namespace Reduced
variable {p} (v:p.Reduced)

theorem equiv_clean47 (w:f.Rich) (wide:f.Wider) (hq:q=1∨q=2) (u:p.FlatFamily) :
    ∃e:v.Equiv w, IsCoprime (p.r e.z) Ndom := by
  have sz := u.size
  have cost := u.loss
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (by omega : 0< u.U.card)
  have nx : p.xh x≠0 := mul_ne_zero (j.hn x (u.good x hx).mem) (u.good x hx).rn
  obtain ⟨W,sub,szW,cop⟩ := p.clean hq u.U _ nx
  have := p.xhd (u.good x hx)
  have nn : Ndom≠0 := by
    intro e
    simpa [e] using locator_degree
  obtain ⟨L,sl,szl,cl⟩ := p.clean hq W Ndom nn
  rw [locator_degree] at szl
  obtain ⟨z,hzL⟩ := Finset.card_pos.mp (by omega : 0< L.card)
  have hz' := sl hzL
  have hz := sub hz'
  have zg := u.good z hz
  have reg := p.regular_of z x (u.flat z hz x hx) (cop z hz')
  have solve (T:Finset K) (sub:T⊆u.U) (sz:48000000≤ T.card) (loss:S.card≤ T.card+22000000)
      (ce:∀y∈T,v.cE w z y=0) : ∃e:v.Equiv w, IsCoprime (p.r e.z) Ndom :=
    ⟨⟨z,T,sz,loss,zg,reg,fun y hy => u.good y (sub hy),fun y hy => u.same z hz y (sub hy),
      fun y hy => u.flat z hz y (sub hy),ce,fun y hy => v.azero w wide zg
       (u.good y (sub hy)) (u.same z hz y (sub hy)) (u.flat z hz y (sub hy)) (ce y hy)⟩,cl z hzL⟩
  by_cases all : ∀y∈u.U,v.cE w z y=0
  · exact solve u.U Finset.Subset.rfl (by omega) (by omega) all
  push Not at all
  obtain ⟨t,ht,et⟩ := all
  obtain ⟨a⟩ := v.ratio w zg (u.good t ht) (u.same z hz t ht) (u.flat z hz t ht)
  obtain ⟨T,st,szT,ct⟩ := p.clean hq u.U _ (a.dn et)
  have := a.dsmall wide
  apply solve T st (by omega) (by omega)
  intro y hy
  obtain ⟨b⟩ := v.ratio w zg (u.good y (st hy)) (u.same z hz y (st hy)) (u.flat z hz y (st hy))
  by_contra n
  exact b.not_two a wide reg (ct y hy) n

end Reduced
end Pencil
end LinearJet
end

theorem linear_clean47 (hq:q=1∨q=2) (sz:100000000≤ S.card) (hard:f.Hard) (wide:f.Wider)
    (lin:f.Linear) : ∃ U:Finset K,∃sub:U⊆S,S.card≤ U.card+30000000 ∧ ∃j:(f.restrict sub).LinearJet,∃p:j.Pencil,
      ∃v:p.Reduced,∀w:(f.restrict sub).Rich, ∃e:v.Equiv w, IsCoprime (p.r e.z) Ndom := by
  obtain ⟨U,sub,s,loss,⟨j⟩⟩ := f.linearJet hq sz lin
  obtain ⟨p⟩ := j.pencil (hard.restrict sub) (by omega)
  obtain ⟨u⟩ := p.flatFamily (hard.restrict sub) hq s
  obtain ⟨v⟩ := p.reduced
  exact ⟨U,sub,loss,j,p,v,fun w => v.equiv_clean47 w (wide.restrict sub) hq u⟩

end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthPencilData47
