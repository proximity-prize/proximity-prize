import ProximityPrize.SubmissionBinaryLower.BlockDarbouxNearBill51
import ProximityPrize.SubmissionBinaryLower.FourthJetSlope49
import ProximityPrize.SubmissionBinaryLower.FourthJetShadow49
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxTiltPeak51
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxReflectPay51
set_option autoImplicit false
section
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 470000
set_option maxRecDepth 5200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49

open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
local notation (priority := high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
set_option linter.unusedSectionVars false
variable {g:Curve L} {m:Measure L} {B:ℕ}

namespace Curve

theorem initialFour51 {u q:L[X]} {i:ℕ} (h:cut q i):
    (u*q).coeff i=u.eval 0*q.coeff i:=by
   obtain ⟨r,rfl⟩:=h
   rw [mul_left_comm u]
   have d (p:L[X]):(X^i*p).coeff i=p.eval 0:=by
     simpa only [zero_add,coeff_zero_eq_eval_zero] using coeff_X_pow_mul p i 0
   rw [d,d,eval_mul]

theorem scaleFour51 {P:BiPoly L} (h:OrdinaryOrder P 4) (q:L[X])
    (i j:ℕ) (l:i+j=4):
    ((C q*P).coeff j).coeff i=q.eval 0*(P.coeff j).coeff i:=by
   rw [coeff_C_mul]
   exact initialFour51 ((coef_ord h j).down (by omega))

theorem vanishFour51 {P:BiPoly L} (h:OrdinaryOrder P 4)
    (hy:∀j,j%2=1→ P.coeff j=0):
    OrdinaryOrder (dXBi P) 4:=by
   intro i j ij
   rw [coeff_dXBi,coeff_derivative]
   by_cases e:i+1+j<4
   · rw [h _ _ e,zero_mul]
   by_cases v:j%2=1
   · rw [hy j v,coeff_zero,zero_mul]
   have c:(i+1)%2=0:=by omega
   rw [←Nat.cast_succ,CharTwo.natCast_eq_mod,c,Nat.cast_zero,mul_zero]

theorem tilted51 (a:g.Core 4) {δ U V:L[X]} (dn:δ.eval 0 ≠0) (un:U.eval 0=0)
   (eq:C δ*g.f+C V*g.h=C U*dXBi g.h+X*(C δ*dXBi g.h)):
    ∃z:L,OrdinaryOrder (g.f+C (C z)*g.h) 5:=by
   refine ⟨V.eval 0/δ.eval 0,?_⟩
   have o:=vanishFour51 a.ph (by
     intro j h
     have w:j≠4:=by omega
     have v:j≠2:=by omega
     have s:j≠0:=by omega
     simp [Curve.h,coeff_C,s,v,w])
   intro i j ij
   rw [coeff_add,coeff_add,coeff_C_mul,coeff_C_mul]
   by_cases r:i+j<4
   · rw [a.pf i j r,a.ph i j r,mul_zero,zero_add]
   have l:i+j=4:=by omega
   have ep:=congrArg (fun P:BiPoly L=>(P.coeff j).coeff i) eq
   simp only [coeff_add,scaleFour51 a.pf _ _ _ l,scaleFour51 a.ph _ _ _ l,
       scaleFour51 o _ _ _ l,un,zero_mul,zero_add] at ep
   have kill:((X*(C δ*dXBi g.h)).coeff j).coeff i=0:=by
     cases j with
     | zero=>simp
     | succ j=>
       rw [coeff_X_mul,coeff_C_mul]
       apply X_pow_dvd_iff.mp (dvd_mul_of_dvd_right (coef_ord o j) δ)
       omega
   rw [kill] at ep
   apply mul_left_cancel₀ dn
   rw [mul_zero,mul_add,←mul_assoc,mul_div_cancel₀ _ dn]
   exact ep

theorem dxEqFour51 (g:Curve L):g.f.derivative=dXBi g.h:=by
   apply AddMonoidAlgebra.ext;apply Finsupp.ext
   intro k
   rw [coeff_derivative,coeff_dXBi,←Nat.cast_succ,CharTwo.natCast_eq_mod]
   by_cases e:k≤4
   · interval_cases k <;> norm_num [Curve.f,Curve.h,coeff_add,coeff_C_mul_X_pow,coeff_C,
       coeff_C_mul,coeff_X,CharTwo.two_eq_zero] <;> ring_nf
   have x:k≠4:=by omega
   have y:k≠2:=by omega
   have z:k≠0:=by omega
   have t:k.succ≠5:=by omega
   have u:k.succ≠4:=by omega
   have v:k.succ≠3:=by omega
   have w:k.succ≠2:=by omega
   have p:k.succ≠1:=by omega
   simp [Curve.f,Curve.h,coeff_add,coeff_C_mul_X_pow,coeff_C,coeff_C_mul,coeff_X,
     x,y,z,t,u,v,w,p]

theorem onFour51 (a:g.Core 4) (ha:g.a.eval 0 ≠0) {δ U V:L[X]} (un:U.eval 0=0)
   (pole:δ.eval 0=0→ V.eval 0 ≠0)
   (eq:C δ*g.f+C V*g.h=C U*dXBi g.h+X*(C δ*dXBi g.h)):
    ∃z:L,OrdinaryOrder (g.f+C (C z)*g.h) 5:=by
   refine tilted51 a ?_ un eq
   intro q
   have ep:=congrArg (fun P:BiPoly L=>(P.coeff 4).eval 0) eq
   simp only [coeff_add,coeff_C_mul,coeff_X_mul,eval_add,eval_mul,q,un,zero_mul,zero_add] at ep
   have h:g.h.coeff 4=g.a:=by simp [Curve.h]
   rw [h] at ep
   exact mul_ne_zero (pole q) ha ep

end Curve
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
end
end
section
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 470000
set_option maxRecDepth 5200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49

open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
local notation (priority := high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
set_option linter.unusedSectionVars false
variable {g:Curve L} {m:Measure L} {B:ℕ}

namespace Factors
variable (f:Factors g m) (s:g.Sect B)

theorem quartic51 [Infinite L] (a:g.Core 4) (ha:g.a.eval 0≠0)
    (t:∃l₀:L,OrdinaryOrder (g.f+C (C l₀)*g.h) 5) (i:Fin 4):
    5≤ f.F i:=by
   obtain ⟨z,hz⟩:=t
   have a0:g.a≠0:=by intro e;simp [e] at ha
   have hn:g.h≠0:=by
     intro e
     have ne:=congrArg (fun p:BiPoly L=>p.coeff 4) e
     simp [Curve.h] at ne
     exact a0 ne
   have b:=f.cap
   rw [ite_eq_right a0,rootMultiplicity_eq_zero ha,Nat.cast_zero] at b
   have v:=f.h_shadow hn a.ph
   have e:1≤ m.depth (f.θ i):=by
     have q:=Finset.add_sum_erase (Finset.univ:Finset (Fin 4))
        (fun j=>m.depth (f.θ j)) (Finset.mem_univ i)
     have u:=Finset.sum_le_sum (s:=(Finset.univ:Finset (Fin 4)).erase i)
        (fun j _=>m.depth_hi (f.θ j))
     rw [Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ i),
       Finset.card_univ,Fintype.card_fin] at u
     norm_num at u v
     linarith
   have l:=m.depth_price (f.θ i) _ hz (lt_of_lt_of_le zero_lt_one e)
   rw [Polynomial.map_add,Polynomial.map_mul,eval_add,eval_mul,f.root,mul_zero,add_zero] at l
   have h:=l.bound (f.fn i)
   rw [F]
   norm_num at h
   linarith [min_le_left (0:ℝ) (m.val (f.θ i))]
end Factors

namespace Curve.Sect
open Forest
variable (s:g.Sect B)

theorem wfeeQuartic51 (z:ℝ) (n:ℕ) (np:1≤ n):
    s.wfee51 1 n z=6*s.fee n z-s.m 0*frac 0 z:=by
   induction n,np using Nat.le_induction with
   | base=>simp [wfee51,fee,pay51];ring
   | succ n le ih=>
     have v:s.wfee51 1 (n+1) z=s.wfee51 1 n z+(pay51 1 n:ℝ)*((s.m n:ℝ)*frac n z):=
       Finset.sum_range_succ _ _
     rw [v,s.fee_step,ih,pay51,ite_eq_right (not_lt.mpr le)]
     push_cast
     ring

theorem capQuartic51 (z:ℝ) (zp:0≤ z) {d:ℕ} (a:s.m 0=4) (b:s.m 1≤ d) (lo:d≤2):
    s.fee B z≤4+(d:ℝ)*(z-1):=by
   have q (j:ℕ):s.m (j+1)≤ d:=by
     induction j with
     | zero=>exact b
     | succ j ih=>simpa using (s.conc (j+1+1) (Nat.succ_pos _)).trans (by simpa)
   have h (j:ℕ):s.M (j+1)≤4+d*j:=by
     induction j with
     | zero=>simp [←s.step,a]
     | succ j ih=>
       rw [←s.step,Nat.mul_succ]
       have:=q j
       omega
   rw [mul_sub,mul_one,←add_sub_assoc,add_sub_right_comm]
   refine s.fee_le zp (by positivity) ?_
   intro j
   cases j with
   | zero=>have l:(d:ℝ)≤2:=by exact_mod_cast lo
           simp only [s.zero,Nat.cast_zero,mul_zero,add_zero]
           linarith
   | succ j=>
     push_cast
     have:=h j
     have c:(s.M (j+1):ℝ)≤4+d*(j:ℝ):=by exact_mod_cast this
     linarith
end Curve.Sect

namespace Factors
variable (f:Factors g m) (s:g.Sect B)

theorem basicQuartic51 [Infinite L] (a:g.Core 4) (ha:g.a.eval 0≠0)
    (t:∃l₀:L,OrdinaryOrder (g.f+C (C l₀)*g.h) 5)
    {d:ℕ} (dd:d≤2) (sm:∀s:g.Sect B,s.P.eval 0=0→ s.m 1≤ d)
    (i:Fin 4):
    s.wfee51 1 B (m.dist s.P (f.θ i))+(if d≤1 then 2 else 1)≤5*f.F i:=by
   let z:=m.dist s.P (f.θ i)
   have big:=f.quartic51 a ha t i
   by_cases zero:B=0
   · simp [Curve.Sect.wfee51,zero];split_ifs <;> linarith
   change s.wfee51 _ _ z+_≤_
   have l:1≤ B:=by omega
   rw [s.wfeeQuartic51 z B l]
   have cap:s.m 0≤4:=by
     have b:=s.ca 1
     have c:g.a≠0:=by intro e;simp [e] at ha
     rw [Curve.Sect.a,ordB,ite_eq_right c,rootMultiplicity_eq_zero ha] at b
     simpa [Curve.Sect.m] using b
   have nn:0≤ z:=m.dist_nn _ _
   rcases le_total z 1 with lo|hi
   · have k:=s.low51 l (by simpa:z≤((1:ℕ):ℝ))
     rw [k,s.fee_step]
     have ff:frac 0 z=z:=by simp [frac,min_eq_right lo,min_eq_left nn]
     rw [ff]
     have le:=mul_le_mul_of_nonneg_right (by exact_mod_cast cap:(s.m 0:ℝ)≤4) nn
     rw [show s.fee 0 z=0 by simp [Curve.Sect.fee]]
     split_ifs <;> linarith
   by_cases e:s.m 0=0
   · have k (j:ℕ):s.m j=0:=by
       induction j with
       | zero=>exact e
       | succ j ih=>have r:=s.conc (j+1) (Nat.succ_pos j);simp [ih] at r;exact r
     have b:s.fee B z=0:=by simp [Curve.Sect.fee,k]
     rw [b,e,Nat.cast_zero,zero_mul,sub_zero]
     split_ifs <;> linarith
   have fit:s.P.eval 0=0:=by
     have av:=s.leR 1
     rw [Curve.Sect.m,s.zero,Nat.sub_zero,Nat.zero_add] at e
     have h:=s.cutR.down (show 1≤ s.r by omega)
     obtain ⟨_,u,v⟩:=Curve.h_cuts a.ph
     have cu:=u.down (show 1≤4-2 by decide)
     have cv:=v.down (show 1≤4 by decide)
     rw [cut,pow_one,X_dvd_iff,coeff_zero_eq_eval_zero] at cu cv h
     rw [g.h_eval,eval_add,eval_add,eval_mul,eval_pow,eval_mul,cu,cv,zero_mul,add_zero,add_zero] at h
     exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h).resolve_left ha)
   have k:=a.first s fit
   have b:=s.capQuartic51 z nn k (sm s fit) dd
   have h:s.fee B z+z-1≤ f.F i:=f.gain s i (by change 0< z;linarith)
   have ff:frac 0 z=1:=by simp [frac,min_eq_left hi,min_eq_left nn]
   rw [ff,k]
   interval_cases d <;> norm_num at b ⊢ <;> linarith
end Factors

namespace Curve.Forest
variable (p:Forest g B) (f:Factors g m)
include f in
theorem four51 [Infinite L] (a:g.Core 4) (ha:g.a.eval 0≠0)
    (t:∃l₀:L,OrdinaryOrder (g.f+C (C l₀)*g.h) 5)
    {d:ℕ} (dd:d≤2) (sm:∀s:g.Sect B,s.P.eval 0=0→ s.m 1≤ d):
    (∑j∈Finset.range B,pay51 1 j*∑s∈p.S j,(s.m j)^2)+4*(if d≤1 then 2 else 1) ≤
      5*(resultant g.f g.h 5 4).rootMultiplicity 0:=by
   have vert:(∑s∈p.S 0,(s.m 0:ℝ))≤5:=by
     have h:(∑s∈p.S 0,s.m 0)≤5:=by
       have u:=Sect.head_sum p.hp (p.S 0) (p.row 0).inj
       unfold firstCap at u;split_ifs at u <;> omega
     exact_mod_cast h
   let c:ℕ:=if d≤1 then 2 else 1
   have root (i:Fin 4):(∑j∈Finset.range B,pay51 1 j*p.root m (f.θ i) j)+c≤5*f.F i:=by
     by_cases active:p.all51.Nonempty
     · obtain ⟨s,_,_,bound⟩:=p.best51 f 1 i active
       apply le_trans (add_le_add_left bound c)
       simpa only [c,Nat.cast_ite,Nat.cast_ofNat,Nat.cast_one] using f.basicQuartic51 s a ha t dd sm i
     have empty (j:ℕ) (hj:j∈Finset.range B):p.S j=∅:=by
       apply Finset.not_nonempty_iff_eq_empty.mp
       rintro ⟨s,hs⟩
       exact active ⟨s,Finset.mem_biUnion.mpr ⟨j,hj,hs⟩⟩
     rw [Finset.sum_eq_zero (fun j hj=>by simp [root,empty j hj])]
     have cc:(c:ℝ)≤2:=by exact_mod_cast (show c≤2 by unfold c;split <;> omega)
     linarith [f.quartic51 a ha t i]
   have h:=(p.flow51 f 1 p.unmarked51)
   rw [p.base51 f 1 (by decide),←Finset.sum_mul] at h
   have v:=mul_le_mul_of_nonneg_right vert f.zero
   have q:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>root i)
   rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
     Fintype.card_fin,nsmul_eq_mul] at q
   have y:(∑j∈Finset.range B,pay51 1 j*p.E j) +4*c≤
       5*((resultant g.f g.h 5 4).rootMultiplicity 0:ℝ):=by
     rw [f.many]
     unfold Factors.F at q
     simp only [Nat.cast_ofNat] at q
     split_ifs at h <;> linarith [f.zero]
   unfold E at y
   exact_mod_cast y
#print axioms four51
end Curve.Forest
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
end
end
section
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 470000
set_option maxRecDepth 5200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49

open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
local notation (priority := high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
set_option linter.unusedSectionVars false
variable {g:Curve L} {m:Measure L} {B:ℕ}

namespace Measure
theorem min44 {x y z:Ext L} (u:x+y=z) (xn:x≠0) (yn:y≠0) (zn:z≠0):
    m.val x=m.val y∨m.val x=m.val z∨m.val y=m.val z:=by
   have b {a b c:Ext L} (eq:a+b=c) (nz:c≠0):min (m.val a) (m.val b)≤ m.val c:=by
     have h:m.low (a+b) (min (m.val a) (m.val b)):=m.add (.inr (min_le_left _ _)) (.inr (min_le_right _ _))
     rw [eq] at h;exact h.bound nz
   have h:=b u zn
   have k:=b (show y+z=x by rw [←u,add_left_comm,CharTwo.add_self_eq_zero,add_zero]) xn
   have e:=b (show x+z=y by rw [←u,←add_assoc,CharTwo.add_self_eq_zero,zero_add]) yn
   rw [min_le_iff] at h k e
   rcases h with h|h<;> rcases k with k|k<;> rcases e with e|e<;>
    first|exact .inl (by linarith)|exact .inr (.inl (by linarith))|exact .inr (.inr (by linarith))
end Measure
namespace Factors
variable (f:Factors g m) (s:g.Sect B)

theorem quarter44 (ha:g.a.eval 0≠0) (i:Fin 4):
   m.dist s.P (f.θ i)≤5/4∨3/2≤ m.dist s.P (f.θ i):=by
   by_contra! h
   let t:=emb L s.P+f.θ i
   have tn:t≠0:=f.away s i
   have v:=congrArg (fun p:BiPoly L=>(p.map (emb L)).eval t) s.shift_h
   simp only [Polynomial.map_mul,Polynomial.map_add,Polynomial.map_C,Polynomial.map_X,Polynomial.map_pow,
     Polynomial.map_comp,eval_comp,eval_mul,eval_add,eval_C,eval_X,eval_pow] at v
   rw [show emb L s.P+t=f.θ i by unfold t;rw [←add_assoc,CharTwo.add_self_eq_zero,zero_add],f.root,add_assoc] at v
   have e:emb L g.a*t^4+emb L g.b*t^2=emb L (g.h.eval s.P):=by
      exact (add_eq_zero_iff_eq_neg.mp (by rw [add_comm];exact v.symm)).trans (CharTwo.neg_eq _)
   have a0:g.a≠0:=by intro e;simp [e] at ha
   have an:=(_root_.map_ne_zero_iff _ (Measure.injective (L:=L))).mpr a0
   have cn:=(_root_.map_ne_zero_iff _ (Measure.injective (L:=L))).mpr s.good
   change 5/4< max 0 (m.val t)∧max 0 (m.val t)<3/2 at h
   have b1:=(lt_max_iff.mp h.1).resolve_left (by norm_num)
   have b2:=(max_lt_iff.mp h.2).2
   have c4:m.val (emb L g.a*t^4)=4*m.val t:=by
     rw [m.prod an (pow_ne_zero _ tn),m.pol a0,rootMultiplicity_eq_zero ha,
        show t^4=t^2*t^2 by ring,m.prod (pow_ne_zero _ tn) (pow_ne_zero _ tn),sq,m.prod tn tn]
     push_cast;ring
   have bad {n:ℕ} (a:4*m.val t=(n:ℝ)):False:=by
     have i:(5:ℝ)< n:=by linarith
     have j:(n:ℝ)<6:=by linarith
     have c:(5:ℕ)< n:=by exact_mod_cast i
     have d:n<6:=by exact_mod_cast j
     omega
   by_cases bn:g.b=0
   · rw [bn,map_zero,zero_mul,add_zero] at e
     rw [e,m.pol s.good] at c4
     exact bad c4.symm
   have b0:=(_root_.map_ne_zero_iff _ (Measure.injective (L:=L))).mpr bn
   have k:=(Measure.min44 (m:=m) e (mul_ne_zero an (pow_ne_zero _ tn)) (mul_ne_zero b0 (pow_ne_zero _ tn)) cn)
   rw [c4,m.prod b0 (pow_ne_zero _ tn),sq,m.prod tn tn,m.pol bn,m.pol s.good] at k
   have de (n:ℕ):(n:ℝ)≤2∨3≤(n:ℝ):=by
     exact_mod_cast (show n≤2∨3≤ n by omega)
   rcases k with k|k|k
   · rcases de (g.b.rootMultiplicity 0) with u|u<;> linarith
   · exact bad k
   have de' (i j:ℕ):(i:ℝ)≤ j+2∨(j:ℝ)+3≤ i:=by
     exact_mod_cast (show i≤ j+2∨j+3≤ i by omega)
   rcases de' (rootMultiplicity 0 (g.h.eval s.P)) (g.b.rootMultiplicity 0) with u|u<;> linarith

end Factors
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
end
end
section
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 5200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49

open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
local notation (priority := high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
set_option linter.unusedSectionVars false
variable {g:Curve L} {m:Measure L} {B:ℕ}

namespace Curve.Sect
open Forest
variable (s:g.Sect B)

theorem capQuartic44 (z:ℝ) (zp:0≤ z) {d:ℕ} (a:s.m 0=4) (b:s.m 1≤ d) (lo:d≤4):
    s.fee B z≤4+(d:ℝ)*(z-1):=by
   have q (j:ℕ):s.m (j+1)≤ d:=by
     induction j with
     | zero=>exact b
     | succ j ih=>simpa using (s.conc (j+1+1) (Nat.succ_pos _)).trans (by simpa)
   have h (j:ℕ):s.M (j+1)≤4+d*j:=by
     induction j with
     | zero=>simp [←s.step,a]
     | succ j ih=>
       rw [←s.step,Nat.mul_succ]
       have:=q j
       omega
   rw [mul_sub,mul_one,←add_sub_assoc,add_sub_right_comm]
   refine s.fee_le zp (by positivity) ?_
   intro j
   cases j with
   | zero=>have l:(d:ℝ)≤4:=by exact_mod_cast lo
           simp only [s.zero,Nat.cast_zero,mul_zero,add_zero]
           linarith
   | succ j=>
     push_cast
     have:=h j
     have c:(s.M (j+1):ℝ)≤4+d*(j:ℝ):=by exact_mod_cast this
     linarith
end Curve.Sect

namespace Factors
variable (f:Factors g m) (s:g.Sect B)

theorem basicQuartic44 [Infinite L] (a:g.Core 4) (ha:g.a.eval 0≠0)
    (t:∃l₀:L,OrdinaryOrder (g.f+C (C l₀)*g.h) 5)
    {d:ℕ} (dd:d≤4) (sm:∀s:g.Sect B,s.P.eval 0=0→ s.m 1≤ d)
    (i:Fin 4):
    5*s.wfee51 1 B (m.dist s.P (f.θ i))+(if d≤1 then 10 else if d=2 then 7 else if d=3 then 2 else 1)≤25*f.F i:=by
   let z:=m.dist s.P (f.θ i)
   have big:=f.quartic51 a ha t i
   by_cases zero:B=0
   · simp [Curve.Sect.wfee51,zero];split_ifs <;> linarith
   change 5*s.wfee51 _ _ z+_≤_
   have l:1≤ B:=by omega
   rw [s.wfeeQuartic51 z B l]
   have cap:s.m 0≤4:=by
     have b:=s.ca 1
     have c:g.a≠0:=by intro e;simp [e] at ha
     rw [Curve.Sect.a,ordB,ite_eq_right c,rootMultiplicity_eq_zero ha] at b
     simpa [Curve.Sect.m] using b
   have nn:0≤ z:=m.dist_nn _ _
   rcases le_total z 1 with lo|hi
   · have k:=s.low51 l (by simpa:z≤((1:ℕ):ℝ))
     rw [k,s.fee_step]
     have ff:frac 0 z=z:=by simp [frac,min_eq_right lo,min_eq_left nn]
     rw [ff]
     have le:=mul_le_mul_of_nonneg_right (by exact_mod_cast cap:(s.m 0:ℝ)≤4) nn
     rw [show s.fee 0 z=0 by simp [Curve.Sect.fee]]
     split_ifs <;> linarith
   by_cases e:s.m 0=0
   · have k (j:ℕ):s.m j=0:=by
       induction j with
       | zero=>exact e
       | succ j ih=>have r:=s.conc (j+1) (Nat.succ_pos j);simp [ih] at r;exact r
     have b:s.fee B z=0:=by simp [Curve.Sect.fee,k]
     rw [b,e,Nat.cast_zero,zero_mul,sub_zero]
     split_ifs <;> linarith
   have fit:s.P.eval 0=0:=by
     have av:=s.leR 1
     rw [Curve.Sect.m,s.zero,Nat.sub_zero,Nat.zero_add] at e
     have h:=s.cutR.down (show 1≤ s.r by omega)
     obtain ⟨_,u,v⟩:=Curve.h_cuts a.ph
     have cu:=u.down (show 1≤4-2 by decide)
     have cv:=v.down (show 1≤4 by decide)
     rw [cut,pow_one,X_dvd_iff,coeff_zero_eq_eval_zero] at cu cv h
     rw [g.h_eval,eval_add,eval_add,eval_mul,eval_pow,eval_mul,cu,cv,zero_mul,add_zero,add_zero] at h
     exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h).resolve_left ha)
   have k:=a.first s fit
   have b:=s.capQuartic44 z nn k (sm s fit) dd
   have h:s.fee B z+z-1≤ f.F i:=f.gain s i (by change 0< z;linarith)
   have ff:frac 0 z=1:=by simp [frac,min_eq_left hi,min_eq_left nn]
   rw [ff,k]
   have ds:z≤5/4∨3/2≤ z:=f.quarter44 s ha i
   interval_cases d <;> norm_num at b ⊢ <;> first|linarith|rcases ds with u|u<;> linarith
end Factors

namespace Curve.Forest
variable (p:Forest g B) (f:Factors g m)
include f in
theorem four44 [Infinite L] (a:g.Core 4) (ha:g.a.eval 0≠0)
    (t:∃l₀:L,OrdinaryOrder (g.f+C (C l₀)*g.h) 5)
    {d:ℕ} (dd:d≤4) (sm:∀s:g.Sect B,s.P.eval 0=0→ s.m 1≤ d):
    5*(∑j∈Finset.range B,pay51 1 j*∑s∈p.S j,(s.m j)^2)+4*(if d≤1 then 10 else if d=2 then 7 else if d=3 then 2 else 1) ≤
      25*(resultant g.f g.h 5 4).rootMultiplicity 0:=by
   have vert:(∑s∈p.S 0,(s.m 0:ℝ))≤5:=by
     have h:(∑s∈p.S 0,s.m 0)≤5:=by
       have u:=Sect.head_sum p.hp (p.S 0) (p.row 0).inj
       unfold firstCap at u;split_ifs at u <;> omega
     exact_mod_cast h
   let c:ℕ:=if d≤1 then 10 else if d=2 then 7 else if d=3 then 2 else 1
   have root (i:Fin 4):5*(∑j∈Finset.range B,pay51 1 j*p.root m (f.θ i) j)+c≤25*f.F i:=by
     by_cases active:p.all51.Nonempty
     · obtain ⟨s,_,_,bound⟩:=p.best51 f 1 i active
       apply le_trans (add_le_add_left (mul_le_mul_of_nonneg_left bound (show (0:ℝ)≤5 by norm_num)) c)
       simpa only [c,Nat.cast_ite,Nat.cast_ofNat,Nat.cast_one] using f.basicQuartic44 s a ha t dd sm i
     have empty (j:ℕ) (hj:j∈Finset.range B):p.S j=∅:=by
       apply Finset.not_nonempty_iff_eq_empty.mp
       rintro ⟨s,hs⟩
       exact active ⟨s,Finset.mem_biUnion.mpr ⟨j,hj,hs⟩⟩
     rw [Finset.sum_eq_zero (fun j hj=>by simp [root,empty j hj])]
     have cc:(c:ℝ)≤10:=by exact_mod_cast (show c≤10 by unfold c;split_ifs <;> omega)
     linarith [f.quartic51 a ha t i]
   have h:=(p.flow51 f 1 p.unmarked51)
   rw [p.base51 f 1 (by decide),←Finset.sum_mul] at h
   have v:=mul_le_mul_of_nonneg_right vert f.zero
   have q:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>root i)
   rw [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,
     Fintype.card_fin,nsmul_eq_mul] at q
   have y:5*(∑j∈Finset.range B,pay51 1 j*p.E j) +4*c≤
       25*((resultant g.f g.h 5 4).rootMultiplicity 0:ℝ):=by
     rw [f.many]
     unfold Factors.F at q
     simp only [Nat.cast_ofNat] at q
     split_ifs at h <;> linarith [f.zero]
   unfold E at y
   exact_mod_cast y
#print axioms four44
end Curve.Forest
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
end
end
section
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 5200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49

open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
local notation (priority := high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
set_option linter.unusedSectionVars false

namespace Curve
variable {g:Curve L} {B:ℕ} (a:Core g 4)
include a in
theorem slopeSpecial51:
    ∃q:L[X],q≠0∧q.natDegree≤(if g.a.eval 0=0 then 4 else 5) ∧
      ∀s:g.Sect B,s.P.eval 0=0→(X-C (s.P.coeff 1))^(s.m 1+1)∣q:=by
  have t:OrdinaryOrder (corrected g.f g.h) 5:=by
    intro i j ij
    rw [corrected,coeff_add,coeff_C_mul,coeff_add]
    have w:(X*(g.f.coeff j)).coeff i=0:=by
      cases i with
      | zero=> simp
      | succ i=>rw [coeff_X_mul];exact a.pf i j (by omega)
    rw [w,zero_add]
    cases j with
    | zero=>simp
    | succ j=>rw [coeff_X_mul];exact a.ph i j (by omega)
  obtain ⟨w,h⟩:=blow_divisible _ _ t
  have n:=reduced_nonzero_of_exact _ _ _ t (tangent_exact a.pf a.ph a.ex) h
  refine ⟨_,n,?_,fun s v=>slope_order s v (a.first s v) h⟩
  have cap:=reduced_degree_le _ _ _ h
  split_ifs with ha
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j lj
    by_cases v:5< j
    · exact coeff_eq_zero_of_natDegree_lt (cap.trans_lt v)
    have u:j=5:=by omega
    subst j
    have d:(X:L[X])^5*(corrected g.f g.h).coeff 5=(X:L[X])^5*w.coeff 5:=by
      simpa only [blow_coeff,←C_pow,coeff_C_mul] using congrArg (fun T:BiPoly L=>T.coeff 5) h
    have e:=mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) d
    rw [coeff_map]
    change (w.coeff 5).eval 0=0
    rw [←e,corrected,coeff_add,coeff_C_mul,coeff_X_mul,eval_add,eval_mul,eval_X,
      zero_mul,zero_add]
    simpa [Curve.h] using ha
  exact cap

include a in
theorem slopeSum51 (S:Finset (g.Sect B)) (z:∀s∈S,s.P.eval 0=0)
   (inj:Set.InjOn (fun s:g.Sect B=>s.key 1) ↑S):
   (∑s∈S,(s.m 1+1))≤(if g.a.eval 0=0 then 4 else 5):=by
   obtain ⟨q,qn,hq,dvd⟩:=slopeSpecial51 (B:=B) a
   have one (s t:g.Sect B) (hs:s∈S) (ht:t∈S) (ne:s≠t):
       s.P.coeff 1≠t.P.coeff 1:=by
      intro eq
      apply ne
      apply inj hs ht
      simp [Sect.key,List.ofFn_succ,coeff_zero_eq_eval_zero,z s hs,z t ht,eq]
   have pd:(∏s∈S,(X-C (s.P.coeff 1))^(s.m 1+1))∣q:=by
     apply Finset.prod_dvd_of_coprime _ (fun s hs=>dvd s (z s hs))
     intro i hi j hj ne
     exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
       (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (one i j hi hj ne)))).pow
   have cap:=(natDegree_le_of_dvd pd qn).trans hq
   rw [natDegree_prod _ _ (fun z _=>pow_ne_zero _ (X_sub_C_ne_zero _))] at cap
   simpa only [natDegree_pow,natDegree_X_sub_C,mul_one] using cap

#print axioms slopeSum51
end Curve
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
end
end
section
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 470000
set_option maxRecDepth 5200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49

open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
local notation (priority := high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
set_option linter.unusedSectionVars false
variable {g:Curve L} {m:Measure L} {B:ℕ}

namespace Curve.Forest
open ProximityPrize.SubmissionBinaryLower.Darboux51.Sections51.Grove

def limb51 (plan:Bool) (j:ℕ):ℕ:=
  let t:=tStep true 2 (4+j)
  let r:=rRate 2 (4+j)
  fee (if plan then 43 else 44) 6 3
    (if plan then 21+6*(4+j)+t else 20+8*(4+j)) t r

def disc51 (j:ℕ):ℕ:=if 4≤ j then 58850 else if 3≤ j then 55000 else if 2≤ j then 26000 else 0
theorem limbBound51 (j:ℕ) (h:j≤4):
    145*limb51 false j+263*limb51 true j+disc51 j ≤
      117504*(j+1)+58752*j^2:=by
   interval_cases j <;> decide +kernel

theorem faceBound51:
    145*fee 0 0 0 44 6 3+263*fee 0 0 0 43 6 3=1892812:=by decide +kernel

variable (p:Forest g B) (f:Factors g m)
theorem limbCost51 (a:g.Core 4) (S:Finset (g.Sect B))
    (z:∀s∈S,s.P.eval 0=0)
    (inj:Set.InjOn (fun s:g.Sect B=>s.key 1) ↑S):
    145*(∑s∈S,limb51 false (s.m 1))+263*(∑s∈S,limb51 true (s.m 1))+
      (∑s∈S,disc51 (s.m 1))≤117504*(if g.a.eval 0=0 then 4 else 5)+
       58752*∑s∈S,(s.m 1)^2:=by
   have slope:=slopeSum51 a S z inj
   have loc (s:g.Sect B) (h:s∈S):=
     limbBound51 (s.m 1) ((s.conc 1 (by decide)).trans (by simpa using (a.first s (z s h)).le))
   have v:=Finset.sum_le_sum loc
   rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
      ←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum] at v
   omega

private theorem finish51 {hd₀ hd₁ t₀ t₁ s E v r u P:ℕ}
   (h:145*hd₀+263*hd₁=1892812)
   (b:145*t₀+263*t₁+s≤117504*P+58752*v)
   (k:E≤5*r)
   (extra:P≤4 ∨(P=5∧(u=1400∨E+8≤5*r∨(E+5≤5*r∧26000≤ s)∨(E+2≤5*r∧55000≤ s)∨(E+1≤5*r∧58850≤ s)))):
   145*(hd₀+t₀)+263*(hd₁+t₁)+9792*E≤408*(3992+120*16+u)+58752*v+48960*r:=by omega

include p f in
theorem fourCharge51 [Infinite L] (a:g.Core 4) (off:Bool)
    (on:off=false→ g.a.eval 0≠0→∃z:L,OrdinaryOrder (g.f+C (C z)*g.h) 5)
    (S:Finset (g.Sect B)) (z:∀s∈S,s.P.eval 0=0)
    (inj:Set.InjOn (fun s:g.Sect B=>s.key 1) ↑S)
    (cover:∀s:g.Sect B,s.P.eval 0=0→2≤ s.m 1→∃r∈S,r.key 1=s.key 1):
    145*(fee 0 0 0 44 6 3+∑s∈S,limb51 false (s.m 1))+
    263*(fee 0 0 0 43 6 3+∑s∈S,limb51 true (s.m 1))+
    9792*(∑j∈Finset.range B,pay51 1 j*∑s∈p.S j,(s.m j)^2) ≤
      408*(3992+120*16+(if off then 1400 else 0))+
      58752*(∑s∈S,(s.m 1)^2)+48960*(resultant g.f g.h 5 4).rootMultiplicity 0:=by
   have h:=limbCost51 a S z inj
   have head:=faceBound51
   have base:=p.simple51 f
   apply finish51 head h base
   by_cases ha:g.a.eval 0=0
   · exact Or.inl (by simp [ha])
   rw [ite_eq_right ha]
   refine Or.inr ⟨rfl,?_⟩
   by_cases active:off=false
   case neg=> exact Or.inl (by cases off <;> first | contradiction | rfl)
   have save (s:g.Sect B) (v:s.P.eval 0=0) (k:2≤ s.m 1):
       disc51 (s.m 1) ≤ ∑r∈S,disc51 (r.m 1):=by
     obtain ⟨r,hr,q⟩:=cover s v k
     rw [←r.same_m s q]
     exact Finset.single_le_sum (f:=fun r:g.Sect B=>disc51 (r.m 1)) (fun _ _=>Nat.zero_le _) hr
   by_cases c₁:∀s:g.Sect B,s.P.eval 0=0→ s.m 1≤1
   · have k:=p.four44 f a ha (on active ha) (by decide:1≤4) c₁
     exact Or.inr (Or.inl (by norm_num at k;omega))
   push_neg at c₁
   obtain ⟨s,v,l⟩:=c₁
   have gain:=save s v l
   rw [disc51] at gain
   by_cases c₂:∀s:g.Sect B,s.P.eval 0=0→ s.m 1≤2
   · have k:=p.four44 f a ha (on active ha) (by decide:2≤4) c₂
     exact Or.inr (Or.inr (Or.inl ⟨by norm_num at k;omega,by split_ifs at gain <;> omega⟩))
   push_neg at c₂
   obtain ⟨r,rv,rk⟩:=c₂
   have extra:=save r rv (by omega)
   rw [disc51] at extra
   by_cases c₃:∀s:g.Sect B,s.P.eval 0=0→ s.m 1≤3
   · have k:=p.four44 f a ha (on active ha) (by decide:3≤4) c₃
     exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by norm_num at k;omega,by split_ifs at extra <;> omega⟩)))
   push_neg at c₃
   obtain ⟨b,bv,bk⟩:=c₃
   have last:=save b bv (by omega)
   rw [disc51,ite_eq_left (show 4≤ b.m 1 from bk)] at last
   have max₄ (s:g.Sect B) (v:s.P.eval 0=0):s.m 1≤4:=by
     simpa using ((s.conc 1 (by decide)).trans (by simpa using (a.first s v).le:s.m (1-1)≤4))
   have k:=p.four44 f a ha (on active ha) (le_refl 4) max₄
   exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by norm_num at k;omega,last⟩)))
#print axioms fourCharge51
end Curve.Forest
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
end
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section

open B6401ContactKerD

open FifthJet
namespace Sections51
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:Hasse (FractionRing K[X])}
variable (N:Native (F:=K) d)

open Jet51
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p

open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]

namespace Grove

open B6407Prefix.Jet49
local notation (priority := high) "X" => Polynomial.X
variable {v:Curve K} {cap:ℕ}

open B6401KerDOrders B6407Prefix
variable {grid off:Bool} {n:ℕ}
namespace Stands
variable (w:Stands v cap grid n off) (a:Scene v cap h f)
open B6407Prefix.Jet49.Curve.Forest

variable {m:Measure K} (F:Factors v m)

theorem perSecond:
    w.premiumBase 1=58752*(∑s∈w.hitSet 1,(s.m 1)^2):=by
  simp only [premiumBase,budget,Finset.mul_sum,show pay51 1 1=6 by decide]
  apply Finset.sum_congr rfl
  intros;ring

theorem cohort (s:v.Sect cap) (hs:s∈w.hitSet 0) (hn:n=3):
    w.hitSet 1=w.p.cohort51 s:=by
  obtain ⟨ft,fit,_,_⟩:=w.firstStatus s hs
  have z:w.added 1=∅:=by
    apply Finset.not_nonempty_iff_eq_empty.mp
    rintro ⟨t,ht⟩
    have:=(w.zero 1 t ht).2.2;omega
  ext t
  simp [hitSet,all,z,cohort51,Curve.Layer.children,Curve.Sect.key0,fit51,ft,fit]

end Stands

end Grove

end Sections51

end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 160000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section

open B6401ContactKerD

open FifthJet
namespace Sections51
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:Hasse (FractionRing K[X])}
variable (N:Native (F:=K) d)

open Jet51
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p

open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]

namespace Grove

open B6407Prefix.Jet49
local notation (priority := high) "X" => Polynomial.X
variable {v:Curve K} {cap:ℕ}

open B6401KerDOrders B6407Prefix
variable {grid off:Bool} {n:ℕ}
namespace Stands
variable (w:Stands v cap grid n off) (a:Scene v cap h f)
open B6407Prefix.Jet49.Curve.Forest

variable {m:Measure K} (F:Factors v m)

include F in
theorem triple [Infinite K] (s:v.Sect cap) (hs:s∈w.hitSet 0) (hn:n=3):
    w.balanced:=by
  subst n
  obtain ⟨ft,fit,eq,_⟩:=w.firstStatus s hs
  subst grid
  have mem:s∈w.p.S 0:=by
    rcases Finset.mem_union.mp (Finset.mem_filter.mp hs).1 with u|u
    · exact u
    have:=(w.zero 0 s u).2.2;omega
  have q:=gridMarked w.u s (Finset.mem_filter.mp hs).2 eq
  have core:=(w.u.2.2.2 rfl).1
  have b:=w.p.correct51 F s q mem fit core.pf core.ph
  rw [←w.cohort s hs rfl] at b
  have sc:w.premiumCost 1≤48960*(∑s∈w.hitSet 1,(s.m 1)^2):=by
    rw [premiumCost,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro t ht
    obtain ⟨ta,tk⟩:=Finset.mem_filter.mp ht
    exact w.second t ta tk (markedLevel w.u t tk)
  obtain ⟨fst0,fst1⟩:=w.lit s hs
  have k:w.premiumCost 0=408*5312:=by rw [fst0];decide +kernel
  clear fst0
  rw [balanced,gross,w.perSecond,show bounty true 3 off=3992 by rfl]
  omega

end Stands

end Grove

end Sections51

end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section

open B6401ContactKerD

open FifthJet
namespace Sections51
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:Hasse (FractionRing K[X])}
variable (N:Native (F:=K) d)

open Jet51
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p

open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]

namespace Grove

open B6407Prefix.Jet49
local notation (priority := high) "X" => Polynomial.X
variable {v:Curve K} {cap:ℕ}

open B6401KerDOrders B6407Prefix
variable {grid off:Bool} {n:ℕ}
namespace Stands
variable (w:Stands v cap grid n off) (a:Scene v cap h f)
open B6407Prefix.Jet49.Curve.Forest

variable {m:Measure K} (F:Factors v m)

include F in
theorem quadruple [Infinite K] (s:v.Sect cap) (hs:s∈w.hitSet 0) (hn:n=4):
    w.balanced:=by
  subst n
  obtain ⟨ft,fit,eq,_⟩:=w.firstStatus s hs
  subst grid
  have z:∀t∈w.hitSet 1,t.P.eval 0=0:=by
    intro t ht
    simpa [fit51] using (Finset.mem_filter.mp ht).2
  have inj:Set.InjOn (fun t:v.Sect cap=>t.key 1) ↑(w.hitSet 1):=by
    intro t ht r hr
    exact w.unique _ (Finset.mem_filter.mp ht).1 (Finset.mem_filter.mp hr).1
  have cv:∀t:v.Sect cap,t.P.eval 0=0→2≤ t.m 1→∃r∈w.hitSet 1,r.key 1=t.key 1:=by
    intro t ht u
    obtain ⟨r,hr,k⟩:=(w.p.row 1).cover t (by omega)
    exact ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hr,by simp [fit51,firstKey k,ht]⟩,k⟩
  have c:=w.u.2.2.2 rfl
  have b:=w.p.fourCharge51 F c.1 off (c.2.2 rfl) (w.hitSet 1) z inj cv
  have pc:w.premiumCost 1=145*(∑s∈w.hitSet 1,limb51 false (s.m 1))+
       263*(∑s∈w.hitSet 1,limb51 true (s.m 1)):=by
    simp only [premiumCost,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t ht
    have tk:=(Finset.mem_filter.mp ht).2
    have e:=markedLevel w.u t tk
    unfold mix cost
    rw [tk,e,←t.step 1,e]
    rfl
  obtain ⟨fst0,fst1⟩:=w.lit s hs
  have k:w.premiumCost 0=145*fee 0 0 0 44 6 3+263*fee 0 0 0 43 6 3:=by rw [fst0];rfl
  rw [balanced,gross,w.perSecond,pc,k,fst1,show bounty true 4 off=3992+(if off then 1400 else 0)
     by cases off<;> rfl]
  omega

end Stands

end Grove

end Sections51

end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 185000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section

open B6401ContactKerD

open FifthJet
namespace Sections51
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:Hasse (FractionRing K[X])}
variable (N:Native (F:=K) d)

open Jet51
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p

open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]

namespace Grove

open B6407Prefix.Jet49
local notation (priority := high) "X" => Polynomial.X
variable {v:Curve K} {cap:ℕ}

open B6401KerDOrders B6407Prefix
variable {grid off:Bool} {n:ℕ}
namespace Stands
variable (w:Stands v cap grid n off) (a:Scene v cap h f)
open B6407Prefix.Jet49.Curve.Forest

variable {m:Measure K} (F:Factors v m)

include F in
theorem approved [Infinite K]:w.balanced:=by
  have b:w.gross≤48960*(resultant v.f v.h 5 4).rootMultiplicity 0:=by
    have:=w.p.simple51 F
    unfold gross
    omega
  by_cases z:(w.hitSet 0).Nonempty
  · obtain ⟨s,hs⟩:=z
    by_cases three:n=3
    · exact w.triple F s hs three
    by_cases four:n=4
    · exact w.quadruple F s hs four
    exact w.plain b s hs three four
  obtain ⟨x,y⟩:=w.noHit (Finset.not_nonempty_iff_eq_empty.mp z)
  unfold balanced
  omega

end Stands

include N in
theorem Scene.load [Infinite K] (a:Scene v cap h f) (grid:Bool) (n:ℕ) (off:Bool)
    (S:Finset (v.Sect cap)) (u:Scene.inputs v grid n off):Rack.contract a grid n off d S:=by
  obtain ⟨m,mz⟩:=measure_zero_exists K
  obtain ⟨F⟩:=factors_exists v m mz u.1 u.2.2.1
  obtain ⟨w,_,cover⟩:=Stands.selects (v.plant cap u.2.1) u S
  refine ⟨w.rack a,?_,w.built N a S cover⟩
  have x:=w.approved F
  have y:=w.compare a
  unfold Stands.balanced at x
  omega

end Grove

end Sections51

end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
