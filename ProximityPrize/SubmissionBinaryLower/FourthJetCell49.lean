import ProximityPrize.SubmissionBinaryLower.FourthJetRule49
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthMoveLoss47
set_option linter.all false

set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
open Polynomial B6401KerDOrders B6401ContactKerD B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47 B6407NativePlace.Fourth47 B6407NativePlace.Fourth47.Family47
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
noncomputable section
variable {D:KerD45Data}
set_option maxRecDepth 18000
open Jet49
section
open B6407NativePlace B6407NativePlace.Light54 B6407TerminalResultant Exception47
namespace Lit54
local notation "EL" => FractionRing L[X]
local notation "j" => (algebraMap L[X] EL)
local notation "ext" => (extend ι)
local notation "∂" => rationalDerivative
variable {x y:L} {p q:BiPoly L} {g:Curve L} {u:K[X]}
theorem scal (u:K[X]) (un:j (u.map ι)≠0) (Q:L[X]) (p:BiPoly K) {d:ℕ} (hd:p.natDegree≤d):
 j ((large47 p u d).eval Q)=j (u.map ι)^d*form p (j Q/j (u.map ι)):=by
 have dl:(large47 p u d).natDegree<d+1:=by
  apply Nat.lt_succ_of_le
  apply natDegree_map_le.trans
  unfold S47.sc
  apply (natDegree_C_mul_le _ _).trans
  rw[natDegree_scaleRoots]
  exact hd
 have df:((p.map planeMap).map ext).natDegree<d+1:=
  Nat.lt_succ_of_le (natDegree_map_le.trans (natDegree_map_le.trans hd))
 rw[form,eval_eq_sum_range' dl,eval_eq_sum_range' df,map_sum,Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro i hi
 have le:i≤d:=Nat.le_of_lt_succ (Finset.mem_range.mp hi)
 rw[large47,map_mul,map_pow,coeff_map,scale_coeff47 u hd,coe_mapRingHom,
  Polynomial.map_mul,Polynomial.map_pow,map_mul,map_pow,coeff_map,coeff_map,extend_algebraMap]
 rw[div_pow,show j (u.map ι)^d=j (u.map ι)^(d-i)*j (u.map ι)^i by rw[←pow_add,Nat.sub_add_cancel le]]
 field_simp
 <;> ring
theorem shifted (g:Curve L) (gf:g.f=shiftBi x y p) (gh:g.h=shiftBi x y q):
 g.a=taylor x (q.coeff 4)∧g.b=taylor x (q.coeff 2) ∧
 g.v+g.b.derivative*C y=taylor x (p.coeff 2):=by
 have h (p:BiPoly L) (k:ℕ):((shiftBi x y p).comp (X+C (C y))).coeff k=taylor x (p.coeff k):=by
  rw[shiftBi,comp_assoc,add_comp,C_comp,X_comp,←add_assoc,add_right_comm,
   CharTwo.add_self_eq_zero,zero_add,comp_X,coeff_map]
  simp[taylor_apply,add_comm]
 have h4:=h q 4
 have h2:=h q 2
 have v2:=h p 2
 rw[←gh] at h4 h2
 rw[←gf] at v2
 have sq0:(X+C (C y))^2=X^2+(C (C y))^2:=CharTwo.add_sq _ _
 have q4:(X+C (C y))^4=X^4+(C (C y))^4:=add_pow_char_pow _ _ 2 2
 simp only[Curve.h,add_comp,mul_comp,pow_comp,C_comp,X_comp,sq0,q4,
  coeff_add,coeff_C_mul,coeff_X_pow,←C_pow,coeff_C] at h4 h2
 norm_num at h4 h2
 have tr:(X+C (C y))^3=(X^2+(C (C y))^2)*(X+C (C y)):=by rw[←sq0];ring
 have fi:(X+C (C y))^5=(X^4+(C (C y))^4)*(X+C (C y)):=by rw[←q4];ring
 simp only[Curve.f,add_comp,mul_comp,pow_comp,C_comp,X_comp,tr,fi,sq0,q4,
   add_mul,mul_add,coeff_add,coeff_C_mul,coeff_mul_C,coeff_X_pow,coeff_X,←C_pow,coeff_C,
   coeff_mul_X] at v2
 norm_num at v2
 exact ⟨h4,h2,(add_comm _ _).trans v2⟩
theorem sca (D:KerD45Data) (u:K[X]):
 (H47 D u).coeff 4=(D.gj 2).map ι ∧
 (H47 D u).coeff 2=(D.gj 1).map ι*(u.map ι)^2 ∧
 (F47 D u).coeff 2=(D.f0.coeff 2).map ι*(u.map ι)^3:=by
 have ha:D.f1.coeff 4=D.gj 2:=D.f1_coeff_even 2
 have hb:D.f1.coeff 2=D.gj 1:=D.f1_coeff_even 1
 simp only[H47,F47,large47,coeff_map,scale_coeff47 _ D.f1_natDegree_eq.le,
  scale_coeff47 _ D.f0_natDegree_le,ha,hb,coe_mapRingHom,show (4:ℕ)-4=0 by decide,
  pow_zero,mul_one,Polynomial.map_mul,Polynomial.map_pow]
 exact ⟨trivial,trivial,trivial⟩
theorem scq (D:KerD45Data) {u:K[X]} (ud:u.derivative=0) (un:j (u.map ι)≠0) (Q:L[X]):
 j ((F47 D u).coeff 2+((H47 D u).coeff 2*Q).derivative)=
 j (u.map ι)^3*quad D (j Q/j (u.map ι)):=by
 have dt:∂ (j (u.map ι)^3)=0:=by
  rw[←map_pow,rationalDerivative_algebraMap,derivative_pow,derivative_map,ud]
  simp
 rw[(sca D u).2.1,(sca D u).2.2,quad,extend_algebraMap,extend_algebraMap,map_add,
  map_mul,map_pow,←rationalDerivative_algebraMap,map_mul,map_mul,map_pow]
 rw[show j ((D.gj 1).map ι)*j (u.map ι)^2*j Q=
   j (u.map ι)^3*(j ((D.gj 1).map ι)*(j Q/j (u.map ι))) by field_simp]
 rw[rationalDerivative_mul,dt,zero_mul,zero_add]
 ring
theorem sectioneq (D:KerD45Data) {u:K[X]} (ud:u.derivative=0) (un:j (u.map ι)≠0)
 (Q:L[X]) (hn:(H47 D u).eval Q≠0) (eq:(F47 D u).eval Q=(H47 D u).eval Q*Q.derivative):
 let P:=j Q/j (u.map ι)
 form D.f1 P≠0∧form D.f0 P=form D.f1 P*∂ P:=by
 have dt:∂ (j (u.map ι))=0:=by rw[rationalDerivative_algebraMap,derivative_map,ud,Polynomial.map_zero,map_zero]
 have sn:j ((H47 D u).eval Q)≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective L[X] EL)).mpr hn
 have e:=congrArg j eq
 rw[F47,H47,map_mul,scal u un Q _ D.f0_natDegree_le,scal u un Q _ D.f1_natDegree_eq.le] at e
 rw[H47,scal u un Q _ D.f1_natDegree_eq.le] at sn
 refine ⟨right_ne_zero_of_mul sn,?_⟩
 rw[rationalDerivative_div _ _ un,dt,rationalDerivative_algebraMap,mul_zero,add_zero]
 field_simp at e ⊢
 exact e
local notation "ν" => B6407NativePlace.ord
theorem rot (x:L) (p:L[X]):(taylor x p).rootMultiplicity 0=p.rootMultiplicity x:=by
 by_cases pn:p=0
 ·simp[pn]
 exact order_shift pn x
theorem rot_ne (x:L) {p:L[X]} (pn:p≠0):taylor x p≠0:=
 fun z=>pn ((taylorEquiv x).injective (by simpa using z))
theorem ar (gh:g.h=shiftBi x y (H47 D u)) (gf:g.f=shiftBi x y (F47 D u)):
 g.a.rootMultiplicity 0=((D.gj 2).map ι).rootMultiplicity x:=by
 rw[(shifted g gf gh).1,(sca D u).1,rot]
theorem Dform (gf:g.f=shiftBi x y p) (gh:g.h=shiftBi x y q)
 (P Q:L[X]) (e:P=taylor x Q-C y):
 g.D P=taylor x (p.coeff 2+(q.coeff 2*Q).derivative):=by
 obtain ⟨_,hb,hv⟩:=shifted g gf gh
 rw[Curve.D,e,map_add,taylor_derivative,taylor_mul,←hv,←hb,
  mul_sub,derivative_sub,show (g.b*C y).derivative=g.b.derivative*C y+g.b*(C y).derivative from derivative_mul,derivative_C,mul_zero,add_zero,
  sub_eq_add_neg,CharTwo.neg_eq]
 ac_rfl
theorem ord_unit {c:L[X]} (cv:c.eval x≠0) {t:EL} (tn:t≠0)
 {p:L[X]} {k:ℕ} (sc:j p=j c^k*t):p≠0∧(p.rootMultiplicity x:ℤ)=ν x t:=by
 have cn:j c≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective L[X] EL)).mpr
  (show c≠0 from fun z=>cv (by rw[z,eval_zero]))
 have nz:¬IsRoot c x:=cv
 refine ⟨?_,?_⟩
 ·intro z
  rw[z,map_zero] at sc
  exact mul_ne_zero (pow_ne_zero k cn) tn sc.symm
 rw[←ord_algebraMap x p,sc,ord_mul x (pow_ne_zero k cn) tn,ord_pow x cn,ord_algebraMap x c,
  rootMultiplicity_eq_zero nz]
 simp
theorem transfer (gf:g.f=shiftBi x y (F47 D u)) (gh:g.h=shiftBi x y (H47 D u))
 (ud:u.derivative=0) (cv:(u.map ι).eval x≠0) {B O:ℕ} (valid:Valid D x O):g.Light54 B O:=by
 intro t
 let Q:=(taylorEquiv x).symm (t.P+C y)
 have e:t.P=taylor x Q-C y:=by
  change t.P=taylorEquiv x ((taylorEquiv x).symm (t.P+C y))-C y
  rw[AlgEquiv.apply_symm_apply,add_sub_cancel_right]
 have hx:g.h.eval t.P=taylor x ((H47 D u).eval Q):=by rw[gh,e,shifted_eval]
 have hn:(H47 D u).eval Q≠0:=by
  intro z
  have a:=t.good
  rw[hx,z,map_zero] at a
  exact a rfl
 have eq:(F47 D u).eval Q=(H47 D u).eval Q*Q.derivative:=by
  have sol:=t.eq
  rw[hx,gf,e,shifted_eval,derivative_sub,derivative_C,sub_zero,←taylor_derivative,←taylor_mul] at sol
  exact (taylorEquiv x).injective sol
 have un:j (u.map ι)≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective L[X] EL)).mpr
  (show u.map ι≠0 from fun z=>cv (by rw[z,eval_zero]))
 let P:=j Q/j (u.map ι)
 obtain ⟨sn,sp⟩:=sectioneq D ud un Q hn eq
 have ro:(t.r:ℤ)=ν x (form D.f1 P):=by
  rw[Curve.Sect.r,hx,rot]
  exact (ord_unit cv sn (scal u un Q _ D.f1_natDegree_eq.le)).2
 rcases valid.2.2 P sn sp with a|b|⟨qn,qd⟩
 ·left;omega
 ·right;left
  have bv:(Curve.Sect.b g B:ℤ)=ν x (extend (algebraMap K L) (planeMap (D.gj 1))):=by
   have bn:(D.gj 1).map ι≠0:=fun z=>valid.2.1 ((Polynomial.map_injective ι ι.injective) (by simpa using z))
   have hu:(u.map ι)≠0:=fun z=>cv (by rw[z,eval_zero])
   have nt:¬IsRoot ((u.map ι)^2) x:=by rw[IsRoot,eval_pow];exact pow_ne_zero _ cv
   have nz:=mul_ne_zero bn (pow_ne_zero 2 hu)
   rw[Curve.Sect.b,(shifted g gf gh).2.1,(sca D u).2.1,ordB,ite_eq_right (rot_ne x nz),
    rot,rootMultiplicity_mul nz,rootMultiplicity_eq_zero nt,add_zero,extended_polynomial_order]
  omega
 right;right
 obtain ⟨dn,dl⟩:=ord_unit cv qn (scq D ud un Q)
 rw[Curve.Sect.d,Dform gf gh t.P Q e,ordB,ite_eq_right (rot_ne x dn),rot]
 exact_mod_cast dl.trans_lt qd
theorem grant (D:KerD45Data) {u:K[X]} (ud:u.derivative=0) (cv:(u.map ι).eval x≠0)
 {B n:ℕ} (nn:n≤minimum60 D x+1)
 (fc:(F47 D u).natDegree≤5) (hc:(H47 D u).natDegree=4):
 let R:=(resultant (F47 D u) (H47 D u) 5 4).rootMultiplicity x
 Shift.Check54 (F47 D u) (H47 D u) x y n B
  (max (profit51 x R ((H47 D u).coeff 4) ((H47 D u).coeff 2)) (amount D x R)):=by
 intro R g gf gh
 have rs:(resultant g.f g.h 5 4).rootMultiplicity 0=R:=by
  rw[gf,gh,shift_res _ _ x y fc hc,rot]
 have h:=Shift.profit_shift51 g gh R
 rw[h]
 by_cases l:amount D x R≤profit51 0 R g.a g.b
 ·left;rw[rs,max_eq_left l]
 rw[max_eq_right (le_of_not_ge l)]
 rcases amount_spec D x R with t|⟨w,c⟩|⟨O,pos,w,q⟩
 ·omega
 ·have h:=w.1
  exact .inr (.inl ⟨transfer gf gh ud cv w,by omega,by rw[rs];exact c⟩)
 right;right
 have h:=w.1
 refine ⟨O,by omega,transfer gf gh ud cv w,?_⟩
 rw[rs,ar gh gf]
 exact q
theorem grid {D:KerD45Data} {i:I} {n:ℕ} (v:n≤5) (k:D.k i≤3)
 (sh:n=2*D.k i-1∨n=2*D.k i):n≤minimum60 D (ι (BinaryIRSProfile.domain i))+1:=by
 have node:=square_polar_order_locator (ι (BinaryIRSProfile.domain i)) ⟨i,rfl⟩
 rw[extended_polynomial_order] at node
 rw[minimum60,alphaThreeCredit_at D i _ rfl,@terminal_allowance_at D i _ rfl]
 split_ifs<;>omega
end Lit54
end
section
theorem Uniform47.window49 {i:I} {u:K[X]} (e:Uniform47 i u) (ct:ChartNative47 D) (k:D.k i≤3):
  ∃n,Jet49.At (shiftBi (x i) (y D i) (F47 D u)) (shiftBi (x i) (y D i) (H47 D u)) (D.k i) n:=by
 obtain ⟨nf,nh⟩:=e.near D (y D i)
 by_cases lo:D.k i≤1
 ·obtain ⟨n,shape,fo,ho,exactm⟩:=ct.low i lo
  exact ⟨n,(nf.ord (m:=n) (by omega)).mpr fo,(nh.ord (m:=n) (by omega)).mpr ho,
   exactm.imp (fun t o=>t ((nf.ord (by omega)).mp o)) (fun t o=>t ((nh.ord (by omega)).mp o)),
   shape,by omega⟩
 by_cases k2:D.k i=2
 ·obtain ⟨_,fo,ho,_,ex⟩:=ct.two i k2
  rw[k2]
  exact at_two ((nf.ord (by decide:3≤8)).mpr fo) ((nh.ord (by decide:3≤8)).mpr ho)
   (ex.imp (fun t o=>t ((nf.ord (by decide)).mp o)) (fun t o=>t ((nh.ord (by decide)).mp o)))
 have k3:D.k i=3:=by omega
 obtain ⟨ho,he,ko⟩:=ct.three i k3
 rw[k3]
 exact ⟨5,at_three ((nh.ord (by decide:5≤8)).mpr ho) (fun v=>he ((nh.ord (by decide)).mp v))
  (((nf.corr nh).ord (by decide:7≤8)).mpr ko)⟩
def tag51 (D:KerD45Data) (v:L) (threshold:ℕ) :=
 20000000*max (cash51 v ((D.gj 2).map ι) ((D.gj 1).map ι) (rootMultiplicity v (resultant47 D)) threshold)
  (B6407NativePlace.Light54.cash D v (rootMultiplicity v (resultant47 D)) threshold)
theorem scale_profit51 (D:KerD45Data) (v:L) {u:K[X]} (cv:(u.map ι).eval v≠0) (R:ℕ):
  profit51 v R ((H47 D u).coeff 4) ((H47 D u).coeff 2) =
  profit51 v R ((D.gj 2).map ι) ((D.gj 1).map ι):=by
 have ha:D.f1.coeff 4=D.gj 2:=D.f1_coeff_even 2
 have hb:D.f1.coeff 2=D.gj 1:=D.f1_coeff_even 1
 have un:(u.map ι)^2≠0:=pow_ne_zero _ (fun h=>cv (by rw[h,eval_zero]))
 have nt:¬IsRoot ((u.map ι)^2) v:=by rw[IsRoot,eval_pow];exact pow_ne_zero _ cv
 rw[H47,large47,coeff_map,coeff_map,scale_coeff47 _ D.f1_natDegree_eq.le,
  scale_coeff47 _ D.f1_natDegree_eq.le,ha,hb,coe_mapRingHom,
  show (4:ℕ)-4=0 by decide,pow_zero,mul_one,Polynomial.map_mul,Polynomial.map_pow,show (4:ℕ)-2=2 by decide]
 by_cases z:(D.gj 1).map ι=0
 ·simp[z,profit51]
 have nz:=mul_ne_zero z un
 simp only[profit51,ite_eq_right nz,ite_eq_right z,rootMultiplicity_mul nz,rootMultiplicity_eq_zero nt,add_zero]
theorem Uniform47.gain49 {i:I} {u:K[X]} (e:Uniform47 i u) (ct:ChartNative47 D)
  (k:D.k i≤3) (B:ℕ) :
  ∃d c,ScaledCell47 D i u B d c ∧
   d.cost+tag51 D (x i) (45+21*(if D.k i≤1 then 1 else 0))+3050000000*zero D i+1420000000*one D i ≤
   10000^2*rootMultiplicity (x i) (resultant47 D)+3870250000+3229750000*three D i+200000*c:=by
 by_cases big:45+21*(if D.k i≤1 then 1 else 0)≤ rootMultiplicity (x i) (resultant47 D)+
    B6407NativePlace.Light54.amount D (x i) (rootMultiplicity (x i) (resultant47 D))
 ·obtain ⟨fc,hc⟩:=e.upper D
  obtain ⟨rn,rr⟩:=e.res ct
  have p:=e.parity D (y D i)
  have prim:=ct.prim (x i)
  rw[←(e.near D 0).1.res,←(e.near D 0).2.res] at prim
  have h:Shift (F47 D u) (H47 D u) (x i) (y D i):=⟨fc,hc,rn,prim,p.hodd,p.fe⟩
  obtain ⟨n,a⟩:=e.window49 ct k
  obtain ⟨d,c,m,m3,m1,w⟩:=h.strong B _ _ a k (by rw[rr];exact big.trans (Nat.add_le_add_left (le_max_right _ _) _)) (e.force ct)
   (Lit54.grant D e.eig (by rw[e.unit];exact one_ne_zero) (Lit54.grid a.cap k a.shape) fc hc)
  rw[rr,scale_profit51 D (x i) (by rw[e.unit];exact one_ne_zero)] at c
  have pay:d.cost+tag51 D (x i) (45+21*(if D.k i≤1 then 1 else 0))+3050000000*zero D i+
   1420000000*one D i≤10000^2*rootMultiplicity (x i) (resultant47 D)+3870250000+3229750000*three D i+200000*0:=by
   rw[mul_zero,add_zero]
   rw[tag51,cash51,B6407NativePlace.Light54.cash]
   unfold bump at c
   simp only[zero,one,three,flag]
   have basic (r due m n:ℕ):max (r-due+(if due≤r then m else 0)) (r+n-due)≤r+max m n-due:=by
    split<;>omega
   refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (basic _ _ _ _)) _) _) _) ?_
   split_ifs at c ⊢<;>omega
  refine ⟨d,0,⟨rfl,?_,fun v=>m (Finset.mem_filter.mp v).2,m3,m1,?_⟩,pay⟩
  ·exact le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.le_add_right _ _) _) _) pay
  intro P pn eq b
  rw[add_zero]
  have v:=w P pn eq b
  simp only[zero,one,three,hit,flag]
  split_ifs at v ⊢<;>exact v
 obtain ⟨d,c,r⟩:=e.build ct k B
 refine ⟨d,c,r,?_⟩
 have h:rootMultiplicity (x i) (resultant47 D)<45+21*(if D.k i≤1 then 1 else 0):=by omega
 rw[tag51,(cash_cap51).2 h,B6407NativePlace.Light54.cash,Nat.sub_eq_zero_of_le (le_of_not_ge big),max_self,mul_zero,add_zero]
 exact r.spend
theorem projective_cell49 {D:KerD45Data} (ct:ChartNative47 D) (i:I) (cap:D.k i≤3)
  (V:Finset K) (P Q:K→ K[X])
  (qn:∀y∈V,(Q y).eval (BinaryIRSProfile.domain i)≠0)
  (g:∀y∈V,liftC D (P y) (Q y)=0∧liftH D (P y) (Q y)≠0) :
  ∃(d:Deck L) (c:ℕ) (u:L[X]) (z:K → Polynomial L),c=0∧u.eval (x i)=1 ∧
  d.cost+tag51 D (x i) (45+21*(if D.k i≤1 then 1 else 0))+3050000000*zero D i+1420000000*one D i ≤
   10000^2*rootMultiplicity (x i) (resultant47 D)+3870250000+3229750000*three D i+200000*c ∧
  (i∈regular D → [y D i]∈d.keys∧d.wt [y D i]=70500) ∧
  (D.k i=3 → [y D i]∈d.keys∧d.wt [y D i]=100000) ∧
  (D.k i=1 → [y D i]∈d.keys∧20250≤d.wt [y D i]) ∧
  ∀j∈V,z j*(Q j).map ι=u*(P j).map ι ∧
   (let m:=rootMultiplicity (x i) ((liftH D (P j) (Q j)).map ι)
    10000*m+40500*hit D (z j) i+9500*three D i+c≤d.reward (taylor (x i) (z j)) ∧
    d.count (taylor (x i) (z j))+2*hit D (z j) i ≤ m+4*(zero D i+one D i)):=by
 obtain ⟨u,e,m⟩:=uniform47 i V Q qn
 choose! b hb using fun j h=>show ∃b,u=Q j*b from m j h
 let w (j:K):=rootMultiplicity (x i) ((liftH D (P j) (Q j)).map ι)
 obtain ⟨d,c,r,cost⟩:=e.gain49 ct cap (V.sup w)
 refine ⟨d,c,u.map ι,fun j=>(b j*P j).map ι,r.cz,e.unit,cost,r.mark,r.mark3,r.mark1,?_⟩
 intro j h
 obtain ⟨eq,n,t⟩:=e.sect (hb j h) (g j h)
 constructor
 ·simp only[hb j h,Polynomial.map_mul]
  ring
 ·dsimp only
  rw[←t]
  exact r.earn _ n eq (t.le.trans (Finset.le_sup (f:=w) h))
