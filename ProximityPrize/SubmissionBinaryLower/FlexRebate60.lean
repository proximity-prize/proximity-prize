import ProximityPrize.SubmissionBinaryLower.FlexSignal60

set_option linter.all false

section UnitFlexShared60
section
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial
open B6401ContactKerD B6407Prefix Sections51.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
namespace Outside
variable {h B:L[X][X]} {e c v t:ℕ} {P Q:I→ L[X]}
section
theorem billedShared60 [Fintype I] [Infinite L] {z:ℝ} (pos:0< Fintype.card I)
  (ze:z=zShared60 e) (lo:13≤ e) (hi:e≤15) (hd:(C (X^c)*h).natDegree=4) (bd:B.natDegree≤ e)
  (rn:resultant (C (X^c)*h) B 4 e ≠0) (hn:h.map (evalRingHom 0)≠0)
  (vp:0< v→ B.map (evalRingHom 0)≠0) (qn:∀i,Q i≠0)
  (pq:∀i,(P i).eval 0≠0∨(Q i).eval 0≠0)
  (fn:∀i,form (C (X^c)*h) 4 (P i) (Q i)≠0)
  (raw:∀i,X^(3*rootMultiplicity 0 (form (C (X^c)*h) 4 (P i) (Q i))+2*v) ∣
   X^(2*t)*form B e (P i) (Q i)):
  let n:ℝ:=Fintype.card I
  let a:=fun i=>rootMultiplicity 0 (form (C (X^c)*h) 4 (P i) (Q i))
  let M:=capV a (fun _=>0) v
  6*(z/n)*(∑i,(a i:ℝ))+recovery60 e*v-
   rootMultiplicity 0 (resultant (C (X^c)*h) B 4 e)-3*(z/n)^2*(∑i,∑j,kernel P Q M i j)
    ≤(if e=13 then 1/2 else 31/2)*(c:ℝ)+19*t:=by
  exact billed63 pos (.inr ⟨ze,rfl⟩) lo hi hd bd rn hn vp qn pq fn raw
end
end Outside
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
section
set_option maxHeartbeats 320000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial
open B6401ContactKerD B6407Prefix Sections51.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
namespace Frame
variable {w G H J e:ℕ} {g h B:L[X][X]} {P Q:I→ L[X]} (f:Frame w G H J e g h B P Q)
include f
theorem shared60 [Fintype I] [Infinite L] {z:ℝ}
  (pos:0< Fintype.card I) (ze:z=zShared60 e)
  (lo:13≤ e) (hi:e≤15) (x:Option L) (T:L[X])
  (raw:∀i,X^(3*valueG w H 4 h P Q x i+2*varG w G g x) ∣
   X^(2*tord T x)*form (chart w J B x) e (up w P Q x i) (dn Q x i))
  (p:Option L→ I→ℕ) (pe:p x=fun _=>0):
  ∃c:ℕ,(C (X^c):L[X][X])∣chart w H h x ∧
  let n:ℝ:=Fintype.card I
  6*(z/n)*(∑i,(valueG w H 4 h P Q x i:ℝ))+recovery60 e*varG w G g x-
   varRes w H J e h B x-3*(z/n)^2*(∑i,∑j,metric w G H g h P Q p x i j)
    ≤(if e=13 then 1/2 else 31/2)*(c:ℝ)+19*tord T x:=by
  have n:=chart_ne f.hSheet.gn w H x
  obtain ⟨c,u,v,pr⟩:=primitiveFactor n.1
  have bd:(chart w J B x).natDegree≤ e:=by
   by_cases bn:B=0
   ·subst B
    cases x
    ·exact (infinity_ordinate _ _ _).trans f.sheet.bd
    exact natDegree_map_le.trans f.sheet.bd
   exact (chart_ne bn w J x).2.trans_le f.sheet.bd
  have hd:=n.2.trans f.hd
  have rn:=f.chart_rn x
  have fn (i:I):form (chart w H h x) 4 (up w P Q x i) (dn Q x i)≠0:=by
   rw[up,dn,form_place 4 f.hc (f.sheet.pd i)]
   exact uni_ne (f.fn i) _ _
  refine ⟨c,⟨u,v⟩,?_⟩
  rw[v] at hd
  rw[v] at rn
  unfold valueG at raw
  rw[v] at fn raw
  unfold metric valueG varRes
  rw[pe,v]
  have pay:=Outside.billedShared60 (P:=up w P Q x) (Q:=dn Q x) (c:=c) (h:=u) (B:=chart w J B x) (v:=varG w G g x) (t:=tord T x) pos ze lo hi hd bd rn pr (f.posPrim x)
   (fun i=>uni_ne (f.sheet.qn i) _ _) (f.sheet.local_pair x) fn raw
  exact pay
end Frame
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
end
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
section
theorem earn60 (e:ℕ) (lo:13≤e) (hi:e≤15) (n v j u a k q c t:ℝ) (np:0<n) (jj:0≤j) (uu:0≤u)
  (te:a=n*(4*j+u)) (ke:n*n*j≤k)
  (fee:6*(zShared60 e/n)*a+v-q-3*(zShared60 e/n)^2*k≤(if e=13 then 1/2 else 31/2)*c+19*t):
  6*(zFlex60 e/n)*a+v-q-3*(zFlex60 e/n)^2*k≤
    (if e=13 then 1/2 else 31/2)*c+19*t+(if e=13 then 543/25 else 12)*u-(if e=13 then 197/5 else 44)*j:=by
  rw[te] at fee ⊢
  have p:=mul_nonneg (sq_nonneg n) jj
  have pu:=mul_nonneg (sq_nonneg n) uu
  interval_cases e <;> norm_num[zFlex60,zShared60] at fee ⊢ <;> field_simp at fee ⊢ <;> linarith only[p,pu,ke,fee]
end
section
open Polynomial B6401ContactKerD B6407Prefix Sections51.Grove
open scoped Classical BigOperators
variable {L:Type} [Field L] [CharP L 2] {I:Type}
theorem poword60 {r:L[X]} (rn:r≠0) (x:L) (n:ℕ):
  rootMultiplicity x (r^n)=n*rootMultiplicity x r:=by
  induction n with
  | zero=>simp
  | succ n ih=>rw[pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n rn) rn),ih,Nat.succ_mul]
theorem valord60 {r U f C₀ M:L[X]} (x:L) (rx:r.eval x=0)
  (cp:IsCoprime r C₀) (cm:IsCoprime r M) (fn:f≠0) (eq:C₀^4*f=r^4*U*M):
  rootMultiplicity x f=4*rootMultiplicity x r+rootMultiplicity x U:=by
  have ok (A:L[X]) (p:IsCoprime r A):A.eval x≠0:=by
    obtain ⟨a,b,e⟩:=p
    intro h
    have c:=congrArg (eval x) e
    simp only[eval_add,eval_mul,rx,h,mul_zero,add_zero,eval_one,zero_ne_one] at c
  have cn:C₀≠0:=fun h=>ok C₀ cp (by rw[h,eval_zero])
  have k:=mul_ne_zero (pow_ne_zero 4 cn) fn
  have lr:=k
  rw[eq] at k
  have rr:=left_ne_zero_of_mul k
  have rn:r≠0:=fun h=>left_ne_zero_of_mul rr (by rw[h];norm_num)
  have b:=congrArg (rootMultiplicity x) eq
  rw[rootMultiplicity_mul lr,rootMultiplicity_mul k,rootMultiplicity_mul rr,poword60 rn,
   poword60 cn,rootMultiplicity_eq_zero (show ¬C₀.IsRoot x from ok C₀ cp),
   rootMultiplicity_eq_zero (show ¬M.IsRoot x from ok M cm)] at b
  omega
theorem kernel60 {r:L[X]} (P Q:I→ L[X]) (M:I→ℕ) (w:ℕ) (x:L)
  (mh:∀i,rootMultiplicity x r≤M i)
  (div:∀i j,r∣P i*Q j-Q i*P j) (i j:I):
  (rootMultiplicity x r:ℝ)≤kernel (up w P Q (some x)) (dn Q (some x)) M i j:=by
  have m:=le_min (mh i) (mh j)
  let V:=P i*Q j-Q i*P j
  have ee:up w P Q (some x) i*dn Q (some x) j-dn Q (some x) i*up w P Q (some x) j=
    uni 0 V (some x):=by
   change shifted x (P i)*shifted x (Q j)-shifted x (Q i)*shifted x (P j)=shifted x (P i*Q j-Q i*P j)
   rw[map_sub,map_mul,map_mul]
  rw[kernel,ee]
  split
  ·exact Nat.cast_le.mpr m
  rename_i ne
  have vn:V≠0:=fun e=>ne (by rw[e,uni,map_zero])
  rw[orderSome vn]
  exact Nat.cast_le.mpr (le_min m ((le_rootMultiplicity_iff vn).mpr
   ((pow_rootMultiplicity_dvd r x).trans (div i j))))
end
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
open ProximityPrize.SubmissionBinaryLower.Darboux51
open FifthJet Sections51 Twin.Cool.Link.Root
namespace Family47
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open Move51 Module Mirror51 Grove
local notation "L" => AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open Sphere47 Sphere47.Crop51
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace Field44
variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}
namespace Survey
variable {ix b:ℕ} {a A:BiPoly L} (t:Survey D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
open B6430Wall1R AbForce48 LinearJet.Pencil.Reduced.Roof47
variable {s:KerD45Syzygy D} {r U:K[X]}
local notation "ordK("x","P")" => rootMultiplicity x (μ P)
open Twin (unit60)
open Projective47
variable {ℓ:ℕ} (sd:Joined60 D T r U ℓ t.P t.Q)
include sd
theorem miss60 (x:L) (rx:(μ r).eval x=0):¬∃i,point i=x:=by
  rintro ⟨i,rfl⟩
  change (r.map ι).eval _=0 at rx
  rw[point,eval_map_apply] at rx
  exact grid_unit47 sd.rc i ((_root_.map_eq_zero_iff ι (ι).injective).mp rx)
theorem value60 (x:L) (rx:(μ r).eval x=0) (i:↥t.labels):
  valueG W₀ H₀ 4 h₀ t.P t.Q (some x) i=4*ordK(x,r)+ordK(x,U):=by
  rw[valueG,up,dn,form_place _ t.frame.hc (t.frame.sheet.pd i),orderSome (t.frame.fn i)]
  obtain ⟨C₀,M,cp,cm,eq⟩:=sd.val i
  exact valord60 x rx cp cm (t.frame.fn i) eq
theorem mass60:
 (∑x∈t.W.filter (fun x=>¬token D (some x)=1),ordK(x,r))=r.natDegree:=by
  have inc:(μ r).roots.toFinset⊆t.W.filter (fun x=>¬token D (some x)=1):=by
   intro x h
   have rx:(μ r).eval x=0:=isRoot_of_mem_roots (Multiset.mem_toFinset.mp h)
   have non:0<t.labels.card:=lt_of_lt_of_le (by decide:0<70000000) t.n
   obtain ⟨y,hy⟩:=Finset.card_pos.mp non
   let i:↥t.labels:=⟨y,hy⟩
   refine Finset.mem_filter.mpr ⟨t.ih i (Multiset.mem_toFinset.mpr ((mem_roots (t.frame.fn i)).mpr ?_)),?_⟩
   ·obtain ⟨C₀,M,cp,cm,eq⟩:=sd.val i
    have h:=congrArg (eval x) eq
    rw[eval_mul,eval_pow,eval_mul,eval_mul,eval_pow,rx] at h
    have k:C₀.eval x≠0:=by
     obtain ⟨a,b,u⟩:=cp
     intro v
     have c:=congrArg (eval x) u
     simp only[eval_add,eval_mul,rx,v,mul_zero,add_zero,eval_one,zero_ne_one] at c
    change eval x _=0
    simpa only [zero_pow (by decide:4≠0),zero_mul,mul_eq_zero,or_iff_right (pow_ne_zero 4 k)] using h
   rw[token,off_marks D (t.miss60 sd x rx)];omega
  have z:=sumRoot _ (μ r) inc
  rw[coe_mapRingHom,natDegree_map] at z
  exact z
end Survey
end Field44
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitFlexShared60

section UnitFlexRebate60
section EarlierProof
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial B6401ContactKerD B6407Prefix Sections51.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type} [Fintype I] [Infinite L]
variable {P Q:I→ L[X]} {M:I→ℕ} {B:L[X][X]}
/-- Applying the contact estimate with the constant polynomial 1 charges
    only the mutual contact of the labels. -/
theorem contactDegree65 (pos:0<Fintype.card I) (bd:B.natDegree≤14)
  (pr:B.map (evalRingHom 0)≠0) (qn:∀i,Q i≠0)
  (pq:∀i,(P i).eval 0≠0∨(Q i).eval 0≠0)
  (D:ℕ) (cap:∀i,D≤M i) (raw:∀i,X^D∣form B 14 (P i) (Q i)):
  let n:ℝ:=Fintype.card I
  (D:ℝ)≤14*(1/n)^2*∑i,∑j,kernel P Q M i j:=by
 intro n
 let zero:I→ℕ:=fun _=>0
 let demand:I→ℕ:=fun _=>D
 have one (i:I):form (1:L[X][X]) 0 (P i) (Q i)=1:=by simp[form]
 have unitRoot : rootMultiplicity (0:L) (1:L[X])=0:=rootMultiplicity_eq_zero (by simp[IsRoot])
 have data:Inputs 1 B 0 14 P Q zero demand M:=by
  refine ⟨by simp,one_ne_zero,bd,by simp,.inl (by simp),qn,pq,?_,?_,?_,?_⟩
  ·intro i;rw[one];exact one_ne_zero
  ·intro i;rw[one,unitRoot]
  ·intro i;simpa only[zero,demand,mul_zero,zero_add] using cap i
  ·intro i
   refine ⟨B,bd,one_dvd _,fun _=>rfl,fun j _=>?_⟩
   simpa only[zero,demand,mul_zero,zero_add] using raw j
 have sealed65:Seal (1:L[X][X]) B 0 14 P Q zero demand:=by
  intro i
  refine ⟨B,bd,one_dvd _,rfl,fun _=>rfl,fun j _=>?_⟩
  simpa only[zero,demand,mul_zero,zero_add] using raw j
 have v:=data.tangent51 (p:=zero) (w:=0) (V:=D) (c:=0)
  (fun i=>Nat.zero_le _) (.inl (fun i=>rfl)) (fun i=>by simp[zero,demand])
  (fun _=>⟨pr,sealed65⟩) 0 (14/3/n) (by norm_num)
 have np:0<n:=by unfold n;exact_mod_cast pos
 have er:resultant (1:L[X][X]) B 0 14=1:=by simp
 rw[er] at v
 simp only[zero,Nat.cast_zero,zero_add,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
   unitRoot] at v
 have nz:n≠0:=ne_of_gt np
 rw[show (Fintype.card I:ℝ)=n from rfl] at v
 push_cast at v
 field_simp at v ⊢
 linarith only[v]

/-- The determinant and the degree bound control the same sum of contacts. -/
theorem collect65 (n j u c v K R:ℝ) (np:0<n) (jj:0≤j) (uu:0≤u)
  (cu:c≤u) (uj:u≤j) (det:n*n*j≤K) (vol:v=0 ∨ 12*j+3*u+2*v≤14*(1/n)^2*K)
  (fee:6*((14/3)/n)*(n*(4*j+u))+28/3*v-R-3*((14/3)/n)^2*K≤2*c+19*0):
  6*(zFlex60 14/n)*(n*(4*j+u))+recovery60 14*v-R-3*(zFlex60 14/n)^2*K≤
   39/2*u-62329/1000*j:=by
  have k:j≤(1/n)^2*K:=by field_simp;linarith only[det]
  have eq (q:ℝ):6*(q/n)*(n*(4*j+u))=6*q*(4*j+u):=by field_simp
  have sq (q:ℝ):3*(q/n)^2*K=3*q^2*((1/n)^2*K):=by ring
  rw[eq,sq] at fee ⊢
  norm_num[zFlex60,recovery60] at fee k vol ⊢
  rcases vol with h|h <;>linarith only[h,k,fee,jj,uu,cu,uj]

/-- On the denominator divisor the lost order is exactly twice its
multiplicity.  The residual contact still forces a negative contribution. -/
theorem collectT67 (n j u c v K R qcost:ℝ) (np:0<n) (jj:0≤j) (uu:0≤u)
  (cu:3*c≤3*j+qcost) (nn:0≤qcost) (uj:u≤j) (det:n*n*j≤K) (vol:v=0 ∨ 10*j+3*u+2*v≤14*(1/n)^2*K)
  (fee:6*((14/3)/n)*(n*(4*j+u))+28/3*v-R-3*((14/3)/n)^2*K≤2*c+19*j):
  6*(zFlex60 14/n)*(n*(4*j+u))+recovery60 14*v-R-3*(zFlex60 14/n)^2*K≤
   (-67/2)*j+1361/100*u+9*qcost:=by
  have k:j≤(1/n)^2*K:=by field_simp;linarith only[det]
  have eq (q:ℝ):6*(q/n)*(n*(4*j+u))=6*q*(4*j+u):=by field_simp
  have sq (q:ℝ):3*(q/n)^2*K=3*q^2*((1/n)^2*K):=by ring
  rw[eq,sq] at fee ⊢
  norm_num[zFlex60,recovery60] at fee k vol ⊢
  rcases vol with h|h <;>linarith only[h,k,fee,jj,uu,cu,nn,uj]

namespace Frame
variable {w G H J e:ℕ} {g h:L[X][X]} (f:Frame w G H J e g h B P Q)
include f in
theorem pole65 (pos:0< Fintype.card I) (he:e=14)
  (x:Option L) (j u₀:ℕ)
  (raw:∀i,X^(3*valueG w H 4 h P Q x i+2*varG w G g x) ∣
    form (chart w J B x) e (up w P Q x i) (dn Q x i))
  (p:Option L→ I→ℕ) (pe:p x=fun _=>0)
  (val:∀i,valueG w H 4 h P Q x i=4*j+u₀)
  (ke:(Fintype.card I:ℝ)*Fintype.card I*j≤∑i,∑l,metric w G H g h P Q p x i l):
  ∃c:ℕ,(C (X^c):L[X][X])∣chart w H h x ∧
  (c≤u₀ → u₀≤j →
   let n:ℝ:=Fintype.card I
   6*(zFlex60 e/n)*(∑i,(valueG w H 4 h P Q x i:ℝ))+recovery60 e*varG w G g x-
    varRes w H J e h B x-3*(zFlex60 e/n)^2*(∑i,∑l,metric w G H g h P Q p x i l)
      ≤39/2*u₀-62329/1000*j):=by
  subst e
  have n:=chart_ne f.hSheet.gn w H x
  obtain ⟨c,u,v,pr⟩:=primitiveFactor n.1
  have bd:(chart w J B x).natDegree≤ 14:=by
   by_cases bn:B=0
   ·subst B
    cases x
    ·exact (infinity_ordinate _ _ _).trans f.sheet.bd
    exact natDegree_map_le.trans f.sheet.bd
   exact (chart_ne bn w J x).2.trans_le f.sheet.bd
  have hd:=n.2.trans f.hd
  have rn:=f.chart_rn x
  have fn (i:I):form (chart w H h x) 4 (up w P Q x i) (dn Q x i)≠0:=by
   rw[up,dn,form_place 4 f.hc (f.sheet.pd i)]
   exact uni_ne (f.fn i) _ _
  refine ⟨c,⟨u,v⟩,?_⟩
  intro cu uj N
  have sum:(∑i,(valueG w H 4 h P Q x i:ℝ))=N*(4*j+u₀):=by
   simp only[val,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,N]
  rw[sum]
  refine collect65 N j u₀ c _ _ _ (by unfold N;exact_mod_cast pos) (by positivity)
   (by positivity) (by exact_mod_cast cu) (by exact_mod_cast uj) ke ?_ ?_
  ·by_cases zero:varG w G g x=0
   ·exact Or.inl (by rw[zero,Nat.cast_zero])
   right
   have prB:=f.posPrim x (Nat.pos_of_ne_zero zero)
   unfold metric
   rw[pe]
   have d:=contactDegree65 (P:=up w P Q x) (Q:=dn Q x)
     (M:=capV (valueG w H 4 h P Q x) (fun _=>0) (varG w G g x))
     pos bd prB (fun i=>uni_ne (f.sheet.qn i) _ _) (f.sheet.local_pair x)
     (3*(4*j+u₀)+2*varG w G g x)
     (fun i=>by rw[capV,val];omega)
     (fun i=>by simpa only[val] using raw i)
   dsimp only[N] at d ⊢
   push_cast at d
   linarith only[d]
  rw[←sum]
  rw[v] at hd rn
  unfold valueG at raw
  rw[v] at fn raw
  unfold metric valueG varRes
  rw[pe,v]
  have pay:=Outside.billed65 (P:=up w P Q x) (Q:=dn Q x) (c:=c) (h:=u) (B:=chart w J B x)
   (v:=varG w G g x) (t:=0) (e:=14) (bound:=2) (z:=14/3) (rate:=28/3)
   pos (.inr ⟨rfl,rfl,rfl,rfl⟩) (by decide) (by decide) hd bd rn pr (f.posPrim x)
   (fun i=>uni_ne (f.sheet.qn i) _ _) (f.sheet.local_pair x) fn (by simpa using raw)
  simpa only[N,Nat.cast_zero] using pay
include f in
theorem poleT67 (pos:0< Fintype.card I) (he:e=14)
  (x:Option L) (j u₀:ℕ)
  (raw:∀i,X^(3*valueG w H 4 h P Q x i+2*varG w G g x) ∣
    X^(2*j)*form (chart w J B x) e (up w P Q x i) (dn Q x i))
  (p:Option L→ I→ℕ) (pe:p x=fun _=>0)
  (val:∀i,valueG w H 4 h P Q x i=4*j+u₀)
  (ke:(Fintype.card I:ℝ)*Fintype.card I*j≤∑i,∑l,metric w G H g h P Q p x i l):
  ∃c:ℕ,(C (X^c):L[X][X])∣chart w H h x ∧
  (∀qcost:ℝ,0≤qcost → 3*(c:ℝ)≤3*j+qcost → u₀≤j →
   let n:ℝ:=Fintype.card I
   6*(zFlex60 e/n)*(∑i,(valueG w H 4 h P Q x i:ℝ))+recovery60 e*varG w G g x-
    varRes w H J e h B x-3*(zFlex60 e/n)^2*(∑i,∑l,metric w G H g h P Q p x i l)
      ≤(-67/2)*j+1361/100*u₀+9*qcost):=by
  subst e
  have n:=chart_ne f.hSheet.gn w H x
  obtain ⟨c,u,v,pr⟩:=primitiveFactor n.1
  have bd:(chart w J B x).natDegree≤ 14:=by
   by_cases bn:B=0
   ·subst B
    cases x
    ·exact (infinity_ordinate _ _ _).trans f.sheet.bd
    exact natDegree_map_le.trans f.sheet.bd
   exact (chart_ne bn w J x).2.trans_le f.sheet.bd
  have hd:=n.2.trans f.hd
  have rn:=f.chart_rn x
  have fn (i:I):form (chart w H h x) 4 (up w P Q x i) (dn Q x i)≠0:=by
   rw[up,dn,form_place 4 f.hc (f.sheet.pd i)]
   exact uni_ne (f.fn i) _ _
  refine ⟨c,⟨u,v⟩,?_⟩
  intro qcost nn cu uj N
  have sum:(∑i,(valueG w H 4 h P Q x i:ℝ))=N*(4*j+u₀):=by
   simp only[val,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,N]
  rw[sum]
  refine collectT67 N j u₀ c _ _ _ qcost (by unfold N;exact_mod_cast pos) (by positivity)
   (by positivity) cu nn (by exact_mod_cast uj) ke ?_ ?_
  ·by_cases zero:varG w G g x=0
   ·exact Or.inl (by rw[zero,Nat.cast_zero])
   right
   have prB:=f.posPrim x (Nat.pos_of_ne_zero zero)
   unfold metric
   rw[pe]
   have d:=contactDegree65 (P:=up w P Q x) (Q:=dn Q x)
     (M:=capV (valueG w H 4 h P Q x) (fun _=>0) (varG w G g x))
     pos bd prB (fun i=>uni_ne (f.sheet.qn i) _ _) (f.sheet.local_pair x)
     (10*j+3*u₀+2*varG w G g x)
     (fun i=>by rw[capV,val];omega)
     (fun i=>by
       have h0:=raw i
       rw[val,show 3*(4*j+u₀)+2*varG w G g x=2*j+(10*j+3*u₀+2*varG w G g x) by omega,
         pow_add,mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)] at h0
       exact h0)
   dsimp only[N] at d ⊢
   push_cast at d
   linarith only[d]
  rw[←sum]
  rw[v] at hd rn
  unfold valueG at raw
  rw[v] at fn raw
  unfold metric valueG varRes
  rw[pe,v]
  have pay:=Outside.billed65 (P:=up w P Q x) (Q:=dn Q x) (c:=c) (h:=u) (B:=chart w J B x)
   (v:=varG w G g x) (t:=j) (e:=14) (bound:=2) (z:=14/3) (rate:=28/3)
   pos (.inr ⟨rfl,rfl,rfl,rfl⟩) (by decide) (by decide) hd bd rn pr (f.posPrim x)
   (fun i=>uni_ne (f.sheet.qn i) _ _) (f.sheet.local_pair x) fn (by simpa using raw)
  simpa only[N] using pay
end Frame
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
end EarlierProof

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
open ProximityPrize.SubmissionBinaryLower.Darboux51
open FifthJet Sections51 Twin.Cool.Link.Root
namespace Family47
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open Move51 Module Mirror51 Grove
local notation "L" => AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open Sphere47 Sphere47.Crop51
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace Field44
variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}
namespace Survey
variable {ix b:ℕ} {a A:BiPoly L} (t:Survey D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
open B6430Wall1R AbForce48 LinearJet.Pencil.Reduced.Roof47
variable {s:KerD45Syzygy D} {r U:K[X]}
local notation "ordK("x","P")" => rootMultiplicity x (μ P)
open Twin (unit60)
open Projective47
variable {ℓ:ℕ} (sd:Joined60 D T r U ℓ t.P t.Q)
include NL sd in
theorem rebate60 (rn:r≠0) (rt:IsCoprime r T) (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (x:L) (rx:(μ r).eval x=0):
  t.excess60 (some x)≤(if t.tier.e=13 then 25 else if t.tier.e=14 then 39/2 else 55/2)*(ordK(x,U):ℝ)+(if t.tier.e=14 then ((-67/2):ℝ) else 3)*ordK(x,T)-(if t.tier.e=13 then 197/5 else if t.tier.e=14 then 62329/1000 else 40)*ordK(x,r):=by
  have off:=t.miss60 sd x rx
  have tx:token D (some x)=0:=by rw[token,off_marks D off]
  let p:=wage t.P t.Q (target D) (marksLow D T)
  have px:p (some x)=fun _=>0:=by
   funext i
   simp only[p,wage,off_marksLow D T off,ite_self]
  have n:0< Fintype.card (↥t.labels):=by
   rw[Fintype.card_coe]
   exact lt_of_lt_of_le (by decide:0<70000000) t.n
  obtain ⟨c,div,fee⟩:=t.frame.shared60 n rfl t.tier.low t.tier.high (some x) (μ T)
    (t.raw NL (some x)) p px
  have ch:c≤ordK(x,U):=smallR aux x div (by rw[zapply];exact rx)
  let N:ℝ:=Fintype.card (↥t.labels)
  let a':=valueG W₀ H₀ 4 h₀ t.P t.Q (some x)
  let k:=metric W₀ t.tier.G H₀ a h₀ t.P t.Q p (some x)
  have te:(∑i,(a' i:ℝ))=N*(4*ordK(x,r)+ordK(x,U)):=by
   simp only[a',t.value60 sd x rx,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
     Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,N]
  have kl (i j:↥t.labels):(ordK(x,r):ℝ)≤k i j:=by
   apply kernel60 t.P t.Q _ W₀ x _ sd.det
   intro l
   rw[capV,t.value60 sd x rx l]
   omega
  have ke:N*N*ordK(x,r)≤∑i,∑j,k i j:=by
   have k':=Finset.sum_le_sum (s:=Finset.univ) fun i _=>
     Finset.sum_le_sum (s:=Finset.univ) fun j _=>kl i j
   simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,N,mul_assoc] using k'
  have tz:ordK(x,T)=0:=by
    apply rootMultiplicity_eq_zero
    intro tx
    have g:=IsCoprime.map rt μ
    obtain ⟨i,j,h⟩:=g
    have f:=congrArg (eval x) h
    simp only [eval_add,eval_mul,rx,mul_zero,zero_add,eval_one] at f
    rw [show (μ T).eval x=0 from tx, mul_zero] at f
    exact zero_ne_one f
  by_cases he:t.tier.e=14
  ·have tz':tord (μ T) (some x)=0:=tz
   obtain ⟨c',dv,rate⟩:=t.frame.pole65 n he (some x) (ordK(x,r)) (ordK(x,U))
    (by simpa only[tz',mul_zero,pow_zero,one_mul] using t.raw NL (some x)) p px
    (t.value60 sd x rx) ke
   have xu:ordK(x,U)≤ordK(x,r):=
    (le_rootMultiplicity_iff (Polynomial.map_ne_zero rn)).mpr
      ((pow_rootMultiplicity_dvd (μ U) x).trans (map_dvd μ sd.uv68))
   have bound:=rate (smallR aux x dv (by rw[zapply];exact rx)) xu
   unfold excess60
   simp only[←show p=wage t.P t.Q (target D) (marksLow D T) from rfl,metricW,capW,tx,
    Nat.add_zero,px,Nat.cast_zero,Finset.sum_const_zero,mul_zero,add_zero,sub_zero]
   simp only[metric,px] at bound
   rw[tz,Nat.cast_zero,mul_zero,add_zero]
   simp [he] at bound ⊢
   exact bound
  simp only [if_neg he]
  have pay:=earn60 t.tier.e t.tier.low t.tier.high N _ _ _ _ _ _ _ _ (by unfold N;exact_mod_cast n)
   (Nat.cast_nonneg _) (Nat.cast_nonneg _) te ke fee
  have e:(if t.tier.e=13 then 1/2 else 31/2)*(c:ℝ)+19*tord (μ T) (some x)+
    (if t.tier.e=13 then 543/25 else 12)*ordK(x,U)-(if t.tier.e=13 then 197/5 else 44)*ordK(x,r)≤
    (if t.tier.e=13 then 25 else if t.tier.e=14 then 39/2 else 55/2)*(ordK(x,U):ℝ)+3*ordK(x,T)-(if t.tier.e=13 then 197/5 else 40)*ordK(x,r):=by
   rw[show tord (μ T) (some x)=ordK(x,T) from rfl]
   have hc:(c:ℝ)≤ordK(x,U):=by exact_mod_cast ch
   have hu:0≤(ordK(x,U):ℝ):=Nat.cast_nonneg _
   have ht:0≤(ordK(x,T):ℝ):=Nat.cast_nonneg _
   rw[tz,Nat.cast_zero]
   split_ifs <;> linarith only[hc,hu,Nat.cast_nonneg (α:=ℝ) (ordK(x,r))]
  unfold excess60
  simp only[←show p=wage t.P t.Q (target D) (marksLow D T) from rfl,metricW,capW,tx,
   Nat.add_zero,px,Nat.cast_zero,Finset.sum_const_zero,mul_zero,add_zero,sub_zero]
  simp only[k,metric,px] at pay
  simp only [if_neg he] at e
  exact pay.trans e
end Survey
end Field44
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitFlexRebate60
