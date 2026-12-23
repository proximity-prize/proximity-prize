import ProximityPrize.SubmissionBinaryLower.FlexSignal60
set_option Elab.async false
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
def zShared60 (e:ℕ):ℝ:=if e=13 then 9/2 else 31/5
namespace Outside
variable {h B:L[X][X]} {e c v t:ℕ} {P Q:I→ L[X]}
section
theorem feeShared60 {n z:ℝ} (pos:0< n) (ze:z=zShared60 e)
  (lo:13≤ e) (hi:e≤15) {a b k R S:ℝ}
  (te:a=b+n*c)
  (rt:S+(c:ℝ)*e=R+((↑(2*(t-v)):ℝ)*4))
  (p:6*(z/n)*(b+n*((↑(2*(v-t)):ℝ)/3))≤ S+(↑(2*(v-t)):ℝ)/3*e+3*(z/n)^2*k):
  6*(z/n)*a+recovery60 e*v-R-3*(z/n)^2*k
    ≤(if e=13 then 14 else 116/5)*(c:ℝ)+76/5*t:=by
  have n0:n≠0:=ne_of_gt pos
  have h:6*(z/n)*(b+n*((↑(2*(v-t)):ℝ)/3))=
    6*(z/n)*a-6*z*c+4*z*(↑(v-t):ℝ):=by
   rw[te];push_cast;field_simp;ring
  rw[h] at p
  push_cast at p rt
  have vp:0≤(v:ℝ):=Nat.cast_nonneg _
  have tp:0≤(t:ℝ):=Nat.cast_nonneg _
  have cp:0≤(c:ℝ):=Nat.cast_nonneg _
  subst z
  by_cases u:v≤ t
  ·have vu:(v:ℝ)≤ t:=by exact_mod_cast u
   rw[Nat.cast_sub u] at rt
   rw[Nat.sub_eq_zero_of_le u,Nat.cast_zero] at p
   interval_cases e <;>norm_num[recovery60,zShared60] at p rt ⊢ <;>linarith only[p,rt,cp,vp,vu,tp]
  have vu:(t:ℝ)≤v:=by exact_mod_cast le_of_not_ge u
  rw[Nat.cast_sub (le_of_not_ge u)] at p
  rw[Nat.sub_eq_zero_of_le (le_of_not_ge u),Nat.cast_zero] at rt
  interval_cases e <;>norm_num[recovery60,zShared60] at p rt ⊢ <;>linarith only[p,rt,cp,vp,vu,tp]
end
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
    ≤(if e=13 then 14 else 116/5)*(c:ℝ)+76/5*t:=by
  intro n a M
  let b:=fun i=>rootMultiplicity 0 (form h 4 (P i) (Q i))
  have eq (i:I):a i=b i+c:=(charge h _ _ _ _ (fn i)).2
  have re:Repair h (C (X^(2*(t-v)))*B) e P Q b (fun _=>0) 0 (2*(v-t)) 0 0:=
    build hd bd rn hn vp qn pq fn raw
  have m (i:I):3*b i+2*(v-t)+0*0≤ M i:=by
   change _≤3*a i+2*v+2*0
   rw[eq];omega
  have q:=re.tariff m (fun i=>Nat.zero_le _) 0 (z/n) (by norm_num)
  have cost:(rootMultiplicity 0 (resultant h (C (X^(2*(t-v)))*B) 4 e):ℝ)+(c:ℝ)*e=
   (rootMultiplicity 0 (resultant (C (X^c)*h) B 4 e):ℝ)+((↑(2*(t-v)):ℝ)*4):=by
   exact_mod_cast (costs rn (2*(t-v))).2
  refine feeShared60 (n:=n) (b:=∑i,(b i:ℝ)) (by unfold n;exact_mod_cast pos) ze lo hi ?_ cost ?_
  ·simp only[eq,Nat.cast_add,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,n]
  simp only[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_zero,
   mul_zero,zero_mul,zero_pow (by decide:(2:ℕ)≠0),sub_zero,add_zero] at q
  exact q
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
    ≤(if e=13 then 14 else 116/5)*(c:ℝ)+76/5*tord T x:=by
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
theorem earn60 (e:ℕ) (lo:13≤e) (hi:e≤15) (n v j u a k q c t:ℝ) (np:0<n) (jj:0≤j)
  (te:a=n*(4*j+u)) (ke:n*n*j≤k)
  (fee:6*(zShared60 e/n)*a+v-q-3*(zShared60 e/n)^2*k≤(if e=13 then 14 else 116/5)*c+76/5*t):
  6*(zFlex60 e/n)*a+v-q-3*(zFlex60 e/n)^2*k≤
    (if e=13 then 14 else 116/5)*c+76/5*t+(if e=13 then 18 else 54/5)*u-33*j:=by
  rw[te] at fee ⊢
  have p:=mul_nonneg (sq_nonneg n) jj
  interval_cases e <;> norm_num[zFlex60,zShared60] at fee ⊢ <;> field_simp at fee ⊢ <;> linarith only[p,ke,fee]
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
