import ProximityPrize.SubmissionBinaryLower.FourthJetMint49
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxReflectClip51
set_option Elab.async false
set_option linter.all false
section UnitBlockDarbouxBrightAll51
section
set_option maxHeartbeats 470000
set_option maxRecDepth 5200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Ew.afk
open Polynomial ubi NQ
open scoped Classical BigOperators
local notation (priority:= high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
set_option linter.unusedSectionVars false
variable {g:Nx L} {m:Measure L} {B:ℕ}
namespace agj
variable (f:agj g m) (s:g.IS B)
section
lemma jbJ (i:Fin 4) (a:0< m.dist s.P (f.θ i)) (b:m.dist s.P (f.θ i)<=1):
  (s.M 1:ℝ)*m.dist s.P (f.θ i)<= f.F i:=by
 let t:=m.dist s.P (f.θ i)
 let z:=emb L s.P+f.θ i
 have j:m.low z t:=by
  right;exact max_le ((lt_max_iff.mp a).resolve_left (lt_irrefl _)).le le_rfl
 have l:0<= t:=a.le
 have n:t<=1:=b
 rw[F]
 apply le_trans (b:=m.val ((g.f.map (emb L)).eval (f.θ i))) _ (by linarith[min_le_left (0:ℝ) (m.val (f.θ i))])
 apply Measure.low.bound _ (f.fn i)
 rw[f.epQ s i z rfl]
 have c (u:ℕ) (k:ℕ) (h:s.M 1<= u+k):
   (s.M 1:ℝ)*t<=(u:ℝ)+k*t:=by
  have e:(s.M 1:ℝ)<= u+(k:ℝ):=by exact_mod_cast h
  linarith[mul_le_mul_of_nonneg_right e l,mul_le_mul_of_nonneg_left n (Nat.cast_nonneg (α:=ℝ) u)]
 change m.low _ ((s.M 1:ℝ)*t)
 apply Measure.low.plus
 .apply Measure.low.plus
  .apply Measure.low.plus
   .apply Measure.low.plus
    .exact ((m.aNb s.aYf.deriv).mul j).weaken (by
      have:=c (s.r-1) 1 (by have:=s.leR 1;omega)
      norm_num at this;exact this)
    .have d:jS (g.D s.P) s.d:=awE _ _
     exact((m.aNb d).mul (j.pow 2)).weaken (c _ _ (by have:=s.cd 1;omega))
   .have d:jS g.b (Nx.IS.b g B):=awE _ _
    exact((m.aNb d.deriv).mul (j.pow 3)).weaken (c _ _ (by have:=s.cb 1;omega))
  .have d:jS (g.E s.P) s.e:=awE _ _
   exact((m.aNb d).mul (j.pow 4)).weaken (c _ _ (s.ce 1))
 .have d:jS g.a (Nx.IS.a g B):=awE _ _
  exact((m.aNb d.deriv).mul (j.pow 5)).weaken (c _ _ (by have:=s.ca 1;omega))
end
section
lemma f9W {j:ℕ} (l:0< j) (d:0< f.gap s j) (z:L[X]) (c:jS z j):
  jS (g.h.eval (s.P+z)) (s.M j+1):=by
 let p:=s.P+z
 by_cases a:g.h.eval p=0
 .rw[show g.h.eval (s.P+z)=0 from a];exact dvd_zero _
 have k (i:Fin 4):emb L p+f.θ i≠0:=by
  intro w
  have e:=eq_neg_of_add_eq_zero_left w
  rw[CharTwo.neg_eq] at e
  have q:emb L (g.h.eval p)=0:=by rw[<-eval_map_apply,e,f.root]
  exact a (Measure.injective (by rwa [map_zero]))
 have h:jS (p+s.P) j:=by simpa [p,add_comm,add_assoc,add_left_comm,CharTwo.add_self_eq_zero] using c
 have b:f.H s j<=((g.h.eval p).rootMultiplicity 0:ℝ):=by
  rw[H,ite_eq_right l.ne',f.val p a]
  exact add_le_add le_rfl (Finset.sum_le_sum (fun i _=>m.cb7 h _ (k i)))
 have n:(s.M j:ℝ)<((g.h.eval p).rootMultiplicity 0:ℝ):=(sub_pos.mp d).trans_le b
 exact(aNl a).mpr (Nat.succ_le_of_lt (by exact_mod_cast n:s.M j<(g.h.eval p).rootMultiplicity 0))
lemma fvi [Infinite L] {j:ℕ} (A:0< j) (k:0< f.gap s j):
  s.M j< s.r/\s.M j< Nx.IS.a g B+4*j/\s.M j< Nx.IS.b g B+2*j:=by
 have first:=f.f9W s A k 0 (dvd_zero _)
 rw[add_zero] at first
 have u:s.M j+1<= s.r:=(aNl s.good).mp first
 have t (z:L[X]) (low:jS z j):jS (g.a*z^4+g.b*z^2) (s.M j+1):=by
  have d:=f.f9W s A k z low
  rw[g.cha,add_assoc] at d
  exact d.flip.mp first
 have o (c:L) (w:c≠0):Exact (C c*X^j) j:=by
  refine⟨dvd_mul_left _ _,fun h=>?_⟩
  have n:C c*X^j≠(0:L[X]):=mul_ne_zero (C_ne_zero.mpr w) (pow_ne_zero _ X_ne_zero)
  have l:=(m.aNb h).bound (fun z=>n (Measure.injective (by rwa [map_zero])))
  rw[m.test w j,Nat.cast_succ] at l
  linarith
 obtain⟨c,q⟩:=Infinite.exists_notMem_finset ({0,1}:Finset L)
 simp only[Finset.mem_insert,Finset.mem_singleton,not_or] at q
 have z:=o 1 one_ne_zero
 have v:=o c q.1
 have e:=o (1+c) (by rw[<-CharTwo.sub_eq_add,sub_ne_zero,ne_comm];exact q.2)
 rw[map_add,add_mul] at e
 have D:=s.rc
 have a:=z.branch v e (B:=B) (by omega) (t _ z.low) (t _ v.low)
 have x:=(t _ z.low).flip
 rw[z.b7c (B:=B) (by omega),z.b7c (B:=B) (by omega)] at x
 exact⟨u,a,x.mp a⟩
end
end agj
namespace Nx
namespace IS
def dhD (s:g.IS B) (j:ℕ):Prop:=
 (s.M (j+1)=s.d+(j+1)+1->2<= s.m j)/\(s.M (j+1)=s.e+3*(j+1)+1->4<= s.m j)
lemma hJr (s:g.IS B):s.dhD 0:=by
 have:=s.step 0;rw[zero] at this
 unfold dhD;omega
end IS
variable (f:agj g m) {j:ℕ}
lemma aCQ.uiW [Infinite L] (S:Finset (g.IS B))
  (G:∀s∈S,0< s.m (j+1))
  (o:Set.InjOn (fun s:g.IS B=>s.key (j+1)) ↑S) (a:g.IS B)
  (k:∀s∈aCQ.children j S a,s.dhD j)
  (h:0< f.gap a (j+1)):
  6*(∑s∈aCQ.children j S a,s.m (j+1))<=5*a.m j:=by
 let A:=aCQ.children j S a
 change 6*(∑s∈A,s.m (j+1))<=_
 by_cases q:A.Nonempty
 .obtain ⟨s,n⟩:=q
  have c (t:g.IS B) (l:t∈A):=G t (Finset.mem_of_mem_filter t l)
  have key:s.key j=a.key j:=(Finset.mem_filter.mp n).2
  rw[<-s.biz a key]
  have K:0< f.gap s (j+1):=by rw[f.abl s ((s.aNN a j).mp key)];exact h
  obtain⟨r,Q,R⟩:=f.fvi s (show 0< j+1 by omega) K
  have d:=s.cd (j+1+1)
  have e:=s.ce (j+1+1)
  have U:=s.step (j+1)
  obtain⟨N,O⟩:=k s n
  by_cases v:∃t∈A,s≠t
  .obtain ⟨t,l,x⟩:=v
   have z:=aCQ.cvT S o a n l x
   have w:A={s,t}:=by
    ext u
    simp only[Finset.mem_insert,Finset.mem_singleton]
    constructor
    .intro C
     by_contra! h
     exact s.two t (show 0< j+1 by omega) z (c s n) (c t l) u
      (aCQ.cvT S o a n C h.1.symm) (aCQ.cvT S o a l C h.2.symm) (c u C)
    rintro(rfl|rfl)<;>assumption
   rw[w,Finset.sum_pair x]
   have H:=s.active t (show 0< j+1 by omega) z (c s n) (c t l)
   have I:=t.active s (show 0< j+1 by omega) (by rwa [add_comm]) (c t l) (c s n)
   have P:=t.cd (j+1+1)
   have T:=t.step (j+1)
   have J:=s.abl t _ z.low
   omega
  push Not at v
  have D:A={s}:=by
   ext t;rw[Finset.mem_singleton]
   exact⟨fun l=>(v t l).symm,fun h=>h.symm ▸ n⟩
  rw[D,Finset.sum_singleton]
  have J:s.M (j+1)=min s.r (min (IS.a g B+4*(j+1)) (min (IS.b g B+2*(j+1))
    (min (s.e+3*(j+1)+1) (s.d+(j+1)+1)))):=ite_eq_right (Nat.succ_ne_zero _)
  omega
 simp[Finset.not_nonempty_iff_eq_empty.mp q]
end Nx
namespace Nx.ah4
variable (p:ah4 g B) (f:agj g m) (k:ℕ)
def alA (k j:ℕ):ℕ:=if j< k then 5 else 6
def fm7:= ∀j,j+1=k->∀s∈p.S (j+1),s.dhD j
lemma dqR:p.fm7 1:=by
 intro j a s _
 have:j=0:=by omega
 rw[this];exact s.hJr
lemma mGV [Infinite L] (j:ℕ)
  (c:∀s∈p.S (j+1),s.dhD j):
  6*p.carry f (j+1)<=5*∑s∈p.S j,(s.m j:ℝ)*f.gap s (j+1):=by
 let a:=p.row j
 let b:=p.row (j+1)
 unfold carry S
 rw[<-a.group b.S b.pos,Finset.mul_sum,Finset.mul_sum]
 apply Finset.sum_le_sum
 intro t _
 have h:(∑s∈aCQ.children j b.S t,(s.m (j+1):ℝ)*f.gap s (j+1))=
   (∑s∈aCQ.children j b.S t,(s.m (j+1):ℝ))*f.gap t (j+1):=by
  rw[Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s g
  have e:=(Finset.mem_filter.mp g).2
  rw[f.abl s ((s.aNN t j).mp e)]
 rw[h]
 rcases(f.nonneg t (j+1)).eq_or_lt with z|pos
 .rw[<-z];simp
 have d:6*(∑s∈aCQ.children j b.S t,(s.m (j+1):ℝ))<=5*(t.m j:ℝ):=by
  exact_mod_cast aCQ.uiW f b.S b.pos b.inj t
   (fun s g=>c s (Finset.mem_of_mem_filter s g)) pos
 rw[<-mul_assoc,<-mul_assoc]
 exact mul_le_mul_of_nonneg_right d pos.le
lemma i9T [Infinite L] (j:ℕ) (b:p.fm7 k):
  alA k j*p.E j+alA k (j+1)*p.carry f (j+1)<=
  alA k j*p.MS f j+alA k j*p.carry f j:=by
 by_cases q:j+1=k
 .have a:p.E j+∑s∈p.S j,(s.m j:ℝ)*f.gap s (j+1)=p.MS f j+p.carry f j:=by
   rw[E,MS,carry,<-Finset.sum_add_distrib,<-Finset.sum_add_distrib]
   exact Finset.sum_congr rfl fun s _=>bGr f s j
  rw[alA,alA,ite_eq_left (by omega:j< k),ite_eq_right (by omega: ¬ j+1< k)]
  norm_num
  linarith[p.mGV f j (b j q)]
 have a:alA k (j+1)=alA k j:=by unfold alA;split_ifs<;> omega
 rw[a,<-mul_add,<-mul_add]
 exact mul_le_mul_of_nonneg_left (p.move f j) (by positivity)
lemma cVo [Infinite L] (a:p.fm7 k):
  (∑j∈Finset.range B,alA k j*p.E j)<=∑j∈Finset.range B,alA k j*p.MS f j:=by
 have z:p.carry f 0=0:=by simp[carry]
 have e (n:ℕ):(∑j∈Finset.range n,alA k j*p.E j)+alA k n*p.carry f n<=
   ∑j∈Finset.range n,alA k j*p.MS f j:=by
  induction n with
  | zero=>simp[z]
  | succ j ih=>
   rw[Finset.sum_range_succ,Finset.sum_range_succ]
   linarith[p.i9T f k j a]
 have q:0<= p.carry f B:=Finset.sum_nonneg (fun s _=>mul_nonneg (by positivity) (f.nonneg s B))
 exact le_trans (le_add_of_nonneg_right (mul_nonneg (by positivity) q)) (e B)
end Nx.ah4
namespace Nx.IS
open ah4
variable (s:g.IS B)
def aNw (k n:ℕ) (z:ℝ):ℝ:=
 ∑j∈Finset.range n,(alA k j:ℝ)*((s.m j:ℝ)*auY j z)
lemma abQ {k n:ℕ} (a:k<= n) {z:ℝ} (b:z<=(k:ℝ)):
  s.kO n z=s.kO k z:=by
 induction n,a using Nat.le_induction with
 | base=>rfl
 | succ n a ih=>
  rw[s.bsH,bzZ (b.trans (by exact_mod_cast a:(k:ℝ)<= n))]
  simpa
lemma hUh (a:g.asD) (j:ℕ):s.m j<=5:=by
 induction j with
 | zero=>exact s.dzR a
 | succ j ih=>simpa using (s.bpp (j+1) (Nat.succ_pos j)).trans (by simpa)
lemma fwQ (f:g.asD) (k n:ℕ) (z:ℝ):
  s.aNw k n z<=5*s.kO n z+5*max 0 (min (n:ℝ) z-k):=by
 induction n with
 | zero=>simp[aNw,kO]
 | succ j ih=>
  have h:s.aNw k (j+1) z=s.aNw k j z+(alA k j:ℝ)*((s.m j:ℝ)*auY j z):=
   Finset.sum_range_succ _ _
  rw[h,s.bsH]
  by_cases q:j< k
  .have h:min ((j+1:ℕ):ℝ) z<= k:=(min_le_left _ _).trans (by exact_mod_cast q:((j+1:ℕ):ℝ)<= k)
   have i:min (j:ℝ) z<= k:=(min_le_left _ _).trans (by exact_mod_cast q.le)
   rw[max_eq_left (sub_nonpos.mpr i)] at ih
   rw[alA,ite_eq_left q,max_eq_left (sub_nonpos.mpr h)]
   norm_num
   linarith
  have e:(k:ℝ)<= j:=by exact_mod_cast (not_lt.mp q)
  rw[alA,ite_eq_right q]
  rcases le_total z (k:ℝ) with c|d
  .rw[min_eq_right (c.trans e)] at ih
   rw[bzZ (c.trans e),min_eq_right (c.trans (e.trans (by norm_num:(j:ℝ)<=((j+1:ℕ):ℝ))))]
   simpa using ih
  have a:=le_min e d
  have b:=le_min (e.trans (by norm_num:(j:ℝ)<=((j+1:ℕ):ℝ))) d
  rw[max_eq_right (sub_nonneg.mpr a)] at ih
  rw[max_eq_right (sub_nonneg.mpr b)]
  have l:=mul_le_mul_of_nonneg_right (by exact_mod_cast s.hUh f j:(s.m j:ℝ)<=5) (cTB j z)
  norm_num
  unfold auY at *
  push_cast at *
  linarith
end Nx.IS
namespace agj
variable (f:agj g m) (s:g.IS B)
lemma edW (j:g.asD) (i:Fin 4):
  s.aNw 1 B (m.dist s.P (f.θ i))<=5*f.F i:=by
 let z:=m.dist s.P (f.θ i)
 apply(s.fwQ j 1 B z).trans
 by_cases zero:B=0
 .subst B
  have e:0<= z:=m.bzX _ _
  simp[Nx.IS.kO,min_eq_left e]
  linarith[f.bve i]
 obtain c|l:=le_total z 1
 .have b:min (B:ℝ) z<=1:=(min_le_right _ _).trans c
  have k:1<= B:=by omega
  rw[s.abQ k (by simpa:z<=((1:ℕ):ℝ)),Nat.cast_one,max_eq_left (sub_nonpos.mpr b)]
  have d:0<= z:=m.bzX _ _
  rw[s.bsH,auY,Nat.cast_zero,min_eq_left d,Nat.cast_one,min_eq_right c]
  simp[Nx.IS.kO,Nx.IS.m]
  rcases d.eq_or_lt with q|a
  .rw[<-q];linarith[f.bve i]
  exact f.jbJ s i a c
 have v:max 0 (min (B:ℝ) z-1)<= z-1:=max_le (by linarith) (sub_le_sub_right (min_le_right _ _) _)
 have a:0< z:=by linarith
 rw[Nat.cast_one]
 have h:s.kO B z+z-1<= f.F i:=f.axe s i a
 linarith
end agj
namespace Nx.ah4
variable (p:ah4 g B) (f:agj g m) (k:ℕ)
def bBw:=(Finset.range B).biUnion p.S
lemma cU8 (i:Fin 4) (active:p.bBw.Nonempty):
  ∃t∈p.bBw,
   (∀s∈p.bBw,m.dist s.P (f.θ i)<= m.dist t.P (f.θ i)) /\
   (∑j∈Finset.range B,alA k j*p.root m (f.θ i) j)<= t.aNw k B (m.dist t.P (f.θ i)):=by
 obtain⟨t,d,a⟩:=Finset.exists_max_image p.bBw (fun s=>m.dist s.P (f.θ i)) active
 refine⟨t,d,a,?_⟩
 apply Finset.sum_le_sum
 intro j b
 exact mul_le_mul_of_nonneg_left (p.one m _ t j (fun s c=>a s
  (Finset.mem_biUnion.mpr ⟨j,b,c⟩))) (by positivity)
lemma cU7 (a:0< k):
  (∑j∈Finset.range B,alA k j*p.MS f j)=
  (if 0< B then 5*∑s∈p.S 0,(s.m 0:ℝ)*f.V else 0)+
   ∑i,∑j∈Finset.range B,alA k j*p.root m (f.θ i) j:=by
 simp_rw[p.b0u f,mul_add,Finset.mul_sum,mul_ite,mul_zero]
 rw[Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.sum_comm (s:=Finset.range B)]
 simp[alA,a,Finset.mul_sum]
include f in
lemma ehS [Infinite L]:
  (∑j∈Finset.range B,alA 1 j*∑s∈p.S j,(s.m j)^2)<=5*(resultant g.f g.h 5 4).rootMultiplicity 0:=by
 by_cases a:p.bBw.Nonempty
 .have d:(∑s∈p.S 0,(s.m 0:ℝ))<=5:=by
   have h:(∑s∈p.S 0,s.m 0)<=5:=by
    have u:=IS.bOX p.hp (p.S 0) (p.row 0).inj
    unfold aUM at u;split_ifs at u<;>omega
   exact_mod_cast h
  have root (i:Fin 4):(∑j∈Finset.range B,alA 1 j*p.root m (f.θ i) j)<=5*f.F i:=by
   obtain⟨t,_,_,b⟩:=p.cU8 f 1 i a
   exact b.trans (f.edW t p.hp i)
  have h:=(p.cVo f 1 p.dqR)
  rw[p.cU7 f 1 (by decide),<-Finset.sum_mul] at h
  have v:=mul_le_mul_of_nonneg_right d f.zero
  have q:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>root i)
  rw[<-Finset.mul_sum] at q
  have t:(∑j∈Finset.range B,alA 1 j*p.E j)<=5*((resultant g.f g.h 5 4).rootMultiplicity 0:ℝ):=by
   rw[f.many]
   unfold agj.F at q
   split_ifs at h<;>linarith[f.zero]
  unfold E at t
  exact_mod_cast t
 have c (j:ℕ) (e:j∈Finset.range B):p.S j=∅:=by
  apply Finset.not_nonempty_iff_eq_empty.mp
  rintro⟨s,k⟩
  exact a ⟨s,Finset.mem_biUnion.mpr ⟨j,e,k⟩⟩
 rw[Finset.sum_eq_zero (fun j e=>by simp[c j e])]
 exact Nat.zero_le _
end Nx.ah4
namespace agj
variable (f:agj g m) (s:g.IS B)
def u2J (p:L[X]):=X*p.derivative+p
lemma ejO {p:L[X]} {n:ℕ} (a:jS p n) (c:n=1\/n=3):
  jS (u2J p) (n+1):=by
 obtain⟨q,rfl⟩:=a
 have b:(2:L[X])=0:=CharTwo.two_eq_zero
 have d:(3:L[X])=1:=by linear_combination b
 unfold u2J
 rcases c with rfl|rfl
 .rw[derivative_mul,derivative_X_pow]
  refine⟨q.derivative,?_⟩
  simp only[Nat.cast_one,map_one,one_mul,pow_one,Nat.reduceSub,pow_zero]
  linear_combination (X*q)*b
 rw[derivative_mul,derivative_X_pow]
 refine⟨q.derivative,?_⟩
 rw[map_natCast,Nat.cast_ofNat,d]
 simp only[one_mul,Nat.reduceSub]
 linear_combination (X^3*q)*b
lemma hzv (i:Fin 4) (z:Ext L) (e:z=emb L s.P+f.θ i):
  emb L X*(g.f.map (emb L)).eval (f.θ i)=
  emb L (u2J (g.h.eval s.P))*z+emb L (X*g.D s.P)*z^2+emb L (u2J g.b)*z^3+
   emb L (X*g.E s.P)*z^4+emb L (u2J g.a)*z^5:=by
 have h:=f.root i
 have v:emb L s.P+z=f.θ i:=by rw[e,<-add_assoc,CharTwo.add_self_eq_zero,zero_add]
 rw[<-v] at h
 have r:emb L (g.h.eval s.P)+emb L g.a*z^4+emb L g.b*z^2=0:=by
  simp only[Nx.h,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_C,Polynomial.map_X,Polynomial.map_pow,
   eval_mul,eval_add,eval_C,eval_X,eval_pow] at h
  rw[show (emb L s.P+z)^4=(emb L s.P)^4+z^4 from add_pow_char_pow _ _ 2 2,CharTwo.add_sq] at h
  rw[g.cxw]
  simp only[map_add,map_mul,map_pow]
  linear_combination h
 rw[f.epQ s i z e]
 simp only[u2J,map_mul,map_add]
 linear_combination -z*r
end agj
namespace Nx.IS
def umW (s:g.IS B):Prop:=s.M 1=3/\2<= s.d
lemma umW.bds {s:g.IS B} (h:s.umW):
  3<= s.r/\1<= b g B/\s.m 1<=2:=by
 obtain⟨f,d⟩:=h
 have step:s.M 1+s.m 1=s.M 2:=s.step 1
 have:=s.leR 1
 have:=s.cb 1
 have:=s.ca 1
 have:=s.cb 2
 have:=s.ce 1
 have c:s.M 1= min s.r (min (a g B+4*1) (min (b g B+2*1)
  (min (s.e+3*1+1) (s.d+1+1)))):=ite_eq_right (by decide)
 have:=s.leR 2
 omega
end Nx.IS
namespace agj
variable (f:agj g m) (s:g.IS B)
lemma ftf {p:L[X]} {n:ℕ} (a:jS p n):jS (u2J p) n:=by
 have z:jS (X:L[X]) 1:=by simp[jS]
 exact((z.mul a.deriv).down (by omega)).add a
lemma gbc (i:Fin 4) (q:s.umW) (a:0< m.dist s.P (f.θ i)) (w:ℝ)
  (low:w<=(max 4 (s.M 2):ℕ)+m.dist s.P (f.θ i))
  (d2:w<=3+2*m.dist s.P (f.θ i))
  (l:w<=2+3*m.dist s.P (f.θ i))
  (n:w<=1+4*m.dist s.P (f.θ i))
  (o:w<=5*m.dist s.P (f.θ i)):
  w<=1+f.F i:=by
 let t:=m.dist s.P (f.θ i)
 let z:=emb L s.P+f.θ i
 have d:m.low z t:=by
  right;exact max_le ((lt_max_iff.mp a).resolve_left (lt_irrefl _)).le le_rfl
 have e:emb L X≠0:=fun v=>X_ne_zero (Measure.injective (by rwa [map_zero]))
 have h:m.low (emb L X*(g.f.map (emb L)).eval (f.θ i)) w:=by
  rw[f.hzv s i z rfl]
  obtain⟨G,C,_⟩:=q.bds
  have H:jS (u2J (g.h.eval s.P)) (max 4 (s.M 2)):=by
   obtain le|A:=le_total (s.M 2) 4
   .rw[max_eq_left le];exact ejO (s.aYf.down G) (by omega)
   rw[max_eq_right A]
   exact ftf (s.aYf.down (s.leR 2))
  have j:jS (X:L[X]) 1:=by simp[jS]
  apply Measure.low.plus
  .apply Measure.low.plus
   .apply Measure.low.plus
    .apply Measure.low.plus
     .exact ((m.aNb H).mul d).weaken low
     have r:jS (g.D s.P) 2:=(awE _ B).down q.2
     exact((m.aNb (j.mul r)).mul (d.pow 2)).weaken (by norm_num;exact d2)
    have k:jS g.b 1:=(awE _ B).down C
    exact((m.aNb (ejO k (by omega))).mul (d.pow 3)).weaken (by norm_num;exact l)
   have u:jS (X*g.E s.P) 1:=by simp[jS]
   exact((m.aNb u).mul (d.pow 4)).weaken (by norm_num;exact n)
  exact((m.any _).mul (d.pow 5)).weaken (by norm_num;exact o)
 have c:=h.bound (mul_ne_zero e (f.fn i))
 rw[m.prod e (f.fn i),m.Bk X_ne_zero] at c
 rw[show rootMultiplicity 0 (X:L[X])=1 by simpa using (rootMultiplicity_X_sub_C_self (x:=(0:L))),Nat.cast_one] at c
 rw[F]
 linarith[min_le_left (0:ℝ) (m.val (f.θ i))]
end agj
namespace agj
variable (f:agj g m) (s:g.IS B)
section
lemma jcZ (q:s.umW) (i:Fin 4) (x:ℝ) (b:x=m.dist s.P (f.θ i)) (c:0<= x)
  (d:x<=1):5*x<=1+f.F i:=by
 rcases c.eq_or_lt with rfl|a
 .linarith[f.bve i]
 have h:(4:ℝ)<=(max 4 (s.M 2):ℕ):=by exact_mod_cast (le_max_left 4 (s.M 2))
 refine f.gbc s i q (by rwa [<-b]) _ ?_ ?_ ?_ ?_ ?_<;>rw[<-b]<;>linarith
lemma l22 (q:s.umW) (i:Fin 4) (x:ℝ) (k:x=m.dist s.P (f.θ i)) (o:1<= x)
  (n:x<=2):4+(s.m 1:ℝ)*(x-1)<= f.F i:=by
 have a:0< m.dist s.P (f.θ i):=by linarith
 have d:(s.m 1:ℝ)<=2:=by exact_mod_cast q.bds.2.2
 have h:(4:ℝ)<=(max 4 (s.M 2):ℕ):=by exact_mod_cast (le_max_left 4 (s.M 2))
 have j:(s.m 1:ℝ)*(x-1)<=2*(x-1):=
  mul_le_mul_of_nonneg_right d (by linarith)
 have first:5+(s.m 1:ℝ)*(x-1)<=(max 4 (s.M 2):ℕ)+x:=by
  obtain b|c:=le_or_gt (s.m 1) 1
  .have l:(s.m 1:ℝ)<=1:=by exact_mod_cast b
   linarith[mul_le_mul_of_nonneg_right l (show 0<= x-1 by linarith)]
  have u:=q.1
  have e:s.M 1+s.m 1=s.M 2:=s.step 1
  have g:(5:ℝ)<=(max 4 (s.M 2):ℕ):=by exact_mod_cast (show 5<= max 4 (s.M 2) by omega)
  linarith
 have v:5+(s.m 1:ℝ)*(x-1)<=1+f.F i:=by
  refine f.gbc s i q a _ ?_ ?_ ?_ ?_ ?_<;>rw[<-k]<;>linarith
 linarith
end
section
lemma gbC (w:g.asD) (i:Fin 4) (q:s.umW):
  s.aNw 1 B (m.dist s.P (f.θ i))+5*(2*min 1 (m.dist s.P (f.θ i))-1)
   <= 5*f.F i+(s.m 1:ℝ)*auY 1 (m.dist s.P (f.θ i)):=by
 let z:=m.dist s.P (f.θ i)
 have j:2<= B:=by have:=s.rc;have:=q.bds.1;omega
 have o:0<= z:=m.bzX _ _
 have l:min (B:ℝ) z<= z:=min_le_right _ _
 have a:s.aNw 1 B z=s.aNw 2 B z+(s.m 1:ℝ)*auY 1 z:=by
  have b (n:ℕ) (u:2<= n):s.aNw 1 n z=s.aNw 2 n z+(s.m 1:ℝ)*auY 1 z:=by
   induction n,u using Nat.le_induction with
   | base=>norm_num[Nx.IS.aNw,Finset.sum_range_succ,Nx.ah4.alA];ring
   | succ n c ih=>
    unfold Nx.IS.aNw at *
    rw[Finset.sum_range_succ,Finset.sum_range_succ,ih]
    rw[Nx.ah4.alA,Nx.ah4.alA,ite_eq_right (by omega: ¬ n<1),ite_eq_right (by omega: ¬ n<2)]
    ring
  exact b B j
 rw[a,add_right_comm]
 apply add_le_add<;>try exact le_rfl
 apply(add_le_add (s.fwQ w 2 B z) le_rfl).trans
 rw[Nat.cast_ofNat]
 obtain d|k:=le_total z 1
 .rw[s.abQ (show 1<= B by omega) (by simpa:z<=((1:ℕ):ℝ)),
   max_eq_left (sub_nonpos.mpr (by linarith:min (B:ℝ) z<=2)),min_eq_right d]
  have t:=f.jcZ s q i z rfl o d
  have e:s.kO 1 z=3*z:=by
   rw[s.bsH,auY,Nat.cast_zero,min_eq_left o,Nat.cast_one,min_eq_right d]
   simp[Nx.IS.kO,Nx.IS.m,q.1]
  rw[e];linarith
 rw[min_eq_left k]
 obtain c|A:=le_total z 2
 .rw[s.abQ j (by simpa:z<=((2:ℕ):ℝ)),max_eq_left (sub_nonpos.mpr (l.trans c))]
  have t:=f.l22 s q i z rfl k c
  have e:s.kO 2 z=3+(s.m 1:ℝ)*(z-1):=by
   have r:((1:ℕ):ℝ)<= z:=by simpa
   have x:z<=((1+1:ℕ):ℝ):=by norm_num;exact c
   rw[s.bsH,s.eBB r,auY,min_eq_right x,min_eq_left r,q.1]
   norm_num
  rw[e];linarith
 have v:max 0 (min (B:ℝ) z-2)<= z-2:=max_le (by linarith) (sub_le_sub_right l _)
 have h:s.kO B z+z-1<= f.F i:=f.axe s i (by change 0< z;linarith)
 linarith
end
end agj
namespace Nx.IS
lemma umW.btO {s t:g.IS B} (q:s.umW) (e:s.key 0=t.key 0):t.umW:=by
 have l:jS (s.P+t.P) 1:=(s.aNN t 0).mp e
 have a:jS g.b 1:=(awE _ B).down q.bds.2.1
 have v:jS (g.D s.P+g.D t.P) 2:=by
  obtain⟨p,c⟩:=a.mul l
  unfold Nx.D
  rw[add_add_add_comm,CharTwo.add_self_eq_zero,zero_add,<-derivative_add,<-mul_add,c]
  rw[show 1+1=2 by decide,sq,derivative_mul,derivative_mul,derivative_X,one_mul,mul_one,
   CharTwo.add_self_eq_zero,zero_mul,zero_add]
  rw[jS,sq];exact dvd_mul_right (X*X) p.derivative
 have K:2<= B:=by have:=s.rc;have:=q.bds.1;omega
 exact⟨(s.abl t 1 l).symm.trans q.1,(v.flip.mp ((awE _ B).down q.2)).toOrd K⟩
end Nx.IS
namespace agj
variable (f:agj g m) (s:g.IS B)
lemma lNa [Infinite L] (q:s.umW):
  f.gap s 1=0/\f.gap s 2=0:=by
 obtain⟨k,d⟩:=q
 have j:s.M 1= min s.r (min (Nx.IS.a g B+4*1) (min (Nx.IS.b g B+2*1)
  (min (s.e+3*1+1) (s.d+1+1)))):=ite_eq_right (by decide)
 have h:s.M 2= min s.r (min (Nx.IS.a g B+4*2) (min (Nx.IS.b g B+2*2)
  (min (s.e+3*2+1) (s.d+2+1)))):=ite_eq_right (by decide)
 constructor
 .symm;apply(f.nonneg s 1).eq_of_not_lt
  intro c
  have:=f.fvi s (show 0<1 by decide) c
  omega
 symm;apply(f.nonneg s 2).eq_of_not_lt
 intro c
 have:=f.fvi s (show 0<2 by decide) c
 omega
end agj
namespace Nx.ah4
variable (p:ah4 g B) (f:agj g m) (s:g.IS B)
def uwh:=aCQ.children 0 (p.S 1) s
def cL5 (i:Fin 4):= ∑t∈p.uwh s,(t.m 1:ℝ)*auY 1 (m.dist t.P (f.θ i))
lemma hQU [Infinite L] (q:s.umW):
  (∑i,p.cL5 f s i)=∑t∈p.uwh s,(t.m 1:ℝ)^2:=by
 unfold cL5
 rw[Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro t d
 have e:=q.btO (Finset.mem_filter.mp d).2.symm
 obtain⟨a,b⟩:=f.lNa t e
 have c:=bGr f t 1
 rw[a,b] at c
 rw[<-Finset.mul_sum]
 simp only[agj.H,Nat.succ_ne_zero,ite_false,add_sub_add_left_eq_sub,
  <-Finset.sum_sub_distrib,mul_zero,add_zero] at c
 exact c.symm
lemma ehx (i:Fin 4):0<= p.cL5 f s i:=
 Finset.sum_nonneg fun _ _=>mul_nonneg (by positivity) (cTB _ _)
lemma hQW (i:Fin 4) (t:g.IS B) (e:t.key 0=s.key 0):
  (t.m 1:ℝ)*auY 1 (m.dist t.P (f.θ i))<= p.cL5 f s i:=by
 by_cases z:t.m 1=0
 .rw[z,Nat.cast_zero,zero_mul];exact p.ehx f s i
 obtain⟨u,j,h⟩:=(p.row 1).cover t (Nat.pos_of_ne_zero z)
 have c:jS (u.P+t.P) 2:=(u.aNN t 1).mp h
 have k:u.key 0=s.key 0:=((u.aNN t 0).mpr (c.down (by omega))).trans e
 have d:u∈p.uwh s:=Finset.mem_filter.mpr ⟨j,k⟩
 apply le_trans _ (Finset.single_le_sum (f:=fun a:g.IS B=>
  (a.m 1:ℝ)*auY 1 (m.dist a.P (f.θ i)))
   (fun a _=>mul_nonneg (by positivity) (cTB _ _)) d)
 rw[u.biz t h]
 apply mul_le_mul_of_nonneg_left _ (by positivity)
 have a:=m.cb7 c _ (f.away u i)
 have b:=m.cb7 (show jS (t.P+u.P) 1 from
  (by rw[add_comm];exact c.down (by omega))) _ (f.away t i)
 unfold auY
 exact sub_le_sub (le_min (min_le_left _ _) a) (le_min (min_le_left _ _) b)
end Nx.ah4
namespace agj
variable (f:agj g m) (s:g.IS B)
lemma meX [Infinite L] (q:s.umW) (r:Exact g.b 1):f.V<=1:=by
 by_contra! h
 have K:3<= B:=le_trans q.bds.1 s.rc
 have n (z:L[X]):jS (g.a*z^4+g.b*z^2) 2:=by
  have d:jS (g.h.eval (s.P+z)) 2:=by
   by_cases m:g.h.eval (s.P+z)=0
   .rw[m];exact dvd_zero _
   have t:(1:ℝ)<((g.h.eval (s.P+z)).rootMultiplicity 0:ℝ):=by
    rw[f.val _ m]
    exact h.trans_le (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _=>le_max_left _ _))
   exact(aNl m).mpr (Nat.succ_le_of_lt (by exact_mod_cast t:
    1<(g.h.eval (s.P+z)).rootMultiplicity 0))
  rw[g.cha,add_assoc] at d
  exact d.flip.mp (s.aYf.down (by have:=q.bds.1;omega))
 have j (c:L) (w:c≠0):Exact (C c) 0:=by
  refine⟨by simp[jS],fun h=>?_⟩
  have e:=(aNl (C_ne_zero.mpr w)).mp h
  simp at e
 obtain⟨c,k⟩:=Infinite.exists_notMem_finset ({0,1}:Finset L)
 simp only[Finset.mem_insert,Finset.mem_singleton,not_or] at k
 have z:=j 1 one_ne_zero
 have v:=j c k.1
 have e:=j (1+c) (by rw[<-CharTwo.sub_eq_add,sub_ne_zero,ne_comm];exact k.2)
 rw[map_add] at e
 have a:=z.branch v e (B:=B) (by omega) (n _) (n _)
 have o:=(n (C 1)).flip
 rw[z.b7c (B:=B) (by omega),z.b7c (B:=B) (by omega)] at o
 have l:=o.mp a
 exact r.strict ((awE _ B).down (by omega))
lemma jmg (q:s.umW) (k:jS g.a 1) (d:Exact g.b 1) (i:Fin 4)
  (a:0< m.dist s.P (f.θ i)):1<= m.dist s.P (f.θ i):=by
 by_contra! h
 let t:=m.dist s.P (f.θ i)
 let z:=emb L s.P+f.θ i
 have x:0< t:=a
 have w:t<1:=h
 have val:m.val z=t:=(max_eq_right ((lt_max_iff.mp a).resolve_left (lt_irrefl _)).le).symm
 have c:z≠0:=f.away s i
 have r:=f.root i
 have v:emb L s.P+z=f.θ i:=by unfold z;rw[<-add_assoc,CharTwo.add_self_eq_zero,zero_add]
 rw[<-v] at r
 have n:emb L (g.h.eval s.P)+emb L g.a*z^4+emb L g.b*z^2=0:=by
  simp only[Nx.h,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_C,Polynomial.map_X,Polynomial.map_pow,
   eval_mul,eval_add,eval_C,eval_X,eval_pow] at r
  rw[show (emb L s.P+z)^4=(emb L s.P)^4+z^4 from add_pow_char_pow _ _ 2 2,CharTwo.add_sq] at r
  rw[g.cxw]
  simp only[map_add,map_mul,map_pow]
  linear_combination r
 have j:=eq_neg_of_add_eq_zero_left n
 rw[CharTwo.neg_eq] at j
 have l:m.low z t:=Or.inr val.ge
 have H:m.low (emb L (g.h.eval s.P)+emb L g.a*z^4) (min 3 (1+4*t)):=by
  refine Measure.low.plus ?_ ?_
  .apply (m.aNb (s.aYf.down q.bds.1)).weaken
   norm_num
  apply((m.aNb k).mul (l.pow 4)).weaken
  norm_num
 rw[j] at H
 have e:emb L g.b≠0:=fun v=>d.ne (Measure.injective (by rwa [map_zero]))
 have h:=H.bound (mul_ne_zero e (pow_ne_zero _ c))
 rw[m.prod e (pow_ne_zero _ c),m.Bk d.ne,d.order,sq,m.prod c c,val] at h
 norm_num at h
 rcases h with u|o<;>linarith
end agj
namespace Nx.ah4
variable (p:ah4 g B) (f:agj g m) (s:g.IS B)
section
lemma jan (q:s.umW) (a:s∈p.S 0) (i:Fin 4) (x:ℝ)
  (g:x<=2*min 1 (m.dist s.P (f.θ i))-1\/(x=0/\m.dist s.P (f.θ i)=0)):
  (∑j∈Finset.range B,alA 1 j*p.root m (f.θ i) j)+5*x<=5*f.F i+p.cL5 f s i:=by
 have K:0< B:=by have:=s.rc;have:=q.bds.1;omega
 have k:s∈p.bBw:=Finset.mem_biUnion.mpr ⟨0,Finset.mem_range.mpr K,a⟩
 obtain⟨t,_,b,c⟩:=p.cU8 f 1 i ⟨s,k⟩
 apply(add_le_add c le_rfl).trans
 by_cases z:x<=0
 .linarith[f.edW t p.hp i,p.ehx f s i]
 obtain l|⟨n,_⟩:=g
 .have d:0< m.dist s.P (f.θ i):=by linarith[min_le_right (1:ℝ) (m.dist s.P (f.θ i))]
  have e:0< m.dist t.P (f.θ i):=d.trans_le (b s k)
  have key:s.key 0=t.key 0:=(s.aNN t 0).mpr (m.ctF (θ:=f.θ i) (j:=0) (by simpa using d) (by simpa using e))
  have r:=f.gbC t p.hp i (q.btO key)
  have h:=min_le_min (le_refl (1:ℝ)) (b s k)
  linarith[p.hQW f s i t key.symm]
 linarith
include f in
lemma hOa [Infinite L] (q:s.umW) (a:s∈p.S 0) (x:Fin 4->ℝ)
  (b:∀i,x i<=2*min 1 (m.dist s.P (f.θ i))-1\/(x i=0/\m.dist s.P (f.θ i)=0))
  (c:2+(∑t∈p.S 0,(t.m 0:ℝ))*f.V<=5*f.V+∑i,x i):
  10+(∑j∈Finset.range B,alA 1 j*∑t∈p.S j,(t.m j)^2) <=
  5*(resultant g.f g.h 5 4).rootMultiplicity 0+∑t∈p.uwh s,(t.m 1)^2:=by
 have K:0< B:=by have:=s.rc;have:=q.bds.1;omega
 have h:=p.cVo f 1 p.dqR
 rw[p.cU7 f 1 (by decide),ite_eq_left K,<-Finset.sum_mul] at h
 have r:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>p.jan f s q a i (x i) (b i))
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,<-Finset.mul_sum,p.hQU f s q] at r
 have t:10+(∑j∈Finset.range B,alA 1 j*p.E j) <=
   5*((resultant g.f g.h 5 4).rootMultiplicity 0:ℝ)+∑t∈p.uwh s,(t.m 1:ℝ)^2:=by
  rw[f.many]
  unfold agj.F at r
  linarith
 unfold E at t
 exact_mod_cast t
end
section
include f in
lemma umW [Infinite L] (q:s.umW) (a:s∈p.S 0)
  (c:(∑t∈p.S 0,t.m 0)<=3\/(jS g.a 1/\Exact g.b 1)):
  10+(∑j∈Finset.range B,alA 1 j*∑t∈p.S j,(t.m j)^2) <=
  5*(resultant g.f g.h 5 4).rootMultiplicity 0+∑t∈p.uwh s,(t.m 1)^2:=by
 have H:=f.nonneg s 1
 simp only[agj.gap,agj.H,q.1,one_ne_zero,ite_false,Nat.cast_one,Nat.cast_ofNat] at H
 rcases c with l|⟨k,e⟩
 .refine p.hOa f s q a (fun i=>2*min 1 (m.dist s.P (f.θ i))-1) (fun _=>Or.inl le_rfl) ?_
  have h:(∑t∈p.S 0,(t.m 0:ℝ))<=3:=by exact_mod_cast l
  rw[Finset.sum_sub_distrib,<-Finset.mul_sum,Finset.sum_const]
  norm_num
  linarith[mul_le_mul_of_nonneg_right h f.zero]
 refine p.hOa f s q a (fun i=>min 1 (m.dist s.P (f.θ i))) ?_ ?_
 .intro i
  rcases(m.bzX s.P (f.θ i)).eq_or_lt with z|d
  .exact Or.inr ⟨by rw[<-z];norm_num,z.symm⟩
  rw[min_eq_left (f.jmg s q k e i d)]
  exact Or.inl (by norm_num)
 have h:(∑t∈p.S 0,(t.m 0:ℝ))<=5:=by
  have u:=IS.bOX p.hp (p.S 0) (p.row 0).inj
  have v:(∑t∈p.S 0,t.m 0)<=5:=by unfold aUM at u;split_ifs at u<;>omega
  exact_mod_cast v
 linarith[f.meX s q e,mul_le_mul_of_nonneg_right h f.zero]
end
end Nx.ah4
namespace Nx
variable (p:ah4 g B) (s:g.IS B)
lemma ah4.lhn (q:s.umW) (a:s∈p.S 0) (n:s.P.eval 0=0)
  (o:Oi g.f 3) (K:Oi g.h 3)
   :
  ((∑t∈p.S 0,t.m 0)<=3\/(jS g.a 1/\Exact g.b 1))\/(Exact g.a 1/\jS g.b 2):=by
 by_cases z:jS g.a 1/\Exact g.b 1
 .exact Or.inl (Or.inr z)
 by_cases M:Exact g.a 1/\jS g.b 2
 .exact Or.inr M
 left;left
 have c:g.c.eval 0=0:=by
  simpa [Nx.h,coeff_add,coeff_C_mul_X_pow,coeff_zero_eq_eval_zero] using K 0 0 (by decide)
 have b:g.b.eval 0=0:=by
  simpa [Nx.h,coeff_add,coeff_C_mul_X_pow,coeff_C,coeff_zero_eq_eval_zero] using K 0 2 (by decide)
 have D:residue g.h=C (g.a.eval 0)*X^4:=by simp[residue,Nx.h,b,c]
 have j (t:g.IS B) (l:t∈p.S 0):t.P.eval 0=0:=by
  have k:0< t.m 0:=(p.row 0).pos t l
  have J (A:L[X]) (k:(X-C (t.P.eval 0))^t.m 0∣A):A.eval (t.P.eval 0)=0:=by
   obtain⟨r,rfl⟩:=k
   simp[zero_pow (show t.m 0≠0 by omega)]
  by_contra v
  have H:g.a.eval 0=0:=by
   have h:=J _ t.eyh
   rw[D,eval_mul,eval_C,eval_pow,eval_X] at h
   exact(mul_eq_zero.mp h).resolve_right (pow_ne_zero _ v)
  have Q:jS g.b 1:=(awE _ B).down q.bds.2.1
  have G:jS g.a 1:=by rw[jS,pow_one,X_dvd_iff,coeff_zero_eq_eval_zero];exact H
  have I:jS g.b 2:=by
   by_contra e
   exact z ⟨G,Q,e⟩
  have R:g.b.derivative.eval 0=0:=by
   obtain⟨r,h⟩:=I.deriv
   rw[h,eval_mul,eval_pow,eval_X]
   norm_num
  have O:jS g.a 2:=by
   by_contra e
   exact M ⟨⟨G,e⟩,I⟩
  have N:g.a.derivative.eval 0=0:=by
   obtain⟨r,h⟩:=O.deriv
   rw[h,eval_mul,eval_pow,eval_X]
   norm_num
  have i:g.w.eval 0=0:=by
   simpa [Nx.f,coeff_add,coeff_C_mul_X_pow,coeff_C_mul,coeff_X,coeff_zero_eq_eval_zero] using o 0 0 (by decide)
  have W:g.v.eval 0=0:=by
   simpa [Nx.f,coeff_add,coeff_C_mul_X_pow,coeff_C_mul,coeff_X,coeff_C,coeff_zero_eq_eval_zero] using o 0 2 (by decide)
  have T:g.c.derivative.eval 0=0:=by
   simpa [Nx.f,coeff_add,coeff_C_mul_X_pow,coeff_C_mul,coeff_X,coeff_C,coeff_zero_eq_eval_zero] using o 0 1 (by decide)
  have x:residue g.f=C (g.u.eval 0)*X^4:=by
   simp[residue,Nx.f,R,i,W,T,N]
  have h:=J _ t.f1Y
  rw[x,eval_mul,eval_C,eval_pow,eval_X] at h
  have V:=(mul_eq_zero.mp h).resolve_right (pow_ne_zero _ v)
  rcases p.hp with U|hp
  .exact U (by simp[x,V])
  exact hp (by simp[D,H])
 have d:p.S 0={s}:=by
  ext t
  rw[Finset.mem_singleton]
  exact⟨fun l=>(p.row 0).inj l a (by simp[IS.key0,j t l,n]),fun h=>h.symm ▸ a⟩
 rw[d,Finset.sum_singleton]
 simpa [IS.m] using q.1.le
end Nx
namespace agj
variable (f:agj g m) (s:g.IS B)
lemma liN (q:s.umW) (k:jS g.a 1) (i:Fin 4) (a:0< m.dist s.P (f.θ i)) (b:m.dist s.P (f.θ i)<=1):
  4*m.dist s.P (f.θ i)<=f.F i:=by
 let t:=m.dist s.P (f.θ i)
 let z:=emb L s.P+f.θ i
 have d:m.low z t:=by
  right;exact max_le ((lt_max_iff.mp a).resolve_left (lt_irrefl _)).le le_rfl
 have G:t<=1:=b
 have C:0<= t:=a.le
 have e:emb L X≠0:=fun v=>X_ne_zero (Measure.injective (by rwa [map_zero]))
 have h:m.low (emb L X*(g.f.map (emb L)).eval (f.θ i)) (1+4*t):=by
  rw[f.hzv s i z rfl]
  obtain⟨A,w,_⟩:=q.bds
  have H:jS (u2J (g.h.eval s.P)) (max 4 (s.M 2)):=by
   obtain le|r:=le_total (s.M 2) 4
   .rw[max_eq_left le];exact ejO (s.aYf.down A) (by omega)
   rw[max_eq_right r]
   exact ftf (s.aYf.down (s.leR 2))
  have j:jS (X:L[X]) 1:=by simp[jS]
  apply Measure.low.plus
  .apply Measure.low.plus
   .apply Measure.low.plus
    .apply Measure.low.plus
     .exact ((m.aNb H).mul d).weaken (by
      have u:(4:ℝ)<=(max 4 (s.M 2):ℕ):=by exact_mod_cast (le_max_left 4 (s.M 2))
      linarith)
     have n:jS (g.D s.P) 2:=(awE _ B).down q.2
     exact((m.aNb (j.mul n)).mul (d.pow 2)).weaken (by norm_num;linarith)
    have l:jS g.b 1:=(awE _ B).down w
    exact((m.aNb (ejO l (by omega))).mul (d.pow 3)).weaken (by norm_num;linarith)
   have o:jS (X*g.E s.P) 1:=by simp[jS]
   exact((m.aNb o).mul (d.pow 4)).weaken (by norm_num)
  exact((m.aNb (ftf k)).mul (d.pow 5)).weaken (by norm_num;linarith)
 have c:=h.bound (mul_ne_zero e (f.fn i))
 rw[m.prod e (f.fn i),m.Bk X_ne_zero] at c
 rw[show rootMultiplicity 0 (X:L[X])=1 by simpa using (rootMultiplicity_X_sub_C_self (x:=(0:L))),Nat.cast_one] at c
 rw[F]
 linarith[min_le_left (0:ℝ) (m.val (f.θ i))]
end agj
namespace Nx.ah4
variable (p:ah4 g B) (f:agj g m) (s:g.IS B)
section
lemma liP (q:s.umW) (a:s∈p.S 0) (i:Fin 4) (x:ℝ)
  (v:x=min 1 (m.dist s.P (f.θ i))) (o:jS g.a 1):
  (∑j∈Finset.range B,alA 1 j*p.root m (f.θ i) j)+5*x<=5*f.F i+p.cL5 f s i:=by
 have K:0< B:=by have:=s.rc;have:=q.bds.1;omega
 have k:s∈p.bBw:=Finset.mem_biUnion.mpr ⟨0,Finset.mem_range.mpr K,a⟩
 obtain⟨t,_,b,l⟩:=p.cU8 f 1 i ⟨s,k⟩
 apply(add_le_add l le_rfl).trans
 by_cases z:x<=0
 .linarith[f.edW t p.hp i,p.ehx f s i]
 have d:0< m.dist s.P (f.θ i):=by linarith[min_le_right (1:ℝ) (m.dist s.P (f.θ i))]
 have e:0< m.dist t.P (f.θ i):=d.trans_le (b s k)
 have key:s.key 0=t.key 0:=(s.aNN t 0).mpr (m.ctF (θ:=f.θ i) (j:=0) (by simpa using d) (by simpa using e))
 have n:=q.btO key
 have h:=min_le_min (le_refl (1:ℝ)) (b s k)
 obtain u|c:=le_total 1 (m.dist t.P (f.θ i))
 .have r:=f.gbC t p.hp i n
  rw[min_eq_left u] at r h
  linarith[p.hQW f s i t key.symm]
 apply le_trans _ (le_add_of_nonneg_right (p.ehx f s i))
 apply(add_le_add (t.fwQ p.hp 1 B _) le_rfl).trans
 have jS:min (B:ℝ) (m.dist t.P (f.θ i))<=1:=(min_le_right _ _).trans c
 rw[t.abQ (show 1<= B by omega) (by simpa using c:m.dist t.P (f.θ i)<=((1:ℕ):ℝ)),
  Nat.cast_one,max_eq_left (sub_nonpos.mpr jS)]
 rw[t.bsH,auY,Nat.cast_zero,min_eq_left e.le,Nat.cast_one,min_eq_right c]
 simp[IS.kO,IS.m,n.1]
 linarith[f.liN t n o i e c,min_le_right (1:ℝ) (m.dist s.P (f.θ i)),b s k]
include f in
lemma liO [Infinite L] (q:s.umW) (a:s∈p.S 0) (x:Fin 4->ℝ)
  (b:∀i,x i=min 1 (m.dist s.P (f.θ i))) (c:jS g.a 1)
  (d:2+(∑t∈p.S 0,(t.m 0:ℝ))*f.V<=5*f.V+∑i,x i):
  10+(∑j∈Finset.range B,alA 1 j*∑t∈p.S j,(t.m j)^2) <=
  5*(resultant g.f g.h 5 4).rootMultiplicity 0+∑t∈p.uwh s,(t.m 1)^2:=by
 have K:0< B:=by have:=s.rc;have:=q.bds.1;omega
 have h:=p.cVo f 1 p.dqR
 rw[p.cU7 f 1 (by decide),ite_eq_left K,<-Finset.sum_mul] at h
 have r:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>p.liP f s q a i (x i) (b i) c)
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,<-Finset.mul_sum,p.hQU f s q] at r
 have t:10+(∑j∈Finset.range B,alA 1 j*p.E j) <=
   5*((resultant g.f g.h 5 4).rootMultiplicity 0:ℝ)+∑t∈p.uwh s,(t.m 1:ℝ)^2:=by
  rw[f.many]
  unfold agj.F at r
  linarith
 unfold E at t
 exact_mod_cast t
end
section
include f in
lemma hHL [Infinite L] (q:s.umW) (a:s∈p.S 0)
  (d:s.P.eval 0=0)
  (k:Oi g.f 3) (l:Oi g.h 3):
  10+(∑j∈Finset.range B,alA 1 j*∑t∈p.S j,(t.m j)^2) <=
  5*(resultant g.f g.h 5 4).rootMultiplicity 0+∑t∈p.uwh s,(t.m 1)^2:=by
 have H:=f.nonneg s 1
 simp only[agj.gap,agj.H,q.1,one_ne_zero,ite_false,Nat.cast_one,Nat.cast_ofNat] at H
 rcases p.lhn s q a d k l with c|⟨b,_⟩
 .exact p.umW f s q a c
 refine p.liO f s q a (fun i=>min 1 (m.dist s.P (f.θ i))) (fun _=>rfl) b.low ?_
 have h:(∑t∈p.S 0,(t.m 0:ℝ))<=5:=by
  have u:=IS.bOX p.hp (p.S 0) (p.row 0).inj
  have v:(∑t∈p.S 0,t.m 0)<=5:=by unfold aUM at u;split_ifs at u<;>omega
  exact_mod_cast v
 have e:=f.cap
 rw[ite_eq_right b.ne,b.order,Nat.cast_one] at e
 linarith[mul_le_mul_of_nonneg_right h f.zero]
end
end Nx.ah4
end ProximityPrize.SubmissionBinaryLower.Ew.afk
end
end
end UnitBlockDarbouxBrightAll51
section UnitBlockDarbouxDues51
section
namespace ProximityPrize.SubmissionBinaryLower.Gy
open Polynomial
open scoped Classical
set_option maxHeartbeats 750000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open ubi
open Gj
namespace Od
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:Om (FractionRing K[X])}
variable (N:Ra (F:=K) d)
open anM
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
namespace SV
variable {P Q:K[X]} {i k m r:ℕ}
open Ew.afk
local notation (priority:= high) "X" => Polynomial.X
variable {v:Nx K} {cap:ℕ}
structure asa (v:Nx K) (cap:ℕ) (h f:BiPoly K) where
 y:K
 plane:Plane51 h f
 root:∀a:K[X],a.derivative=0->∃z,a=z^2
 qf:alo (v.f-f.comp (C (C y)+X)) (8*cap+100)
 qh:alo (v.h-h.comp (C (C y)+X)) (8*cap+100)
namespace asa
variable (a:asa v cap h f) (s:v.IS cap)
def DJ:=C a.y+s.P
lemma ref {y0:K} (p:K[X]) (k:ℕ) (A B:BiPoly K) (w:ℕ)
  (e:alo (A-B.comp (C (C y0)+X)) w):
  alo (A.comp (C p+C (X^k)*X)-RG (C y0+p) k B) w:=by
 have a:=e.comp (C p+C (X^k)*X)
 rw[sub_comp,comp_assoc,add_comp,C_comp,X_comp,<-add_assoc,<-map_add] at a
 exact a
omit [CharP K 2] in
lemma keep {A:BiPoly K} (e:alo (A-RG P k B) m) (x:alo A m):
  order P k m B:=by
 rw[order,map_pow]
 exact(dvd_sub_right x).mp e
lemma gauge (j:ℕ) (e:0< j) (l:j<= cap+1):
  bef h f (a.DJ s) j (s.M j):=by
 let z:BiPoly K:=C ((X:K[X])^j)*X
 have c:alo z j:=by unfold alo z;rw[map_pow];exact dvd_mul_right _ _
 have k:s.M j<= cap:=le_trans (s.leR j) s.rc
 have b:=ref s.P j v.h h _ a.qh
 have d:=ref s.P j v.f f _ a.qf
 refine⟨e,keep (b.down (by omega)) (s.h_j j z c),?_⟩
 apply keep _ (s.f_j j z c)
 apply alo.down (n:=8*cap+100) _ (by omega)
 rw[bRW,map_add,cRx,aQ0 _ _ (C _),C_comp,DJ,derivative_add,derivative_C,zero_add]
 have g:alo ((v.h.comp (C s.P+C (X^j)*X)-RG (C a.y+s.P) j h)*C s.P.derivative)
   (8*cap+100):=dvd_mul_of_dvd_left b _
 convert d.add g using 1
 unfold z
 ring
def cvt (j:ℕ) (jp:0< j) (jb:j<= cap+1):beg h f where
 P:=a.DJ s
 depth:=j
 height:=s.M j
 W:=(fix a.plane (a.DJ s) a.root).choose
 good:=a.gauge s j jp jb
 fix:=(fix a.plane (a.DJ s) a.root).choose_spec
end asa
end SV
end Od
end
end ProximityPrize.SubmissionBinaryLower.Gy
section
set_option maxHeartbeats 470000
set_option maxRecDepth 5200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Ew.afk
open Polynomial ubi NQ
open scoped Classical BigOperators
local notation (priority:= high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
set_option linter.unusedSectionVars false
variable {g:Nx L} {m:Measure L} {B:ℕ}
namespace Nx.IS
variable (s t:g.IS B)
lemma ehO (q:s.umW) (a:s.m 1=1):
  s.r=4/\b g B=1/\s.M 2=4:=by
 obtain⟨h,d⟩:=q
 have f:s.M 1= min s.r (min (IS.a g B+4*1) (min (b g B+2*1)
  (min (s.e+3*1+1) (s.d+1+1)))):=ite_eq_right (by decide)
 have c:s.M 2= min s.r (min (IS.a g B+4*2) (min (b g B+2*2)
  (min (s.e+3*2+1) (s.d+2+1)))):=ite_eq_right (by decide)
 have j:s.M 1+s.m 1=s.M 2:=s.step 1
 omega
lemma hUd (q:s.umW) (h:s.key 0=t.key 0)
  (v:0< s.m 1) (w:0< t.m 1):s.key 1=t.key 1:=by
 by_contra z
 have e:Exact (s.P+t.P) 1:=⟨(s.aNN t 0).mp h,fun x=>z ((s.aNN t 1).mpr x)⟩
 have:=s.active t (show 0<1 by decide) e v w
 have:=q.1
 omega
lemma fq8 (a:s.m 1=1) (q:s.umW) (h:s.key 0=t.key 0)
  (j:ℕ) (k:0< j) (c:0< t.m j):
  j=1/\s.key 1=t.key 1/\t.M 2=4:=by
 have b {k j:ℕ} (le:k<= j):t.m j<= t.m k:=by
  induction j,le using Nat.le_induction with
  | base=>rfl
  | succ i _ ih=>
   have z:=t.bpp (i+1) (by omega)
   rw[Nat.add_sub_cancel] at z
   exact z.trans ih
 have d:=s.hUd t q h (by omega) (c.trans_le (b k))
 have⟨r,_,e⟩:=t.ehO (q.btO h) ((t.biz s d.symm).trans a)
 have v:t.M 2+t.m 2=t.M 3:=t.step 2
 have:=t.leR 3
 by_cases u:j=1
 .exact ⟨u,d,e⟩
 have:=b (show 2<= j by omega)
 omega
end Nx.IS
end ProximityPrize.SubmissionBinaryLower.Ew.afk
end
end
namespace ProximityPrize.SubmissionBinaryLower.Gy
open Polynomial
open scoped Classical
set_option maxHeartbeats 750000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open ubi
open Gj
namespace Od
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:Om (FractionRing K[X])}
variable (N:Ra (F:=K) d)
open anM
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
namespace SV
section
variable {P Q:K[X]} {i k m r:ℕ}
open Ew.afk
local notation (priority:= high) "X" => Polynomial.X
variable {v:Nx K} {cap:ℕ}
namespace asa
variable (a:asa v cap h f) (s:v.IS cap)
lemma cover {c:K[X]} (q:s.umW) (t:X*c=v.h.eval s.P):
  order (a.DJ s) 2 5 (h+C (X*c)):=by
 let z:BiPoly K:=C ((X:K[X])^2)*X
 have f:alo z 2:=by unfold alo z;rw[map_pow];exact dvd_mul_right _ _
 have k:=ref s.P 2 v.h h _ a.qh
 have j:jS v.b 1:=(awE _ cap).down q.bds.2.1
 apply keep (A:=v.h.comp (C s.P+z)+C (X*c))
 .rw[map_add,aQ0 _ _ (C _),C_comp,add_sub_add_right_eq_sub]
  exact k.down (by omega)
 have e:=congrArg (fun p:BiPoly K=>p.comp z) s.dDL
 simp only[comp_assoc,add_comp,mul_comp,pow_comp,C_comp,X_comp] at e
 have d (A B C:BiPoly K):A+B+C+A=B+C:=by rw[add_assoc A B C,add_comm _ A,<-add_assoc,CharTwo.add_self_eq_zero,zero_add]
 rw[e,t,d]
 have g:jS v.a 0:=by simp[jS]
 have l:alo (C v.a*z^4) 5:=(g.lift.mul (f.pow 4)).down (by decide)
 have m:alo (C v.b*z^2) 5:=(j.lift.mul (f.pow 2)).down (by decide)
 exact l.add m
omit [CharP K 2] in
lemma auu {c:K[X]} (a:(X:K[X])^3∣c):high (K:=K) 3 (φ c):=by
 obtain⟨q,rfl⟩:=a
 rw[map_mul]
 exact((high.auu (K:=K) 3).mul (high.basic q)).down (by decide)
lemma f8B (q:s.umW) (t:s.m 1=1):
  ∃ c:K[X],X^3∣c/\X*c=v.h.eval s.P:=by
 have a:=s.aYf
 rw[(s.ehO q t).1] at a
 obtain⟨z,e⟩:=a
 exact⟨X^3*z,dvd_mul_right _ _,by rw[e];ring⟩
lemma share (t:v.IS cap) (j:ℕ) (e:s.key j=t.key j):
  X^(j+1)∣a.DJ s-a.DJ t:=by
 rw[DJ,DJ,add_sub_add_left_eq_sub,CharTwo.sub_eq_add]
 exact(s.aNN t j).mp e
end asa
end
section
def a9t (b a:Bool) (x t:ℕ):ℕ:=
 if b then (if a then 21 else 0)+6*x+t else (if a then 20 else 0)+8*x
def b2o (a b mode:Bool) (x j y:ℕ):ℕ:=
 kO (a9t a b x (aFk mode j x)) (aFk mode j x) (aGF j x)
   (a9t a b (x+y) (aFk mode (j+1) (x+y))) (aFk mode (j+1) (x+y)) (aGF (j+1) (x+y))
def dDN (a:Bool) (x t r:ℕ):ℕ:=
 kO 0 0 0 (a9t a false x t) t r
lemma esN (mode:Bool) (x j y:ℕ) (c:j<= x):
  let t:=aFk mode j x
  let r:=aGF j x
  let b:=aFk mode (j+1) (x+y)
  let a:=aGF (j+1) (x+y)
  t<=2*x/\r<= x/\y<=2*(a-r)/\2*(a-r)<= y+2 /\
   3*y<=2*(b-t)+1/\2*(b-t)<=3*y+3:=by
 simp only[aFk,bCd,aGF]
 cases mode<;>simp only[ite_true,ite_false,Bool.false_eq_true]<;>split_ifs<;>omega
lemma iFV (mode:Bool) (x j y:ℕ) (a:j<= x) (b:0< y):
  aFk mode j x<= aFk mode (j+1) (x+y)/\aGF j x<= aGF (j+1) (x+y):=by
 have:=esN mode x j y a;dsimp only at this
 omega
lemma iMn (a b t r d c:ℕ):
  kO a t r (a+b) (t+d) (r+c)<=kO 0 0 0 b d c:=by
 unfold kO
 apply Finset.sum_le_sum
 intro i _
 apply Finset.sum_le_sum
 intro k _
 unfold tri
 apply Nat.div_le_div_right
 apply Nat.mul_le_mul<;>unfold bgX<;>simp only[mul_add]<;>omega
lemma fQh (a f mode:Bool) (x j y:ℕ) (h:j<= x) (n:0< y):
  b2o a f mode x j y <=
   dDN a y (aFk mode (j+1) (x+y)-aFk mode j x) (aGF (j+1) (x+y)-aGF j x):=by
 obtain⟨l,m⟩:=iFV mode x j y h n
 obtain⟨b,e⟩:=Nat.exists_eq_add_of_le l
 obtain⟨c,d⟩:=Nat.exists_eq_add_of_le m
 have g:=esN mode x j y h;dsimp only at g
 have k:a9t a f (x+y) (aFk mode j x+b)=
   a9t a f x (aFk mode j x)+a9t a false y b:=by
  simp only[a9t,Bool.false_eq_true,ite_false];split_ifs<;> omega
 rw[b2o,dDN,e,d,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left,k]
 apply iMn
end
end SV
end Od
end
end ProximityPrize.SubmissionBinaryLower.Gy
namespace ProximityPrize.SubmissionBinaryLower.Gy
open Polynomial
open scoped Classical
set_option maxHeartbeats 1850000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open ubi
open Gj
namespace Od
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:Om (FractionRing K[X])}
variable (N:Ra (F:=K) d)
open anM
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
namespace SV
lemma iMH (x t r:ℕ) (g:0< x) (x5:x<=5)
  (c:x<=2*r) (d:2*r<= x+2) (e:3*x<=2*t+1) (f:2*t<=3*x+3):
  39*dDN false x t r+11*dDN true x t r<=3840*x^2:=by
 interval_cases x
 .have u:1<= t:=by omega
  have v:t<=3:=by omega
  have a:1<= r:=by omega
  have b:r<=1:=by omega
  interval_cases r<;>interval_cases t<;>decide +kernel
 .have u:3<= t:=by omega
  have v:t<=4:=by omega
  have a:1<= r:=by omega
  have b:r<=2:=by omega
  interval_cases r<;>interval_cases t<;>decide +kernel
 .have u:4<= t:=by omega
  have v:t<=6:=by omega
  have a:2<= r:=by omega
  have b:r<=2:=by omega
  interval_cases r<;>interval_cases t<;>decide +kernel
 .have u:6<= t:=by omega
  have v:t<=7:=by omega
  have a:2<= r:=by omega
  have b:r<=3:=by omega
  interval_cases r<;>interval_cases t<;>decide +kernel
 .have u:7<= t:=by omega
  have v:t<=9:=by omega
  have a:3<= r:=by omega
  have b:r<=3:=by omega
  interval_cases r<;>interval_cases t<;>decide +kernel
lemma iy3 (a mode:Bool) (x j y:ℕ) (b:j<= x) (c:0< y) (d:y<=5):
  39*b2o false a mode x j y+11*b2o true a mode x j y <=3840*y^2:=by
 apply le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ (fQh _ _ _ _ _ _ b c)) (Nat.mul_le_mul_left _ (fQh _ _ _ _ _ _ b c)))
 have:=esN mode x j y b;dsimp only at this
 exact iMH _ _ _ c d this.2.2.1 this.2.2.2.1 this.2.2.2.2.1 this.2.2.2.2.2
end SV
end Od
end
end ProximityPrize.SubmissionBinaryLower.Gy
end
end UnitBlockDarbouxDues51
section UnitBlockDarbouxCellGarden51
section
namespace ProximityPrize.SubmissionBinaryLower.Gy
open Polynomial
open scoped Classical
set_option maxHeartbeats 750000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open ubi
open Gj
namespace Od
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:Om (FractionRing K[X])}
variable (N:Ra (F:=K) d)
open anM
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
namespace SV
open Ew.afk
local notation (priority:= high) "X" => Polynomial.X
variable {v:Nx K} {cap:ℕ}
section
def bdX (a:Bool) (n:ℕ):Bool:=(a && decide (n=4)) || decide (n=3)
def bdd (a:Bool) (n j M:ℕ):ℕ:=
 if a/\n=3/\j=2/\M=4 then 7 else aFk (bdX a n) j M
def aE5 (g:Nx K):Bool:=by classical exact decide (g.a.eval 0=0)
def b1V (a b:Bool):ℕ:=if a || b then 45 else 46
def bGl (c a b:Bool) (n j M:ℕ):ℕ:=
 if b/\(n=4\/n=2)/\j=1 then (if n=2 then 26 else b1V c a)
 else a9t a b M (bdd b n j M)
def b2a (m:ℕ->ℕ) (r cap:ℕ):ℕ:=
 (Finset.range cap).sup (fun i=>if m i< r then i+1 else 0)
def uuM (a:Bool) (m:ℕ->ℕ) (r cap:ℕ):ℕ:=
 max (if a/\(m 1=4\/m 1=2) then 2 else 1) (b2a m r cap)
def bHV (a:Bool) (m:ℕ->ℕ) (r cap:ℕ):ℕ:=
 bdd a (m 1) (uuM a m r cap) r
namespace bhM
variable (s:v.IS cap)
lemma jRy {i j:ℕ} (a:i<= j):s.M i<= s.M j:=by
 induction j,a using Nat.le_induction with
 | base=>rfl
 | succ k _ ih=>exact ih.trans (s.mono k)
lemma eKG {i j:ℕ} (a:i<= j):s.m j<= s.m i:=by
 induction j,a using Nat.le_induction with
 | base=>rfl
 | succ k _ ih=>exact le_trans (s.bpp (k+1) (by omega)) (by simpa)
lemma akD (j:ℕ) (u:0< s.m j):j+1<= s.M (j+1):=by
 induction j with
 | zero=>have:=s.step 0;rw[s.zero] at this;omega
 | succ j ih=>
  have h:=ih (u.trans_le (eKG s (Nat.le_succ j)))
  have e:=s.step (j+1)
  omega
omit [CharP K 2] in
lemma fQG:b2a s.M s.r cap<= cap:=by
 apply Finset.sup_le
 intro i a
 rw[Finset.mem_range] at a
 split_ifs<;> omega
lemma fSZ (i:ℕ) (l:b2a s.M s.r cap <= i):s.M i=s.r:=by
 apply le_antisymm (s.leR _)
 by_contra! a
 by_cases b:i< cap
 .have e:=(Finset.sup_le_iff.mp l) (b:=i) (Finset.mem_range.mpr b)
  rw[ite_eq_left a] at e
  omega
 have:=jRy s (le_of_not_gt b);rw[s.full] at this
 omega
lemma iFw (i:ℕ) (l:i< b2a s.M s.r cap):0< s.m i:= by
 by_contra! h
 have b (j:ℕ) (a:i<= j):s.M j=s.M i:= by
  induction j,a using Nat.le_induction with
  | base=>rfl
  | succ k le ih=>
   have:=eKG s le
   rw[<-s.step,ih,show s.m k=0 by omega,add_zero]
 have:=fQG s
 have e:= b cap (by omega)
 rw[s.full] at e
 apply(not_le_of_gt l)
 apply Finset.sup_le
 intro j _
 by_cases u:j < i
 .split_ifs<;> omega
 rw[b j (by omega),<-e,ite_eq_right (lt_irrefl _)]
 omega
lemma done (c:Bool):
  let j:=uuM c s.M s.r cap
  0< j/\j<= cap+1/\s.M j=s.r /\
   (0< s.m (j-1)\/(c/\((j=1/\s.M 1=0)\/(j=2/\(s.M 1=4\/s.M 1=2))))\/s.r=0):=by
 have first:=s.leR 1
 have f:=s.rc
 have b:=fQG s
 let j:=uuM c s.M s.r cap
 have g:b2a s.M s.r cap<= j:=le_max_right _ _
 have d:0< j/\j<= cap+1:=by unfold j uuM;split_ifs<;> omega
 refine⟨d.1,d.2,fSZ s j g,?_⟩
 by_cases h:j=b2a s.M s.r cap
 .exact Or.inl (iFw s (j-1) (by omega))
 have a:=fSZ s (j-1) (by omega)
 right
 by_cases z:c/\(s.M 1=4\/s.M 1=2)
 .have e:j=2:=by unfold j uuM at *;rw[ite_eq_left z] at *;omega
  exact Or.inl ⟨z.1,Or.inr ⟨e,z.2⟩⟩
 have e:j=1:=by unfold j uuM at *;rw[ite_eq_right z] at *;omega
 rw[e,show 1-1=0 by decide,s.zero] at a
 exact Or.inr a.symm
end bhM
end
section
def biq (FU:Bool) (n:ℕ) (a:Bool):=
 if FU then
  if n=0 then 1252 else if n<=2 then 1316 else
  if n=5 then 2577 else if n=4 then (if a then 1887 else 1785) else 1755
 else 0
def aj1 (FU:Bool) (p:K[X]):Bool:=FU && decide (p.eval 0=0)
structure aw7 (K:Type) [Field K] where
 roots:Finset K
 bed:K-> bm7 K (ℕ×K[X])
def aw7.cost (a:aw7 K):= ∑k∈a.roots,(a.bed k).cost
def aw7.cKK (a:aw7 K) (h f:BiPoly K) (d:Om E) (y:E) (b rate:ℕ):=
 ∃k∈a.roots,(a.bed k).cxW (R51 h f) y (uiC h f d y) b rate
def aw7.cYS (a:Bool-> aw7 K) (FU:Bool) (b:asa v cap h f)
  (d:Om E) (S:Finset (v.IS cap)):=
 ∀s∈S,∀y:E,V(y) f=V(y) h*d.d1 y-> high (8*cap+100) (y-φ (b.DJ s))->
  let c:=aj1 FU s.P
  let t:=bHV c s.M s.r cap
  (c=true\/0< s.r)->∀plan,(a plan).cKK h f d y (a9t plan c s.r t) t
open NQ Ew
def asa.inputs (v:Nx K) (FU:Bool) (n:ℕ) (b:Bool):=
 v.a≠0/\v.asD/\resultant v.f v.h 5 4≠0 /\
 (FU=true-> v.Core n /\
  (n=3-> Oi (Ew.aim v.f v.h) 5) /\
  (n=4 -> b=false-> v.a.eval 0≠0->∃z:K,Oi (v.f+C (C z)*v.h) 5))
def aw7.contract (b:asa v cap h f) (FU:Bool) (n:ℕ) (c:Bool)
  (d:Om E) (S:Finset (v.IS cap)):=
 ∃a:Bool-> aw7 K,39*(a false).cost+11*(a true).cost<=
  50*(biq FU n c+64*(resultant v.f v.h 5 4).rootMultiplicity 0) /\
  aw7.cYS a FU b d S
end
section
lemma mjc (mode:Bool) (j r:ℕ) (b:2<= j) (a:j<= r):
  3*r<=2*aFk mode j r/\aFk mode j r<=2*r:=by
 simp only[aFk,bCd,aGF]
 cases mode<;>simp only[ite_true,ite_false,Bool.false_eq_true]<;>split_ifs<;>omega
lemma hPJ (a:Bool) (s:v.IS cap) (f:v.asD):
  3*s.r<=2*bHV a s.M s.r cap/\bHV a s.M s.r cap<=2*s.r:=by
 let j:=uuM a s.M s.r cap
 have q:=bhM.done s a
 change 0< j/\j<= cap+1/\s.M j=s.r/\_ at q
 change 3*s.r<=2*bdd a (s.M 1) j s.r/\bdd a (s.M 1) j s.r<=2*s.r
 by_cases z:j=1
 .have e:s.M 1=s.r:=by rw[<-z];exact q.2.2.1
  have c:=s.dzR f
  rw[Nx.IS.m,s.zero,Nat.sub_zero,e] at c
  rw[z,e]
  generalize s.r=x at *
  interval_cases x<;>cases a<;> decide +kernel
 have d:j<= s.r:=by
  rcases q.2.2.2 with b|⟨_,u⟩|zero
  .have l:=bhM.akD s (j-1) b
   rw[Nat.sub_add_cancel q.1] at l
   exact l.trans (s.leR _)
  .have h:=s.leR 1
   omega
  have c:j<=1:=by
   have l:b2a s.M s.r cap<=1:=by
    apply Finset.sup_le
    intro i _
    rw[ite_eq_right (by rw[zero];omega:¬s.M i< s.r)]
    omega
   unfold j uuM
   have h:=s.leR 1
   split_ifs<;> omega
  omega
 unfold bdd
 split_ifs
 .omega
 exact mjc _ _ _ (by omega) d
end
section
open NQ Ew
variable {FU off:Bool} {n:ℕ}
lemma cQa (u:asa.inputs v FU n off) (s:v.IS cap)
  (c:aj1 FU s.P=true) (g:s.M 1=3):s.umW:=by
 simp only[aj1,Bool.and_eq_true,decide_eq_true_eq] at c
 obtain⟨a,l,_⟩:=u.2.2.2 c.1
 have d:=a.first s c.2
 rw[Nx.IS.m,s.zero,Nat.sub_zero,g] at d
 have o:=l d.symm
 have h:v.h.coeff 1=0:=by simp[Nx.h,coeff_add,coeff_C_mul_X_pow,coeff_C]
 have z:jS v.v 2:=by
  rw[jS,X_pow_dvd_iff]
  intro i r
  have e:=o (i+1) 2 (by omega)
  rw[aim,coeff_add,coeff_C_mul,coeff_X_mul,h,add_zero,coeff_X_mul] at e
  simpa [Nx.f,coeff_add,coeff_C_mul_X_pow,coeff_C_mul,coeff_X,coeff_C] using e
 have j:jS v.b 1:=(awE _ cap).down (show 1<= Nx.IS.b v cap by have:=s.cb 1;omega)
 have x:jS s.P 1:=by rw[jS,pow_one,X_dvd_iff,coeff_zero_eq_eval_zero];exact c.2
 have k:jS (v.b*s.P).derivative 2:=by
  obtain⟨p,q⟩:=j.mul x
  rw[q,show 1+1=2 by decide,sq,derivative_mul,derivative_mul,derivative_X,one_mul,mul_one,
   CharTwo.add_self_eq_zero,zero_mul,zero_add]
  rw[jS,sq];exact dvd_mul_right _ _
 have K:=s.leR 1
 have:=s.rc
 exact⟨g,(z.add k).toOrd (by omega)⟩
lemma bhz (u:asa.inputs v FU n off) (s:v.IS cap)
  (a:aj1 FU s.P=true):s.M 1=n:=by
 simp only[aj1,Bool.and_eq_true,decide_eq_true_eq] at a
 simpa [Nx.IS.m] using (u.2.2.2 a.1).1.first s a.2
end
section
open NQ Ew
variable {FU off:Bool} {n:ℕ}
section
structure aw0 (v:Nx K) (cap:ℕ) (FU:Bool) (n:ℕ) (off:Bool) where
 p:v.ah4 cap
 u:asa.inputs v FU n off
 added:ℕ-> Finset (v.IS cap)
 zero:∀j s,s∈added j-> s.m j=0/\aj1 FU s.P=true/\((j=0/\n=0)\/(j=1/\(n=4\/n=2)))
 inj:∀j,Set.InjOn (fun s:v.IS cap=>s.key j) ↑(added j)
namespace aw0
variable (w:aw0 v cap FU n off)
def all (j:ℕ):=w.p.S j ∪ w.added j
def cover (S:Finset (v.IS cap)):= ∀s∈S,∀j,s.m j=0-> aj1 FU s.P=true->
 ((j=0/\n=0)\/(j=1/\(n=4\/n=2))) -> ∃t∈w.added j,t.key j=s.key j
def keys:=(w.all 0).image (fun s=>s.P.eval 0)
def part (y:K) (j:ℕ):=(w.all j).filter (fun s=>s.P.eval 0=y)
lemma ckf (j:ℕ):Disjoint (w.p.S j) (w.added j):=by
 apply Finset.disjoint_left.mpr
 intro s a b
 exact((w.p.row j).pos s a).ne' (w.zero j s b).1
lemma unique (j:ℕ):Set.InjOn (fun s:v.IS cap=>s.key j) ↑(w.all j):=by
 intro s a t b k
 change s.key j=t.key j at k
 have c:=s.biz t k
 rcases Finset.mem_union.mp a with a|a<;>rcases Finset.mem_union.mp b with b|b
 .exact (w.p.row j).inj a b k
 .have:= (w.p.row j).pos s a;have:=(w.zero j t b).1;omega
 .have:= (w.p.row j).pos t b;have:=(w.zero j s a).1;omega
 exact w.inj j a b k
lemma once {j:ℕ} (s:v.IS cap) (a:s∈w.all (j+1)):0< s.m j:= by
 rcases Finset.mem_union.mp a with pos|z
 .exact ((w.p.row _).pos s pos).trans_le (bhM.eKG s (Nat.le_succ j))
 obtain⟨_,u,k⟩:=w.zero _ s z
 have e:=bhz w.u s u
 rw[show j=0 by omega,Nx.IS.m,s.zero,e]
 omega
lemma before {j:ℕ} (s:v.IS cap) (a:s∈w.all (j+1)):
  ∃t∈w.all j,t.key j=s.key j:=by
 obtain⟨t,b,u⟩:=(w.p.row j).cover s (w.once s a)
 exact⟨t,Finset.mem_union_left _ b,u⟩
lemma ccN {s t:v.IS cap} {j:ℕ} (u:s.key j=t.key j):
  s.P.eval 0=t.P.eval 0:=by
 have e:s.key 0=t.key 0:=(s.aNN t 0).mpr (((s.aNN t j).mp u).down (by omega))
 simpa only[Nx.IS.key0,List.cons.injEq,and_true] using e
lemma included {j:ℕ} (s:v.IS cap) (a:s∈w.all j):s.P.eval 0∈w.keys:=by
 induction j generalizing s with
 | zero=>exact Finset.mem_image_of_mem _ a
 | succ j ih=>
  obtain⟨t,b,u⟩:=w.before s a
  rw[<-ccN u];exact ih t b
lemma eyY (p:v.ah4 cap) (u:asa.inputs v FU n off) (S:Finset (v.IS cap)):
  ∃w:aw0 v cap FU n off,w.p=p/\w.cover S:=by
 let R (j:ℕ):=S.filter fun s=>s.m j=0/\aj1 FU s.P=true/\((j=0/\n=0)\/(j=1/\(n=4\/n=2)))
 have c (j:ℕ):∃added⊆R j,Set.InjOn (fun s:v.IS cap=>s.key j) ↑added /\
   ∀s∈R j,∃t∈added,t.key j=s.key j:=by
  let W:=(R j).image (fun s=>s.key j)
  have l (x:↥W):∃t∈R j,t.key j=x.val:=Finset.mem_image.mp x.property
  choose b hb e using l
  refine⟨W.attach.image b,?_,?_,?_⟩
  .intro s a
   obtain⟨x,_,rfl⟩:=Finset.mem_image.mp a
   exact hb x
  .intro s a t d g
   obtain⟨x,_,rfl⟩:=Finset.mem_image.mp a
   obtain⟨y,_,rfl⟩:=Finset.mem_image.mp d
   exact congrArg b (Subtype.ext ((e x).symm.trans (g.trans (e y))))
  intro s a
  let x:↥W:=⟨s.key j,Finset.mem_image_of_mem _ a⟩
  exact⟨b x,Finset.mem_image_of_mem _ (Finset.mem_attach _ x),e x⟩
 choose added sub inj cov using c
 refine⟨⟨p,u,added,fun j s h=>(Finset.mem_filter.mp (sub j h)).2,inj⟩,rfl,?_⟩
 exact fun s a j f d k=>cov j s (Finset.mem_filter.mpr ⟨a,f,d,k⟩)
end aw0
end
namespace aw0
variable (w:aw0 v cap FU n off)
section
lemma iYm (S:Finset (v.IS cap)) (c:w.cover S)
  (s:v.IS cap) (o:s∈S) (u:aj1 FU s.P=true\/0< s.r):
  let a:=aj1 FU s.P
  ∃j≤ cap,uuM a s.M s.r cap=j+1/\∃t∈w.all j,t.key j=s.key j:=by
 let a:=aj1 FU s.P
 let k:=uuM a s.M s.r cap
 obtain⟨g,x,_,h⟩:=bhM.done s a
 change 0< k at g
 change k<= cap+1 at x
 refine⟨k-1,by omega,Nat.sub_add_cancel g |>.symm,?_⟩
 by_cases z:0< s.m (k-1)
 .obtain ⟨t,d,u⟩:=(w.p.row (k-1)).cover s z
  exact⟨t,Finset.mem_union_left _ d,u⟩
 have b:a=true/\((k=1/\s.M 1=0)\/(k=2/\(s.M 1=4\/s.M 1=2))):=by
  rcases h with l|l|l
  .exact (z l).elim
  .exact l
  have q:a=true:=u.resolve_right (by omega)
  have f:s.M 1=0:=by have:=s.leR 1;omega
  have e:b2a s.M s.r cap<=1:=by
   apply Finset.sup_le
   intro i _
   rw[ite_eq_right (by rw[l];omega:¬s.M i< s.r)]
   omega
  have n:k=1:=by unfold k uuM;rw[f,ite_eq_right (by omega),max_eq_left e]
  exact⟨q,Or.inl ⟨n,f⟩⟩
 have:=bhz w.u s b.1
 obtain⟨t,d,u⟩:=c s o (k-1) (by omega) b.1 (by omega)
 exact⟨t,Finset.mem_union_right _ d,u⟩
lemma bO3 {j:ℕ} (s:v.IS cap) (a:s∈w.all j):j<= cap:=by
 cases j with
 | zero=>omega
 | succ j=>
  have h:=bhM.akD s j (w.once s a)
  exact(h.trans (s.leR _)).trans s.rc
lemma ccM {s t:v.IS cap} {j:ℕ} (u:s.key j=t.key j):
  aj1 FU s.P=aj1 FU t.P:=by rw[aj1,aj1,ccN u]
lemma cub {s t:v.IS cap} {j:ℕ} (u:s.key j=t.key j):
  s.M 1=t.M 1:=s.abl t 1 (((s.aNN t j).mp u).down (by omega))
lemma itI (b:Bool) (s:v.IS cap):
  let a:=aj1 FU s.P
  let j:=uuM a s.M s.r cap
  bGl (aE5 v) b a (s.M 1) j s.r=a9t b a s.r (bdd a (s.M 1) j s.r):=by
 dsimp only[bGl]
 split
 .next h=>
   have c:=h.2.2
   rw[uuM,ite_eq_left ⟨h.1,h.2.1⟩] at c
   omega
 rfl
end
section
def mode (y:K):=decide (∃s∈w.all 0,s.P.eval 0=y/\bdX (aj1 FU s.P) (s.M 1)=true)
lemma modeAt {j:ℕ} (s:v.IS cap) (d:s∈w.all j):w.mode (s.P.eval 0)=bdX (aj1 FU s.P) (s.M 1):=by
 obtain⟨t,f,c⟩:=Finset.mem_image.mp (w.included s d)
 have key (u:v.IS cap) (v0:u.P.eval 0=s.P.eval 0):u.key 0=s.key 0:=by
  simp[Nx.IS.key0,v0]
 have b (u:v.IS cap) (v0:u.P.eval 0=s.P.eval 0):
   bdX (aj1 FU u.P) (u.M 1)=bdX (aj1 FU s.P) (s.M 1):=by
  rw[ccM (key u v0),cub (key u v0)]
 apply Bool.eq_iff_iff.mpr
 rw[mode,decide_eq_true_iff]
 constructor
 .rintro ⟨u,_,e,a⟩
  rwa [b u e] at a
 exact fun h=>⟨t,f,c,(b t c).trans h⟩
def narrow (FU:Bool) (x:K) (s:v.IS cap):=
 s.P.eval 0=x/\aj1 FU s.P=true/\s.umW/\s.m 1=1
lemma iNy (s t:v.IS cap) (x:K) (u:narrow FU x s) (b:narrow FU x t):
  s.key 1=t.key 1:=by
 obtain⟨a,_,d,e⟩:=u
 obtain⟨c,_,_,f⟩:=b
 exact s.hUd t d (by simp[Nx.IS.key0,a,c]) (by omega) (by omega)
def bme (FU:Bool) (v:Nx K) (cap:ℕ) (x:K):=
 if u:∃s:v.IS cap,narrow FU x s then
  (asa.f8B _ u.choose_spec.2.2.1 u.choose_spec.2.2.2).choose
 else 0
lemma cRW (x:K):
  (X^3∣bme FU v cap x)/\(bme FU v cap x=0/\(¬ ∃s:v.IS cap,narrow FU x s) \/
   ∃s:v.IS cap,narrow FU x s/\X*bme FU v cap x=v.h.eval s.P):=by
 unfold bme
 split
 .next u=>
   have t:=(asa.f8B _ u.choose_spec.2.2.1 u.choose_spec.2.2.2).choose_spec
   exact⟨t.1,Or.inr ⟨_,u.choose_spec,t.2⟩⟩
 exact⟨dvd_zero _,Or.inl ⟨rfl,by assumption⟩⟩
end
section
def bWk (FU:Bool) (j:ℕ) (s:v.IS cap):=
 aj1 FU s.P=true/\s.M 1=3/\j+1=2/\s.M (j+1)=4
lemma epF {j:ℕ} (s:v.IS cap) (u:asa.inputs v FU n off) (h:bWk FU j s):
  narrow FU (s.P.eval 0) s:=by
 obtain⟨a,b,k,p⟩:=h
 have e:s.M 1+s.m 1=s.M 2:=s.step 1
 rw[k] at p
 exact⟨rfl,a,cQa u s a b,by omega⟩
lemma f2c (s:v.IS cap) {j:ℕ} (g:s∈w.all j) (h:0< j)
  (t:v.IS cap) (u:narrow FU (s.P.eval 0) t):
  bWk FU j s/\t.key 1=s.key 1:=by
 obtain⟨e,d,q,m⟩:=u
 have key:t.key 0=s.key 0:=by simp[Nx.IS.key0,e]
 have b:aj1 FU s.P=true:=(ccM key).symm.trans d
 have c:s.M 1=3:=(cub key).symm.trans q.1
 have pos:0< s.m j:=by
  rcases Finset.mem_union.mp g with a|a
  .exact (w.p.row j).pos s a
  have:=(w.zero j s a).2.2
  have:=bhz w.u s b
  omega
 obtain⟨rfl,z,f⟩:=t.fq8 s m q key j h pos
 exact⟨⟨b,c,rfl,f⟩,z⟩
lemma fJx {j:ℕ} (s:v.IS cap) (a:s∈w.all (j+1)):
  ¬bWk FU j s:=by
 intro h
 have m:=(epF s w.u h).2.2.2
 obtain⟨c,k,z,e⟩:=h
 have q:=s.ehO (cQa w.u s c k) m
 have u:=w.once s a
 have d:=bhz w.u s c
 have pos:0< s.m (j+1):=by
  rcases Finset.mem_union.mp a with b|b
  .exact (w.p.row _).pos s b
  have:=(w.zero _ s b).2.2;omega
 have:=s.step (j+1)
 have:=s.leR (j+1+1)
 omega
lemma ijw {j:ℕ} (s:v.IS cap) (a:s∈w.all (j+1))
  (c:bme FU v cap (s.P.eval 0)≠0):
  aFk (bdX (aj1 FU s.P) (s.M 1)) (j+1) (s.M (j+1))<=3+aGF (j+1) (s.M (j+1)):=by
 obtain⟨_,⟨z,_⟩|⟨t,u,_⟩⟩:=cRW (FU:=FU) (cap:=cap) (v:=v) (s.P.eval 0)
 .exact (c z).elim
 obtain⟨⟨b,k,m,_⟩,_⟩:=w.f2c s a (Nat.succ_pos _) t u
 rw[show j=0 by omega,show 0+1=1 by decide,k,b]
 decide
end
section
variable (a:asa v cap h f)
def tF (a:asa v cap h f) (FU b:Bool) (j:ℕ) (s:v.IS cap):=
 if hj:j<= cap then
  let x:=aj1 FU s.P
  let H:=s.M 1
  let M:=s.M (j+1)
  (((a.cvt s (j+1) (by omega) (by omega)).aXJ (bdX x H)
   (bGl (aE5 v) b x H (j+1) M)).aYe
   (bme FU v cap (s.P.eval 0)) (bdd x H (j+1) M))
 else empty K
lemma b0k {j:ℕ} (b:Bool) (s:v.IS cap) (c:j<= cap):
  let x:=aj1 FU s.P
  let H:=s.M 1
  let M:=s.M (j+1)
  tF a FU b j s=
  (((a.cvt s (j+1) (by omega) (by omega)).aXJ (bdX x H)
   (bGl (aE5 v) b x H (j+1) M)).aYe
   (bme FU v cap (s.P.eval 0)) (bdd x H (j+1) M)):=by
 rw[tF,dite_eq_left c]
lemma k22 (p q:aJ8 K) (h:p.link q) (c:K[X]) (b:X^3∣c)
  (a:c≠0-> p.t<=3+p.r) (d:ℕ):(p.aYe c p.t).link (q.aYe c d):=by
 by_cases z:c=0
 .subst c
  rw[p.fSz _ rfl]
  refine⟨h.step,h.share,?_,h.dw,?_,h.sw⟩
  .simpa only[aJ8.aYe,map_zero,zero_pow (by decide:2≠0),zero_mul,add_zero] using h.dg
  simpa only[aJ8.aYe,map_zero,zero_pow (by decide:2≠0),zero_mul,add_zero] using h.sg
 exact p.fSy q b h (a z) d
lemma iFP (b:Bool) (s:v.IS cap):
  (empty K).link (tF a FU b 0 s):=by
 rw[b0k _ _ _ (Nat.zero_le cap)]
 apply aJ8.iKJ _ (cRW _).1
 apply beg.root
 rfl
lemma iNA (b:Bool) {j:ℕ} (s t:v.IS cap) (c:s∈w.all (j+1))
  (key:t.key j=s.key j):
  (tF a FU b j t).link (tF a FU b (j+1) s):=by
 have f:=w.bO3 s c
 have d:t.M (j+1)=s.M (j+1):=t.abl s _ ((t.aNN s j).mp key)
 have e:bdd (aj1 FU s.P) (s.M 1) (j+1) (s.M (j+1))=
   aFk (bdX (aj1 FU s.P) (s.M 1)) (j+1) (s.M (j+1)):=ite_eq_right (w.fJx s c)
 rw[b0k _ _ _ (by omega:j<= cap),b0k _ _ _ f,ccN key,ccM key,cub key,d,e,<-d]
 refine k22 _ _ ?_ _ (cRW _).1 ?_ _
 .exact beg.attach _ _ a.plane _ _ _ rfl (a.share s t _ key.symm)
 intro z
 have r:=w.ijw s c z
 rw[<-d] at r
 exact r
end
section
variable (a:asa v cap h f)
def entries (y:K):=
 (Finset.range (cap+1)).biUnion fun j=>(w.part y j).image (Prod.mk j)
lemma dxN (y:K) (j:ℕ) (s:v.IS cap):
  (j,s)∈w.entries y↔s∈w.all j/\s.P.eval 0=y:=by
 constructor
 .intro h
  obtain⟨i,_,e⟩:=Finset.mem_biUnion.mp h
  obtain⟨t,b,a⟩:=Finset.mem_image.mp e
  obtain⟨rfl,rfl⟩:=Prod.mk.inj a
  exact Finset.mem_filter.mp b
 intro h
 exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_range.mpr (Nat.lt_succ.mpr (w.bO3 _ h.1)),
  Finset.mem_image.mpr ⟨s,Finset.mem_filter.mpr h,rfl⟩⟩
def prev (b:Bool) (j:ℕ) (s:v.IS cap):=
 match j with
 | 0=>empty K
 | i+1=>if hs:s∈w.all (i+1) then tF a FU b i (w.before s hs).choose else empty K
def bed (plan:Bool) (y:K):bm7 K (ℕ×v.IS cap) where
 rows:=w.entries y
 prev:=fun i=>w.prev a plan i.1 i.2
 node:=fun i=>tF a FU plan i.1 i.2
 link:=by
  rintro⟨j,s⟩ h
  obtain⟨hs,_⟩:=(w.dxN y j s).mp h
  cases j with
  | zero=>exact iFP a plan s
  | succ i=>
   dsimp only
   rw[prev,dite_eq_left hs]
   exact w.iNA a plan s _ hs (w.before s hs).choose_spec.2
 before:=by
  rintro⟨j,s⟩ h
  obtain⟨hs,he⟩:=(w.dxN y j s).mp h
  cases j with
  | zero=>exact Or.inl rfl
  | succ i=>
   let t:=(w.before s hs).choose
   obtain⟨ht,k⟩:=(w.before s hs).choose_spec
   right
   exact⟨(i,t),(w.dxN _ _ _).mpr ⟨ht,(ccN k).trans he⟩,by simp[prev,hs,t]⟩
 H:=bPs (w.mode y) h (bme FU v cap y)
 sq:=by
  obtain⟨z,e⟩:=iPo (w.mode y) h
  refine⟨z+C (bme FU v cap y),?_⟩
  rw[bPs,e,CharTwo.add_sq]
end
end aw0
end
end SV
end Od
end
end ProximityPrize.SubmissionBinaryLower.Gy
end
end UnitBlockDarbouxCellGarden51
section UnitBlockDarbouxReflectPay51
section
namespace ProximityPrize.SubmissionBinaryLower.Gy
open Polynomial
open scoped Classical
set_option maxHeartbeats 750000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open ubi
open Gj
namespace Od
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:Om (FractionRing K[X])}
variable (N:Ra (F:=K) d)
open anM
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
namespace SV
open Ew.afk
local notation (priority:= high) "X" => Polynomial.X
variable {v:Nx K} {cap:ℕ}
open NQ Ew
variable {FU off:Bool} {n:ℕ}
namespace bm7
variable {I J:Type} (p:bm7 K I) (f:I-> J) (inj:Function.Injective f)
def replace (f:I-> J) (q:I-> aJ8 K) (j:J):=
 if h:∃i,f i=j then q h.choose else empty K
include inj in
lemma cuh (q:I-> aJ8 K) (i:I):replace f q (f i)=q i:=by
 have e:∃a,f a=f i:=⟨i,rfl⟩
 rw[replace,dite_eq_left e,inj e.choose_spec]
def relabel (inj:Function.Injective f):bm7 K J where
 rows:=p.rows.image f
 prev:=replace f p.prev
 node:=replace f p.node
 link:=by
  intro x h
  obtain⟨i,hi,rfl⟩:=Finset.mem_image.mp h
  rw[cuh f inj,cuh f inj]
  exact p.link i hi
 before:=by
  intro x h
  obtain⟨i,hi,rfl⟩:=Finset.mem_image.mp h
  rw[cuh f inj]
  rcases p.before i hi with a|⟨j,hj,b⟩
  .exact Or.inl a
  exact Or.inr ⟨f j,Finset.mem_image_of_mem _ hj,(cuh f inj _ _).trans b⟩
 H:=p.H
 sq:=p.sq
lemma itt:(p.relabel f inj).cost=p.cost:=by
 simp only[cost,relabel]
 rw[Finset.sum_image inj.injOn]
 simp only[cuh f inj]
lemma iBd {R:BiPoly K} {y z:E} {m t:ℕ} (a:p.cxW R y z m t):
  (p.relabel f inj).cxW R y z m t:=by
 obtain⟨i,b,a⟩:=a
 refine⟨f i,Finset.mem_image_of_mem _ b,?_⟩
 simpa only[relabel,cuh f inj] using a
end bm7
namespace aw0
section
variable (w:aw0 v cap FU n off)
variable (a:asa v cap h f)
variable (y:FractionRing K[X])
include N in
lemma iO1 {j:ℕ} (e:Bool) (s:v.IS cap) (k:s∈w.all j)
  (dy:V(y) f=V(y) h*d.d1 y) (n:high (j+1) (y-φ (a.DJ s))) (b:bWk FU j s):
  (tF a FU e j s).hit h f (bPs (w.mode (s.P.eval 0)) h
   (bme FU v cap (s.P.eval 0))) d y:=by
 obtain⟨B,⟨_,A⟩|⟨t,o,z⟩⟩:=cRW (FU:=FU) (cap:=cap) (v:=v) (s.P.eval 0)
 .exact (A ⟨s,epF s w.u b⟩).elim
 have q:=(epF s w.u b)
 obtain⟨l,x,D,_⟩:=b
 obtain rfl:j=1:=by omega
 have r:s.M (1+1)=4:=(s.ehO q.2.2.1 q.2.2.2).2.2
 have m:=iNy s t _ q o
 have g:=eCx _ _ 2 5 _ (a.share s t _ m) (a.cover t o.2.2.1 z)
 have c:=high.byK g n
 rw[map_add,show V(y) (C (X*bme FU v cap (s.P.eval 0)))=
  φ (X*bme FU v cap (s.P.eval 0)) from eval₂_C φ y,map_mul] at c
 rw[b0k _ _ _ (w.bO3 s k),w.modeAt s k,l,x,r]
 refine beg.iXO N (a.cvt s (1+1) (by decide) (Nat.succ_le_succ (w.bO3 _ k))) y
  a.plane (bGl (aE5 v) e true 3 (1+1) 4) dy n (asa.auu B) ?_ c
 change 3=aGF (1+1) (s.M (1+1))
 rw[r];decide
include N in
lemma iVk {j:ℕ} (b:Bool) (s:v.IS cap) (k:s∈w.all j)
  (dy:V(y) f=V(y) h*d.d1 y) (l:high (j+1) (y-φ (a.DJ s))):
  (tF a FU b j s).hit h f (bPs (w.mode (s.P.eval 0)) h
   (bme FU v cap (s.P.eval 0))) d y:=by
 by_cases c:bWk FU j s
 .exact w.iO1 N a y b s k dy l c
 have e:bdd (aj1 FU s.P) (s.M 1) (j+1) (s.M (j+1))=
   aFk (bdX (aj1 FU s.P) (s.M 1)) (j+1) (s.M (j+1)):=ite_eq_right c
 rw[b0k _ _ _ (w.bO3 s k),w.modeAt s k,e]
 obtain⟨x,⟨z,_⟩|⟨t,n,_⟩⟩:=cRW (FU:=FU) (cap:=cap) (v:=v) (s.P.eval 0)
 .let u:=a.cvt s (j+1) (by omega) (Nat.succ_le_succ (w.bO3 _ k))
  let mode:=bdX (aj1 FU s.P) (s.M 1)
  let g:=bGl (aE5 v) b (aj1 FU s.P) (s.M 1) (j+1) (s.M (j+1))
  rw[z,bPs,map_zero,zero_pow (by decide:2≠0),add_zero]
  change ((u.aXJ mode g).aYe 0 (u.aXJ mode g).t).hit h f (bnz mode h) d y
  rw[(u.aXJ mode g).fSz _ rfl]
  exact beg.hit N u y a.plane mode g dy l
 have r:j=0:=by
  by_contra! h
  exact c (w.f2c s k (Nat.pos_of_ne_zero h) t n).1
 obtain⟨key,o,q,_⟩:=n
 have m:t.key 0=s.key 0:=by simp[Nx.IS.key0,key]
 have first:s.M 1=3:=(cub m).symm.trans q.1
 have hit:aj1 FU s.P=true:=(ccM m).symm.trans o
 refine beg.iBw N (a.cvt s (j+1) (by omega) (Nat.succ_le_succ (w.bO3 _ k))) y
  a.plane (bdX (aj1 FU s.P) (s.M 1)) (bGl (aE5 v) b (aj1 FU s.P) (s.M 1) (j+1) (s.M (j+1)))
  dy l (asa.auu x) ?_
 change aFk (bdX (aj1 FU s.P) (s.M 1)) (j+1) (s.M (j+1))<=3+aGF (j+1) (s.M (j+1))
 rw[r,show 0+1=1 by decide,first,hit];decide
end
section
variable (w:aw0 v cap FU n off)
variable (a:asa v cap h f)
def tag (u:ℕ×v.IS cap):=(u.1,u.2.P)
lemma gbK:Function.Injective (tag (v:=v) (cap:=cap)):=by
 rintro⟨i,s⟩ ⟨j,t⟩ h
 obtain⟨rfl,e⟩:=Prod.mk.inj h
 dsimp only at e
 cases s;cases t;dsimp only at e;congr
def bM8 (plan:Bool):aw7 K where
 roots:=w.keys
 bed:=fun y=>(w.bed a plan y).relabel tag gbK
lemma KI {y:E} {p q:K[X]} {i:ℕ} (u:high i (y-φ p)) (e:X^i∣q-p):
  high i (y-φ q):=by
 have v:high i (φ q-φ p):=by
  obtain⟨r,f⟩:=e
  rw[<-map_sub,f,map_mul]
  exact((high.auu (K:=K) i).mul (high.basic r)).down (by omega)
 simpa only[sub_sub_sub_cancel_right] using u.sub v
lemma iWZ (b:Bool) (s t:v.IS cap) (j:ℕ) (u:j<= cap)
  (key:t.key j=s.key j)
  (last:uuM (aj1 FU s.P) s.M s.r cap=j+1):
  let k:=tF a FU b j t
  let x:=aj1 FU s.P
  let r:=bHV x s.M s.r cap
  k.mass=a9t b x s.r r/\k.t=r:=by
 let x:=aj1 FU s.P
 have d:t.M (j+1)=s.r:=(t.abl s _ ((t.aNN s j).mp key)).trans
  (by rw[<-last];exact(bhM.done s x).2.2.1)
 have c:=itI (FU:=FU) b s
 dsimp only[bHV] at *
 rw[last] at c
 rw[b0k _ _ _ u,ccM key,cub key,d,c,last]
 exact⟨rfl,rfl⟩
include N in
lemma cYS (S:Finset (v.IS cap)) (g:w.cover S):aw7.cYS (w.bM8 a) FU a d S:=by
 intro s r y n z o t u b
 obtain⟨j,q,e,Q,m,f⟩:=w.iYm S g s r u
 let x:=Q.P.eval 0
 have l:=KI (z.down (show j+1<=8*cap+100 by omega)) (a.share Q s j f)
 have c:=w.iVk N a y b Q m n l
 obtain⟨h,k⟩:=iWZ (FU:=FU) a b s Q j q f e
 refine⟨x,w.included Q m,?_⟩
 refine(w.bed a b x).iBd tag gbK ?_
 exact⟨(j,Q),(w.dxN _ _ _).mpr ⟨m,rfl⟩,h,k,c⟩
end
section
variable (w:aw0 v cap FU n off) (a:asa v cap h f)
def bDb (a c b:Bool) (H j x z:ℕ):ℕ:=
 kO (if j=0 then 0 else bGl a c b H j x)
   (if j=0 then 0 else bdd b H j x)
   (if j=0 then 0 else aGF j x)
   (bGl a c b H (j+1) z) (bdd b H (j+1) z) (aGF (j+1) z)
def cost (FU a:Bool) (j:ℕ) (s:v.IS cap):=
 bDb (aE5 v) a (aj1 FU s.P) (s.M 1) j (s.M j) (s.M (j+1))
def mix (FU:Bool) (j:ℕ) (s:v.IS cap):=
 39*cost FU false j s+11*cost FU true j s
lemma standard (c:Bool) (j:ℕ) (s:v.IS cap) (d:s∈w.all j):
  (w.prev a c j s).charge (tF a FU c j s)=cost FU c j s:=by
 have b:=w.bO3 _ d
 rw[b0k _ _ _ b]
 cases j with
 | zero=>rfl
 | succ j=>
  have h:=(w.before s d).choose_spec
  let t:=(w.before s d).choose
  have e:t.M (j+1)=s.M (j+1):=t.abl s _ ((t.aNN s j).mp h.2)
  rw[prev,dite_eq_left d,b0k _ _ _ (by omega:j<= cap),
   ccM h.2,cub h.2,e]
  simp only[aJ8.charge,aJ8.aYe,beg.aXJ,asa.cvt,cost,bDb,Nat.succ_ne_zero,ite_false]
  rw[e]
lemma iUY (b:Bool) (x:K):
  (w.bed a b x).cost=∑j∈Finset.range (cap+1),∑s∈w.part x j,cost FU b j s:=by
 have c:Set.PairwiseDisjoint (↑(Finset.range (cap+1)):Set ℕ)
   (fun j=>(w.part x j).image (Prod.mk j)):=by
  intro i _ j _ f
  apply Finset.disjoint_left.mpr
  intro k s t
  obtain⟨_,_,rfl⟩:=Finset.mem_image.mp s
  obtain⟨_,_,e⟩:=Finset.mem_image.mp t
  exact f (Prod.mk.inj e).1.symm
 simp only[bm7.cost,bed,entries]
 rw[Finset.sum_biUnion c]
 apply Finset.sum_congr rfl
 intro j _
 rw[Finset.sum_image (fun _ _ _ _ e=>(Prod.mk.inj e).2)]
 exact Finset.sum_congr rfl fun s d=>w.standard a b j s (Finset.mem_filter.mp d).1
lemma iOw (b:Bool):
  (w.bM8 a b).cost=∑j∈Finset.range (cap+1),∑s∈w.all j,cost FU b j s:=by
 simp only[aw7.cost,bM8,bm7.itt,iUY]
 rw[Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro j _
 simp only[part,Finset.sum_filter]
 rw[Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro s c
 rw[Finset.sum_ite_eq,ite_eq_left (w.included s c)]
lemma iFo:
  39*(w.bM8 a false).cost+11*(w.bM8 a true).cost=
   ∑j∈Finset.range (cap+1),∑s∈w.all j,mix FU j s:=by
 simp only[iOw,mix,Finset.sum_add_distrib,Finset.mul_sum]
end
section
variable (w:aw0 v cap FU n off) (a:asa v cap h f)
lemma gzv (b:Bool) (j:ℕ) (s:v.IS cap) (e:s∈w.all (j+1))
  (c: ¬ (aj1 FU s.P=true/\(s.M 1=4\/s.M 1=2)/\j=0))
  (a:¬bWk FU (j+1) s):
  cost FU b (j+1) s=b2o b (aj1 FU s.P)
   (bdX (aj1 FU s.P) (s.M 1)) (s.M (j+1)) (j+1) (s.m (j+1)):=by
 have v:¬ (aj1 FU s.P=true/\(s.M 1=4\/s.M 1=2)/\j+1=1):=by
  rintro⟨x,y,z⟩;exact c ⟨x,y,by omega⟩
 have d:=w.fJx s e
 unfold cost bDb b2o bGl bdd
 unfold bWk at d a
 simp only[Nat.succ_ne_zero,ite_false,v,d,a,show j+1+1≠1 by omega,
  and_false,ite_false]
 rw[s.step (j+1)]
lemma bEW (j:ℕ) (s:v.IS cap) (c:s∈w.all (j+1))
  (b: ¬ (aj1 FU s.P=true/\(s.M 1=4\/s.M 1=2)/\j=0))
  (a:¬bWk FU (j+1) s):
  mix FU (j+1) s<=3840*(s.m (j+1))^2:=by
 rw[mix,w.gzv false j s c b a,w.gzv true j s c b a]
 have pos:0< s.m (j+1):=by
  rcases Finset.mem_union.mp c with x|x
  .exact (w.p.row _).pos s x
  obtain⟨_,u,k⟩:=w.zero _ s x
  have e:=bhz w.u s u
  exact(b ⟨u,by omega,by omega⟩).elim
 exact iy3 _ _ _ _ _ (bhM.akD s j (w.once s c)) pos (s.hUh w.p.hp _)
lemma second (s:v.IS cap) (d:s∈w.all 1)
  (c:aj1 FU s.P=true) (a:s.M 1=3):
  mix FU 1 s<=3200*(s.m 1)^2:=by
 have g:0< s.m 1:=by
  rcases Finset.mem_union.mp d with x|x
  .exact (w.p.row _).pos s x
  have:=w.zero _ s x
  have:=bhz w.u s c;omega
 have f:=(cQa w.u s c a).bds.2.2
 have e:=s.step 1
 unfold mix cost
 rw[c,a,<-e,a]
 rcases(show s.m 1=1\/s.m 1=2 by omega) with u|u<;>rw[u]<;> (generalize aE5 v=b<;>cases b<;>decide +kernel)
end
section
variable (w:aw0 v cap FU n off) (a:asa v cap h f)
open Ew.afk.Nx.ah4
def budget (j:ℕ) (s:v.IS cap):=640*(alA 1 j*(s.m j)^2)
def apI (j:ℕ):=(w.all j).filter (fun s=>aj1 FU s.P=true)
lemma iNr (a:Bool) (x:ℕ) (b:x<=5):
  39*bDb a false false x 0 0 x+11*bDb a true false x 0 0 x<=3200*x^2:=by
 cases a<;>interval_cases x<;>decide +kernel
lemma iM8 (a:Bool) (x:ℕ) (c:x<=5) (k:x≠3) (v:x≠4) (d:x≠2) (b:Bool):
  39*bDb a false true x 0 0 x+11*bDb a true true x 0 0 x<=
   3200*x^2+50*biq true x b:=by
 cases a<;>interval_cases x<;>cases b<;> first|contradiction|decide +kernel
include w in
lemma aot (s:v.IS cap) (a:aj1 FU s.P=false):
  mix FU 0 s<= budget 0 s:=by
 have h:=s.dzR w.p.hp
 rw[Nx.IS.m,s.zero,Nat.sub_zero] at h
 simp only[mix,cost,budget,a,s.zero,Nx.IS.m,Nat.sub_zero]
 rw[show 0+1=1 by decide]
 have z:=iNr (aE5 v) (s.M 1) h
 rw[show alA 1 0=5 from rfl]
 omega
lemma a4F {j:ℕ} (s:v.IS cap) (f:s∈w.all (j+1))
  (c:aj1 FU s.P=false\/j≠0\/(n≠3/\n≠4/\n≠2)):
  mix FU (j+1) s<= budget (j+1) s:=by
 have v: ¬ (aj1 FU s.P=true/\(s.M 1=4\/s.M 1=2)/\j=0):=by
  rintro⟨b,d,rfl⟩
  have e:=bhz w.u s b
  rcases c with a|a|a<;>first|contradiction|omega|simp_all
 have h: ¬bWk FU (j+1) s:=by
  rintro⟨b,d,k,_⟩
  have e:=bhz w.u s b
  rcases c with a|a|a<;>first|omega|simp_all
 rw[budget,show alA 1 (j+1)=6 by unfold alA;split_ifs<;> omega]
 have:=w.bEW j s f v h
 omega
lemma fTW (j:ℕ):
  (∑s∈w.all j,mix FU j s)+(∑s∈w.apI j,budget j s)<=
  (∑s∈w.all j,budget j s)+(∑s∈w.apI j,mix FU j s):=by
 simp only[apI,Finset.sum_filter,<-Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro s a
 cases e:aj1 FU s.P
 .simp only[Bool.false_eq_true,ite_false,add_zero]
  cases j with
  | zero=>exact w.aot s e
  | succ i=>exact w.a4F s a (Or.inl e)
 simp only[ite_true,add_comm];exact le_rfl
lemma iYw (j:ℕ):
  (∑s∈w.all (j+2),mix FU (j+2) s) <= ∑s∈w.all (j+2),budget (j+2) s:=by
 exact Finset.sum_le_sum (fun s a=>w.a4F s a (Or.inr (Or.inl (by omega))))
end
section
variable (w:aw0 v cap FU n off) (a:asa v cap h f)
open Ew.afk.Nx.ah4
def aWM (j:ℕ):= ∑s∈w.apI j,mix FU j s
def bFY (j:ℕ):= ∑s∈w.apI j,budget j s
def bI2:=640*(∑j∈Finset.range cap,alA 1 j*∑s∈w.p.S j,(s.m j)^2)
lemma fS6:w.all (cap+1)=∅ :=by
 apply Finset.not_nonempty_iff_eq_empty.mp
 rintro⟨s,a⟩
 have:=w.bO3 _ a;omega
lemma atEnd:w.p.S cap=∅ :=by
 apply Finset.not_nonempty_iff_eq_empty.mp
 rintro⟨s,a⟩
 have h:=bhM.akD s cap ((w.p.row cap).pos s a)
 have:=s.leR (cap+1)
 have:=s.rc;omega
lemma fQg (j:ℕ):
  (∑s∈w.all j,budget j s)=640*(alA 1 j*∑s∈w.p.S j,(s.m j)^2):=by
 rw[all,Finset.sum_union (w.ckf j),Finset.sum_eq_zero (s:=w.added j)
  (fun s h=>by simp[budget,(w.zero _ s h).1]),add_zero]
 simp only[budget,Finset.mul_sum]
lemma iM0:
  (∑j∈Finset.range (cap+1+1),∑s∈w.all j,budget j s)=w.bI2:=by
 rw[Finset.sum_range_succ,w.fS6,Finset.sum_empty,add_zero]
 rw[Finset.sum_range_succ,w.fQg cap,w.atEnd,Finset.sum_empty,mul_zero,mul_zero,add_zero]
 simp only[w.fQg,bI2,Finset.mul_sum]
lemma iXB:
  (∑j∈Finset.range (cap+1+1),∑s∈w.all j,mix FU j s)=
   39*(w.bM8 a false).cost+11*(w.bM8 a true).cost:=by
 rw[Finset.sum_range_succ,w.fS6,Finset.sum_empty,add_zero,w.iFo a]
lemma compare:
  39*(w.bM8 a false).cost+11*(w.bM8 a true).cost+w.bFY 0+w.bFY 1 <=
    w.bI2+w.aWM 0+w.aWM 1:=by
 rw[<-w.iXB a,<-w.iM0,Finset.sum_range_succ',Finset.sum_range_succ',
  Finset.sum_range_succ',Finset.sum_range_succ']
 have h:=Finset.sum_le_sum (s:=Finset.range cap) fun j _=>w.iYw j
 have b:=w.fTW 0
 have c:=w.fTW 1
 unfold bFY aWM
 simp only[Nat.add_assoc,Nat.reduceAdd]
 omega
end
section
variable (w:aw0 v cap FU n off) (a:asa v cap h f)
open Ew.afk.Nx.ah4
lemma iFQ (s:v.IS cap) (a:s∈w.apI 0):w.apI 0={s}:=by
 ext t;rw[Finset.mem_singleton]
 constructor
 .intro d
  obtain⟨f,c⟩:=Finset.mem_filter.mp d
  obtain⟨e,b⟩:=Finset.mem_filter.mp a
  apply w.unique 0 f e
  simp only[aj1,Bool.and_eq_true,decide_eq_true_eq] at c b
  simp[Nx.IS.key0,c.2,b.2]
 exact fun h=>h.symm ▸ a
lemma jRC (e:w.apI 0=∅):
  w.aWM 0=0/\w.aWM 1=0:=by
 have b:w.apI 1=∅:=by
  apply Finset.not_nonempty_iff_eq_empty.mp
  rintro⟨s,c⟩
  obtain⟨u,h⟩:=Finset.mem_filter.mp c
  obtain⟨t,d,a⟩:=w.before s u
  have r:t∈w.apI 0:=Finset.mem_filter.mpr ⟨d,(ccM a).trans h⟩
  simp[e] at r
 simp[aWM,e,b]
lemma cPF (s:v.IS cap) (b:s∈w.apI 0):
  FU=true/\s.P.eval 0=0/\s.M 1=n/\n<=5:=by
 have v:=(Finset.mem_filter.mp b).2
 have a:=bhz w.u s v
 simp only[aj1,Bool.and_eq_true,decide_eq_true_eq] at v
 exact⟨v.1,v.2,a,(w.u.2.2.2 v.1).1.top⟩
lemma lit (s:v.IS cap) (a:s∈w.apI 0):
  w.aWM 0=39*bDb (aE5 v) false true n 0 0 n+11*bDb (aE5 v) true true n 0 0 n /\
  w.bFY 0=3200*n^2:=by
 have v:=(Finset.mem_filter.mp a).2
 have b:=bhz w.u s v
 simp only[aWM,bFY,w.iFQ s a,Finset.sum_singleton,mix,cost,budget,
  v,show 0+1=1 by decide,b,s.zero,show alA 1 0=5 from rfl,Nx.IS.m,Nat.sub_zero]
 constructor<;>first|trivial|ring
def balanced:=
 w.bI2+w.aWM 0+w.aWM 1 <=
  50*(biq FU n off+64*(resultant v.f v.h 5 4).rootMultiplicity 0)+w.bFY 0+w.bFY 1
lemma plain
  (b:w.bI2<=3200*(resultant v.f v.h 5 4).rootMultiplicity 0)
  (s:v.IS cap) (d:s∈w.apI 0) (n3:n≠3) (g:n≠4) (e:n≠2):w.balanced:=by
 obtain⟨o,_,_,l⟩:=w.cPF s d
 obtain⟨a,c⟩:=w.lit s d
 have q:=iM8 (aE5 v) n l n3 g e off
 have m:w.aWM 1<= w.bFY 1:=by
  exact Finset.sum_le_sum (fun t k=>w.a4F (j:=0) t (Finset.mem_filter.mp k).1
   (Or.inr (Or.inr ⟨n3,g,e⟩)))
 unfold balanced
 subst FU
 omega
end
end aw0
end SV
end Od
end
end ProximityPrize.SubmissionBinaryLower.Gy
end
section
namespace ProximityPrize.SubmissionBinaryLower.Gy
open Polynomial
open scoped Classical
section
set_option maxHeartbeats 640000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open ubi
open Gj
namespace Od
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:Om (FractionRing K[X])}
variable (N:Ra (F:=K) d)
open anM
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
namespace ug1
open Ew SV
local notation (priority:= high) "X" => Polynomial.X
local notation "ξ" => (φ (X:K[X]))
local notation "ρ" => rev K
open ufD
variable {q:agW} {w H b z δ:ℕ} {r m:K[X]} {h' f':BiPoly K}
variable (a:Span q w H b z δ) (v:View w (H+δ) h f h' f')
def cxI (P:aw7 K) (h f:BiPoly K) (d:Om E) (y:E) (S T:ℕ):=
  P.cKK h f d y S T\/(S=0/\high 0 y)
omit [CharP K 2] in
lemma aLc {y:E} (b:high 0 y) (p l r:BiPoly K):high 0 (V(y) p+V(y) l*V(y) r):=by
  have u:=high.ev b p
  have v:=high.ev b l
  have z:=high.ev b r
  have a:=high.mul v z
  exact high.add u a
omit [FiniteDimensional K M] in
include N in
lemma iC5 (F:Box K M) (u:M) (h f:BiPoly K) {y:E} (b:high 0 y) (T:ℕ):
  djm F h f d u y 0 T:=by
  have r (j:Fin 3):high 0 (row F u y (V(y) (R51 h f)) j):=by
   unfold row
   have e:=aLc b (F j 0 u) (F j 1 u) (R51 h f)
   exact e
  have z:high 0 (uiC h f d y):=by
   unfold uiC
   have e:=(((b.ev h).pow 3).mul (b.eaV N)).add (b.ev (S51 h f))
   exact e
  intro i
  simp only[Nat.zero_sub,mul_zero]
  have c:=high.mul (r 1) (high.pow z 4)
  have g:=high.mul (r 2) (high.pow z 8)
  have k:=high.add (r 0) c
  have l:=high.add k g
  fin_cases i
  .exact l
  .exact r 1
include N a in
lemma iHO [IsAlgClosed K] (P:aw7 K) (h f:BiPoly K) (r m:K[X]):
  azi K P.cost (fun u=>∀(y:E) (S T:ℕ),cxI P h f d y S T->
   djm (upper q w H z δ r m h f) h f d u y S T):=by
  have b:=azi.all P.roots (fun i _=>(P.bed i).a2o
    (upper q w H z δ r m h f) (a.pure _ _ _ _) (R51 h f))
  refine b.map ?_
  intro u j y S T g
  rcases g with ⟨i,e,c⟩|⟨rfl,k⟩
  .exact j i e y (uiC h f d y) S T c
  .exact iC5 N _ _ _ _ k _
end ug1
end Od
end
end
section
set_option maxHeartbeats 320000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open ubi
open Gj
namespace Od
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:Om (FractionRing K[X])}
variable (N:Ra (F:=K) d)
open anM
local notation (priority:= high) "X" => Polynomial.X
local notation "V("y")" => eval₂RingHom φ y
namespace ug1
open ufD
open SV
open Module
variable {L:Type} [Field L] [Algebra K L] [CharP L 2]
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "ψ" => algebraMap L[X] (FractionRing L[X])
local notation "EL" => FractionRing L[X]
local notation "σ" => awl K L
variable {dL:Om (FractionRing L[X])} (NL:Ra (F:=L) dL)
variable {I J:Type}
variable [IsAlgClosed L] [IsGalois K L]
variable {q:agW} {w H b z δ:ℕ} {r m B:K[X]} {h f:BiPoly K} {h' f':BiPoly L} {y:FractionRing K[X]}
variable (a:Span q w H b z δ) (v:View w (H+δ) (h.map (mapRingHom (algebraMap K L))) (f.map (mapRingHom (algebraMap K L))) h' f')
def dhX (P:aSY L I J) (R:aw7 L) (h f:BiPoly K) (d b:BiPoly L)
   (r B t:K[X]) (a:Om EL) (y:E) (w D z S T:ℕ):=
  ∃ c A F C G:ℕ,B.natDegree+c=D /\
   t∣B/\P.cRO h f (r*t) a y A F/\cxI R d b a (aul w (σ y)) C G /\
   S+2*z+4<=A+C+38*c/\F+G<= T
def dhY (a:ℕ) (P:aSY L I J) (R:aw7 L) (h f:BiPoly K) (e d:BiPoly L)
   (r B t:K[X]) (b:Om EL) (y:E) (w D z S T:ℕ):=
  ∃ c A F C G:ℕ,B.natDegree+c=D /\
   t∣B/\P.cRO h f (r*t) b y A F/\cxI R e d b (aul w (σ y)) C G /\
   S+2*z+4<=A+C+38*c/\F+G<= T /\
   S+2*z+4+32*a<=A+C+70*c
def eDw (P:aSY L I J) (R:aw7 L) (h f:BiPoly K) (d c:BiPoly L)
   (r m:K[X]) (b:Om EL) (q:agW) (w H z δ:ℕ) (u:q.space L):=
  (∀i∈P.rows,P.erX q (μ r) (μ m) (h.map μ) (f.map μ) b i u) /\
   (∀(x:EL) (S T:ℕ),cxI R d c b x S T->
    djm (upper q w H z δ (μ r) (μ m) d c) d c b u x S T)
include NL a v in
lemma hRc (P:aSY L I J) (R:aw7 L) (r m:K[X]):
  azi L (P.cost+R.cost) (eDw P R h f h' f' r m dL q w H z δ):=
  (P.a2o q (μ r) (μ m) (h.map μ) (f.map μ) v.pl dL).add
   (iHO NL a R h' f' (μ r) (μ m))
include N NL a v in
lemma jR3 (P:aSY L I J) (R:aw7 L) {k S T jS:ℕ} (kp:0< k)
  {t:K[X]} (tn:t≠0) (tz:t.natDegree=z)
  (tt:aQ6 d h f r m B y q.D q.ws q.R q.W)
  (md:m.natDegree<= w) (rn:r≠0) (bn:B≠0) (rd:r.natDegree=b)
  (dy:u7E h f y dL) (st:4*T<= S)
  (wl:B.natDegree+jS<=q.D)
  (wi:2*q.L+12*q.D<2*S+136*z+64*jS)
  (wj:2*q.L+12*q.D<2*(k+(S-4*T))+4*(q.W+3*q.D)+136*z)
  (ok:dhX P R h f h' f' r B t dL y w q.D z S T)
  (U:Submodule L (q.space L)) (wb:∀a∈U,q.u3f (μ t) a) (l:∀u∈U,eDw P R h f h' f' r m dL q w H z δ u):
  let F:=q.family h f r m
  let z:=uiC h f d y
  let V:=q.bPR (K:=K) U
  (∀a:V,F.out y z a.val=0)/\paid k (fun a:V=>F.four y a.val):=by
  obtain⟨c,we,wf,g,j,bd,tb,⟨Q,s,sc⟩,up,wa,wk⟩:=ok
  obtain⟨wc,C,n,wg,M⟩:=Q.realize s 0
  obtain⟨wd,G,o,wh,O⟩:=Q.realize s 4
  refine fSS N NL a v kp tb tn tz tt md rn bn rd bd dy C G n o
    (S:=g) (T:=j) ?_ ?_ U wb ?_ (fun u i=>(l u i).2 _ _ _ up)
  .norm_num[bH1,bI0];omega
  .norm_num[bH1,bI0];omega
  intro u i
  have e (x:L) (A:x∈Q.GA):=P.hUC NL q (μ r) (μ m) (h.map μ) (f.map μ)
    x u (l _ i).1 (σ y) _ _ (sc x A)
  refine⟨M _ ?_,O _ ?_⟩
  .intro x A;simpa only[Bill.scale,zero_mul,Nat.sub_zero] using (e x A).1
  .exact fun x A=>(e x A).2
include N NL a v in
lemma gyY (P:aSY L I J) (R:aw7 L) {k S T jS:ℕ} (kp:0< k)
  {t:K[X]} (tn:t≠0) (tz:t.natDegree=z)
  (tt:aQ6 d h f r m B y q.D q.ws q.R q.W)
  (md:m.natDegree<= w) (rn:r≠0) (bn:B≠0) (rd:r.natDegree=b)
  (dy:u7E h f y dL) (st:4*T<= S)
  (wi:2*q.L+12*q.D<2*S+136*z+64*jS)
  (wj:2*q.L+12*q.D<2*(k+(S-4*T))+4*(q.W+3*q.D)+136*z)
  (ok:dhY jS P R h f h' f' r B t dL y w q.D z S T)
  (U:Submodule L (q.space L)) (wb:∀a∈U,q.u3f (μ t) a) (n:∀u∈U,eDw P R h f h' f' r m dL q w H z δ u):
  let F:=q.family h f r m
  let z:=uiC h f d y
  let V:=q.bPR (K:=K) U
  (∀a:V,F.out y z a.val=0)/\paid k (fun a:V=>F.four y a.val):=by
  obtain⟨c,we,wf,j,l,bd,tb,⟨i,A,sc⟩,up,wa,wk,g⟩:=ok
  obtain⟨wc,G,o,wg,O⟩:=i.realize A 0
  obtain⟨wd,M,s,wh,Q⟩:=i.realize A 4
  refine fSS N NL a v kp tb tn tz tt md rn bn rd bd dy G M o s
    (S:=j) (T:=l) ?_ ?_ U wb ?_ (fun u hu=>(n u hu).2 _ _ _ up)
  .norm_num[bH1,bI0];omega
  .norm_num[bH1,bI0];omega
  intro u hu
  have e (x:L) (C:x∈i.GA):=P.hUC NL q (μ r) (μ m) (h.map μ) (f.map μ)
    x u (n _ hu).1 (σ y) _ _ (sc x C)
  refine⟨O _ ?_,Q _ ?_⟩
  .intro x C;simpa only[Bill.scale,zero_mul,Nat.sub_zero] using (e x C).1
  .exact fun x C=>(e x C).2
end ug1
end Od
end
end
end ProximityPrize.SubmissionBinaryLower.Gy
end
end UnitBlockDarbouxReflectPay51
section UnitBlockDarbouxSceneLoad51
section
set_option maxHeartbeats 470000
set_option maxRecDepth 5200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Ew.afk
open Polynomial ubi NQ
open scoped Classical BigOperators
local notation (priority:= high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
set_option linter.unusedSectionVars false
variable {g:Nx L} {m:Measure L} {B:ℕ}
namespace Nx
lemma lXP {u q:L[X]} {i:ℕ} (h:jS q i):
  (u*q).coeff i=u.eval 0*q.coeff i:=by
  obtain⟨r,rfl⟩:=h
  rw[mul_left_comm u]
  have d (p:L[X]):(X^i*p).coeff i=p.eval 0:=by
   simpa only[zero_add,coeff_zero_eq_eval_zero] using coeff_X_pow_mul p i 0
  rw[d,d,eval_mul]
lemma fvA {P:BiPoly L} (h:Oi P 4) (q:L[X])
  (i j:ℕ) (l:i+j=4):
  ((C q*P).coeff j).coeff i=q.eval 0*(P.coeff j).coeff i:=by
  rw[coeff_C_mul]
  exact lXP ((bGm h j).down (by omega))
lemma mex {P:BiPoly L} (h:Oi P 4)
  (a:∀j,j%2=1-> P.coeff j=0):
  Oi (KN P) 4:=by
  intro i j b
  rw[coeff_dXBi,coeff_derivative]
  by_cases e:i+1+j<4
  .rw[h _ _ e,zero_mul]
  by_cases v:j%2=1
  .rw[a j v,coeff_zero,zero_mul]
  have c:(i+1)%2=0:=by omega
  rw[<-Nat.cast_succ,CharTwo.natCast_eq_mod,c,Nat.cast_zero,mul_zero]
lemma fww (a:g.Core 4) {δ U V:L[X]} (d:δ.eval 0 ≠0) (k:U.eval 0=0)
  (e:C δ*g.f+C V*g.h=C U*KN g.h+X*(C δ*KN g.h)):
  ∃z:L,Oi (g.f+C (C z)*g.h) 5:=by
  refine⟨V.eval 0/δ.eval 0,?_⟩
  have o:=mex a.ph (by
   intro j h
   have w:j≠4:=by omega
   have v:j≠2:=by omega
   have s:j≠0:=by omega
   simp[Nx.h,coeff_C,s,v,w])
  intro i j m
  rw[coeff_add,coeff_add,coeff_C_mul,coeff_C_mul]
  by_cases r:i+j<4
  .rw[a.pf i j r,a.ph i j r,mul_zero,zero_add]
  have l:i+j=4:=by omega
  have c:=congrArg (fun P:BiPoly L=>(P.coeff j).coeff i) e
  simp only[coeff_add,fvA a.pf _ _ _ l,fvA a.ph _ _ _ l,
    fvA o _ _ _ l,k,zero_mul,zero_add] at c
  have b:((X*(C δ*KN g.h)).coeff j).coeff i=0:=by
   cases j with
   | zero=>simp
   | succ j=>
    rw[coeff_X_mul,coeff_C_mul]
    apply X_pow_dvd_iff.mp (dvd_mul_of_dvd_right (bGm o j) δ)
    omega
  rw[b] at c
  apply mul_left_cancel₀ d
  rw[mul_zero,mul_add,<-mul_assoc,mul_div_cancel₀ _ d]
  exact c
lemma lcn (g:Nx L):g.f.derivative=KN g.h:=by
  apply AddMonoidAlgebra.ext;apply Finsupp.ext
  intro k
  rw[coeff_derivative,coeff_dXBi,<-Nat.cast_succ,CharTwo.natCast_eq_mod]
  by_cases e:k<=4
  .interval_cases k<;>norm_num[Nx.f,Nx.h,coeff_add,coeff_C_mul_X_pow,coeff_C,
    coeff_C_mul,coeff_X,CharTwo.two_eq_zero]<;>ring_nf
  have x:k≠4:=by omega
  have y:k≠2:=by omega
  have z:k≠0:=by omega
  have t:k.succ≠5:=by omega
  have u:k.succ≠4:=by omega
  have v:k.succ≠3:=by omega
  have w:k.succ≠2:=by omega
  have p:k.succ≠1:=by omega
  simp[Nx.f,Nx.h,coeff_add,coeff_C_mul_X_pow,coeff_C,coeff_C_mul,coeff_X,
   x,y,z,t,u,v,w,p]
lemma l7v (a:g.Core 4) (j:g.a.eval 0 ≠0) {δ U V:L[X]} (e:U.eval 0=0)
  (b:δ.eval 0=0-> V.eval 0 ≠0)
  (d:C δ*g.f+C V*g.h=C U*KN g.h+X*(C δ*KN g.h)):
  ∃z:L,Oi (g.f+C (C z)*g.h) 5:=by
  refine fww a ?_ e d
  intro q
  have c:=congrArg (fun P:BiPoly L=>(P.coeff 4).eval 0) d
  simp only[coeff_add,coeff_C_mul,coeff_X_mul,eval_add,eval_mul,q,e,zero_mul,zero_add] at c
  have h:g.h.coeff 4=g.a:=by simp[Nx.h]
  rw[h] at c
  exact mul_ne_zero (b q) j c
end Nx
namespace agj
variable (f:agj g m) (s:g.IS B)
lemma hPc [Infinite L] (a:g.Core 4) (d:g.a.eval 0≠0)
  (t:∃l₀:L,Oi (g.f+C (C l₀)*g.h) 5) (i:Fin 4):
  5<= f.F i:=by
  obtain⟨z,o⟩:=t
  have c:g.a≠0:=by intro e;simp[e] at d
  have n:g.h≠0:=by
   intro e
   have k:=congrArg (fun p:BiPoly L=>p.coeff 4) e
   simp[Nx.h] at k
   exact c k
  have b:=f.cap
  rw[ite_eq_right c,rootMultiplicity_eq_zero d,Nat.cast_zero] at b
  have v:=f.dzO n a.ph
  have e:1<= m.depth (f.θ i):=by
   have q:=Finset.add_sum_erase (Finset.univ:Finset (Fin 4))
    (fun j=>m.depth (f.θ j)) (Finset.mem_univ i)
   have u:=Finset.sum_le_sum (s:=(Finset.univ:Finset (Fin 4)).erase i)
    (fun j _=>m.cRF (f.θ j))
   rw[Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ,Fintype.card_fin] at u
   norm_num at u v
   linarith
  have l:=m.edQ (f.θ i) _ o (lt_of_lt_of_le zero_lt_one e)
  rw[Polynomial.map_add,Polynomial.map_mul,eval_add,eval_mul,f.root,mul_zero,add_zero] at l
  have h:=l.bound (f.fn i)
  rw[F]
  norm_num at h
  linarith[min_le_left (0:ℝ) (m.val (f.θ i))]
end agj
namespace Nx.IS
open ah4
variable (s:g.IS B)
lemma mfQ (z:ℝ) (n:ℕ) (a:1<= n):
  s.aNw 1 n z=6*s.kO n z-s.m 0*auY 0 z:=by
  induction n,a using Nat.le_induction with
  | base=>simp[aNw,kO,alA];ring
  | succ n le ih=>
   have v:s.aNw 1 (n+1) z=s.aNw 1 n z+(alA 1 n:ℝ)*((s.m n:ℝ)*auY n z):=
    Finset.sum_range_succ _ _
   rw[v,s.bsH,ih,alA,ite_eq_right (not_lt.mpr le)]
   push_cast
   ring
end Nx.IS
namespace agj
variable (f:agj g m) (s:g.IS B)
end agj
namespace Nx.ah4
variable (p:ah4 g B) (f:agj g m)
end Nx.ah4
namespace Measure
lemma jRv {x y z:Ext L} (u:x+y=z) (d:x≠0) (yn:y≠0) (f:z≠0):
  m.val x=m.val y\/m.val x=m.val z\/m.val y=m.val z:=by
  have b {a b c:Ext L} (eq:a+b=c) (nz:c≠0):min (m.val a) (m.val b)<= m.val c:=by
   have h:m.low (a+b) (min (m.val a) (m.val b)):=m.add (.inr (min_le_left _ _)) (.inr (min_le_right _ _))
   rw[eq] at h;exact h.bound nz
  have h:=b u f
  have k:=b (show y+z=x by rw[<-u,add_left_comm,CharTwo.add_self_eq_zero,add_zero]) d
  have e:=b (show x+z=y by rw[<-u,<-add_assoc,CharTwo.add_self_eq_zero,zero_add]) yn
  rw[min_le_iff] at h k e
  rcases h with h|h<;> rcases k with k|k<;> rcases e with e|e<;>
  first|exact .inl (by linarith)|exact .inr (.inl (by linarith))|exact .inr (.inr (by linarith))
end Measure
namespace agj
variable (f:agj g m) (s:g.IS B)
lemma mgp (B:g.a.eval 0≠0) (i:Fin 4):
  m.dist s.P (f.θ i)<=5/4\/3/2<= m.dist s.P (f.θ i):=by
  by_contra! h
  let t:=emb L s.P+f.θ i
  have l:t≠0:=f.away s i
  have v:=congrArg (fun p:BiPoly L=>(p.map (emb L)).eval t) s.dDL
  simp only[Polynomial.map_mul,Polynomial.map_add,Polynomial.map_C,Polynomial.map_X,Polynomial.map_pow,
   Polynomial.map_comp,eval_comp,eval_mul,eval_add,eval_C,eval_X,eval_pow] at v
  rw[show emb L s.P+t=f.θ i by unfold t;rw[<-add_assoc,CharTwo.add_self_eq_zero,zero_add],f.root,add_assoc] at v
  have e:emb L g.a*t^4+emb L g.b*t^2=emb L (g.h.eval s.P):=by
   exact(add_eq_zero_iff_eq_neg.mp (by rw[add_comm];exact v.symm)).trans (CharTwo.neg_eq _)
  have x:g.a≠0:=by intro e;simp[e] at B
  have z:=(_root_.map_ne_zero_iff _ (Measure.injective (L:=L))).mpr x
  have C:=(_root_.map_ne_zero_iff _ (Measure.injective (L:=L))).mpr s.good
  change 5/4< max 0 (m.val t)/\max 0 (m.val t)<3/2 at h
  have G:=(lt_max_iff.mp h.1).resolve_left (by norm_num)
  have H:=(max_lt_iff.mp h.2).2
  have r:m.val (emb L g.a*t^4)=4*m.val t:=by
   rw[m.prod z (pow_ne_zero _ l),m.Bk x,rootMultiplicity_eq_zero B,
    show t^4=t^2*t^2 by ring,m.prod (pow_ne_zero _ l) (pow_ne_zero _ l),sq,m.prod l l]
   push_cast;ring
  have o {n:ℕ} (a:4*m.val t=(n:ℝ)):False:=by
   have i:(5:ℝ)< n:=by linarith
   have j:(n:ℝ)<6:=by linarith
   have c:(5:ℕ)< n:=by exact_mod_cast i
   have d:n<6:=by exact_mod_cast j
   omega
  by_cases q:g.b=0
  .rw[q,map_zero,zero_mul,add_zero] at e
   rw[e,m.Bk s.good] at r
   exact o r.symm
  have A:=(_root_.map_ne_zero_iff _ (Measure.injective (L:=L))).mpr q
  have k:=(Measure.jRv (m:=m) e (mul_ne_zero z (pow_ne_zero _ l)) (mul_ne_zero A (pow_ne_zero _ l)) C)
  rw[r,m.prod A (pow_ne_zero _ l),sq,m.prod l l,m.Bk q,m.Bk s.good] at k
  have D (n:ℕ):(n:ℝ)<=2\/3<=(n:ℝ):=by
   exact_mod_cast (show n<=2\/3<= n by omega)
  rcases k with k|k|k
  .rcases D (g.b.rootMultiplicity 0) with u|u<;> linarith
  .exact o k
  have w (i j:ℕ):(i:ℝ)<= j+2\/(j:ℝ)+3<= i:=by
   exact_mod_cast (show i<= j+2\/j+3<= i by omega)
  rcases w (rootMultiplicity 0 (g.h.eval s.P)) (g.b.rootMultiplicity 0) with u|u<;> linarith
end agj
end ProximityPrize.SubmissionBinaryLower.Ew.afk
end
end
section
section
set_option maxHeartbeats 720000
set_option maxRecDepth 5200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Ew.afk
open Polynomial ubi NQ
open scoped Classical BigOperators
local notation (priority:= high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
set_option linter.unusedSectionVars false
variable {g:Nx L} {m:Measure L} {B:ℕ}
namespace Nx.IS
open ah4
variable (s:g.IS B)
lemma lkk (z:ℝ) (f:0<= z) {d:ℕ} (a:s.m 0=4) (b:s.m 1<= d) (e:d<=4):
  s.kO B z<=4+(d:ℝ)*(z-1):=by
  have q (j:ℕ):s.m (j+1)<= d:=by
   induction j with
   | zero=>exact b
   | succ j ih=>simpa using (s.bpp (j+1+1) (Nat.succ_pos _)).trans (by simpa)
  have h (j:ℕ):s.M (j+1)<=4+d*j:=by
   induction j with
   | zero=>simp[<-s.step,a]
   | succ j ih=>
    rw[<-s.step,Nat.mul_succ]
    have:=q j
    omega
  rw[mul_sub,mul_one,<-add_sub_assoc,add_sub_right_comm]
  refine s.ceB f (by positivity) ?_
  intro j
  cases j with
  | zero=>have l:(d:ℝ)<=4:=by exact_mod_cast e
          simp only[s.zero,Nat.cast_zero,mul_zero,add_zero]
          linarith
  | succ j=>
    push_cast
    have:=h j
    have c:(s.M (j+1):ℝ)<=4+d*(j:ℝ):=by exact_mod_cast this
    linarith
end Nx.IS
namespace agj
variable (f:agj g m) (s:g.IS B)
lemma liF [Infinite L] (a:g.Core 4) (o:g.a.eval 0≠0)
  (t:∃l₀:L,Oi (g.f+C (C l₀)*g.h) 5)
  {d:ℕ} (H:d<=4) (M:∀s:g.IS B,s.P.eval 0=0-> s.m 1<= d)
  (i:Fin 4):
  5*s.aNw 1 B (m.dist s.P (f.θ i))+(if d<=1 then 10 else if d=2 then 7 else if d=3 then 2 else 1)<=25*f.F i:=by
  let z:=m.dist s.P (f.θ i)
  have G:=f.hPc a o t i
  by_cases zero:B=0
  .simp[Nx.IS.aNw,zero];split_ifs<;>linarith
  change 5*s.aNw _ _ z+_<=_
  have l:1<= B:=by omega
  rw[s.mfQ z B l]
  have w:s.m 0<=4:=by
   have b:=s.ca 1
   have c:g.a≠0:=by intro e;simp[e] at o
   rw[Nx.IS.a,aKZ,ite_eq_right c,rootMultiplicity_eq_zero o] at b
   simpa [Nx.IS.m] using b
  have q:0<= z:=m.bzX _ _
  obtain K|J:=le_total z 1
  .have k:=s.abQ l (by simpa:z<=((1:ℕ):ℝ))
   rw[k,s.bsH]
   have x:auY 0 z=z:=by simp[auY,min_eq_right K,min_eq_left q]
   rw[x]
   have O:=mul_le_mul_of_nonneg_right (by exact_mod_cast w:(s.m 0:ℝ)<=4) q
   rw[show s.kO 0 z=0 by simp[Nx.IS.kO]]
   split_ifs<;>linarith
  by_cases e:s.m 0=0
  .have k (j:ℕ):s.m j=0:=by
    induction j with
    | zero=>exact e
    | succ j ih=>have r:=s.bpp (j+1) (Nat.succ_pos j);simp[ih] at r;exact r
   have b:s.kO B z=0:=by simp[Nx.IS.kO,k]
   rw[b,e,Nat.cast_zero,zero_mul,sub_zero]
   split_ifs<;>linarith
  have n:s.P.eval 0=0:=by
   have N:=s.leR 1
   rw[Nx.IS.m,s.zero,Nat.sub_zero,Nat.zero_add] at e
   have h:=s.aYf.down (show 1<= s.r by omega)
   obtain⟨_,u,v⟩:=Nx.eB0 a.ph
   have A:=u.down (show 1<=4-2 by decide)
   have D:=v.down (show 1<=4 by decide)
   rw[jS,pow_one,X_dvd_iff,coeff_zero_eq_eval_zero] at A D h
   rw[g.cxw,eval_add,eval_add,eval_mul,eval_pow,eval_mul,A,D,zero_mul,add_zero,add_zero] at h
   exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h).resolve_left o)
  have k:=a.first s n
  have b:=s.lkk z q k (M s n) H
  have h:s.kO B z+z-1<= f.F i:=f.axe s i (by change 0< z;linarith)
  have x:auY 0 z=1:=by simp[auY,min_eq_left J,min_eq_left q]
  rw[x,k]
  have I:z<=5/4\/3/2<= z:=f.mgp s o i
  interval_cases d<;>norm_num at b ⊢<;>first|linarith|rcases I with u|u<;> linarith
end agj
namespace Nx.ah4
variable (p:ah4 g B) (f:agj g m)
include f in
lemma dGX [Infinite L] (a:g.Core 4) (o:g.a.eval 0≠0)
  (t:∃l₀:L,Oi (g.f+C (C l₀)*g.h) 5)
  {d:ℕ} (r:d<=4) (x:∀s:g.IS B,s.P.eval 0=0-> s.m 1<= d):
  5*(∑j∈Finset.range B,alA 1 j*∑s∈p.S j,(s.m j)^2)+4*(if d<=1 then 10 else if d=2 then 7 else if d=3 then 2 else 1) <=
   25*(resultant g.f g.h 5 4).rootMultiplicity 0:=by
  have l:(∑s∈p.S 0,(s.m 0:ℝ))<=5:=by
   have h:(∑s∈p.S 0,s.m 0)<=5:=by
    have u:=IS.bOX p.hp (p.S 0) (p.row 0).inj
    unfold aUM at u;split_ifs at u<;>omega
   exact_mod_cast h
  let c:ℕ:=if d<=1 then 10 else if d=2 then 7 else if d=3 then 2 else 1
  have root (i:Fin 4):5*(∑j∈Finset.range B,alA 1 j*p.root m (f.θ i) j)+c<=25*f.F i:=by
   by_cases b:p.bBw.Nonempty
   .obtain ⟨s,_,_,e⟩:=p.cU8 f 1 i b
    apply le_trans (add_le_add_left (mul_le_mul_of_nonneg_left e (show (0:ℝ)<=5 by norm_num)) c)
    simpa only[c,Nat.cast_ite,Nat.cast_ofNat,Nat.cast_one] using f.liF s a o t r x i
   have k (j:ℕ) (n:j∈Finset.range B):p.S j=∅:=by
    apply Finset.not_nonempty_iff_eq_empty.mp
    rintro⟨s,w⟩
    exact b ⟨s,Finset.mem_biUnion.mpr ⟨j,n,w⟩⟩
   rw[Finset.sum_eq_zero (fun j n=>by simp[root,k j n])]
   have z:(c:ℝ)<=10:=by exact_mod_cast (show c<=10 by unfold c;split_ifs<;>omega)
   linarith[f.hPc a o t i]
  have h:=(p.cVo f 1 p.dqR)
  rw[p.cU7 f 1 (by decide),<-Finset.sum_mul] at h
  have v:=mul_le_mul_of_nonneg_right l f.zero
  have q:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>root i)
  rw[<-Finset.mul_sum,Finset.sum_add_distrib,<-Finset.mul_sum,Finset.sum_const,Finset.card_univ,
   Fintype.card_fin,nsmul_eq_mul] at q
  have y:5*(∑j∈Finset.range B,alA 1 j*p.E j) +4*c<=
    25*((resultant g.f g.h 5 4).rootMultiplicity 0:ℝ):=by
   rw[f.many]
   unfold agj.F at q
   simp only[Nat.cast_ofNat] at q
   split_ifs at h<;>linarith[f.zero]
  unfold E at y
  exact_mod_cast y
end Nx.ah4
end ProximityPrize.SubmissionBinaryLower.Ew.afk
end
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Ew.afk
open Polynomial ubi NQ
open scoped Classical BigOperators
local notation (priority:= high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
set_option linter.unusedSectionVars false
namespace Nx
variable {g:Nx L} {B:ℕ} (a:Core g 4)
include a in
lemma mE3:
  ∃q:L[X],q≠0/\q.natDegree<=(if g.a.eval 0=0 then 4 else 5) /\
   ∀s:g.IS B,s.P.eval 0=0->(X-C (s.P.coeff 1))^(s.m 1+1)∣q:=by
 have t:Oi (aim g.f g.h) 5:=by
  intro i j k
  rw[aim,coeff_add,coeff_C_mul,coeff_add]
  have w:(X*(g.f.coeff j)).coeff i=0:=by
   cases i with
   | zero=> simp
   | succ i=>rw[coeff_X_mul];exact a.pf i j (by omega)
  rw[w,zero_add]
  cases j with
  | zero=>simp
  | succ j=>rw[coeff_X_mul];exact a.ph i j (by omega)
 obtain⟨w,h⟩:=upL _ _ t
 have n:=uxE _ _ _ t (hSN a.pf a.ph a.ex) h
 refine⟨_,n,?_,fun s v=>cLB s v (a.first s v) h⟩
 have b:=uzK _ _ _ h
 split_ifs with c
 .apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j l
  by_cases v:5< j
  .exact coeff_eq_zero_of_natDegree_lt (b.trans_lt v)
  have u:j=5:=by omega
  subst j
  have d:(X:L[X])^5*(aim g.f g.h).coeff 5=(X:L[X])^5*w.coeff 5:=by
   simpa only[aUF,<-C_pow,coeff_C_mul] using congrArg (fun T:BiPoly L=>T.coeff 5) h
  have e:=mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) d
  rw[coeff_map]
  change (w.coeff 5).eval 0=0
  rw[<-e,aim,coeff_add,coeff_C_mul,coeff_X_mul,eval_add,eval_mul,eval_X,
   zero_mul,zero_add]
  simpa [Nx.h] using c
 exact b
include a in
lemma hWx (S:Finset (g.IS B)) (z:∀s∈S,s.P.eval 0=0)
  (e:Set.InjOn (fun s:g.IS B=>s.key 1) ↑S):
  (∑s∈S,(s.m 1+1))<=(if g.a.eval 0=0 then 4 else 5):=by
  obtain⟨q,u,o,d⟩:=mE3 (B:=B) a
  have h (s t:g.IS B) (c:s∈S) (ht:t∈S) (f:s≠t):
    s.P.coeff 1≠t.P.coeff 1:=by
   intro k
   apply f
   apply e c ht
   simp[IS.key,List.ofFn_succ,coeff_zero_eq_eval_zero,z s c,z t ht,k]
  have r:(∏s∈S,(X-C (s.P.coeff 1))^(s.m 1+1))∣q:=by
   apply Finset.prod_dvd_of_coprime _ (fun s c=>d s (z s c))
   intro i l j n f
   exact(Polynomial.isCoprime_X_sub_C_of_isUnit_sub
    (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (h i j l n f)))).pow
  have b:=(natDegree_le_of_dvd r u).trans o
  rw[natDegree_prod _ _ (fun z _=>pow_ne_zero _ (X_sub_C_ne_zero _))] at b
  simpa only[natDegree_pow,natDegree_X_sub_C,mul_one] using b
end Nx
end ProximityPrize.SubmissionBinaryLower.Ew.afk
end
end
section
set_option maxHeartbeats 470000
set_option maxRecDepth 5200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Ew.afk
open Polynomial ubi NQ
open scoped Classical BigOperators
local notation (priority:= high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
set_option linter.unusedSectionVars false
variable {g:Nx L} {m:Measure L} {B:ℕ}
namespace Nx.ah4
open ProximityPrize.SubmissionBinaryLower.Gy.Od.SV
def b2c (b a:Bool) (j:ℕ):ℕ:=
 let t:=aFk true 2 (4+j)
 let r:=aGF 2 (4+j)
 kO (b1V b a) 6 3
  (if a then 21+6*(4+j)+t else 20+8*(4+j)) t r
def b1P (j:ℕ):ℕ:=if 4<= j then 4455 else if 3<= j then 3815 else if 2<= j then 1895 else 0
lemma l0h (a:Bool) (j:ℕ) (h:j<=4):
  39*b2c a false j+11*b2c a true j+b1P j <=
   (if a then 5787 else 4695)*(j+1)+3840*j^2:=by
  cases a<;>interval_cases j<;>decide +kernel
lemma lOp (a:Bool):
  39*kO 0 0 0 (b1V a false) 6 3+11*kO 0 0 0 (b1V a true) 6 3=(if a then 117000 else 122070):=by cases a<;> decide +kernel
variable (p:ah4 g B) (f:agj g m)
lemma l0i (a:g.Core 4) (S:Finset (g.IS B))
  (z:∀s∈S,s.P.eval 0=0)
  (c:Set.InjOn (fun s:g.IS B=>s.key 1) ↑S):
  39*(∑s∈S,b2c (aE5 g) false (s.m 1))+11*(∑s∈S,b2c (aE5 g) true (s.m 1))+
   (∑s∈S,b1P (s.m 1))<=(if aE5 g then 5787*4 else 4695*5)+
    3840*∑s∈S,(s.m 1)^2:=by
  have b:=hWx a S z c
  have d (s:g.IS B) (h:s∈S):=
   l0h (aE5 g) (s.m 1) ((s.bpp 1 (by decide)).trans (by simpa using (a.first s (z s h)).le))
  have v:=Finset.sum_le_sum d
  rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
   <-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at v
  unfold aE5 at v ⊢
  split_ifs at b v ⊢ <;> simp_all only[decide_true,decide_false,Bool.false_eq_true,ite_true,ite_false] <;> omega
private lemma fq8 {a c d e s E v r u:ℕ} {P:Bool}
  (h:39*a+11*c=(if P then 117000 else 122070))
  (b:39*d+11*e+s<=(if P then 5787*4 else 4695*5)+3840*v)
  (k:E<=5*r)
  (extra:P=true \/(P=false/\(u=102\/E+8<=5*r\/(E+5<=5*r/\1895<= s)\/(E+2<=5*r/\3815<= s)\/(E+1<=5*r/\4455<= s)))):
  39*(a+d)+11*(c+e)+640*E<=50*(1785+64*16+u)+3840*v+3200*r:=by cases P<;>norm_num at *<;>omega
include p f in
lemma lRa [Infinite L] (a:g.Core 4) (x:Bool)
  (on:x=false-> g.a.eval 0≠0->∃z:L,Oi (g.f+C (C z)*g.h) 5)
  (S:Finset (g.IS B)) (z:∀s∈S,s.P.eval 0=0)
  (I:Set.InjOn (fun s:g.IS B=>s.key 1) ↑S)
  (D:∀s:g.IS B,s.P.eval 0=0->2<= s.m 1->∃r∈S,r.key 1=s.key 1):
  39*(kO 0 0 0 (b1V (aE5 g) false) 6 3+∑s∈S,b2c (aE5 g) false (s.m 1))+
  11*(kO 0 0 0 (b1V (aE5 g) true) 6 3+∑s∈S,b2c (aE5 g) true (s.m 1))+
  640*(∑j∈Finset.range B,alA 1 j*∑s∈p.S j,(s.m j)^2) <=
   50*(1785+64*16+(if x then 102 else 0))+
   3840*(∑s∈S,(s.m 1)^2)+3200*(resultant g.f g.h 5 4).rootMultiplicity 0:=by
  have h:=l0i a S z I
  have H:=lOp (aE5 g)
  have G:=p.ehS f
  apply fq8 H h G
  by_cases u:g.a.eval 0=0
  .exact Or.inl (by simp[aE5,u])
  rw[show aE5 g=false by simp[aE5,u]]
  refine Or.inr ⟨rfl,?_⟩
  by_cases c:x=false
  case neg=> exact Or.inl (by cases x<;>first | contradiction | rfl)
  have t (s:g.IS B) (v:s.P.eval 0=0) (k:2<= s.m 1):
    b1P (s.m 1) <= ∑r∈S,b1P (r.m 1):=by
   obtain⟨r,M,q⟩:=D s v k
   rw[<-r.biz s q]
   exact Finset.single_le_sum (f:=fun r:g.IS B=>b1P (r.m 1)) (fun _ _=>Nat.zero_le _) M
  by_cases d:∀s:g.IS B,s.P.eval 0=0-> s.m 1<=1
  .have k:=p.dGX f a u (on c u) (by decide:1<=4) d
   exact Or.inr (Or.inl (by norm_num at k;omega))
  push_neg at d
  obtain⟨s,v,l⟩:=d
  have A:=t s v l
  rw[b1P] at A
  by_cases e:∀s:g.IS B,s.P.eval 0=0-> s.m 1<=2
  .have k:=p.dGX f a u (on c u) (by decide:2<=4) e
   exact Or.inr (Or.inr (Or.inl ⟨by norm_num at k;omega,by split_ifs at A<;>omega⟩))
  push_neg at e
  obtain⟨r,N,O⟩:=e
  have o:=t r N (by omega)
  rw[b1P] at o
  by_cases n:∀s:g.IS B,s.P.eval 0=0-> s.m 1<=3
  .have k:=p.dGX f a u (on c u) (by decide:3<=4) n
   exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by norm_num at k;omega,by split_ifs at o<;>omega⟩)))
  push_neg at n
  obtain⟨b,K,J⟩:=n
  have last:=t b K (by omega)
  rw[b1P,ite_eq_left (show 4<= b.m 1 from J)] at last
  have w (s:g.IS B) (v:s.P.eval 0=0):s.m 1<=4:=by
   simpa using ((s.bpp 1 (by decide)).trans (by simpa using (a.first s v).le:s.m (1-1)<=4))
  have k:=p.dGX f a u (on c u) (le_refl 4) w
  exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by norm_num at k;omega,last⟩)))
end Nx.ah4
end ProximityPrize.SubmissionBinaryLower.Ew.afk
end
end
namespace ProximityPrize.SubmissionBinaryLower.Gy
open Polynomial
open scoped Classical
section
set_option maxHeartbeats 750000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open ubi
open Gj
namespace Od
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:Om (FractionRing K[X])}
variable (N:Ra (F:=K) d)
open anM
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
namespace SV
open Ew.afk
local notation (priority:= high) "X" => Polynomial.X
variable {v:Nx K} {cap:ℕ}
open NQ Ew
variable {FU off:Bool} {n:ℕ}
namespace aw0
variable (w:aw0 v cap FU n off) (a:asa v cap h f)
open Ew.afk.Nx.ah4
variable {m:Measure K} (F:agj v m)
lemma eq8:
  w.bFY 1=3840*(∑s∈w.apI 1,(s.m 1)^2):=by
 simp only[bFY,budget,Finset.mul_sum,show alA 1 1=6 by decide]
 apply Finset.sum_congr rfl
 intros;ring
lemma eBr (s:v.IS cap) (c:s∈w.apI 0) (e:n=3):
  w.apI 1=w.p.uwh s:=by
 obtain⟨b,a,_,_⟩:=w.cPF s c
 have z:w.added 1=∅:=by
  apply Finset.not_nonempty_iff_eq_empty.mp
  rintro⟨t,d⟩
  have:=(w.zero 1 t d).2.2;omega
 ext t
 simp[apI,all,z,uwh,Nx.aCQ.children,Nx.IS.key0,aj1,b,a]
end aw0
end SV
end Od
end
end
section
set_option maxHeartbeats 160000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open ubi
open Gj
namespace Od
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:Om (FractionRing K[X])}
variable (N:Ra (F:=K) d)
open anM
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
namespace SV
open Ew.afk
local notation (priority:= high) "X" => Polynomial.X
variable {v:Nx K} {cap:ℕ}
open NQ Ew
variable {FU off:Bool} {n:ℕ}
namespace aw0
variable (w:aw0 v cap FU n off) (a:asa v cap h f)
open Ew.afk.Nx.ah4
variable {m:Measure K} (F:agj v m)
include F in
lemma triple [Infinite K] (s:v.IS cap) (d:s∈w.apI 0) (x:n=3):
  w.balanced:=by
 subst n
 obtain⟨r,e,j,_⟩:=w.cPF s d
 subst FU
 have f:s∈w.p.S 0:=by
  rcases Finset.mem_union.mp (Finset.mem_filter.mp d).1 with u|u
  .exact u
  have:=(w.zero 0 s u).2.2;omega
 have q:=cQa w.u s (Finset.mem_filter.mp d).2 j
 have a:=(w.u.2.2.2 rfl).1
 have b:=w.p.hHL F s q f e a.pf a.ph
 rw[<-w.eBr s d rfl] at b
 have z:w.aWM 1<=3200*(∑s∈w.apI 1,(s.m 1)^2):=by
  rw[aWM,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t l
  obtain⟨o,h⟩:=Finset.mem_filter.mp l
  exact w.second t o h (bhz w.u t h)
 obtain⟨c,g⟩:=w.lit s d
 have k:w.aWM 0=50*2459:=by rw[c];generalize aE5 v=b;cases b<;>decide +kernel
 clear c
 rw[balanced,bI2,w.eq8,show biq true 3 off=1755 by rfl]
 omega
end aw0
end SV
end Od
end
end
section
set_option maxHeartbeats 750000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open ubi
open Gj
namespace Od
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:Om (FractionRing K[X])}
variable (N:Ra (F:=K) d)
open anM
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
namespace SV
open Ew.afk
local notation (priority:= high) "X" => Polynomial.X
variable {v:Nx K} {cap:ℕ}
open NQ Ew
variable {FU off:Bool} {n:ℕ}
namespace aw0
variable (w:aw0 v cap FU n off) (a:asa v cap h f)
open Ew.afk.Nx.ah4
variable {m:Measure K} (F:agj v m)
lemma jck (a:Bool) (j:ℕ) (h:j<=2):
  39*bDb a false true 2 1 2 (2+j)+11*bDb a true true 2 1 2 (2+j)<=
    9183*(j+1)+3840*j^2:=by
 cases a<;>interval_cases j<;>decide +kernel
lemma lb6 (s:v.IS cap) (l:s∈w.apI 0) (C:n=2)
  (b:w.bI2<=3200*(resultant v.f v.h 5 4).rootMultiplicity 0):
  w.balanced:=by
 subst n
 obtain⟨B,q,A,_⟩:=w.cPF s l
 subst FU
 have z:∀t∈w.apI 1,t.P.eval 0=0:=by
  intro t c
  simpa [aj1] using (Finset.mem_filter.mp c).2
 have d:Set.InjOn (fun t:v.IS cap=>t.key 1) ↑(w.apI 1):=by
  intro t c r x
  exact w.unique _ (Finset.mem_filter.mp c).1 (Finset.mem_filter.mp x).1
 have g:=Nx.hSI (w.u.2.2.2 rfl).1 (w.apI 1) z d
 have D:w.aWM 1<= 9183*(∑t∈w.apI 1,(t.m 1+1))+
    3840*(∑t∈w.apI 1,(t.m 1)^2):=by
  simp only[aWM,Finset.mul_sum,<-Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro t c
  have o:=(Finset.mem_filter.mp c).2
  have e:=bhz w.u t o
  unfold mix cost
  rw[o,e,<-t.step 1,e]
  apply jck
  exact(t.bpp 1 (by decide)).trans (by simpa using ((w.u.2.2.2 rfl).1.first t (z t c)).le)
 obtain⟨a,j⟩:=w.lit s l
 have k:w.aWM 0=41850:=by rw[a];generalize aE5 v=b;cases b<;>decide +kernel
 clear a
 rw[balanced,w.eq8,show biq true 2 off=1316 by rfl]
 omega
include F in
lemma iHq [Infinite K] (s:v.IS cap) (j:s∈w.apI 0) (C:n=4):
  w.balanced:=by
 subst n
 obtain⟨B,q,A,_⟩:=w.cPF s j
 subst FU
 have z:∀t∈w.apI 1,t.P.eval 0=0:=by
  intro t a
  simpa [aj1] using (Finset.mem_filter.mp a).2
 have h:Set.InjOn (fun t:v.IS cap=>t.key 1) ↑(w.apI 1):=by
  intro t a r g
  exact w.unique _ (Finset.mem_filter.mp a).1 (Finset.mem_filter.mp g).1
 have o:∀t:v.IS cap,t.P.eval 0=0->2<= t.m 1->∃r∈w.apI 1,r.key 1=t.key 1:=by
  intro t a u
  obtain⟨r,g,k⟩:=(w.p.row 1).cover t (by omega)
  exact⟨r,Finset.mem_filter.mpr ⟨Finset.mem_union_left _ g,by simp[aj1,ccN k,a]⟩,k⟩
 have c:=w.u.2.2.2 rfl
 have b:=w.p.lRa F c.1 off (c.2.2 rfl) (w.apI 1) z h o
 have x:w.aWM 1=39*(∑s∈w.apI 1,b2c (aE5 v) false (s.m 1))+
    11*(∑s∈w.apI 1,b2c (aE5 v) true (s.m 1)):=by
  simp only[aWM,Finset.mul_sum,<-Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t a
  have l:=(Finset.mem_filter.mp a).2
  have e:=bhz w.u t l
  unfold mix cost
  rw[l,e,<-t.step 1,e]
  rfl
 obtain⟨d,f⟩:=w.lit s j
 have k:w.aWM 0=39*kO 0 0 0 (b1V (aE5 v) false) 6 3+11*kO 0 0 0 (b1V (aE5 v) true) 6 3:=by rw[d];rfl
 rw[balanced,bI2,w.eq8,x,k,f,show biq true 4 off=1785+(if off then 102 else 0)
   by cases off<;> rfl]
 omega
end aw0
end SV
end Od
end
end
section
set_option maxHeartbeats 181000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open ubi
open Gj
namespace Od
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:Om (FractionRing K[X])}
variable (N:Ra (F:=K) d)
open anM
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
namespace SV
open Ew.afk
local notation (priority:= high) "X" => Polynomial.X
variable {v:Nx K} {cap:ℕ}
open NQ Ew
variable {FU off:Bool} {n:ℕ}
namespace aw0
variable (w:aw0 v cap FU n off) (a:asa v cap h f)
open Ew.afk.Nx.ah4
variable {m:Measure K} (F:agj v m)
include F in
lemma iKD [Infinite K]:w.balanced:=by
 have b:w.bI2<=3200*(resultant v.f v.h 5 4).rootMultiplicity 0:=by
  have:=w.p.ehS F
  unfold bI2
  omega
 by_cases z:(w.apI 0).Nonempty
 .obtain ⟨s,e⟩:=z
  by_cases a:n=3
  .exact w.triple F s e a
  by_cases c:n=4
  .exact w.iHq F s e c
  by_cases d:n=2
  .exact w.lb6 s e d b
  exact w.plain b s e a c d
 obtain⟨x,y⟩:=w.jRC (Finset.not_nonempty_iff_eq_empty.mp z)
 unfold balanced
 omega
end aw0
include N in
lemma asa.load [Infinite K] (a:asa v cap h f) (FU:Bool) (n:ℕ) (c:Bool)
  (S:Finset (v.IS cap)) (u:asa.inputs v FU n c):aw7.contract a FU n c d S:=by
 obtain⟨m,e⟩:=uqR K
 obtain⟨F⟩:=dhJ v m e u.1 u.2.2.1
 obtain⟨w,_,b⟩:=aw0.eyY (v.cBE cap u.2.1) u S
 refine⟨w.bM8 a,?_,w.cYS N a S b⟩
 have x:=w.iKD F
 have y:=w.compare a
 unfold aw0.balanced at x
 omega
