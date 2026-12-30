import ProximityPrize.SubmissionBinaryLower.FourthJetMint49
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxReflectClip51
set_option Elab.async false
set_option linter.all false
section UnitBlockDarbouxBrightAll51
section
set_option maxHeartbeats 470000
set_option maxRecDepth 5200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucD.Jet49
open Polynomial ubi ucn
open scoped Classical BigOperators
local notation (priority := high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
set_option linter.unusedSectionVars false
variable {g:Curve L} {m:Measure L} {B:ℕ}
namespace Factors
variable (f:Factors g m) (s:g.AAw B)
section
theorem O3y (i:Fin 4) (a:0<m.dist s.P (f.θ i)) (b:m.dist s.P (f.θ i)<=1):
  (s.M 1:ℝ)*m.dist s.P (f.θ i)<=f.F i:=by
 let t:=m.dist s.P (f.θ i)
 let z:=emb L s.P+f.θ i
 have zt:m.low z t:=by
  right;exact max_le ((lt_max_iff.mp a).resolve_left (lt_irrefl _)).le le_rfl
 have tn:0<=t:=a.le
 have tt:t<=1:=b
 rw[F]
 apply le_trans (b:=m.val ((g.f.map (emb L)).eval (f.θ i))) _ (by linarith [min_le_left (0:ℝ) (m.val (f.θ i))])
 apply Measure.low.bound _ (f.fn i)
 rw[f.IcS s i z rfl]
 have scale (u:ℕ) (k:ℕ) (h:s.M 1<=u+k):
   (s.M 1:ℝ)*t<=(u:ℝ)+k*t:=by
  have e:(s.M 1:ℝ)<=u+(k:ℝ):=by exact_mod_cast h
  linarith [mul_le_mul_of_nonneg_right e tn,mul_le_mul_of_nonneg_left tt (Nat.cast_nonneg (α:=ℝ) u)]
 change m.low _ ((s.M 1:ℝ)*t)
 apply Measure.low.plus
 .apply Measure.low.plus
  .apply Measure.low.plus
   .apply Measure.low.plus
    .exact ((m.CCp s.CeN.deriv).mul zt).weaken (by
      have:=scale (s.r-1) 1 (by have:=s.leR 1;omega)
      norm_num at this;exact this)
    .have d:MG (g.D s.P) s.d:=BVa _ _
     exact ((m.CCp d).mul (zt.pow 2)).weaken (scale _ _ (by have:=s.cd 1;omega))
   .have d:MG g.b (Curve.AAw.b g B):=BVa _ _
    exact ((m.CCp d.deriv).mul (zt.pow 3)).weaken (scale _ _ (by have:=s.cb 1;omega))
  .have d:MG (g.E s.P) s.e:=BVa _ _
   exact ((m.CCp d).mul (zt.pow 4)).weaken (scale _ _ (s.ce 1))
 .have d:MG g.a (Curve.AAw.a g B):=BVa _ _
  exact ((m.CCp d.deriv).mul (zt.pow 5)).weaken (scale _ _ (by have:=s.ca 1;omega))
end
section
theorem LXP {j:ℕ} (jp:0<j) (pos:0<f.O1 s j) (z:L[X]) (low:MG z j):
  MG (g.h.eval (s.P+z)) (s.M j+1):=by
 let p:=s.P+z
 by_cases pn:g.h.eval p=0
 .rw[show g.h.eval (s.P+z)=0 from pn];exact dvd_zero _
 have hn (i:Fin 4):emb L p+f.θ i≠0:=by
  intro w
  have e:=eq_neg_of_add_eq_zero_left w
  rw[CharTwo.neg_eq] at e
  have q:emb L (g.h.eval p)=0:=by rw[<-eval_map_apply,e,f.root]
  exact pn (Measure.injective (by rwa [map_zero]))
 have h:MG (p+s.P) j:=by simpa [p,add_comm,add_assoc,add_left_comm,CharTwo.add_self_eq_zero] using low
 have bal:f.H s j<=((g.h.eval p).rootMultiplicity 0:ℝ):=by
  rw[H,ite_eq_right jp.ne',f.val p pn]
  exact add_le_add le_rfl (Finset.sum_le_sum (fun i _=>m.FEf h _ (hn i)))
 have lt:(s.M j:ℝ)<((g.h.eval p).rootMultiplicity 0:ℝ):=(sub_pos.mp pos).trans_le bal
 exact (CCw pn).mpr (Nat.succ_le_of_lt (by exact_mod_cast lt:s.M j<(g.h.eval p).rootMultiplicity 0))
theorem JrG [Infinite L] {j:ℕ} (jp:0<j) (pos:0<f.O1 s j):
  s.M j<s.r/\s.M j<Curve.AAw.a g B+4*j/\s.M j<Curve.AAw.b g B+2*j:=by
 have first:=f.LXP s jp pos 0 (dvd_zero _)
 rw[add_zero] at first
 have u:s.M j+1<=s.r:=(CCw s.good).mp first
 have sq (z:L[X]) (low:MG z j):MG (g.a*z^4+g.b*z^2) (s.M j+1):=by
  have d:=f.LXP s jp pos z low
  rw[g.FKB,add_assoc] at d
  exact d.flip.mp first
 have ex (c:L) (w:c≠0):Exact (C c*X^j) j:=by
  refine ⟨dvd_mul_left _ _,fun h=>?_⟩
  have n:C c*X^j≠(0:L[X]):=mul_ne_zero (C_ne_zero.mpr w) (pow_ne_zero _ X_ne_zero)
  have l:=(m.CCp h).bound (fun z=>n (Measure.injective (by rwa [map_zero])))
  rw[m.test w j,Nat.cast_succ] at l
  linarith
 obtain ⟨c,hc⟩:=Infinite.exists_notMem_finset ({0,1}:Finset L)
 simp only[Finset.mem_insert,Finset.mem_singleton,not_or] at hc
 have z:=ex 1 one_ne_zero
 have v:=ex c hc.1
 have e:=ex (1+c) (by rw[<-CharTwo.sub_eq_add,sub_ne_zero,ne_comm];exact hc.2)
 rw[map_add,add_mul] at e
 have lim:=s.rc
 have a:=z.branch v e (B:=B) (by omega) (sq _ z.low) (sq _ v.low)
 have eq:=(sq _ z.low).flip
 rw[z.crit (B:=B) (by omega),z.crit (B:=B) (by omega)] at eq
 exact ⟨u,a,eq.mp a⟩
end
end Factors
namespace Curve
namespace AAw
def G1g (s:g.AAw B) (j:ℕ):Prop:=
 (s.M (j+1)=s.d+(j+1)+1->2<=s.m j)/\(s.M (j+1)=s.e+3*(j+1)+1->4<=s.m j)
theorem Mxb (s:g.AAw B):s.G1g 0:=by
 have:=s.step 0;rw[zero] at this
 unfold G1g;omega
end AAw
variable (f:Factors g m) {j:ℕ}
theorem BmZ.uiW [Infinite L] (S:Finset (g.AAw B))
  (pos:∀s∈S,0<s.m (j+1))
  (inj:Set.InjOn (fun s:g.AAw B=>s.key (j+1)) ↑S) (a:g.AAw B)
  (Cit:∀s∈BmZ.children j S a,s.G1g j)
  (h:0<f.O1 a (j+1)):
  6*(∑s∈BmZ.children j S a,s.m (j+1))<=5*a.m j:=by
 let A:=BmZ.children j S a
 change 6*(∑s∈A,s.m (j+1))<=_
 by_cases q:A.Nonempty
 .obtain ⟨s,hs⟩:=q
  have act (t:g.AAw B) (ht:t∈A):=pos t (Finset.mem_of_mem_filter t ht)
  have key:s.key j=a.key j:=(Finset.mem_filter.mp hs).2
  rw[<-s.DP7 a key]
  have gt:0<f.O1 s (j+1):=by rw[f.oY s ((s.CDJ a j).mp key)];exact h
  obtain ⟨r,ha,hb⟩:=f.JrG s (show 0<j+1 by omega) gt
  have d:=s.cd (j+1+1)
  have e:=s.ce (j+1+1)
  have st:=s.step (j+1)
  obtain ⟨bd,be⟩:=Cit s hs
  by_cases v:∃t∈A,s≠t
  .obtain ⟨t,ht,stn⟩:=v
   have ex:=BmZ.Fne S inj a hs ht stn
   have pair:A={s,t}:=by
    ext u
    simp only[Finset.mem_insert,Finset.mem_singleton]
    constructor
    .intro hu
     by_contra! h
     exact s.two t (show 0<j+1 by omega) ex (act s hs) (act t ht) u
      (BmZ.Fne S inj a hs hu h.1.symm) (BmZ.Fne S inj a ht hu h.2.symm) (act u hu)
    rintro (rfl|rfl)<;>assumption
   rw[pair,Finset.sum_pair stn]
   have K4:=s.active t (show 0<j+1 by omega) ex (act s hs) (act t ht)
   have K5:=t.active s (show 0<j+1 by omega) (by rwa [add_comm]) (act t ht) (act s hs)
   have dk:=t.cd (j+1+1)
   have sk:=t.step (j+1)
   have eq:=s.oY t _ ex.low
   omega
  push Not at v
  have one:A={s}:=by
   ext t;rw[Finset.mem_singleton]
   exact ⟨fun ht=>(v t ht).symm,fun h=>h.symm ▸ hs⟩
  rw[one,Finset.sum_singleton]
  have eq:s.M (j+1)=min s.r (min (AAw.a g B+4*(j+1)) (min (AAw.b g B+2*(j+1))
    (min (s.e+3*(j+1)+1) (s.d+(j+1)+1)))):=ite_eq_right (Nat.succ_ne_zero _)
  omega
 simp[Finset.not_nonempty_iff_eq_empty.mp q]
end Curve
namespace Curve.Aps
variable (p:Aps g B) (f:Factors g m) (k:ℕ)
def Azh (k j:ℕ):ℕ:=if j<k then 5 else 6
def Ji0:=∀j,j+1=k->∀s∈p.S (j+1),s.G1g j
theorem HB8:p.Ji0 1:=by
 intro j hj s _
 have:j=0:=by omega
 rw[this];exact s.Mxb
theorem SyC [Infinite L] (j:ℕ)
  (Cit:∀s∈p.S (j+1),s.G1g j):
  6*p.carry f (j+1)<=5*∑s∈p.S j,(s.m j:ℝ)*f.O1 s (j+1):=by
 let a:=p.row j
 let b:=p.row (j+1)
 unfold carry S
 rw[<-a.group b.S b.pos,Finset.mul_sum,Finset.mul_sum]
 apply Finset.sum_le_sum
 intro t _
 have eq:(∑s∈BmZ.children j b.S t,(s.m (j+1):ℝ)*f.O1 s (j+1))=
   (∑s∈BmZ.children j b.S t,(s.m (j+1):ℝ))*f.O1 t (j+1):=by
  rw[Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s hs
  have e:=(Finset.mem_filter.mp hs).2
  rw[f.oY s ((s.CDJ t j).mp e)]
 rw[eq]
 rcases (f.nonneg t (j+1)).eq_or_lt with z|pos
 .rw[<-z];simp
 have bound:6*(∑s∈BmZ.children j b.S t,(s.m (j+1):ℝ))<=5*(t.m j:ℝ):=by
  exact_mod_cast BmZ.uiW f b.S b.pos b.inj t
   (fun s hs=>Cit s (Finset.mem_of_mem_filter s hs)) pos
 rw[<-mul_assoc,<-mul_assoc]
 exact mul_le_mul_of_nonneg_right bound pos.le
theorem O2O [Infinite L] (j:ℕ) (sw:p.Ji0 k):
  Azh k j*p.E j+Azh k (j+1)*p.carry f (j+1)<=
  Azh k j*p.X7 f j+Azh k j*p.carry f j:=by
 by_cases q:j+1=k
 .have eq:p.E j+∑s∈p.S j,(s.m j:ℝ)*f.O1 s (j+1)=p.X7 f j+p.carry f j:=by
   rw[E,X7,carry,<-Finset.sum_add_distrib,<-Finset.sum_add_distrib]
   exact Finset.sum_congr rfl fun s _=>BXD f s j
  rw[Azh,Azh,ite_eq_left (by omega:j<k),ite_eq_right (by omega:¬ j+1<k)]
  norm_num
  linarith [p.SyC f j (sw j q)]
 have eq:Azh k (j+1)=Azh k j:=by unfold Azh;split_ifs<;>omega
 rw[eq,<-mul_add,<-mul_add]
 exact mul_le_mul_of_nonneg_left (p.move f j) (by positivity)
theorem GX8 [Infinite L] (sw:p.Ji0 k):
  (∑j∈Finset.range B,Azh k j*p.E j)<=∑j∈Finset.range B,Azh k j*p.X7 f j:=by
 have z:p.carry f 0=0:=by simp[carry]
 have e (n:ℕ):(∑j∈Finset.range n,Azh k j*p.E j)+Azh k n*p.carry f n<=
   ∑j∈Finset.range n,Azh k j*p.X7 f j:=by
  induction n with
  | zero=>simp[z]
  | succ j ih=>
   rw[Finset.sum_range_succ,Finset.sum_range_succ]
   linarith [p.O2O f k j sw]
 have q:0<=p.carry f B:=Finset.sum_nonneg (fun s _=>mul_nonneg (by positivity) (f.nonneg s B))
 exact le_trans (le_add_of_nonneg_right (mul_nonneg (by positivity) q)) (e B)
end Curve.Aps
namespace Curve.AAw
open Aps
variable (s:g.AAw B)
def CC8 (k n:ℕ) (z:ℝ):ℝ:=
 ∑j∈Finset.range n,(Azh k j:ℝ)*((s.m j:ℝ)*BNy j z)
theorem AUU {k n:ℕ} (le:k<=n) {z:ℝ} (low:z<=(k:ℝ)):
  s.MO n z=s.MO k z:=by
 induction n,le using Nat.le_induction with
 | base=>rfl
 | succ n le ih=>
  rw[s.Dmz,D1G (low.trans (by exact_mod_cast le:(k:ℝ)<=n))]
  simpa
theorem M6r (hp:g.Prim) (j:ℕ):s.m j<=5:=by
 induction j with
 | zero=>exact s.HUl hp
 | succ j ih=>simpa using (s.DrG (j+1) (Nat.succ_pos j)).trans (by simpa)
theorem Jsh (hp:g.Prim) (k n:ℕ) (z:ℝ):
  s.CC8 k n z<=5*s.MO n z+5*max 0 (min (n:ℝ) z-k):=by
 induction n with
 | zero=>simp[CC8,MO]
 | succ j ih=>
  have h:s.CC8 k (j+1) z=s.CC8 k j z+(Azh k j:ℝ)*((s.m j:ℝ)*BNy j z):=
   Finset.sum_range_succ _ _
  rw[h,s.Dmz]
  by_cases q:j<k
  .have h:min ((j+1:ℕ):ℝ) z<=k:=(min_le_left _ _).trans (by exact_mod_cast q:((j+1:ℕ):ℝ)<=k)
   have i:min (j:ℝ) z<=k:=(min_le_left _ _).trans (by exact_mod_cast q.le)
   rw[max_eq_left (sub_nonpos.mpr i)] at ih
   rw[Azh,ite_eq_left q,max_eq_left (sub_nonpos.mpr h)]
   norm_num
   linarith
  have e:(k:ℝ)<=j:=by exact_mod_cast (not_lt.mp q)
  rw[Azh,ite_eq_right q]
  rcases le_total z (k:ℝ) with lo|hi
  .rw[min_eq_right (lo.trans e)] at ih
   rw[D1G (lo.trans e),min_eq_right (lo.trans (e.trans (by norm_num:(j:ℝ)<=((j+1:ℕ):ℝ))))]
   simpa using ih
  have h₀:=le_min e hi
  have ACX:=le_min (e.trans (by norm_num:(j:ℝ)<=((j+1:ℕ):ℝ))) hi
  rw[max_eq_right (sub_nonneg.mpr h₀)] at ih
  rw[max_eq_right (sub_nonneg.mpr ACX)]
  have net:=mul_le_mul_of_nonneg_right (by exact_mod_cast s.M6r hp j:(s.m j:ℝ)<=5) (GWO j z)
  norm_num
  unfold BNy at*
  push_cast at*
  linarith
end Curve.AAw
namespace Factors
variable (f:Factors g m) (s:g.AAw B)
theorem IAd (hp:g.Prim) (i:Fin 4):
  s.CC8 1 B (m.dist s.P (f.θ i))<=5*f.F i:=by
 let z:=m.dist s.P (f.θ i)
 apply (s.Jsh hp 1 B z).trans
 by_cases zero:B=0
 .subst B
  have e:0<=z:=m.D1D _ _
  simp[Curve.AAw.MO,min_eq_left e]
  linarith [f.DpL i]
 obtain lo|hi:=le_total z 1
 .have MG:min (B:ℝ) z<=1:=(min_le_right _ _).trans lo
  have ne:1<=B:=by omega
  rw[s.AUU ne (by simpa:z<=((1:ℕ):ℝ)),Nat.cast_one,max_eq_left (sub_nonpos.mpr MG)]
  have hz:0<=z:=m.D1D _ _
  rw[s.Dmz,BNy,Nat.cast_zero,min_eq_left hz,Nat.cast_one,min_eq_right lo]
  simp[Curve.AAw.MO,Curve.AAw.m]
  rcases hz.eq_or_lt with q|pos
  .rw[<-q];linarith [f.DpL i]
  exact f.O3y s i pos lo
 have v:max 0 (min (B:ℝ) z-1)<=z-1:=max_le (by linarith) (sub_le_sub_right (min_le_right _ _) _)
 have pos:0<z:=by linarith
 rw[Nat.cast_one]
 have h:s.MO B z+z-1<=f.F i:=f.APy s i pos
 linarith
end Factors
namespace Curve.Aps
variable (p:Aps g B) (f:Factors g m) (k:ℕ)
def D2l:=(Finset.range B).biUnion p.S
theorem GXs (i:Fin 4) (active:p.D2l.Nonempty):
  ∃t∈p.D2l,
   (∀s∈p.D2l,m.dist s.P (f.θ i)<=m.dist t.P (f.θ i))/\
   (∑j∈Finset.range B,Azh k j*p.root m (f.θ i) j)<=t.CC8 k B (m.dist t.P (f.θ i)):=by
 obtain ⟨t,ht,BNv⟩:=Finset.exists_max_image p.D2l (fun s=>m.dist s.P (f.θ i)) active
 refine ⟨t,ht,BNv,?_⟩
 apply Finset.sum_le_sum
 intro j hj
 exact mul_le_mul_of_nonneg_left (p.one m _ t j (fun s hs=>BNv s
  (Finset.mem_biUnion.mpr ⟨j,hj,hs⟩))) (by positivity)
theorem GXr (kp:0<k):
  (∑j∈Finset.range B,Azh k j*p.X7 f j)=
  (if 0<B then 5*∑s∈p.S 0,(s.m 0:ℝ)*f.V else 0)+
   ∑i,∑j∈Finset.range B,Azh k j*p.root m (f.θ i) j:=by
 simp_rw[p.Eqa f,mul_add,Finset.mul_sum,mul_ite,mul_zero]
 rw[Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.sum_comm (s:=Finset.range B)]
 simp[Azh,kp,Finset.mul_sum]
include f in
theorem IDm [Infinite L]:
  (∑j∈Finset.range B,Azh 1 j*∑s∈p.S j,(s.m j)^2)<=5*(resultant g.f g.h 5 4).rootMultiplicity 0:=by
 by_cases active:p.D2l.Nonempty
 .have A6x:(∑s∈p.S 0,(s.m 0:ℝ))<=5:=by
   have h:(∑s∈p.S 0,s.m 0)<=5:=by
    have u:=AAw.EW3 p.hp (p.S 0) (p.row 0).inj
    unfold CWd at u;split_ifs at u<;>omega
   exact_mod_cast h
  have root (i:Fin 4):(∑j∈Finset.range B,Azh 1 j*p.root m (f.θ i) j)<=5*f.F i:=by
   obtain ⟨t,_,_,bound⟩:=p.GXs f 1 i active
   exact bound.trans (f.IAd t p.hp i)
  have h:=(p.GX8 f 1 p.HB8)
  rw[p.GXr f 1 (by decide),<-Finset.sum_mul] at h
  have v:=mul_le_mul_of_nonneg_right A6x f.zero
  have q:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>root i)
  rw[<-Finset.mul_sum] at q
  have t:(∑j∈Finset.range B,Azh 1 j*p.E j)<=5*((resultant g.f g.h 5 4).rootMultiplicity 0:ℝ):=by
   rw[f.many]
   unfold Factors.F at q
   split_ifs at h<;>linarith [f.zero]
  unfold E at t
  exact_mod_cast t
 have empty (j:ℕ) (hj:j∈Finset.range B):p.S j=∅:=by
  apply Finset.not_nonempty_iff_eq_empty.mp
  rintro ⟨s,hs⟩
  exact active ⟨s,Finset.mem_biUnion.mpr ⟨j,hj,hs⟩⟩
 rw[Finset.sum_eq_zero (fun j hj=>by simp[empty j hj])]
 exact Nat.zero_le _
end Curve.Aps
namespace Factors
variable (f:Factors g m) (s:g.AAw B)
def u2J (p:L[X]):=X*p.derivative+p
theorem IFV {p:L[X]} {n:ℕ} (a:MG p n) (odd:n=1\/n=3):
  MG (u2J p) (n+1):=by
 obtain ⟨q,rfl⟩:=a
 have two:(2:L[X])=0:=CharTwo.two_eq_zero
 have th:(3:L[X])=1:=by linear_combination two
 unfold u2J
 rcases odd with rfl|rfl
 .rw[derivative_mul,derivative_X_pow]
  refine ⟨q.derivative,?_⟩
  simp only[Nat.cast_one,map_one,one_mul,pow_one,Nat.reduceSub,pow_zero]
  linear_combination (X*q)*two
 rw[derivative_mul,derivative_X_pow]
 refine ⟨q.derivative,?_⟩
 rw[map_natCast,Nat.cast_ofNat,th]
 simp only[one_mul,Nat.reduceSub]
 linear_combination (X^3*q)*two
theorem Mpv (i:Fin 4) (z:Ext L) (e:z=emb L s.P+f.θ i):
  emb L X*(g.f.map (emb L)).eval (f.θ i)=
  emb L (u2J (g.h.eval s.P))*z+emb L (X*g.D s.P)*z^2+emb L (u2J g.b)*z^3+
   emb L (X*g.E s.P)*z^4+emb L (u2J g.a)*z^5:=by
 have h:=f.root i
 have v:emb L s.P+z=f.θ i:=by rw[e,<-add_assoc,CharTwo.add_self_eq_zero,zero_add]
 rw[<-v] at h
 have r:emb L (g.h.eval s.P)+emb L g.a*z^4+emb L g.b*z^2=0:=by
  simp only[Curve.h,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_C,Polynomial.map_X,Polynomial.map_pow,
   eval_mul,eval_add,eval_C,eval_X,eval_pow] at h
  rw[show (emb L s.P+z)^4=(emb L s.P)^4+z^4 from add_pow_char_pow _ _ 2 2,CharTwo.add_sq] at h
  rw[g.Fow]
  simp only[map_add,map_mul,map_pow]
  linear_combination h
 rw[f.IcS s i z e]
 simp only[u2J,map_mul,map_add]
 linear_combination -z*r
end Factors
namespace Curve.AAw
def umW (s:g.AAw B):Prop:=s.M 1=3/\2<=s.d
theorem umW.bds {s:g.AAw B} (h:s.umW):
  3<=s.r/\1<=b g B/\s.m 1<=2:=by
 obtain ⟨eq,d⟩:=h
 have step:s.M 1+s.m 1=s.M 2:=s.step 1
 have:=s.leR 1
 have:=s.cb 1
 have:=s.ca 1
 have:=s.cb 2
 have:=s.ce 1
 have eq':s.M 1=min s.r (min (a g B+4*1) (min (b g B+2*1)
  (min (s.e+3*1+1) (s.d+1+1)))):=ite_eq_right (by decide)
 have:=s.leR 2
 omega
end Curve.AAw
namespace Factors
variable (f:Factors g m) (s:g.AAw B)
theorem Jot {p:L[X]} {n:ℕ} (a:MG p n):MG (u2J p) n:=by
 have z:MG (X:L[X]) 1:=by simp[MG]
 exact ((z.mul a.deriv).down (by omega)).add a
theorem LYN (i:Fin 4) (q:s.umW) (a:0<m.dist s.P (f.θ i)) (w:ℝ)
  (low:w<=(max 4 (s.M 2):ℕ)+m.dist s.P (f.θ i))
  (d2:w<=3+2*m.dist s.P (f.θ i))
  (d3:w<=2+3*m.dist s.P (f.θ i))
  (d4:w<=1+4*m.dist s.P (f.θ i))
  (d5:w<=5*m.dist s.P (f.θ i)):
  w<=1+f.F i:=by
 let t:=m.dist s.P (f.θ i)
 let z:=emb L s.P+f.θ i
 have zt:m.low z t:=by
  right;exact max_le ((lt_max_iff.mp a).resolve_left (lt_irrefl _)).le le_rfl
 have xn:emb L X≠0:=fun v=>X_ne_zero (Measure.injective (by rwa [map_zero]))
 have h:m.low (emb L X*(g.f.map (emb L)).eval (f.θ i)) w:=by
  rw[f.Mpv s i z rfl]
  obtain ⟨qr,qb,_⟩:=q.bds
  have H:MG (u2J (g.h.eval s.P)) (max 4 (s.M 2)):=by
   obtain le|ge:=le_total (s.M 2) 4
   .rw[max_eq_left le];exact IFV (s.CeN.down qr) (by omega)
   rw[max_eq_right ge]
   exact Jot (s.CeN.down (s.leR 2))
  have X1:MG (X:L[X]) 1:=by simp[MG]
  apply Measure.low.plus
  .apply Measure.low.plus
   .apply Measure.low.plus
    .apply Measure.low.plus
     .exact ((m.CCp H).mul zt).weaken low
     have di:MG (g.D s.P) 2:=(BVa _ B).down q.2
     exact ((m.CCp (X1.mul di)).mul (zt.pow 2)).weaken (by norm_num;exact d2)
    have bi:MG g.b 1:=(BVa _ B).down qb
    exact ((m.CCp (IFV bi (by omega))).mul (zt.pow 3)).weaken (by norm_num;exact d3)
   have ei:MG (X*g.E s.P) 1:=by simp[MG]
   exact ((m.CCp ei).mul (zt.pow 4)).weaken (by norm_num;exact d4)
  exact ((m.any _).mul (zt.pow 5)).weaken (by norm_num;exact d5)
 have lim:=h.bound (mul_ne_zero xn (f.fn i))
 rw[m.prod xn (f.fn i),m.OJ X_ne_zero] at lim
 rw[show rootMultiplicity 0 (X:L[X])=1 by simpa using (rootMultiplicity_X_sub_C_self (x:=(0:L))),Nat.cast_one] at lim
 rw[F]
 linarith [min_le_left (0:ℝ) (m.val (f.θ i))]
end Factors
namespace Factors
variable (f:Factors g m) (s:g.AAw B)
section
theorem O4m (q:s.umW) (i:Fin 4) (x:ℝ) (xq:x=m.dist s.P (f.θ i)) (lo:0<=x)
  (hi:x<=1):5*x<=1+f.F i:=by
 rcases lo.eq_or_lt with rfl|a
 .linarith [f.DpL i]
 have h:(4:ℝ)<=(max 4 (s.M 2):ℕ):=by exact_mod_cast (le_max_left 4 (s.M 2))
 refine f.LYN s i q (by rwa [<-xq]) _ ?_ ?_ ?_ ?_ ?_<;>rw[<-xq]<;>linarith
theorem SQE (q:s.umW) (i:Fin 4) (x:ℝ) (xq:x=m.dist s.P (f.θ i)) (lo:1<=x)
  (hi:x<=2):4+(s.m 1:ℝ)*(x-1)<=f.F i:=by
 have a:0<m.dist s.P (f.θ i):=by linarith
 have mid:(s.m 1:ℝ)<=2:=by exact_mod_cast q.bds.2.2
 have h:(4:ℝ)<=(max 4 (s.M 2):ℕ):=by exact_mod_cast (le_max_left 4 (s.M 2))
 have lim:(s.m 1:ℝ)*(x-1)<=2*(x-1):=
  mul_le_mul_of_nonneg_right mid (by linarith)
 have first:5+(s.m 1:ℝ)*(x-1)<=(max 4 (s.M 2):ℕ)+x:=by
  obtain small|ZU:=le_or_gt (s.m 1) 1
  .have l:(s.m 1:ℝ)<=1:=by exact_mod_cast small
   linarith [mul_le_mul_of_nonneg_right l (show 0<=x-1 by linarith)]
  have u:=q.1
  have e:s.M 1+s.m 1=s.M 2:=s.step 1
  have g:(5:ℝ)<=(max 4 (s.M 2):ℕ):=by exact_mod_cast (show 5<=max 4 (s.M 2) by omega)
  linarith
 have v:5+(s.m 1:ℝ)*(x-1)<=1+f.F i:=by
  refine f.LYN s i q a _ ?_ ?_ ?_ ?_ ?_<;>rw[<-xq]<;>linarith
 linarith
end
section
theorem LYW (hp:g.Prim) (i:Fin 4) (q:s.umW):
  s.CC8 1 B (m.dist s.P (f.θ i))+5*(2*min 1 (m.dist s.P (f.θ i))-1)
   <=5*f.F i+(s.m 1:ℝ)*BNy 1 (m.dist s.P (f.θ i)):=by
 let z:=m.dist s.P (f.θ i)
 have B2:2<=B:=by have:=s.rc;have:=q.bds.1;omega
 have nn:0<=z:=m.D1D _ _
 have lt:min (B:ℝ) z<=z:=min_le_right _ _
 have AB3:s.CC8 1 B z=s.CC8 2 B z+(s.m 1:ℝ)*BNy 1 z:=by
  have step (n:ℕ) (u:2<=n):s.CC8 1 n z=s.CC8 2 n z+(s.m 1:ℝ)*BNy 1 z:=by
   induction n,u using Nat.le_induction with
   | base=>norm_num[Curve.AAw.CC8,Finset.sum_range_succ,Curve.Aps.Azh];ring
   | succ n le ih=>
    unfold Curve.AAw.CC8 at*
    rw[Finset.sum_range_succ,Finset.sum_range_succ,ih]
    rw[Curve.Aps.Azh,Curve.Aps.Azh,ite_eq_right (by omega:¬ n<1),ite_eq_right (by omega:¬ n<2)]
    ring
  exact step B B2
 rw[AB3,add_right_comm]
 apply add_le_add<;>try exact le_rfl
 apply (add_le_add (s.Jsh hp 2 B z) le_rfl).trans
 rw[Nat.cast_ofNat]
 obtain lo|hi:=le_total z 1
 .rw[s.AUU (show 1<=B by omega) (by simpa:z<=((1:ℕ):ℝ)),
   max_eq_left (sub_nonpos.mpr (by linarith:min (B:ℝ) z<=2)),min_eq_right lo]
  have ce:=f.O4m s q i z rfl nn lo
  have e:s.MO 1 z=3*z:=by
   rw[s.Dmz,BNy,Nat.cast_zero,min_eq_left nn,Nat.cast_one,min_eq_right lo]
   simp[Curve.AAw.MO,Curve.AAw.m,q.1]
  rw[e];linarith
 rw[min_eq_left hi]
 obtain le|ge:=le_total z 2
 .rw[s.AUU B2 (by simpa:z<=((2:ℕ):ℝ)),max_eq_left (sub_nonpos.mpr (lt.trans le))]
  have ce:=f.SQE s q i z rfl hi le
  have e:s.MO 2 z=3+(s.m 1:ℝ)*(z-1):=by
   have ql:((1:ℕ):ℝ)<=z:=by simpa
   have qr:z<=((1+1:ℕ):ℝ):=by norm_num;exact le
   rw[s.Dmz,s.Ik9 ql,BNy,min_eq_right qr,min_eq_left ql,q.1]
   norm_num
  rw[e];linarith
 have v:max 0 (min (B:ℝ) z-2)<=z-2:=max_le (by linarith) (sub_le_sub_right lt _)
 have h:s.MO B z+z-1<=f.F i:=f.APy s i (by change 0<z;linarith)
 linarith
end
end Factors
namespace Curve.AAw
theorem umW.ASX {s t:g.AAw B} (q:s.umW) (e:s.key 0=t.key 0):t.umW:=by
 have l:MG (s.P+t.P) 1:=(s.CDJ t 0).mp e
 have b1:MG g.b 1:=(BVa _ B).down q.bds.2.1
 have v:MG (g.D s.P+g.D t.P) 2:=by
  obtain ⟨p,hp⟩:=b1.mul l
  unfold Curve.D
  rw[add_add_add_comm,CharTwo.add_self_eq_zero,zero_add,<-derivative_add,<-mul_add,hp]
  rw[show 1+1=2 by decide,sq,derivative_mul,derivative_mul,derivative_X,one_mul,mul_one,
   CharTwo.add_self_eq_zero,zero_mul,zero_add]
  rw[MG,sq];exact dvd_mul_right (X*X) p.derivative
 have K:2<=B:=by have:=s.rc;have:=q.bds.1;omega
 exact ⟨(s.oY t 1 l).symm.trans q.1,(v.flip.mp ((BVa _ B).down q.2)).toOrd K⟩
end Curve.AAw
namespace Factors
variable (f:Factors g m) (s:g.AAw B)
theorem SCB [Infinite L] (q:s.umW):
  f.O1 s 1=0/\f.O1 s 2=0:=by
 obtain ⟨eq,d⟩:=q
 have eq':s.M 1=min s.r (min (Curve.AAw.a g B+4*1) (min (Curve.AAw.b g B+2*1)
  (min (s.e+3*1+1) (s.d+1+1)))):=ite_eq_right (by decide)
 have eq'':s.M 2=min s.r (min (Curve.AAw.a g B+4*2) (min (Curve.AAw.b g B+2*2)
  (min (s.e+3*2+1) (s.d+2+1)))):=ite_eq_right (by decide)
 constructor
 .symm;apply (f.nonneg s 1).eq_of_not_lt
  intro pos
  have:=f.JrG s (show 0<1 by decide) pos
  omega
 symm;apply (f.nonneg s 2).eq_of_not_lt
 intro pos
 have:=f.JrG s (show 0<2 by decide) pos
 omega
end Factors
namespace Curve.Aps
variable (p:Aps g B) (f:Factors g m) (s:g.AAw B)
def uwh:=BmZ.children 0 (p.S 1) s
def GAZ (i:Fin 4):=∑t∈p.uwh s,(t.m 1:ℝ)*BNy 1 (m.dist t.P (f.θ i))
theorem M4E [Infinite L] (q:s.umW):
  (∑i,p.GAZ f s i)=∑t∈p.uwh s,(t.m 1:ℝ)^2:=by
 unfold GAZ
 rw[Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro t ht
 have e:=q.ASX (Finset.mem_filter.mp ht).2.symm
 obtain ⟨eq1,eq2⟩:=f.SCB t e
 have c:=BXD f t 1
 rw[eq1,eq2] at c
 rw[<-Finset.mul_sum]
 simp only[Factors.H,Nat.succ_ne_zero,ite_false,add_sub_add_left_eq_sub,
  <-Finset.sum_sub_distrib,mul_zero,add_zero] at c
 exact c.symm
theorem IDR (i:Fin 4):0<=p.GAZ f s i:=
 Finset.sum_nonneg fun _ _=>mul_nonneg (by positivity) (GWO _ _)
theorem M4F (i:Fin 4) (t:g.AAw B) (e:t.key 0=s.key 0):
  (t.m 1:ℝ)*BNy 1 (m.dist t.P (f.θ i))<=p.GAZ f s i:=by
 by_cases z:t.m 1=0
 .rw[z,Nat.cast_zero,zero_mul];exact p.IDR f s i
 obtain ⟨u,hu,eq⟩:=(p.row 1).cover t (Nat.pos_of_ne_zero z)
 have Ckg:MG (u.P+t.P) 2:=(u.CDJ t 1).mp eq
 have us:u.key 0=s.key 0:=((u.CDJ t 0).mpr (Ckg.down (by omega))).trans e
 have sub:u∈p.uwh s:=Finset.mem_filter.mpr ⟨hu,us⟩
 apply le_trans _ (Finset.single_le_sum (f:=fun a:g.AAw B=>
  (a.m 1:ℝ)*BNy 1 (m.dist a.P (f.θ i)))
   (fun a _=>mul_nonneg (by positivity) (GWO _ _)) sub)
 rw[u.DP7 t eq]
 apply mul_le_mul_of_nonneg_left _ (by positivity)
 have a:=m.FEf Ckg _ (f.away u i)
 have b:=m.FEf (show MG (t.P+u.P) 1 from
  (by rw[add_comm];exact Ckg.down (by omega))) _ (f.away t i)
 unfold BNy
 exact sub_le_sub (le_min (min_le_left _ _) a) (le_min (min_le_left _ _) b)
end Curve.Aps
namespace Factors
variable (f:Factors g m) (s:g.AAw B)
theorem SeN [Infinite L] (q:s.umW) (be:Exact g.b 1):f.V<=1:=by
 by_contra! h
 have K:3<=B:=le_trans q.bds.1 s.rc
 have sq (z:L[X]):MG (g.a*z^4+g.b*z^2) 2:=by
  have d:MG (g.h.eval (s.P+z)) 2:=by
   by_cases pn:g.h.eval (s.P+z)=0
   .rw[pn];exact dvd_zero _
   have hi:(1:ℝ)<((g.h.eval (s.P+z)).rootMultiplicity 0:ℝ):=by
    rw[f.val _ pn]
    exact h.trans_le (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _=>le_max_left _ _))
   exact (CCw pn).mpr (Nat.succ_le_of_lt (by exact_mod_cast hi:
    1<(g.h.eval (s.P+z)).rootMultiplicity 0))
  rw[g.FKB,add_assoc] at d
  exact d.flip.mp (s.CeN.down (by have:=q.bds.1;omega))
 have ex (c:L) (w:c≠0):Exact (C c) 0:=by
  refine ⟨by simp[MG],fun h=>?_⟩
  have e:=(CCw (C_ne_zero.mpr w)).mp h
  simp at e
 obtain ⟨c,hc⟩:=Infinite.exists_notMem_finset ({0,1}:Finset L)
 simp only[Finset.mem_insert,Finset.mem_singleton,not_or] at hc
 have z:=ex 1 one_ne_zero
 have v:=ex c hc.1
 have e:=ex (1+c) (by rw[<-CharTwo.sub_eq_add,sub_ne_zero,ne_comm];exact hc.2)
 rw[map_add] at e
 have a:=z.branch v e (B:=B) (by omega) (sq _) (sq _)
 have eq:=(sq (C 1)).flip
 rw[z.crit (B:=B) (by omega),z.crit (B:=B) (by omega)] at eq
 have l:=eq.mp a
 exact be.strict ((BVa _ B).down (by omega))
theorem O87 (q:s.umW) (ac:MG g.a 1) (be:Exact g.b 1) (i:Fin 4)
  (a:0<m.dist s.P (f.θ i)):1<=m.dist s.P (f.θ i):=by
 by_contra! h
 let t:=m.dist s.P (f.θ i)
 let z:=emb L s.P+f.θ i
 have tn:0<t:=a
 have tl:t<1:=h
 have val:m.val z=t:=(max_eq_right ((lt_max_iff.mp a).resolve_left (lt_irrefl _)).le).symm
 have zn:z≠0:=f.away s i
 have r:=f.root i
 have v:emb L s.P+z=f.θ i:=by unfold z;rw[<-add_assoc,CharTwo.add_self_eq_zero,zero_add]
 rw[<-v] at r
 have eq:emb L (g.h.eval s.P)+emb L g.a*z^4+emb L g.b*z^2=0:=by
  simp only[Curve.h,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_C,Polynomial.map_X,Polynomial.map_pow,
   eval_mul,eval_add,eval_C,eval_X,eval_pow] at r
  rw[show (emb L s.P+z)^4=(emb L s.P)^4+z^4 from add_pow_char_pow _ _ 2 2,CharTwo.add_sq] at r
  rw[g.Fow]
  simp only[map_add,map_mul,map_pow]
  linear_combination r
 have s1:=eq_neg_of_add_eq_zero_left eq
 rw[CharTwo.neg_eq] at s1
 have l:m.low z t:=Or.inr val.ge
 have H:m.low (emb L (g.h.eval s.P)+emb L g.a*z^4) (min 3 (1+4*t)):=by
  refine Measure.low.plus ?_ ?_
  .apply (m.CCp (s.CeN.down q.bds.1)).weaken
   norm_num
  apply ((m.CCp ac).mul (l.pow 4)).weaken
  norm_num
 rw[s1] at H
 have bn:emb L g.b≠0:=fun v=>be.ne (Measure.injective (by rwa [map_zero]))
 have h:=H.bound (mul_ne_zero bn (pow_ne_zero _ zn))
 rw[m.prod bn (pow_ne_zero _ zn),m.OJ be.ne,be.order,sq,m.prod zn zn,val] at h
 norm_num at h
 rcases h with lo|hi<;>linarith
end Factors
namespace Curve.Aps
variable (p:Aps g B) (f:Factors g m) (s:g.AAw B)
section
theorem O2m (q:s.umW) (a:s∈p.S 0) (i:Fin 4) (x:ℝ)
  (low:x<=2*min 1 (m.dist s.P (f.θ i))-1\/(x=0/\m.dist s.P (f.θ i)=0)):
  (∑j∈Finset.range B,Azh 1 j*p.root m (f.θ i) j)+5*x<=5*f.F i+p.GAZ f s i:=by
 have K:0<B:=by have:=s.rc;have:=q.bds.1;omega
 have sa:s∈p.D2l:=Finset.mem_biUnion.mpr ⟨0,Finset.mem_range.mpr K,a⟩
 obtain ⟨t,_,BNv,bnd⟩:=p.GXs f 1 i ⟨s,sa⟩
 apply (add_le_add bnd le_rfl).trans
 by_cases z:x<=0
 .linarith [f.IAd t p.hp i,p.IDR f s i]
 obtain lo|⟨zx,_⟩:=low
 .have d:0<m.dist s.P (f.θ i):=by linarith [min_le_right (1:ℝ) (m.dist s.P (f.θ i))]
  have e:0<m.dist t.P (f.θ i):=d.trans_le (BNv s sa)
  have key:s.key 0=t.key 0:=(s.CDJ t 0).mpr (m.Fk6 (θ:=f.θ i) (j:=0) (by simpa using d) (by simpa using e))
  have r:=f.LYW t p.hp i (q.ASX key)
  have h:=min_le_min (le_refl (1:ℝ)) (BNv s sa)
  linarith [p.M4F f s i t key.symm]
 linarith
include f in
theorem M1o [Infinite L] (q:s.umW) (a:s∈p.S 0) (x:Fin 4->ℝ)
  (low:∀i,x i<=2*min 1 (m.dist s.P (f.θ i))-1\/(x i=0/\m.dist s.P (f.θ i)=0))
  (ok:2+(∑t∈p.S 0,(t.m 0:ℝ))*f.V<=5*f.V+∑i,x i):
  10+(∑j∈Finset.range B,Azh 1 j*∑t∈p.S j,(t.m j)^2)<=
  5*(resultant g.f g.h 5 4).rootMultiplicity 0+∑t∈p.uwh s,(t.m 1)^2:=by
 have K:0<B:=by have:=s.rc;have:=q.bds.1;omega
 have h:=p.GX8 f 1 p.HB8
 rw[p.GXr f 1 (by decide),ite_eq_left K,<-Finset.sum_mul] at h
 have r:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>p.O2m f s q a i (x i) (low i))
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,<-Finset.mul_sum,p.M4E f s q] at r
 have t:10+(∑j∈Finset.range B,Azh 1 j*p.E j)<=
   5*((resultant g.f g.h 5 4).rootMultiplicity 0:ℝ)+∑t∈p.uwh s,(t.m 1:ℝ)^2:=by
  rw[f.many]
  unfold Factors.F at r
  linarith
 unfold E at t
 exact_mod_cast t
end
section
include f in
theorem umW [Infinite L] (q:s.umW) (a:s∈p.S 0)
  (K3:(∑t∈p.S 0,t.m 0)<=3\/(MG g.a 1/\Exact g.b 1)):
  10+(∑j∈Finset.range B,Azh 1 j*∑t∈p.S j,(t.m j)^2)<=
  5*(resultant g.f g.h 5 4).rootMultiplicity 0+∑t∈p.uwh s,(t.m 1)^2:=by
 have H:=f.nonneg s 1
 simp only[Factors.O1,Factors.H,q.1,one_ne_zero,ite_false,Nat.cast_one,Nat.cast_ofNat] at H
 rcases K3 with le|⟨ac,bc⟩
 .refine p.M1o f s q a (fun i=>2*min 1 (m.dist s.P (f.θ i))-1) (fun _=>Or.inl le_rfl) ?_
  have h:(∑t∈p.S 0,(t.m 0:ℝ))<=3:=by exact_mod_cast le
  rw[Finset.sum_sub_distrib,<-Finset.mul_sum,Finset.sum_const]
  norm_num
  linarith [mul_le_mul_of_nonneg_right h f.zero]
 refine p.M1o f s q a (fun i=>min 1 (m.dist s.P (f.θ i))) ?_ ?_
 .intro i
  rcases (m.D1D s.P (f.θ i)).eq_or_lt with z|pos
  .exact Or.inr ⟨by rw[<-z];norm_num,z.symm⟩
  rw[min_eq_left (f.O87 s q ac bc i pos)]
  exact Or.inl (by norm_num)
 have h:(∑t∈p.S 0,(t.m 0:ℝ))<=5:=by
  have u:=AAw.EW3 p.hp (p.S 0) (p.row 0).inj
  have v:(∑t∈p.S 0,t.m 0)<=5:=by unfold CWd at u;split_ifs at u<;>omega
  exact_mod_cast v
 linarith [f.SeN s q bc,mul_le_mul_of_nonneg_right h f.zero]
end
end Curve.Aps
namespace Curve
variable (p:Aps g B) (s:g.AAw B)
theorem Aps.uBTU (q:s.umW) (a:s∈p.S 0) (SP:s.P.eval 0=0)
  (fo:AE8 g.f 3) (ho:AE8 g.h 3)
   :
  ((∑t∈p.S 0,t.m 0)<=3\/(MG g.a 1/\Exact g.b 1))\/(Exact g.a 1/\MG g.b 2):=by
 by_cases z:MG g.a 1/\Exact g.b 1
 .exact Or.inl (Or.inr z)
 by_cases zz:Exact g.a 1/\MG g.b 2
 .exact Or.inr zz
 left;left
 have c:g.c.eval 0=0:=by
  simpa [Curve.h,coeff_add,coeff_C_mul_X_pow,coeff_zero_eq_eval_zero] using ho 0 0 (by decide)
 have b:g.b.eval 0=0:=by
  simpa [Curve.h,coeff_add,coeff_C_mul_X_pow,coeff_C,coeff_zero_eq_eval_zero] using ho 0 2 (by decide)
 have Rh:residue g.h=C (g.a.eval 0)*X^4:=by simp[residue,Curve.h,b,c]
 have force (t:g.AAw B) (ht:t∈p.S 0):t.P.eval 0=0:=by
  have low:0<t.m 0:=(p.row 0).pos t ht
  have ev (A:L[X]) (low:(X-C (t.P.eval 0))^t.m 0∣A):A.eval (t.P.eval 0)=0:=by
   obtain ⟨r,rfl⟩:=low
   simp[zero_pow (show t.m 0≠0 by omega)]
  by_contra v
  have ag:g.a.eval 0=0:=by
   have h:=ev _ t.IiC
   rw[Rh,eval_mul,eval_C,eval_pow,eval_X] at h
   exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ v)
  have bc:MG g.b 1:=(BVa _ B).down q.bds.2.1
  have ac:MG g.a 1:=by rw[MG,pow_one,X_dvd_iff,coeff_zero_eq_eval_zero];exact ag
  have be:MG g.b 2:=by
   by_contra e
   exact z ⟨ac,bc,e⟩
  have bd:g.b.derivative.eval 0=0:=by
   obtain ⟨r,h⟩:=be.deriv
   rw[h,eval_mul,eval_pow,eval_X]
   norm_num
  have ae:MG g.a 2:=by
   by_contra e
   exact zz ⟨⟨ac,e⟩,be⟩
  have ad:g.a.derivative.eval 0=0:=by
   obtain ⟨r,h⟩:=ae.deriv
   rw[h,eval_mul,eval_pow,eval_X]
   norm_num
  have w0:g.w.eval 0=0:=by
   simpa [Curve.f,coeff_add,coeff_C_mul_X_pow,coeff_C_mul,coeff_X,coeff_zero_eq_eval_zero] using fo 0 0 (by decide)
  have v0:g.v.eval 0=0:=by
   simpa [Curve.f,coeff_add,coeff_C_mul_X_pow,coeff_C_mul,coeff_X,coeff_C,coeff_zero_eq_eval_zero] using fo 0 2 (by decide)
  have cd:g.c.derivative.eval 0=0:=by
   simpa [Curve.f,coeff_add,coeff_C_mul_X_pow,coeff_C_mul,coeff_X,coeff_C,coeff_zero_eq_eval_zero] using fo 0 1 (by decide)
  have Rf:residue g.f=C (g.u.eval 0)*X^4:=by
   simp[residue,Curve.f,bd,w0,v0,cd,ad]
  have h:=ev _ t.LRg
  rw[Rf,eval_mul,eval_C,eval_pow,eval_X] at h
  have ud:=(mul_eq_zero.mp h).resolve_right (pow_ne_zero _ v)
  rcases p.hp with fp|hp
  .exact fp (by simp[Rf,ud])
  exact hp (by simp[Rh,ag])
 have single:p.S 0={s}:=by
  ext t
  rw[Finset.mem_singleton]
  exact ⟨fun ht=>(p.row 0).inj ht a (by simp[AAw.C2V,force t ht,SP]),fun h=>h.symm ▸ a⟩
 rw[single,Finset.sum_singleton]
 simpa [AAw.m] using q.1.le
end Curve
namespace Factors
variable (f:Factors g m) (s:g.AAw B)
theorem RjF (q:s.umW) (ac:MG g.a 1) (i:Fin 4) (a:0<m.dist s.P (f.θ i)) (b:m.dist s.P (f.θ i)<=1):
  4*m.dist s.P (f.θ i)<=f.F i:=by
 let t:=m.dist s.P (f.θ i)
 let z:=emb L s.P+f.θ i
 have zt:m.low z t:=by
  right;exact max_le ((lt_max_iff.mp a).resolve_left (lt_irrefl _)).le le_rfl
 have tt:t<=1:=b
 have tn:0<=t:=a.le
 have xn:emb L X≠0:=fun v=>X_ne_zero (Measure.injective (by rwa [map_zero]))
 have h:m.low (emb L X*(g.f.map (emb L)).eval (f.θ i)) (1+4*t):=by
  rw[f.Mpv s i z rfl]
  obtain ⟨qr,qb,_⟩:=q.bds
  have H:MG (u2J (g.h.eval s.P)) (max 4 (s.M 2)):=by
   obtain le|ge:=le_total (s.M 2) 4
   .rw[max_eq_left le];exact IFV (s.CeN.down qr) (by omega)
   rw[max_eq_right ge]
   exact Jot (s.CeN.down (s.leR 2))
  have X1:MG (X:L[X]) 1:=by simp[MG]
  apply Measure.low.plus
  .apply Measure.low.plus
   .apply Measure.low.plus
    .apply Measure.low.plus
     .exact ((m.CCp H).mul zt).weaken (by
      have u:(4:ℝ)<=(max 4 (s.M 2):ℕ):=by exact_mod_cast (le_max_left 4 (s.M 2))
      linarith)
     have di:MG (g.D s.P) 2:=(BVa _ B).down q.2
     exact ((m.CCp (X1.mul di)).mul (zt.pow 2)).weaken (by norm_num;linarith)
    have bi:MG g.b 1:=(BVa _ B).down qb
    exact ((m.CCp (IFV bi (by omega))).mul (zt.pow 3)).weaken (by norm_num;linarith)
   have ei:MG (X*g.E s.P) 1:=by simp[MG]
   exact ((m.CCp ei).mul (zt.pow 4)).weaken (by norm_num)
  exact ((m.CCp (Jot ac)).mul (zt.pow 5)).weaken (by norm_num;linarith)
 have lim:=h.bound (mul_ne_zero xn (f.fn i))
 rw[m.prod xn (f.fn i),m.OJ X_ne_zero] at lim
 rw[show rootMultiplicity 0 (X:L[X])=1 by simpa using (rootMultiplicity_X_sub_C_self (x:=(0:L))),Nat.cast_one] at lim
 rw[F]
 linarith [min_le_left (0:ℝ) (m.val (f.θ i))]
end Factors
namespace Curve.Aps
variable (p:Aps g B) (f:Factors g m) (s:g.AAw B)
section
theorem RjH (q:s.umW) (a:s∈p.S 0) (i:Fin 4) (x:ℝ)
  (low:x=min 1 (m.dist s.P (f.θ i))) (ac:MG g.a 1):
  (∑j∈Finset.range B,Azh 1 j*p.root m (f.θ i) j)+5*x<=5*f.F i+p.GAZ f s i:=by
 have K:0<B:=by have:=s.rc;have:=q.bds.1;omega
 have sa:s∈p.D2l:=Finset.mem_biUnion.mpr ⟨0,Finset.mem_range.mpr K,a⟩
 obtain ⟨t,_,BNv,bnd⟩:=p.GXs f 1 i ⟨s,sa⟩
 apply (add_le_add bnd le_rfl).trans
 by_cases z:x<=0
 .linarith [f.IAd t p.hp i,p.IDR f s i]
 have d:0<m.dist s.P (f.θ i):=by linarith [min_le_right (1:ℝ) (m.dist s.P (f.θ i))]
 have e:0<m.dist t.P (f.θ i):=d.trans_le (BNv s sa)
 have key:s.key 0=t.key 0:=(s.CDJ t 0).mpr (m.Fk6 (θ:=f.θ i) (j:=0) (by simpa using d) (by simpa using e))
 have qt:=q.ASX key
 have h:=min_le_min (le_refl (1:ℝ)) (BNv s sa)
 obtain hi|lo:=le_total 1 (m.dist t.P (f.θ i))
 .have r:=f.LYW t p.hp i qt
  rw[min_eq_left hi] at r h
  linarith [p.M4F f s i t key.symm]
 apply le_trans _ (le_add_of_nonneg_right (p.IDR f s i))
 apply (add_le_add (t.Jsh p.hp 1 B _) le_rfl).trans
 have MG:min (B:ℝ) (m.dist t.P (f.θ i))<=1:=(min_le_right _ _).trans lo
 rw[t.AUU (show 1<=B by omega) (by simpa using lo:m.dist t.P (f.θ i)<=((1:ℕ):ℝ)),
  Nat.cast_one,max_eq_left (sub_nonpos.mpr MG)]
 rw[t.Dmz,BNy,Nat.cast_zero,min_eq_left e.le,Nat.cast_one,min_eq_right lo]
 simp[AAw.MO,AAw.m,qt.1]
 linarith [f.RjF t qt ac i e lo,min_le_right (1:ℝ) (m.dist s.P (f.θ i)),BNv s sa]
include f in
theorem RjG [Infinite L] (q:s.umW) (a:s∈p.S 0) (x:Fin 4->ℝ)
  (low:∀i,x i=min 1 (m.dist s.P (f.θ i))) (ac:MG g.a 1)
  (ok:2+(∑t∈p.S 0,(t.m 0:ℝ))*f.V<=5*f.V+∑i,x i):
  10+(∑j∈Finset.range B,Azh 1 j*∑t∈p.S j,(t.m j)^2)<=
  5*(resultant g.f g.h 5 4).rootMultiplicity 0+∑t∈p.uwh s,(t.m 1)^2:=by
 have K:0<B:=by have:=s.rc;have:=q.bds.1;omega
 have h:=p.GX8 f 1 p.HB8
 rw[p.GXr f 1 (by decide),ite_eq_left K,<-Finset.sum_mul] at h
 have r:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>p.RjH f s q a i (x i) (low i) ac)
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,<-Finset.mul_sum,p.M4E f s q] at r
 have t:10+(∑j∈Finset.range B,Azh 1 j*p.E j)<=
   5*((resultant g.f g.h 5 4).rootMultiplicity 0:ℝ)+∑t∈p.uwh s,(t.m 1:ℝ)^2:=by
  rw[f.many]
  unfold Factors.F at r
  linarith
 unfold E at t
 exact_mod_cast t
end
section
include f in
theorem MwF [Infinite L] (q:s.umW) (a:s∈p.S 0)
  (SP:s.P.eval 0=0)
  (fo:AE8 g.f 3) (ho:AE8 g.h 3):
  10+(∑j∈Finset.range B,Azh 1 j*∑t∈p.S j,(t.m j)^2)<=
  5*(resultant g.f g.h 5 4).rootMultiplicity 0+∑t∈p.uwh s,(t.m 1)^2:=by
 have H:=f.nonneg s 1
 simp only[Factors.O1,Factors.H,q.1,one_ne_zero,ite_false,Nat.cast_one,Nat.cast_ofNat] at H
 rcases p.uBTU s q a SP fo ho with alt|⟨ac,_⟩
 .exact p.umW f s q a alt
 refine p.RjG f s q a (fun i=>min 1 (m.dist s.P (f.θ i))) (fun _=>rfl) ac.low ?_
 have h:(∑t∈p.S 0,(t.m 0:ℝ))<=5:=by
  have u:=AAw.EW3 p.hp (p.S 0) (p.row 0).inj
  have v:(∑t∈p.S 0,t.m 0)<=5:=by unfold CWd at u;split_ifs at u<;>omega
  exact_mod_cast v
 have lim:=f.Kw
 rw[ite_eq_right ac.ne,ac.order,Nat.cast_one] at lim
 linarith [mul_le_mul_of_nonneg_right h f.zero]
end
end Curve.Aps
end ProximityPrize.SubmissionBinaryLower.ucD.Jet49
end
end
end UnitBlockDarbouxBrightAll51
section UnitBlockDarbouxDues51
section
namespace ProximityPrize.SubmissionBinaryLower.ucH
open Polynomial
open scoped Classical
set_option maxHeartbeats 750000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open ubi
open FifthJet
namespace uco
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:AEP (FractionRing K[X])}
variable (N:Native (F:=K) d)
open A6Z
variable {h f A B g Γ R:Nd K}
local notation "V("p")" => eval₂RingHom φ p
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
namespace Grove
variable {P Q:K[X]} {i k m r:ℕ}
open ucD.Jet49
local notation (priority := high) "X" => Polynomial.X
variable {v:Curve K} {Kw:ℕ}
structure BJz (v:Curve K) (Kw:ℕ) (h f:Nd K) where
 y:K
 Sk:A9x h f
 root:∀a:K[X],a.derivative=0->∃z,a=z^2
 qf:Azn (v.f-f.comp (C (C y)+X)) (8*Kw+100)
 qh:Azn (v.h-h.comp (C (C y)+X)) (8*Kw+100)
namespace BJz
variable (a:BJz v Kw h f) (s:v.AAw Kw)
def jJ:=C a.y+s.P
theorem ref {y0:K} (p:K[X]) (k:ℕ) (A B:Nd K) (w:ℕ)
  (e:Azn (A-B.comp (C (C y0)+X)) w):
  Azn (A.comp (C p+C (X^k)*X)-AHN (C y0+p) k B) w:=by
 have eq:=e.comp (C p+C (X^k)*X)
 rw[sub_comp,comp_assoc,add_comp,C_comp,X_comp,<-add_assoc,<-map_add] at eq
 exact eq
omit [CharP K 2] in
theorem keep {A:Nd K} (e:Azn (A-AHN P k B) m) (x:Azn A m):
  order P k m B:=by
 rw[order,map_pow]
 exact (dvd_sub_right x).mp e
theorem gauge (j:ℕ) (jp:0<j) (jb:j<=Kw+1):
  Gauge h f (a.jJ s) j (s.M j):=by
 let z:Nd K:=C ((X:K[X])^j)*X
 have sz:Azn z j:=by unfold Azn z;rw[map_pow];exact dvd_mul_right _ _
 have top:s.M j<=Kw:=le_trans (s.leR j) s.rc
 have dh:=ref s.P j v.h h _ a.qh
 have df:=ref s.P j v.f f _ a.qf
 refine ⟨jp,keep (dh.down (by omega)) (s.h_j j z sz),?_⟩
 apply keep _ (s.f_j j z sz)
 apply Azn.down (n:=8*Kw+100) _ (by omega)
 rw[EZg,map_add,GUM,CLo _ _ (C _),C_comp,jJ,derivative_add,derivative_C,zero_add]
 have ok:Azn ((v.h.comp (C s.P+C (X^j)*X)-AHN (C a.y+s.P) j h)*C s.P.derivative)
   (8*Kw+100):=dvd_mul_of_dvd_left dh _
 convert df.add ok using 1
 unfold z
 ring
def Fm6 (j:ℕ) (jp:0<j) (jb:j<=Kw+1):DFS h f where
 P:=a.jJ s
 depth:=j
 height:=s.M j
 W:=(fix a.Sk (a.jJ s) a.root).choose
 good:=a.gauge s j jp jb
 fix:=(fix a.Sk (a.jJ s) a.root).choose_spec
end BJz
end Grove
end uco
end
end ProximityPrize.SubmissionBinaryLower.ucH
section
set_option maxHeartbeats 470000
set_option maxRecDepth 5200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucD.Jet49
open Polynomial ubi ucn
open scoped Classical BigOperators
local notation (priority := high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
set_option linter.unusedSectionVars false
variable {g:Curve L} {m:Measure L} {B:ℕ}
namespace Curve.AAw
variable (s t:g.AAw B)
theorem IDi (q:s.umW) (a:s.m 1=1):
  s.r=4/\b g B=1/\s.M 2=4:=by
 obtain ⟨eq,d⟩:=q
 have eq':s.M 1=min s.r (min (AAw.a g B+4*1) (min (b g B+2*1)
  (min (s.e+3*1+1) (s.d+1+1)))):=ite_eq_right (by decide)
 have eq'':s.M 2=min s.r (min (AAw.a g B+4*2) (min (b g B+2*2)
  (min (s.e+3*2+1) (s.d+2+1)))):=ite_eq_right (by decide)
 have st:s.M 1+s.m 1=s.M 2:=s.step 1
 omega
theorem M6n (q:s.umW) (h:s.key 0=t.key 0)
  (v:0<s.m 1) (w:0<t.m 1):s.key 1=t.key 1:=by
 by_contra z
 have e:Exact (s.P+t.P) 1:=⟨(s.CDJ t 0).mp h,fun x=>z ((s.CDJ t 1).mpr x)⟩
 have:=s.active t (show 0<1 by decide) e v w
 have:=q.1
 omega
theorem Jm5 (a:s.m 1=1) (q:s.umW) (h:s.key 0=t.key 0)
  (j:ℕ) (k:0<j) (pos:0<t.m j):
  j=1/\s.key 1=t.key 1/\t.M 2=4:=by
 have mono {k j:ℕ} (le:k<=j):t.m j<=t.m k:=by
  induction j,le using Nat.le_induction with
  | base=>rfl
  | succ i _ ih=>
   have z:=t.DrG (i+1) (by omega)
   rw[Nat.add_sub_cancel] at z
   exact z.trans ih
 have eq:=s.M6n t q h (by omega) (pos.trans_le (mono k))
 have ⟨r,_,e⟩:=t.IDi (q.ASX h) ((t.DP7 s eq.symm).trans a)
 have v:t.M 2+t.m 2=t.M 3:=t.step 2
 have:=t.leR 3
 by_cases u:j=1
 .exact ⟨u,eq,e⟩
 have:=mono (show 2<=j by omega)
 omega
end Curve.AAw
end ProximityPrize.SubmissionBinaryLower.ucD.Jet49
end
end
namespace ProximityPrize.SubmissionBinaryLower.ucH
open Polynomial
open scoped Classical
set_option maxHeartbeats 750000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open ubi
open FifthJet
namespace uco
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:AEP (FractionRing K[X])}
variable (N:Native (F:=K) d)
open A6Z
variable {h f A B g Γ R:Nd K}
local notation "V("p")" => eval₂RingHom φ p
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
namespace Grove
section
variable {P Q:K[X]} {i k m r:ℕ}
open ucD.Jet49
local notation (priority := high) "X" => Polynomial.X
variable {v:Curve K} {Kw:ℕ}
namespace BJz
variable (a:BJz v Kw h f) (s:v.AAw Kw)
theorem cover {c:K[X]} (q:s.umW) (t:X*c=v.h.eval s.P):
  order (a.jJ s) 2 5 (h+C (X*c)):=by
 let z:Nd K:=C ((X:K[X])^2)*X
 have sz:Azn z 2:=by unfold Azn z;rw[map_pow];exact dvd_mul_right _ _
 have dh:=ref s.P 2 v.h h _ a.qh
 have b1:MG v.b 1:=(BVa _ Kw).down q.bds.2.1
 apply keep (A:=v.h.comp (C s.P+z)+C (X*c))
 .rw[map_add,CLo _ _ (C _),C_comp,add_sub_add_right_eq_sub]
  exact dh.down (by omega)
 have e:=congrArg (fun p:Nd K=>p.comp z) s.HXc
 simp only[comp_assoc,add_comp,mul_comp,pow_comp,C_comp,X_comp] at e
 have drop (A B C:Nd K):A+B+C+A=B+C:=by rw[add_assoc A B C,add_comm _ A,<-add_assoc,CharTwo.add_self_eq_zero,zero_add]
 rw[e,t,drop]
 have a0:MG v.a 0:=by simp[MG]
 have ua:Azn (C v.a*z^4) 5:=(a0.lift.mul (sz.pow 4)).down (by decide)
 have ub:Azn (C v.b*z^2) 5:=(b1.lift.mul (sz.pow 2)).down (by decide)
 exact ua.add ub
omit [CharP K 2] in
theorem ApB {c:K[X]} (sz:(X:K[X])^3∣c):high (K:=K) 3 (φ c):=by
 obtain ⟨q,rfl⟩:=sz
 rw[map_mul]
 exact ((high.ApB (K:=K) 3).mul (high.basic q)).down (by decide)
theorem LWD (q:s.umW) (t:s.m 1=1):
  ∃ c:K[X],X^3∣c/\X*c=v.h.eval s.P:=by
 have cc:=s.CeN
 rw[(s.IDi q t).1] at cc
 obtain ⟨z,e⟩:=cc
 exact ⟨X^3*z,dvd_mul_right _ _,by rw[e];ring⟩
theorem share (t:v.AAw Kw) (j:ℕ) (e:s.key j=t.key j):
  X^(j+1)∣a.jJ s-a.jJ t:=by
 rw[jJ,jJ,add_sub_add_left_eq_sub,CharTwo.sub_eq_add]
 exact (s.CDJ t j).mp e
end BJz
end
section
def BXI (AHA UZ:Bool) (x t:ℕ):ℕ:=
 if AHA then (if UZ then 21 else 0)+6*x+t else (if UZ then 20 else 0)+8*x
def EYh (AHA UZ mode:Bool) (x j y:ℕ):ℕ:=
 MO (BXI AHA UZ x (BvG mode j x)) (BvG mode j x) (ByR j x)
   (BXI AHA UZ (x+y) (BvG mode (j+1) (x+y))) (BvG mode (j+1) (x+y)) (ByR (j+1) (x+y))
def HXf (AHA:Bool) (x t r:ℕ):ℕ:=
 MO 0 0 0 (BXI AHA false x t) t r
theorem Ifd (mode:Bool) (x j y:ℕ) (jy:j<=x):
  let t:=BvG mode j x
  let r:=ByR j x
  let t':=BvG mode (j+1) (x+y)
  let r':=ByR (j+1) (x+y)
  t<=2*x/\r<=x/\y<=2*(r'-r)/\2*(r'-r)<=y+2/\
   3*y<=2*(t'-t)+1/\2*(t'-t)<=3*y+3:=by
 simp only[BvG,EJh,ByR]
 cases mode<;>simp only[ite_true,ite_false,Bool.false_eq_true]<;>split_ifs<;>omega
theorem Oil (mode:Bool) (x j y:ℕ) (jy:j<=x) (yp:0<y):
  BvG mode j x<=BvG mode (j+1) (x+y)/\ByR j x<=ByR (j+1) (x+y):=by
 have:=Ifd mode x j y jy;dsimp only at this
 omega
theorem Om1 (a b t r t' r':ℕ):
  MO a t r (a+b) (t+t') (r+r')<=MO 0 0 0 b t' r':=by
 unfold MO
 apply Finset.sum_le_sum
 intro i _
 apply Finset.sum_le_sum
 intro k _
 unfold tri
 apply Nat.div_le_div_right
 apply Nat.mul_le_mul<;>unfold BEI<;>simp only[mul_add]<;>omega
theorem LIJ (AHA UZ mode:Bool) (x j y:ℕ) (jy:j<=x) (yp:0<y):
  EYh AHA UZ mode x j y<=
   HXf AHA y (BvG mode (j+1) (x+y)-BvG mode j x) (ByR (j+1) (x+y)-ByR j x):=by
 obtain ⟨le,lr⟩:=Oil mode x j y jy yp
 obtain ⟨b,e⟩:=Nat.exists_eq_add_of_le le
 obtain ⟨c,d⟩:=Nat.exists_eq_add_of_le lr
 have AD1:=Ifd mode x j y jy;dsimp only at AD1
 have eh:BXI AHA UZ (x+y) (BvG mode j x+b)=
   BXI AHA UZ x (BvG mode j x)+BXI AHA false y b:=by
  simp only[BXI,Bool.false_eq_true,ite_false];split_ifs<;>omega
 rw[EYh,HXf,e,d,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left,eh]
 apply Om1
end
end Grove
end uco
end
end ProximityPrize.SubmissionBinaryLower.ucH
namespace ProximityPrize.SubmissionBinaryLower.ucH
open Polynomial
open scoped Classical
set_option maxHeartbeats 1850000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open ubi
open FifthJet
namespace uco
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:AEP (FractionRing K[X])}
variable (N:Native (F:=K) d)
open A6Z
variable {h f A B g Γ R:Nd K}
local notation "V("p")" => eval₂RingHom φ p
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
namespace Grove
theorem OnC (x t r:ℕ) (xp:0<x) (x5:x<=5)
  (rl:x<=2*r) (ru:2*r<=x+2) (tl:3*x<=2*t+1) (tu:2*t<=3*x+3):
  149*HXf false x t r+101*HXf true x t r<=19200*x^2:=by
 interval_cases x
 .have u:1<=t:=by omega
  have v:t<=3:=by omega
  have a:1<=r:=by omega
  have b:r<=1:=by omega
  interval_cases r<;>interval_cases t<;>decide+kernel
 .have u:3<=t:=by omega
  have v:t<=4:=by omega
  have a:1<=r:=by omega
  have b:r<=2:=by omega
  interval_cases r<;>interval_cases t<;>decide+kernel
 .have u:4<=t:=by omega
  have v:t<=6:=by omega
  have a:2<=r:=by omega
  have b:r<=2:=by omega
  interval_cases r<;>interval_cases t<;>decide+kernel
 .have u:6<=t:=by omega
  have v:t<=7:=by omega
  have a:2<=r:=by omega
  have b:r<=3:=by omega
  interval_cases r<;>interval_cases t<;>decide+kernel
 .have u:7<=t:=by omega
  have v:t<=9:=by omega
  have a:3<=r:=by omega
  have b:r<=3:=by omega
  interval_cases r<;>interval_cases t<;>decide+kernel
theorem Ody (UZ mode:Bool) (x j y:ℕ) (jy:j<=x) (yp:0<y) (y5:y<=5):
  149*EYh false UZ mode x j y+101*EYh true UZ mode x j y<=19200*y^2:=by
 apply le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ (LIJ _ _ _ _ _ _ jy yp)) (Nat.mul_le_mul_left _ (LIJ _ _ _ _ _ _ jy yp)))
 have:=Ifd mode x j y jy;dsimp only at this
 exact OnC _ _ _ yp y5 this.2.2.1 this.2.2.2.1 this.2.2.2.2.1 this.2.2.2.2.2
end Grove
end uco
end
end ProximityPrize.SubmissionBinaryLower.ucH
end
end UnitBlockDarbouxDues51
section UnitBlockDarbouxCellGarden51
section
namespace ProximityPrize.SubmissionBinaryLower.ucH
open Polynomial
open scoped Classical
set_option maxHeartbeats 750000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open ubi
open FifthJet
namespace uco
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:AEP (FractionRing K[X])}
variable (N:Native (F:=K) d)
open A6Z
variable {h f A B g Γ R:Nd K}
local notation "V("p")" => eval₂RingHom φ p
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
namespace Grove
open ucD.Jet49
local notation (priority := high) "X" => Polynomial.X
variable {v:Curve K} {Kw:ℕ}
section
def DP1 (UZ:Bool) (n:ℕ):Bool:=(UZ && decide (n=4)) || decide (n=3)
def DZn (UZ:Bool) (n j M:ℕ):ℕ:=
 if UZ/\n=3/\j=2/\M=4 then 7 else BvG (DP1 UZ n) j M
def Brh (g:Curve K):Bool:=by classical exact decide (g.a.eval 0=0)
def Erp (small AHA:Bool):ℕ:=if small || AHA then 45 else 46
def EGv (small AHA UZ:Bool) (n j M:ℕ):ℕ:=
 if UZ/\(n=4\/n=2)/\j=1 then (if n=2 then 26 else Erp small AHA)
 else BXI AHA UZ M (DZn UZ n j M)
def Erz (m:ℕ->ℕ) (r Kw:ℕ):ℕ:=
 (Finset.range Kw).sup (fun i=>if m i<r then i+1 else 0)
def uuM (UZ:Bool) (m:ℕ->ℕ) (r Kw:ℕ):ℕ:=
 max (if UZ/\(m 1=4\/m 1=2) then 2 else 1) (Erz m r Kw)
def EYf (UZ:Bool) (m:ℕ->ℕ) (r Kw:ℕ):ℕ:=
 DZn UZ (m 1) (uuM UZ m r Kw) r
namespace CurveBill
variable (s:v.AAw Kw)
theorem Pc2 {i j:ℕ} (a:i<=j):s.M i<=s.M j:=by
 induction j,a using Nat.le_induction with
 | base=>rfl
 | succ k _ ih=>exact ih.trans (s.mono k)
theorem Itr {i j:ℕ} (a:i<=j):s.m j<=s.m i:=by
 induction j,a using Nat.le_induction with
 | base=>rfl
 | succ k _ ih=>exact le_trans (s.DrG (k+1) (by omega)) (by simpa)
theorem AMp (j:ℕ) (u:0<s.m j):j+1<=s.M (j+1):=by
 induction j with
 | zero=>have:=s.step 0;rw[s.zero] at this;omega
 | succ j ih=>
  have h:=ih (u.trans_le (Itr s (Nat.le_succ j)))
  have e:=s.step (j+1)
  omega
omit [CharP K 2] in
theorem LIs:Erz s.M s.r Kw<=Kw:=by
 apply Finset.sup_le
 intro i hi
 rw[Finset.mem_range] at hi
 split_ifs<;>omega
theorem LJz (i:ℕ) (l:Erz s.M s.r Kw<=i):s.M i=s.r:=by
 apply le_antisymm (s.leR _)
 by_contra! Cfp
 by_cases b:i<Kw
 .have e:=(Finset.sup_le_iff.mp l) (b:=i) (Finset.mem_range.mpr b)
  rw[ite_eq_left Cfp] at e
  omega
 have:=Pc2 s (le_of_not_gt b);rw[s.full] at this
 omega
theorem OiA (i:ℕ) (l:i<Erz s.M s.r Kw):0<s.m i:=by
 by_contra! h
 have stop (j:ℕ) (a:i<=j):s.M j=s.M i:=by
  induction j,a using Nat.le_induction with
  | base=>rfl
  | succ k le ih=>
   have:=Itr s le
   rw[<-s.step,ih,show s.m k=0 by omega,add_zero]
 have:=LIs s
 have e:=stop Kw (by omega)
 rw[s.full] at e
 apply (not_le_of_gt l)
 apply Finset.sup_le
 intro j _
 by_cases u:j< i
 .split_ifs<;>omega
 rw[stop j (by omega),<-e,ite_eq_right (lt_irrefl _)]
 omega
theorem done (UZ:Bool):
  let j:=uuM UZ s.M s.r Kw
  0<j/\j<=Kw+1/\s.M j=s.r/\
   (0<s.m (j-1)\/(UZ/\((j=1/\s.M 1=0)\/(j=2/\(s.M 1=4\/s.M 1=2))))\/s.r=0):=by
 have first:=s.leR 1
 have lim:=s.rc
 have b:=LIs s
 let j:=uuM UZ s.M s.r Kw
 have lo:Erz s.M s.r Kw<=j:=le_max_right _ _
 have top:0<j/\j<=Kw+1:=by unfold j uuM;split_ifs<;>omega
 refine ⟨top.1,top.2,LJz s j lo,?_⟩
 by_cases eq:j=Erz s.M s.r Kw
 .exact Or.inl (OiA s (j-1) (by omega))
 have a:=LJz s (j-1) (by omega)
 right
 by_cases z:UZ/\(s.M 1=4\/s.M 1=2)
 .have hj:j=2:=by unfold j uuM at*;rw[ite_eq_left z] at*;omega
  exact Or.inl ⟨z.1,Or.inr ⟨hj,z.2⟩⟩
 have hj:j=1:=by unfold j uuM at*;rw[ite_eq_right z] at*;omega
 rw[hj,show 1-1=0 by decide,s.zero] at a
 exact Or.inr a.symm
end CurveBill
end
section
def DPu (oD:Bool) (n:ℕ) (off:Bool):=
 if oD then
  if n=0 then 1252 else if n<=2 then 1316 else
  if n=5 then 2546 else if n=4/\off then 1859 else 1755
 else 0
def Av8 (oD:Bool) (p:K[X]):Bool:=oD && decide (p.eval 0=0)
structure BXW (K:Type) [Field K] where
 roots:Finset K
 bed:K->Dak K (ℕ×K[X])
def BXW.cost (a:BXW K):=∑k∈a.roots,(a.bed k).cost
def BXW.FV8 (a:BXW K) (h f:Nd K) (d:AEP E) (y:E) (mass rate:ℕ):=
 ∃k∈a.roots,(a.bed k).FpS (R51 h f) y (uiC h f d y) mass rate
def BXW.Gbi (a:Bool->BXW K) (oD:Bool) (b:BJz v Kw h f)
  (d:AEP E) (S:Finset (v.AAw Kw)):=
 ∀s∈S,∀y:E,V(y) f=V(y) h*d.d1 y->high (8*Kw+100) (y-φ (b.jJ s))->
  let UZ:=Av8 oD s.P
  let t:=EYf UZ s.M s.r Kw
  (UZ=true\/0<s.r)->∀AHA,(a AHA).FV8 h f d y (BXI AHA UZ s.r t) t
open ucn ucD
def BJz.inputs (v:Curve K) (oD:Bool) (n:ℕ) (off:Bool):=
 v.a≠0/\v.Prim/\resultant v.f v.h 5 4≠0/\
 (oD=true->v.Core n/\
  (n=3->AE8 (ucD.AqW v.f v.h) 5)/\
  (n=4 ->off=false->v.a.eval 0≠0->∃z:K,AE8 (v.f+C (C z)*v.h) 5))
def BXW.contract (b:BJz v Kw h f) (oD:Bool) (n:ℕ) (off:Bool)
  (d:AEP E) (S:Finset (v.AAw Kw)):=
 ∃a:Bool->BXW K,149*(a false).cost+101*(a true).cost<=
  250*(DPu oD n off+64*(resultant v.f v.h 5 4).rootMultiplicity 0)/\
  BXW.Gbi a oD b d S
end
section
theorem SiZ (mode:Bool) (j r:ℕ) (lo:2<=j) (hi:j<=r):
  3*r<=2*BvG mode j r/\BvG mode j r<=2*r:=by
 simp only[BvG,EJh,ByR]
 cases mode<;>simp only[ite_true,ite_false,Bool.false_eq_true]<;>split_ifs<;>omega
theorem M3H (UZ:Bool) (s:v.AAw Kw) (hp:v.Prim):
  3*s.r<=2*EYf UZ s.M s.r Kw/\EYf UZ s.M s.r Kw<=2*s.r:=by
 let j:=uuM UZ s.M s.r Kw
 have q:=CurveBill.done s UZ
 change 0<j/\j<=Kw+1/\s.M j=s.r/\_ at q
 change 3*s.r<=2*DZn UZ (s.M 1) j s.r/\DZn UZ (s.M 1) j s.r<=2*s.r
 by_cases z:j=1
 .have e:s.M 1=s.r:=by rw[<-z];exact q.2.2.1
  have le:=s.HUl hp
  rw[Curve.AAw.m,s.zero,Nat.sub_zero,e] at le
  rw[z,e]
  generalize s.r=x at*
  interval_cases x<;>cases UZ<;>decide+kernel
 have hi:j<=s.r:=by
  rcases q.2.2.2 with pos|⟨_,u⟩|zero
  .have l:=CurveBill.AMp s (j-1) pos
   rw[Nat.sub_add_cancel q.1] at l
   exact l.trans (s.leR _)
  .have h:=s.leR 1
   omega
  have le:j<=1:=by
   have l:Erz s.M s.r Kw<=1:=by
    apply Finset.sup_le
    intro i _
    rw[ite_eq_right (by rw[zero];omega:¬s.M i<s.r)]
    omega
   unfold j uuM
   have h:=s.leR 1
   split_ifs<;>omega
  omega
 unfold DZn
 split_ifs
 .omega
 exact SiZ _ _ _ (by omega) hi
end
section
open ucn ucD
variable {oD off:Bool} {n:ℕ}
theorem GS0 (u:BJz.inputs v oD n off) (s:v.AAw Kw)
  (ht:Av8 oD s.P=true) (eq:s.M 1=3):s.umW:=by
 simp only[Av8,Bool.and_eq_true,decide_eq_true_eq] at ht
 obtain ⟨core,co,_⟩:=u.2.2.2 ht.1
 have en:=core.first s ht.2
 rw[Curve.AAw.m,s.zero,Nat.sub_zero,eq] at en
 have o:=co en.symm
 have h:v.h.coeff 1=0:=by simp[Curve.h,coeff_add,coeff_C_mul_X_pow,coeff_C]
 have z:MG v.v 2:=by
  rw[MG,X_pow_dvd_iff]
  intro i hi
  have e:=o (i+1) 2 (by omega)
  rw[AqW,coeff_add,coeff_C_mul,coeff_X_mul,h,add_zero,coeff_X_mul] at e
  simpa [Curve.f,coeff_add,coeff_C_mul_X_pow,coeff_C_mul,coeff_X,coeff_C] using e
 have b1:MG v.b 1:=(BVa _ Kw).down (show 1<=Curve.AAw.b v Kw by have:=s.cb 1;omega)
 have x:MG s.P 1:=by rw[MG,pow_one,X_dvd_iff,coeff_zero_eq_eval_zero];exact ht.2
 have bi:MG (v.b*s.P).derivative 2:=by
  obtain ⟨p,hp⟩:=b1.mul x
  rw[hp,show 1+1=2 by decide,sq,derivative_mul,derivative_mul,derivative_X,one_mul,mul_one,
   CharTwo.add_self_eq_zero,zero_mul,zero_add]
  rw[MG,sq];exact dvd_mul_right _ _
 have K:=s.leR 1
 have:=s.rc
 exact ⟨eq,(z.add bi).toOrd (by omega)⟩
theorem DPB (u:BJz.inputs v oD n off) (s:v.AAw Kw)
  (ht:Av8 oD s.P=true):s.M 1=n:=by
 simp only[Av8,Bool.and_eq_true,decide_eq_true_eq] at ht
 simpa [Curve.AAw.m] using (u.2.2.2 ht.1).1.first s ht.2
end
section
open ucn ucD
variable {oD off:Bool} {n:ℕ}
section
structure BXG (v:Curve K) (Kw:ℕ) (oD:Bool) (n:ℕ) (off:Bool) where
 p:v.Aps Kw
 u:BJz.inputs v oD n off
 added:ℕ->Finset (v.AAw Kw)
 zero:∀j s,s∈added j->s.m j=0/\Av8 oD s.P=true/\((j=0/\n=0)\/(j=1/\(n=4\/n=2)))
 inj:∀j,Set.InjOn (fun s:v.AAw Kw=>s.key j) ↑(added j)
namespace BXG
variable (w:BXG v Kw oD n off)
def all (j:ℕ):=w.p.S j ∪ w.added j
def cover (S:Finset (v.AAw Kw)):=∀s∈S,∀j,s.m j=0->Av8 oD s.P=true->
 ((j=0/\n=0)\/(j=1/\(n=4\/n=2))) ->∃t∈w.added j,t.key j=s.key j
def keys:=(w.all 0).image (fun s=>s.P.eval 0)
def part (y:K) (j:ℕ):=(w.all j).filter (fun s=>s.P.eval 0=y)
theorem AYr (j:ℕ):Disjoint (w.p.S j) (w.added j):=by
 apply Finset.disjoint_left.mpr
 intro s hs ht
 exact ((w.p.row j).pos s hs).ne' (w.zero j s ht).1
theorem unique (j:ℕ):Set.InjOn (fun s:v.AAw Kw=>s.key j) ↑(w.all j):=by
 intro s hs t ht k
 change s.key j=t.key j at k
 have eq:=s.DP7 t k
 rcases Finset.mem_union.mp hs with hs|hs<;>rcases Finset.mem_union.mp ht with ht|ht
 .exact (w.p.row j).inj hs ht k
 .have:=(w.p.row j).pos s hs;have:=(w.zero j t ht).1;omega
 .have:=(w.p.row j).pos t ht;have:=(w.zero j s hs).1;omega
 exact w.inj j hs ht k
theorem once {j:ℕ} (s:v.AAw Kw) (hs:s∈w.all (j+1)):0<s.m j:=by
 rcases Finset.mem_union.mp hs with pos|z
 .exact ((w.p.row _).pos s pos).trans_le (CurveBill.Itr s (Nat.le_succ j))
 obtain ⟨_,u,k⟩:=w.zero _ s z
 have e:=DPB w.u s u
 rw[show j=0 by omega,Curve.AAw.m,s.zero,e]
 omega
theorem before {j:ℕ} (s:v.AAw Kw) (hs:s∈w.all (j+1)):
  ∃t∈w.all j,t.key j=s.key j:=by
 obtain ⟨t,ht,u⟩:=(w.p.row j).cover s (w.once s hs)
 exact ⟨t,Finset.mem_union_left _ ht,u⟩
theorem FFa {s t:v.AAw Kw} {j:ℕ} (u:s.key j=t.key j):
  s.P.eval 0=t.P.eval 0:=by
 have e:s.key 0=t.key 0:=(s.CDJ t 0).mpr (((s.CDJ t j).mp u).down (by omega))
 simpa only [Curve.AAw.C2V,List.cons.injEq,and_true] using e
theorem included {j:ℕ} (s:v.AAw Kw) (hs:s∈w.all j):s.P.eval 0∈w.keys:=by
 induction j generalizing s with
 | zero=>exact Finset.mem_image_of_mem _ hs
 | succ j ih=>
  obtain ⟨t,ht,u⟩:=w.before s hs
  rw[<-FFa u];exact ih t ht
theorem Ii9 (p:v.Aps Kw) (u:BJz.inputs v oD n off) (S:Finset (v.AAw Kw)):
  ∃w:BXG v Kw oD n off,w.p=p/\w.cover S:=by
 let R (j:ℕ):=S.filter fun s=>s.m j=0/\Av8 oD s.P=true/\((j=0/\n=0)\/(j=1/\(n=4\/n=2)))
 have pick (j:ℕ):∃added⊆R j,Set.InjOn (fun s:v.AAw Kw=>s.key j) ↑added/\
   ∀s∈R j,∃t∈added,t.key j=s.key j:=by
  let W:=(R j).image (fun s=>s.key j)
  have ok (x:↥W):∃t∈R j,t.key j=x.val:=Finset.mem_image.mp x.property
  choose b hb e using ok
  refine ⟨W.attach.image b,?_,?_,?_⟩
  .intro s hs
   obtain ⟨x,_,rfl⟩:=Finset.mem_image.mp hs
   exact hb x
  .intro s hs t ht he
   obtain ⟨x,_,rfl⟩:=Finset.mem_image.mp hs
   obtain ⟨y,_,rfl⟩:=Finset.mem_image.mp ht
   exact congrArg b (Subtype.ext ((e x).symm.trans (he.trans (e y))))
  intro s hs
  let x:↥W:=⟨s.key j,Finset.mem_image_of_mem _ hs⟩
  exact ⟨b x,Finset.mem_image_of_mem _ (Finset.mem_attach _ x),e x⟩
 choose added sub inj cov using pick
 refine ⟨⟨p,u,added,fun j s h=>(Finset.mem_filter.mp (sub j h)).2,inj⟩,rfl,?_⟩
 exact fun s hs j eq ht hj=>cov j s (Finset.mem_filter.mpr ⟨hs,eq,ht,hj⟩)
end BXG
end
namespace BXG
variable (w:BXG v Kw oD n off)
section
theorem Ot0 (S:Finset (v.AAw Kw)) (cov:w.cover S)
  (s:v.AAw Kw) (hs:s∈S) (u:Av8 oD s.P=true\/0<s.r):
  let UZ:=Av8 oD s.P
  ∃j≤Kw,uuM UZ s.M s.r Kw=j+1/\∃t∈w.all j,t.key j=s.key j:=by
 let UZ:=Av8 oD s.P
 let k:=uuM UZ s.M s.r Kw
 obtain ⟨pk,kb,_,h⟩:=CurveBill.done s UZ
 change 0<k at pk
 change k<=Kw+1 at kb
 refine ⟨k-1,by omega,Nat.sub_add_cancel pk |>.symm,?_⟩
 by_cases z:0<s.m (k-1)
 .obtain ⟨t,ht,u⟩:=(w.p.row (k-1)).cover s z
  exact ⟨t,Finset.mem_union_left _ ht,u⟩
 have flag:UZ=true/\((k=1/\s.M 1=0)\/(k=2/\(s.M 1=4\/s.M 1=2))):=by
  rcases h with l|l|l
  .exact (z l).elim
  .exact l
  have hu:UZ=true:=u.resolve_right (by omega)
  have m0:s.M 1=0:=by have:=s.leR 1;omega
  have one:Erz s.M s.r Kw<=1:=by
   apply Finset.sup_le
   intro i _
   rw[ite_eq_right (by rw[l];omega:¬s.M i<s.r)]
   omega
  have eq:k=1:=by unfold k uuM;rw[m0,ite_eq_right (by omega),max_eq_left one]
  exact ⟨hu,Or.inl ⟨eq,m0⟩⟩
 have:=DPB w.u s flag.1
 obtain ⟨t,ht,u⟩:=cov s hs (k-1) (by omega) flag.1 (by omega)
 exact ⟨t,Finset.mem_union_right _ ht,u⟩
theorem EXK {j:ℕ} (s:v.AAw Kw) (hs:s∈w.all j):j<=Kw:=by
 cases j with
 | zero=>omega
 | succ j=>
  have h:=CurveBill.AMp s j (w.once s hs)
  exact (h.trans (s.leR _)).trans s.rc
theorem FFZ {s t:v.AAw Kw} {j:ℕ} (u:s.key j=t.key j):
  Av8 oD s.P=Av8 oD t.P:=by rw[Av8,Av8,FFa u]
theorem FlQ {s t:v.AAw Kw} {j:ℕ} (u:s.key j=t.key j):
  s.M 1=t.M 1:=s.oY t 1 (((s.CDJ t j).mp u).down (by omega))
theorem OZB (AHA:Bool) (s:v.AAw Kw):
  let UZ:=Av8 oD s.P
  let j:=uuM UZ s.M s.r Kw
  EGv (Brh v) AHA UZ (s.M 1) j s.r=BXI AHA UZ s.r (DZn UZ (s.M 1) j s.r):=by
 dsimp only[EGv]
 split
 .next h=>
   have hh:=h.2.2
   rw[uuM,ite_eq_left ⟨h.1,h.2.1⟩] at hh
   omega
 rfl
end
section
def mode (y:K):=decide (∃s∈w.all 0,s.P.eval 0=y/\DP1 (Av8 oD s.P) (s.M 1)=true)
theorem LXj {j:ℕ} (s:v.AAw Kw) (hs:s∈w.all j):w.mode (s.P.eval 0)=DP1 (Av8 oD s.P) (s.M 1):=by
 obtain ⟨t,ht,eq⟩:=Finset.mem_image.mp (w.included s hs)
 have key (u:v.AAw Kw) (v0:u.P.eval 0=s.P.eval 0):u.key 0=s.key 0:=by
  simp[Curve.AAw.C2V,v0]
 have oY (u:v.AAw Kw) (v0:u.P.eval 0=s.P.eval 0):
   DP1 (Av8 oD u.P) (u.M 1)=DP1 (Av8 oD s.P) (s.M 1):=by
  rw[FFZ (key u v0),FlQ (key u v0)]
 apply Bool.eq_iff_iff.mpr
 rw[mode,decide_eq_true_iff]
 constructor
 .rintro ⟨u,_,e,a⟩
  rwa [oY u e] at a
 exact fun h=>⟨t,ht,eq,(oY t eq).trans h⟩
def narrow (oD:Bool) (x:K) (s:v.AAw Kw):=
 s.P.eval 0=x/\Av8 oD s.P=true/\s.umW/\s.m 1=1
theorem On5 (s t:v.AAw Kw) (x:K) (u:narrow oD x s) (b:narrow oD x t):
  s.key 1=t.key 1:=by
 obtain ⟨es,_,qs,ms⟩:=u
 obtain ⟨et,_,_,mt⟩:=b
 exact s.M6n t qs (by simp[Curve.AAw.C2V,es,et]) (by omega) (by omega)
def DZV (oD:Bool) (v:Curve K) (Kw:ℕ) (x:K):=
 if u:∃s:v.AAw Kw,narrow oD x s then
  (BJz.LWD _ u.choose_spec.2.2.1 u.choose_spec.2.2.2).choose
 else 0
theorem GVR (x:K):
  (X^3∣DZV oD v Kw x)/\(DZV oD v Kw x=0/\(¬ ∃s:v.AAw Kw,narrow oD x s) \/
   ∃s:v.AAw Kw,narrow oD x s/\X*DZV oD v Kw x=v.h.eval s.P):=by
 unfold DZV
 split
 .next u=>
   have t:=(BJz.LWD _ u.choose_spec.2.2.1 u.choose_spec.2.2.2).choose_spec
   exact ⟨t.1,Or.inr ⟨_,u.choose_spec,t.2⟩⟩
 exact ⟨dvd_zero _,Or.inl ⟨rfl,by assumption⟩⟩
end
section
def Efy (oD:Bool) (j:ℕ) (s:v.AAw Kw):=
 Av8 oD s.P=true/\s.M 1=3/\j+1=2/\s.M (j+1)=4
theorem IcJ {j:ℕ} (s:v.AAw Kw) (u:BJz.inputs v oD n off) (h:Efy oD j s):
  narrow oD (s.P.eval 0) s:=by
 obtain ⟨UZ,eq,k,p⟩:=h
 have e:s.M 1+s.m 1=s.M 2:=s.step 1
 rw[k] at p
 exact ⟨rfl,UZ,GS0 u s UZ eq,by omega⟩
theorem LRm (s:v.AAw Kw) {j:ℕ} (hs:s∈w.all j) (jp:0<j)
  (t:v.AAw Kw) (u:narrow oD (s.P.eval 0) t):
  Efy oD j s/\t.key 1=s.key 1:=by
 obtain ⟨e,ft,q,m⟩:=u
 have key:t.key 0=s.key 0:=by simp[Curve.AAw.C2V,e]
 have SP:Av8 oD s.P=true:=(FFZ key).symm.trans ft
 have eq:s.M 1=3:=(FlQ key).symm.trans q.1
 have pos:0<s.m j:=by
  rcases Finset.mem_union.mp hs with a|a
  .exact (w.p.row j).pos s a
  have:=(w.zero j s a).2.2
  have:=DPB w.u s SP
  omega
 obtain ⟨rfl,z,f⟩:=t.Jm5 s m q key j jp pos
 exact ⟨⟨SP,eq,rfl,f⟩,z⟩
theorem LGy {j:ℕ} (s:v.AAw Kw) (hs:s∈w.all (j+1)):
  ¬Efy oD j s:=by
 intro h
 have m:=(IcJ s w.u h).2.2.2
 obtain ⟨ht,k,z,eq⟩:=h
 have q:=s.IDi (GS0 w.u s ht k) m
 have u:=w.once s hs
 have UZ:=DPB w.u s ht
 have pos:0<s.m (j+1):=by
  rcases Finset.mem_union.mp hs with b|b
  .exact (w.p.row _).pos s b
  have:=(w.zero _ s b).2.2;omega
 have:=s.step (j+1)
 have:=s.leR (j+1+1)
 omega
theorem OOk {j:ℕ} (s:v.AAw Kw) (hs:s∈w.all (j+1))
  (nz:DZV oD v Kw (s.P.eval 0)≠0):
  BvG (DP1 (Av8 oD s.P) (s.M 1)) (j+1) (s.M (j+1))<=3+ByR (j+1) (s.M (j+1)):=by
 obtain ⟨_,⟨z,_⟩|⟨t,u,_⟩⟩:=GVR (oD:=oD) (Kw:=Kw) (v:=v) (s.P.eval 0)
 .exact (nz z).elim
 obtain ⟨⟨ht,k,m,_⟩,_⟩:=w.LRm s hs (Nat.succ_pos _) t u
 rw[show j=0 by omega,show 0+1=1 by decide,k,ht]
 decide
end
section
variable (a:BJz v Kw h f)
def KY (a:BJz v Kw h f) (oD AHA:Bool) (j:ℕ) (s:v.AAw Kw):=
 if hj:j<=Kw then
  let x:=Av8 oD s.P
  let H:=s.M 1
  let M:=s.M (j+1)
  (((a.Fm6 s (j+1) (by omega) (by omega)).CR4 (DP1 x H)
   (EGv (Brh v) AHA x H (j+1) M)).CeL
   (DZV oD v Kw (s.P.eval 0)) (DZn x H (j+1) M))
 else empty K
theorem EqL {j:ℕ} (AHA:Bool) (s:v.AAw Kw) (hj:j<=Kw):
  let x:=Av8 oD s.P
  let H:=s.M 1
  let M:=s.M (j+1)
  KY a oD AHA j s=
  (((a.Fm6 s (j+1) (by omega) (by omega)).CR4 (DP1 x H)
   (EGv (Brh v) AHA x H (j+1) M)).CeL
   (DZV oD v Kw (s.P.eval 0)) (DZn x H (j+1) M)):=by
 rw[KY,dite_eq_left hj]
theorem RTX (p q:B5N K) (h:p.link q) (c:K[X]) (sz:X^3∣c)
  (le:c≠0->p.t<=3+p.r) (d:ℕ):(p.CeL c p.t).link (q.CeL c d):=by
 by_cases z:c=0
 .subst c
  rw[p.LJn _ rfl]
  refine ⟨h.step,h.share,?_,h.dw,?_,h.sw⟩
  .simpa only [B5N.CeL,map_zero,zero_pow (by decide:2≠0),zero_mul,add_zero] using h.dg
  simpa only [B5N.CeL,map_zero,zero_pow (by decide:2≠0),zero_mul,add_zero] using h.sg
 exact p.LJm q sz h (le z) d
theorem Oii (AHA:Bool) (s:v.AAw Kw):
  (empty K).link (KY a oD AHA 0 s):=by
 rw[EqL _ _ _ (Nat.zero_le Kw)]
 apply B5N.OlI _ (GVR _).1
 apply DFS.root
 rfl
theorem On7 (AHA:Bool) {j:ℕ} (s t:v.AAw Kw) (hs:s∈w.all (j+1))
  (key:t.key j=s.key j):
  (KY a oD AHA j t).link (KY a oD AHA (j+1) s):=by
 have hj:=w.EXK s hs
 have d:t.M (j+1)=s.M (j+1):=t.oY s _ ((t.CDJ s j).mp key)
 have e:DZn (Av8 oD s.P) (s.M 1) (j+1) (s.M (j+1))=
   BvG (DP1 (Av8 oD s.P) (s.M 1)) (j+1) (s.M (j+1)):=ite_eq_right (w.LGy s hs)
 rw[EqL _ _ _ (by omega:j<=Kw),EqL _ _ _ hj,FFa key,FFZ key,FlQ key,d,e,<-d]
 refine RTX _ _ ?_ _ (GVR _).1 ?_ _
 .exact DFS.attach _ _ a.Sk _ _ _ rfl (a.share s t _ key.symm)
 intro z
 have r:=w.OOk s hs z
 rw[<-d] at r
 exact r
end
section
variable (a:BJz v Kw h f)
def entries (y:K):=
 (Finset.range (Kw+1)).biUnion fun j=>(w.part y j).image (Prod.mk j)
theorem HTC (y:K) (j:ℕ) (s:v.AAw Kw):
  (j,s)∈w.entries y↔s∈w.all j/\s.P.eval 0=y:=by
 constructor
 .intro h
  obtain ⟨i,_,e⟩:=Finset.mem_biUnion.mp h
  obtain ⟨t,ht,eq⟩:=Finset.mem_image.mp e
  obtain ⟨rfl,rfl⟩:=Prod.mk.inj eq
  exact Finset.mem_filter.mp ht
 intro h
 exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_range.mpr (Nat.lt_succ.mpr (w.EXK _ h.1)),
  Finset.mem_image.mpr ⟨s,Finset.mem_filter.mpr h,rfl⟩⟩
def prev (AHA:Bool) (j:ℕ) (s:v.AAw Kw):=
 match j with
 | 0=>empty K
 | i+1=>if hs:s∈w.all (i+1) then KY a oD AHA i (w.before s hs).choose else empty K
def bed (AHA:Bool) (y:K):Dak K (ℕ×v.AAw Kw) where
 rows:=w.entries y
 prev:=fun i=>w.prev a AHA i.1 i.2
 node:=fun i=>KY a oD AHA i.1 i.2
 link:=by
  rintro ⟨j,s⟩ h
  obtain ⟨hs,_⟩:=(w.HTC y j s).mp h
  cases j with
  | zero=>exact Oii a AHA s
  | succ i=>
   dsimp only
   rw[prev,dite_eq_left hs]
   exact w.On7 a AHA s _ hs (w.before s hs).choose_spec.2
 before:=by
  rintro ⟨j,s⟩ h
  obtain ⟨hs,he⟩:=(w.HTC y j s).mp h
  cases j with
  | zero=>exact Or.inl rfl
  | succ i=>
   let t:=(w.before s hs).choose
   obtain ⟨ht,k⟩:=(w.before s hs).choose_spec
   right
   exact ⟨(i,t),(w.HTC _ _ _).mpr ⟨ht,(FFa k).trans he⟩,by simp[prev,hs,t]⟩
 H:=EXX (w.mode y) h (DZV oD v Kw y)
 sq:=by
  obtain ⟨z,e⟩:=OpH (w.mode y) h
  refine ⟨z+C (DZV oD v Kw y),?_⟩
  rw[EXX,e,CharTwo.add_sq]
end
end BXG
end
end Grove
end uco
end
end ProximityPrize.SubmissionBinaryLower.ucH
end
end UnitBlockDarbouxCellGarden51
section UnitBlockDarbouxReflectPay51
section
namespace ProximityPrize.SubmissionBinaryLower.ucH
open Polynomial
open scoped Classical
set_option maxHeartbeats 750000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open ubi
open FifthJet
namespace uco
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:AEP (FractionRing K[X])}
variable (N:Native (F:=K) d)
open A6Z
variable {h f A B g Γ R:Nd K}
local notation "V("p")" => eval₂RingHom φ p
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
namespace Grove
open ucD.Jet49
local notation (priority := high) "X" => Polynomial.X
variable {v:Curve K} {Kw:ℕ}
open ucn ucD
variable {oD off:Bool} {n:ℕ}
namespace Dak
variable {I J:Type} (p:Dak K I) (f:I->J) (inj:Function.Injective f)
def replace (f:I->J) (q:I->B5N K) (j:J):=
 if h:∃i,f i=j then q h.choose else empty K
include inj in
theorem Flc (q:I->B5N K) (i:I):replace f q (f i)=q i:=by
 have e:∃a,f a=f i:=⟨i,rfl⟩
 rw[replace,dite_eq_left e,inj e.choose_spec]
def relabel (inj:Function.Injective f):Dak K J where
 rows:=p.rows.image f
 prev:=replace f p.prev
 node:=replace f p.node
 link:=by
  intro x h
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp h
  rw[Flc f inj,Flc f inj]
  exact p.link i hi
 before:=by
  intro x h
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp h
  rw[Flc f inj]
  rcases p.before i hi with a|⟨j,hj,b⟩
  .exact Or.inl a
  exact Or.inr ⟨f j,Finset.mem_image_of_mem _ hj,(Flc f inj _ _).trans b⟩
 H:=p.H
 sq:=p.sq
theorem OY5:(p.relabel f inj).cost=p.cost:=by
 simp only[cost,relabel]
 rw[Finset.sum_image inj.injOn]
 simp only[Flc f inj]
theorem OfS {R:Nd K} {y z:E} {m t:ℕ} (a:p.FpS R y z m t):
  (p.relabel f inj).FpS R y z m t:=by
 obtain ⟨i,hi,a⟩:=a
 refine ⟨f i,Finset.mem_image_of_mem _ hi,?_⟩
 simpa only [relabel,Flc f inj] using a
end Dak
namespace BXG
section
variable (w:BXG v Kw oD n off)
variable (a:BJz v Kw h f)
variable (y:FractionRing K[X])
include N in
theorem Oo6 {j:ℕ} (AHA:Bool) (s:v.AAw Kw) (hs:s∈w.all j)
  (dy:V(y) f=V(y) h*d.d1 y) (hy:high (j+1) (y-φ (a.jJ s))) (AY9:Efy oD j s):
  (KY a oD AHA j s).UZ h f (EXX (w.mode (s.P.eval 0)) h
   (DZV oD v Kw (s.P.eval 0))) d y:=by
 obtain ⟨sz,⟨_,no⟩|⟨t,nt,ht⟩⟩:=GVR (oD:=oD) (Kw:=Kw) (v:=v) (s.P.eval 0)
 .exact (no ⟨s,IcJ s w.u AY9⟩).elim
 have q:=(IcJ s w.u AY9)
 obtain ⟨hts,eq,jq,_⟩:=AY9
 obtain rfl:j=1:=by omega
 have s4:s.M (1+1)=4:=(s.IDi q.2.2.1 q.2.2.2).2.2
 have key:=On5 s t _ q nt
 have good:=Imh _ _ 2 5 _ (a.share s t _ key) (a.cover t nt.2.2.1 ht)
 have BN9:=high.DzW good hy
 rw[map_add,show V(y) (C (X*DZV oD v Kw (s.P.eval 0)))=
  φ (X*DZV oD v Kw (s.P.eval 0)) from eval₂_C φ y,map_mul] at BN9
 rw[EqL _ _ _ (w.EXK s hs),w.LXj s hs,hts,eq,s4]
 refine DFS.Otf N (a.Fm6 s (1+1) (by decide) (Nat.succ_le_succ (w.EXK _ hs))) y
  a.Sk (EGv (Brh v) AHA true 3 (1+1) 4) dy hy (BJz.ApB sz) ?_ BN9
 change 3=ByR (1+1) (s.M (1+1))
 rw[s4];decide
include N in
theorem Or3 {j:ℕ} (AHA:Bool) (s:v.AAw Kw) (hs:s∈w.all j)
  (dy:V(y) f=V(y) h*d.d1 y) (hy:high (j+1) (y-φ (a.jJ s))):
  (KY a oD AHA j s).UZ h f (EXX (w.mode (s.P.eval 0)) h
   (DZV oD v Kw (s.P.eval 0))) d y:=by
 by_cases AY9:Efy oD j s
 .exact w.Oo6 N a y AHA s hs dy hy AY9
 have e:DZn (Av8 oD s.P) (s.M 1) (j+1) (s.M (j+1))=
   BvG (DP1 (Av8 oD s.P) (s.M 1)) (j+1) (s.M (j+1)):=ite_eq_right AY9
 rw[EqL _ _ _ (w.EXK s hs),w.LXj s hs,e]
 obtain ⟨sz,⟨z,_⟩|⟨t,nt,_⟩⟩:=GVR (oD:=oD) (Kw:=Kw) (v:=v) (s.P.eval 0)
 .let u:=a.Fm6 s (j+1) (by omega) (Nat.succ_le_succ (w.EXK _ hs))
  let mode:=DP1 (Av8 oD s.P) (s.M 1)
  let KX:=EGv (Brh v) AHA (Av8 oD s.P) (s.M 1) (j+1) (s.M (j+1))
  rw[z,EXX,map_zero,zero_pow (by decide:2≠0),add_zero]
  change ((u.CR4 mode KX).CeL 0 (u.CR4 mode KX).t).UZ h f (DbB mode h) d y
  rw[(u.CR4 mode KX).LJn _ rfl]
  exact DFS.UZ N u y a.Sk mode KX dy hy
 have jz:j=0:=by
  by_contra! h
  exact AY9 (w.LRm s hs (Nat.pos_of_ne_zero h) t nt).1
 obtain ⟨key,ft,q,_⟩:=nt
 have eq:t.key 0=s.key 0:=by simp[Curve.AAw.C2V,key]
 have first:s.M 1=3:=(FlQ eq).symm.trans q.1
 have UZ:Av8 oD s.P=true:=(FFZ eq).symm.trans ft
 refine DFS.Ofd N (a.Fm6 s (j+1) (by omega) (Nat.succ_le_succ (w.EXK _ hs))) y
  a.Sk (DP1 (Av8 oD s.P) (s.M 1)) (EGv (Brh v) AHA (Av8 oD s.P) (s.M 1) (j+1) (s.M (j+1)))
  dy hy (BJz.ApB sz) ?_
 change BvG (DP1 (Av8 oD s.P) (s.M 1)) (j+1) (s.M (j+1))<=3+ByR (j+1) (s.M (j+1))
 rw[jz,show 0+1=1 by decide,first,UZ];decide
end
section
variable (w:BXG v Kw oD n off)
variable (a:BJz v Kw h f)
def tag (u:ℕ×v.AAw Kw):=(u.1,u.2.P)
theorem LYi:Function.Injective (tag (v:=v) (Kw:=Kw)):=by
 rintro ⟨i,s⟩ ⟨j,t⟩ h
 obtain ⟨rfl,e⟩:=Prod.mk.inj h
 dsimp only at e
 cases s;cases t;dsimp only at e;congr
def EOU (AHA:Bool):BXW K where
 roots:=w.keys
 bed:=fun y=>(w.bed a AHA y).relabel tag LYi
theorem Wu {y:E} {p q:K[X]} {i:ℕ} (u:high i (y-φ p)) (e:X^i∣q-p):
  high i (y-φ q):=by
 have v:high i (φ q-φ p):=by
  obtain ⟨r,f⟩:=e
  rw[<-map_sub,f,map_mul]
  exact ((high.ApB (K:=K) i).mul (high.basic r)).down (by omega)
 simpa only [sub_sub_sub_cancel_right] using u.sub v
theorem OtD (AHA:Bool) (s t:v.AAw Kw) (j:ℕ) (u:j<=Kw)
  (key:t.key j=s.key j)
  (last:uuM (Av8 oD s.P) s.M s.r Kw=j+1):
  let k:=KY a oD AHA j t
  let x:=Av8 oD s.P
  let r:=EYf x s.M s.r Kw
  k.mass=BXI AHA x s.r r/\k.t=r:=by
 let x:=Av8 oD s.P
 have eq:t.M (j+1)=s.r:=(t.oY s _ ((t.CDJ s j).mp key)).trans
  (by rw[<-last];exact (CurveBill.done s x).2.2.1)
 have KX:=OZB (oD:=oD) AHA s
 dsimp only[EYf] at*
 rw[last] at KX
 rw[EqL _ _ _ u,FFZ key,FlQ key,eq,KX,last]
 exact ⟨rfl,rfl⟩
include N in
theorem Gbi (S:Finset (v.AAw Kw)) (cov:w.cover S):BXW.Gbi (w.EOU a) oD a d S:=by
 intro s hs y dy hy UZ t u AHA
 obtain ⟨j,hj,e,Q,hQ,key⟩:=w.Ot0 S cov s hs u
 let x:=Q.P.eval 0
 have l:=Wu (hy.down (show j+1<=8*Kw+100 by omega)) (a.share Q s j key)
 have good:=w.Or3 N a y AHA Q hQ dy l
 obtain ⟨eq1,eq2⟩:=OtD (oD:=oD) a AHA s Q j hj key e
 refine ⟨x,w.included Q hQ,?_⟩
 refine (w.bed a AHA x).OfS tag LYi ?_
 exact ⟨(j,Q),(w.HTC _ _ _).mpr ⟨hQ,rfl⟩,eq1,eq2,good⟩
end
section
variable (w:BXG v Kw oD n off) (a:BJz v Kw h f)
def D6E (small AHA UZ:Bool) (H j x z:ℕ):ℕ:=
 MO (if j=0 then 0 else EGv small AHA UZ H j x)
   (if j=0 then 0 else DZn UZ H j x)
   (if j=0 then 0 else ByR j x)
   (EGv small AHA UZ H (j+1) z) (DZn UZ H (j+1) z) (ByR (j+1) z)
def cost (oD AHA:Bool) (j:ℕ) (s:v.AAw Kw):=
 D6E (Brh v) AHA (Av8 oD s.P) (s.M 1) j (s.M j) (s.M (j+1))
def mix (oD:Bool) (j:ℕ) (s:v.AAw Kw):=
 149*cost oD false j s+101*cost oD true j s
theorem standard (AHA:Bool) (j:ℕ) (s:v.AAw Kw) (hs:s∈w.all j):
  (w.prev a AHA j s).charge (KY a oD AHA j s)=cost oD AHA j s:=by
 have b:=w.EXK _ hs
 rw[EqL _ _ _ b]
 cases j with
 | zero=>rfl
 | succ j=>
  have h:=(w.before s hs).choose_spec
  let t:=(w.before s hs).choose
  have e:t.M (j+1)=s.M (j+1):=t.oY s _ ((t.CDJ s j).mp h.2)
  rw[prev,dite_eq_left hs,EqL _ _ _ (by omega:j<=Kw),
   FFZ h.2,FlQ h.2,e]
  simp only[B5N.charge,B5N.CeL,DFS.CR4,BJz.Fm6,cost,D6E,Nat.succ_ne_zero,ite_false]
  rw[e]
theorem Orm (AHA:Bool) (x:K):
  (w.bed a AHA x).cost=∑j∈Finset.range (Kw+1),∑s∈w.part x j,cost oD AHA j s:=by
 have pair:Set.PairwiseDisjoint (↑(Finset.range (Kw+1)):Set ℕ)
   (fun j=>(w.part x j).image (Prod.mk j)):=by
  intro i _ j _ ij
  apply Finset.disjoint_left.mpr
  intro k s t
  obtain ⟨_,_,rfl⟩:=Finset.mem_image.mp s
  obtain ⟨_,_,e⟩:=Finset.mem_image.mp t
  exact ij (Prod.mk.inj e).1.symm
 simp only[Dak.cost,bed,entries]
 rw[Finset.sum_biUnion pair]
 apply Finset.sum_congr rfl
 intro j _
 rw[Finset.sum_image (fun _ _ _ _ e=>(Prod.mk.inj e).2)]
 exact Finset.sum_congr rfl fun s hs=>w.standard a AHA j s (Finset.mem_filter.mp hs).1
theorem Ooh (AHA:Bool):
  (w.EOU a AHA).cost=∑j∈Finset.range (Kw+1),∑s∈w.all j,cost oD AHA j s:=by
 simp only[BXW.cost,EOU,Dak.OY5,Orm]
 rw[Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro j _
 simp only[part,Finset.sum_filter]
 rw[Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro s hs
 rw[Finset.sum_ite_eq,ite_eq_left (w.included s hs)]
theorem Oh7:
  149*(w.EOU a false).cost+101*(w.EOU a true).cost=
   ∑j∈Finset.range (Kw+1),∑s∈w.all j,mix oD j s:=by
 simp only[Ooh,mix,Finset.sum_add_distrib,Finset.mul_sum]
end
section
variable (w:BXG v Kw oD n off) (a:BJz v Kw h f)
theorem Lqa (AHA:Bool) (j:ℕ) (s:v.AAw Kw) (hs:s∈w.all (j+1))
  (no4:¬ (Av8 oD s.P=true/\(s.M 1=4\/s.M 1=2)/\j=0))
  (K2:¬Efy oD (j+1) s):
  cost oD AHA (j+1) s=EYh AHA (Av8 oD s.P)
   (DP1 (Av8 oD s.P) (s.M 1)) (s.M (j+1)) (j+1) (s.m (j+1)):=by
 have v:¬ (Av8 oD s.P=true/\(s.M 1=4\/s.M 1=2)/\j+1=1):=by
  rintro ⟨x,y,z⟩;exact no4 ⟨x,y,by omega⟩
 have lo:=w.LGy s hs
 unfold cost D6E EYh EGv DZn
 unfold Efy at lo K2
 simp only[Nat.succ_ne_zero,ite_false,v,lo,K2,show j+1+1≠1 by omega,
  and_false,ite_false]
 rw[s.step (j+1)]
theorem BmN (j:ℕ) (s:v.AAw Kw) (hs:s∈w.all (j+1))
  (no4:¬ (Av8 oD s.P=true/\(s.M 1=4\/s.M 1=2)/\j=0))
  (K2:¬Efy oD (j+1) s):
  mix oD (j+1) s<=19200*(s.m (j+1))^2:=by
 rw[mix,w.Lqa false j s hs no4 K2,w.Lqa true j s hs no4 K2]
 have pos:0<s.m (j+1):=by
  rcases Finset.mem_union.mp hs with x|x
  .exact (w.p.row _).pos s x
  obtain ⟨_,u,k⟩:=w.zero _ s x
  have e:=DPB w.u s u
  exact (no4 ⟨u,by omega,by omega⟩).elim
 exact Ody _ _ _ _ _ (CurveBill.AMp s j (w.once s hs)) pos (s.M6r w.p.hp _)
theorem second (s:v.AAw Kw) (hs:s∈w.all 1)
  (ht:Av8 oD s.P=true) (eq:s.M 1=3):
  mix oD 1 s<=16000*(s.m 1)^2:=by
 have lp:0<s.m 1:=by
  rcases Finset.mem_union.mp hs with x|x
  .exact (w.p.row _).pos s x
  have:=w.zero _ s x
  have:=DPB w.u s ht;omega
 have hi:=(GS0 w.u s ht eq).bds.2.2
 have st:=s.step 1
 unfold mix cost
 rw[ht,eq,<-st,eq]
 rcases (show s.m 1=1\/s.m 1=2 by omega) with u|u<;>rw[u]<;>(generalize Brh v=b<;>cases b<;>decide+kernel)
end
section
variable (w:BXG v Kw oD n off) (a:BJz v Kw h f)
open ucD.Jet49.Curve.Aps
def budget (j:ℕ) (s:v.AAw Kw):=3200*(Azh 1 j*(s.m j)^2)
def BBs (j:ℕ):=(w.all j).filter (fun s=>Av8 oD s.P=true)
theorem Onz (small:Bool) (x:ℕ) (le:x<=5):
  149*D6E small false false x 0 0 x+101*D6E small true false x 0 0 x<=16000*x^2:=by
 cases small<;>interval_cases x<;>decide+kernel
theorem Onq (small:Bool) (x:ℕ) (le:x<=5) (k:x≠3) (v:x≠4) (v2:x≠2) (off:Bool):
  149*D6E small false true x 0 0 x+101*D6E small true true x 0 0 x<=
   16000*x^2+250*DPu true x off:=by
 cases small<;>interval_cases x<;>cases off<;>first|contradiction|decide+kernel
include w in
theorem AWy (s:v.AAw Kw) (AUr:Av8 oD s.P=false):
  mix oD 0 s<=budget 0 s:=by
 have h:=s.HUl w.p.hp
 rw[Curve.AAw.m,s.zero,Nat.sub_zero] at h
 simp only[mix,cost,budget,AUr,s.zero,Curve.AAw.m,Nat.sub_zero]
 rw[show 0+1=1 by decide]
 have z:=Onz (Brh v) (s.M 1) h
 rw[show Azh 1 0=5 from rfl]
 omega
theorem BN9 {j:ℕ} (s:v.AAw Kw) (hs:s∈w.all (j+1))
  (ok:Av8 oD s.P=false\/j≠0\/(n≠3/\n≠4/\n≠2)):
  mix oD (j+1) s<=budget (j+1) s:=by
 have v:¬ (Av8 oD s.P=true/\(s.M 1=4\/s.M 1=2)/\j=0):=by
  rintro ⟨ft,eq,rfl⟩
  have e:=DPB w.u s ft
  rcases ok with a|a|a<;>first|contradiction|omega|simp_all
 have h:¬Efy oD (j+1) s:=by
  rintro ⟨ft,eq,k,_⟩
  have e:=DPB w.u s ft
  rcases ok with a|a|a<;>first|omega|simp_all
 rw[budget,show Azh 1 (j+1)=6 by unfold Azh;split_ifs<;>omega]
 have:=w.BmN j s hs v h
 omega
theorem LKp (j:ℕ):
  (∑s∈w.all j,mix oD j s)+(∑s∈w.BBs j,budget j s)<=
  (∑s∈w.all j,budget j s)+(∑s∈w.BBs j,mix oD j s):=by
 simp only[BBs,Finset.sum_filter,<-Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro s hs
 cases e:Av8 oD s.P
 .simp only[Bool.false_eq_true,ite_false,add_zero]
  cases j with
  | zero=>exact w.AWy s e
  | succ i=>exact w.BN9 s hs (Or.inl e)
 simp only[ite_true,add_comm];exact le_rfl
theorem Ot9 (j:ℕ):
  (∑s∈w.all (j+2),mix oD (j+2) s)<=∑s∈w.all (j+2),budget (j+2) s:=by
 exact Finset.sum_le_sum (fun s hs=>w.BN9 s hs (Or.inr (Or.inl (by omega))))
end
section
variable (w:BXG v Kw oD n off) (a:BJz v Kw h f)
open ucD.Jet49.Curve.Aps
def Ccc (j:ℕ):=∑s∈w.BBs j,mix oD j s
def EGa (j:ℕ):=∑s∈w.BBs j,budget j s
def D2s:=3200*(∑j∈Finset.range Kw,Azh 1 j*∑s∈w.p.S j,(s.m j)^2)
theorem LJ5:w.all (Kw+1)=∅:=by
 apply Finset.not_nonempty_iff_eq_empty.mp
 rintro ⟨s,hs⟩
 have:=w.EXK _ hs;omega
theorem atEnd:w.p.S Kw=∅:=by
 apply Finset.not_nonempty_iff_eq_empty.mp
 rintro ⟨s,hs⟩
 have h:=CurveBill.AMp s Kw ((w.p.row Kw).pos s hs)
 have:=s.leR (Kw+1)
 have:=s.rc;omega
theorem LIH (j:ℕ):
  (∑s∈w.all j,budget j s)=3200*(Azh 1 j*∑s∈w.p.S j,(s.m j)^2):=by
 rw[all,Finset.sum_union (w.AYr j),Finset.sum_eq_zero (s:=w.added j)
  (fun s h=>by simp[budget,(w.zero _ s h).1]),add_zero]
 simp only[budget,Finset.mul_sum]
theorem Onh:
  (∑j∈Finset.range (Kw+1+1),∑s∈w.all j,budget j s)=w.D2s:=by
 rw[Finset.sum_range_succ,w.LJ5,Finset.sum_empty,add_zero]
 rw[Finset.sum_range_succ,w.LIH Kw,w.atEnd,Finset.sum_empty,mul_zero,mul_zero,add_zero]
 simp only[w.LIH,D2s,Finset.mul_sum]
theorem OtX:
  (∑j∈Finset.range (Kw+1+1),∑s∈w.all j,mix oD j s)=
   149*(w.EOU a false).cost+101*(w.EOU a true).cost:=by
 rw[Finset.sum_range_succ,w.LJ5,Finset.sum_empty,add_zero,w.Oh7 a]
theorem compare:
  149*(w.EOU a false).cost+101*(w.EOU a true).cost+w.EGa 0+w.EGa 1<=
    w.D2s+w.Ccc 0+w.Ccc 1:=by
 rw[<-w.OtX a,<-w.Onh,Finset.sum_range_succ',Finset.sum_range_succ',
  Finset.sum_range_succ',Finset.sum_range_succ']
 have h:=Finset.sum_le_sum (s:=Finset.range Kw) fun j _=>w.Ot9 j
 have b:=w.LKp 0
 have c:=w.LKp 1
 unfold EGa Ccc
 simp only[Nat.add_assoc,Nat.reduceAdd]
 omega
end
section
variable (w:BXG v Kw oD n off) (a:BJz v Kw h f)
open ucD.Jet49.Curve.Aps
theorem Oij (s:v.AAw Kw) (hs:s∈w.BBs 0):w.BBs 0={s}:=by
 ext t;rw[Finset.mem_singleton]
 constructor
 .intro ht
  obtain ⟨ta,tk⟩:=Finset.mem_filter.mp ht
  obtain ⟨sa,sk⟩:=Finset.mem_filter.mp hs
  apply w.unique 0 ta sa
  simp only[Av8,Bool.and_eq_true,decide_eq_true_eq] at tk sk
  simp[Curve.AAw.C2V,tk.2,sk.2]
 exact fun h=>h.symm ▸ hs
theorem Pc5 (e:w.BBs 0=∅):
  w.Ccc 0=0/\w.Ccc 1=0:=by
 have b:w.BBs 1=∅:=by
  apply Finset.not_nonempty_iff_eq_empty.mp
  rintro ⟨s,hs⟩
  obtain ⟨u,h⟩:=Finset.mem_filter.mp hs
  obtain ⟨t,ht,key⟩:=w.before s u
  have r:t∈w.BBs 0:=Finset.mem_filter.mpr ⟨ht,(FFZ key).trans h⟩
  simp[e] at r
 simp[Ccc,e,b]
theorem GSR (s:v.AAw Kw) (hs:s∈w.BBs 0):
  oD=true/\s.P.eval 0=0/\s.M 1=n/\n<=5:=by
 have v:=(Finset.mem_filter.mp hs).2
 have eq:=DPB w.u s v
 simp only[Av8,Bool.and_eq_true,decide_eq_true_eq] at v
 exact ⟨v.1,v.2,eq,(w.u.2.2.2 v.1).1.top⟩
theorem lit (s:v.AAw Kw) (hs:s∈w.BBs 0):
  w.Ccc 0=149*D6E (Brh v) false true n 0 0 n+101*D6E (Brh v) true true n 0 0 n/\
  w.EGa 0=16000*n^2:=by
 have v:=(Finset.mem_filter.mp hs).2
 have eq:=DPB w.u s v
 simp only[Ccc,EGa,w.Oij s hs,Finset.sum_singleton,mix,cost,budget,
  v,show 0+1=1 by decide,eq,s.zero,show Azh 1 0=5 from rfl,Curve.AAw.m,Nat.sub_zero]
 constructor<;>first|trivial|ring
def balanced:=
 w.D2s+w.Ccc 0+w.Ccc 1<=
  250*(DPu oD n off+64*(resultant v.f v.h 5 4).rootMultiplicity 0)+w.EGa 0+w.EGa 1
theorem plain
  (b:w.D2s<=16000*(resultant v.f v.h 5 4).rootMultiplicity 0)
  (s:v.AAw Kw) (hs:s∈w.BBs 0) (n3:n≠3) (n4:n≠4) (n2:n≠2):w.balanced:=by
 obtain ⟨ft,_,_,le⟩:=w.GSR s hs
 obtain ⟨fst0,fst1⟩:=w.lit s hs
 have hc:=Onq (Brh v) n le n3 n4 n2 off
 have sec:w.Ccc 1<=w.EGa 1:=by
  exact Finset.sum_le_sum (fun t ht=>w.BN9 (j:=0) t (Finset.mem_filter.mp ht).1
   (Or.inr (Or.inr ⟨n3,n4,n2⟩)))
 unfold balanced
 subst oD
 omega
end
end BXG
end Grove
end uco
end
end ProximityPrize.SubmissionBinaryLower.ucH
end
section
namespace ProximityPrize.SubmissionBinaryLower.ucH
open Polynomial
open scoped Classical
section
set_option maxHeartbeats 640000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open ubi
open FifthJet
namespace uco
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:AEP (FractionRing K[X])}
variable (N:Native (F:=K) d)
open A6Z
variable {h f A B g Γ R:Nd K}
local notation "V("p")" => eval₂RingHom φ p
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
namespace ug1
open ucD Grove
local notation (priority := high) "X" => Polynomial.X
local notation "ξ" => (φ (X:K[X]))
local notation "ρ" => rev K
open ufD
variable {q:AkP} {w H b z δ:ℕ} {r m:K[X]} {h' f':Nd K}
variable (a:Span q w H b z δ) (v:View w (H+δ) h f h' f')
def FpG (P:BXW K) (h f:Nd K) (d:AEP E) (y:E) (S T:ℕ):=
  P.FV8 h f d y S T\/(S=0/\high 0 y)
omit [CharP K 2] in
theorem BKK {y:E} (hy:high 0 y) (p l r:Nd K):high 0 (V(y) p+V(y) l*V(y) r):=by
  have u:=high.ev hy p
  have v:=high.ev hy l
  have z:=high.ev hy r
  have a:=high.mul v z
  exact high.add u a
omit [FiniteDimensional K M] in
include N in
theorem OgW (F:Box K M) (u:M) (h f:Nd K) {y:E} (hy:high 0 y) (T:ℕ):
  G3U F h f d u y 0 T:=by
  have r (j:Fin 3):high 0 (row F u y (V(y) (R51 h f)) j):=by
   unfold row
   have e:=BKK hy (F j 0 u) (F j 1 u) (R51 h f)
   exact e
  have z:high 0 (uiC h f d y):=by
   unfold uiC
   have e:=(((hy.ev h).pow 3).mul (hy.E1o N)).add (hy.ev (S51 h f))
   exact e
  intro i
  simp only[Nat.zero_sub,mul_zero]
  have a1:=high.mul (r 1) (high.pow z 4)
  have a2:=high.mul (r 2) (high.pow z 8)
  have b1:=high.add (r 0) a1
  have b2:=high.add b1 a2
  fin_cases i
  .exact b2
  .exact r 1
include N a in
theorem Ojv [IsAlgClosed K] (P:BXW K) (h f:Nd K) (r m:K[X]):
  Bc2 K P.cost (fun u=>∀(y:E) (S T:ℕ),FpG P h f d y S T->
   G3U (upper q w H z δ r m h f) h f d u y S T):=by
  have b:=Bc2.all P.roots (fun i _=>(P.bed i).B1G
    (upper q w H z δ r m h f) (a.pure _ _ _ _) (R51 h f))
  refine b.map ?_
  intro u hu y S T hp
  rcases hp with ⟨i,hi,c⟩|⟨rfl,hy⟩
  .exact hu i hi y (uiC h f d y) S T c
  .exact OgW N _ _ _ _ hy _
end ug1
end uco
end
end
section
set_option maxHeartbeats 320000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open ubi
open FifthJet
namespace uco
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:AEP (FractionRing K[X])}
variable (N:Native (F:=K) d)
open A6Z
local notation (priority := high) "X" => Polynomial.X
local notation "V("y")" => eval₂RingHom φ y
namespace ug1
open ufD
open Grove
open Module
variable {L:Type} [Field L] [Algebra K L] [CharP L 2]
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "ψ" => algebraMap L[X] (FractionRing L[X])
local notation "EL" => FractionRing L[X]
local notation "σ" => BU8 K L
variable {dL:AEP (FractionRing L[X])} (NL:Native (F:=L) dL)
variable {I J:Type}
variable [IsAlgClosed L] [IsGalois K L]
variable {q:AkP} {w H b z δ:ℕ} {r m B:K[X]} {h f:Nd K} {h' f':Nd L} {y:FractionRing K[X]}
variable (a:Span q w H b z δ) (v:View w (H+δ) (h.map (mapRingHom (algebraMap K L))) (f.map (mapRingHom (algebraMap K L))) h' f')
def G2H (P:CRJ L I J) (R:BXW L) (h f:Nd K) (h' f':Nd L)
   (r B t:K[X]) (dL:AEP EL) (y:E) (w D z S T:ℕ):=
  ∃ c A F C G:ℕ,B.natDegree+c=D/\
   t∣B/\P.GVL h f (r*t) dL y A F/\FpG R h' f' dL (BO8 w (σ y)) C G/\
   S+2*z+4<=A+C+38*c/\F+G<=T
def G2I (net:ℕ) (P:CRJ L I J) (R:BXW L) (h f:Nd K) (h' f':Nd L)
   (r B t:K[X]) (dL:AEP EL) (y:E) (w D z S T:ℕ):=
  ∃ c A F C G:ℕ,B.natDegree+c=D/\
   t∣B/\P.GVL h f (r*t) dL y A F/\FpG R h' f' dL (BO8 w (σ y)) C G/\
   S+2*z+4<=A+C+38*c/\F+G<=T/\
   S+2*z+4+32*net<=A+C+70*c
def Ini (P:CRJ L I J) (R:BXW L) (h f:Nd K) (h' f':Nd L)
   (r m:K[X]) (dL:AEP EL) (q:AkP) (w H z δ:ℕ) (u:q.space L):=
  (∀i∈P.rows,P.IeI q (μ r) (μ m) (h.map μ) (f.map μ) dL i u)/\
   (∀(x:EL) (S T:ℕ),FpG R h' f' dL x S T->
    G3U (upper q w H z δ (μ r) (μ m) h' f') h' f' dL u x S T)
include NL a v in
theorem M4L (P:CRJ L I J) (R:BXW L) (r m:K[X]):
  Bc2 L (P.cost+R.cost) (Ini P R h f h' f' r m dL q w H z δ):=
  (P.B1G q (μ r) (μ m) (h.map μ) (f.map μ) v.pl dL).add
   (Ojv NL a R h' f' (μ r) (μ m))
include N NL a v in
theorem PdH (P:CRJ L I J) (R:BXW L) {k S T MG:ℕ} (kp:0<k)
  {t:K[X]} (tn:t≠0) (tz:t.natDegree=z)
  (tt:B4x d h f r m B y q.D q.ws q.R q.W) (ec:t^4∣tt.e) (gc:t^12∣tt.g)
  (md:m.natDegree<=w) (rn:r≠0) (bn:B≠0) (rd:r.natDegree=b)
  (dy:u7E h f y dL) (st:4*T<=S)
  (red:B.natDegree+MG<=q.D)
  (p₀:2*q.L+12*q.D<2*S+136*z+64*MG)
  (AlY:2*q.L+12*q.D<2*(k+(S-4*T))+4*(q.W+3*q.D)+136*z)
  (ok:G2H P R h f h' f' r B t dL y w q.D z S T)
  (U:Submodule L (q.space L)) (pad:∀a∈U,q.u3f (μ t) a) (all:∀u∈U,Ini P R h f h' f' r m dL q w H z δ u):
  let F:=q.family h f r m
  let z:=uiC h f d y
  let V:=q.EXm (K:=K) U
  (∀a:V,F.out y z a.val=0)/\RA k (fun a:V=>F.four y a.val):=by
  obtain ⟨c,Age,Ws,BSS,ARw,bd,tb,⟨B',MO,sc⟩,up,lower,Kw⟩:=ok
  obtain ⟨AmG,n₀,AF5,APg,AUl⟩:=B'.realize MO 0
  obtain ⟨BXT,LG,c₁,AHl,Bk9⟩:=B'.realize MO 4
  refine LJu N NL a v kp tb tn tz tt ec gc md rn bn rd bd dy n₀ LG AF5 c₁
    (S:=BSS) (T:=ARw) ?_ ?_ U pad ?_ (fun u hu=>(all u hu).2 _ _ _ up)
  .norm_num[EIC,D2p];omega
  .norm_num[EIC,D2p];omega
  intro u hu
  have e (x:L) (hx:x∈B'.ON):=P.M68 NL q (μ r) (μ m) (h.map μ) (f.map μ)
    x u (all _ hu).1 (σ y) _ _ (sc x hx)
  refine ⟨AUl _ ?_,Bk9 _ ?_⟩
  .intro x hx;simpa only [AZl.scale,zero_mul,Nat.sub_zero] using (e x hx).1
  .exact fun x hx=>(e x hx).2
include N NL a v in
theorem DcE (P:CRJ L I J) (R:BXW L) {k S T MG:ℕ} (kp:0<k)
  {t:K[X]} (tn:t≠0) (tz:t.natDegree=z)
  (tt:B4x d h f r m B y q.D q.ws q.R q.W) (ec:t^4∣tt.e) (gc:t^12∣tt.g)
  (md:m.natDegree<=w) (rn:r≠0) (bn:B≠0) (rd:r.natDegree=b)
  (dy:u7E h f y dL) (st:4*T<=S)
  (p₀:2*q.L+12*q.D<2*S+136*z+64*MG)
  (AlY:2*q.L+12*q.D<2*(k+(S-4*T))+4*(q.W+3*q.D)+136*z)
  (ok:G2I MG P R h f h' f' r B t dL y w q.D z S T)
  (U:Submodule L (q.space L)) (pad:∀a∈U,q.u3f (μ t) a) (all:∀u∈U,Ini P R h f h' f' r m dL q w H z δ u):
  let F:=q.family h f r m
  let z:=uiC h f d y
  let V:=q.EXm (K:=K) U
  (∀a:V,F.out y z a.val=0)/\RA k (fun a:V=>F.four y a.val):=by
  obtain ⟨c,Age,Ws,BSS,ARw,bd,tb,⟨B',MO,sc⟩,up,lower,Kw,Eqc⟩:=ok
  obtain ⟨AmG,n₀,AF5,APg,AUl⟩:=B'.realize MO 0
  obtain ⟨BXT,LG,c₁,AHl,Bk9⟩:=B'.realize MO 4
  refine LJu N NL a v kp tb tn tz tt ec gc md rn bn rd bd dy n₀ LG AF5 c₁
    (S:=BSS) (T:=ARw) ?_ ?_ U pad ?_ (fun u hu=>(all u hu).2 _ _ _ up)
  .norm_num[EIC,D2p];omega
  .norm_num[EIC,D2p];omega
  intro u hu
  have e (x:L) (hx:x∈B'.ON):=P.M68 NL q (μ r) (μ m) (h.map μ) (f.map μ)
    x u (all _ hu).1 (σ y) _ _ (sc x hx)
  refine ⟨AUl _ ?_,Bk9 _ ?_⟩
  .intro x hx;simpa only [AZl.scale,zero_mul,Nat.sub_zero] using (e x hx).1
  .exact fun x hx=>(e x hx).2
end ug1
end uco
end
end
end ProximityPrize.SubmissionBinaryLower.ucH
end
end UnitBlockDarbouxReflectPay51
section UnitBlockDarbouxSceneLoad51
section
set_option maxHeartbeats 470000
set_option maxRecDepth 5200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucD.Jet49
open Polynomial ubi ucn
open scoped Classical BigOperators
local notation (priority := high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
set_option linter.unusedSectionVars false
variable {g:Curve L} {m:Measure L} {B:ℕ}
namespace Curve
theorem SLy {u q:L[X]} {i:ℕ} (h:MG q i):
  (u*q).coeff i=u.eval 0*q.coeff i:=by
  obtain ⟨r,rfl⟩:=h
  rw[mul_left_comm u]
  have d (p:L[X]):(X^i*p).coeff i=p.eval 0:=by
   simpa only [zero_add,coeff_zero_eq_eval_zero] using coeff_X_pow_mul p i 0
  rw[d,d,eval_mul]
theorem JrY {P:Nd L} (h:AE8 P 4) (q:L[X])
  (i j:ℕ) (l:i+j=4):
  ((C q*P).coeff j).coeff i=q.eval 0*(P.coeff j).coeff i:=by
  rw[coeff_C_mul]
  exact SLy ((EGw h j).down (by omega))
theorem Sd1 {P:Nd L} (h:AE8 P 4)
  (hy:∀j,j%2=1->P.coeff j=0):
  AE8 (ABp P) 4:=by
  intro i j ij
  rw[ATa,coeff_derivative]
  by_cases e:i+1+j<4
  .rw[h _ _ e,zero_mul]
  by_cases v:j%2=1
  .rw[hy j v,coeff_zero,zero_mul]
  have c:(i+1)%2=0:=by omega
  rw[<-Nat.cast_succ,CharTwo.natCast_eq_mod,c,Nat.cast_zero,mul_zero]
theorem JsI (a:g.Core 4) {δ U V:L[X]} (dn:δ.eval 0 ≠0) (un:U.eval 0=0)
  (eq:C δ*g.f+C V*g.h=C U*ABp g.h+X*(C δ*ABp g.h)):
  ∃z:L,AE8 (g.f+C (C z)*g.h) 5:=by
  refine ⟨V.eval 0/δ.eval 0,?_⟩
  have o:=Sd1 a.ph (by
   intro j h
   have w:j≠4:=by omega
   have v:j≠2:=by omega
   have s:j≠0:=by omega
   simp[Curve.h,coeff_C,s,v,w])
  intro i j ij
  rw[coeff_add,coeff_add,coeff_C_mul,coeff_C_mul]
  by_cases r:i+j<4
  .rw[a.pf i j r,a.ph i j r,mul_zero,zero_add]
  have l:i+j=4:=by omega
  have ep:=congrArg (fun P:Nd L=>(P.coeff j).coeff i) eq
  simp only[coeff_add,JrY a.pf _ _ _ l,JrY a.ph _ _ _ l,
    JrY o _ _ _ l,un,zero_mul,zero_add] at ep
  have kill:((X*(C δ*ABp g.h)).coeff j).coeff i=0:=by
   cases j with
   | zero=>simp
   | succ j=>
    rw[coeff_X_mul,coeff_C_mul]
    apply X_pow_dvd_iff.mp (dvd_mul_of_dvd_right (EGw o j) δ)
    omega
  rw[kill] at ep
  apply mul_left_cancel₀ dn
  rw[mul_zero,mul_add,<-mul_assoc,mul_div_cancel₀ _ dn]
  exact ep
theorem ReG (g:Curve L):g.f.derivative=ABp g.h:=by
  apply AddMonoidAlgebra.ext;apply Finsupp.ext
  intro k
  rw[coeff_derivative,ATa,<-Nat.cast_succ,CharTwo.natCast_eq_mod]
  by_cases e:k<=4
  .interval_cases k<;>norm_num[Curve.f,Curve.h,coeff_add,coeff_C_mul_X_pow,coeff_C,
    coeff_C_mul,coeff_X,CharTwo.two_eq_zero]<;>ring_nf
  have x:k≠4:=by omega
  have y:k≠2:=by omega
  have z:k≠0:=by omega
  have t:k.succ≠5:=by omega
  have u:k.succ≠4:=by omega
  have v:k.succ≠3:=by omega
  have w:k.succ≠2:=by omega
  have p:k.succ≠1:=by omega
  simp[Curve.f,Curve.h,coeff_add,coeff_C_mul_X_pow,coeff_C,coeff_C_mul,coeff_X,
   x,y,z,t,u,v,w,p]
theorem ST2 (a:g.Core 4) (ha:g.a.eval 0 ≠0) {δ U V:L[X]} (un:U.eval 0=0)
  (Qw:δ.eval 0=0->V.eval 0 ≠0)
  (eq:C δ*g.f+C V*g.h=C U*ABp g.h+X*(C δ*ABp g.h)):
  ∃z:L,AE8 (g.f+C (C z)*g.h) 5:=by
  refine JsI a ?_ un eq
  intro q
  have ep:=congrArg (fun P:Nd L=>(P.coeff 4).eval 0) eq
  simp only[coeff_add,coeff_C_mul,coeff_X_mul,eval_add,eval_mul,q,un,zero_mul,zero_add] at ep
  have h:g.h.coeff 4=g.a:=by simp[Curve.h]
  rw[h] at ep
  exact mul_ne_zero (Qw q) ha ep
end Curve
namespace Factors
variable (f:Factors g m) (s:g.AAw B)
theorem M2f [Infinite L] (a:g.Core 4) (ha:g.a.eval 0≠0)
  (t:∃l₀:L,AE8 (g.f+C (C l₀)*g.h) 5) (i:Fin 4):
  5<=f.F i:=by
  obtain ⟨z,hz⟩:=t
  have a0:g.a≠0:=by intro e;simp[e] at ha
  have hn:g.h≠0:=by
   intro e
   have ne:=congrArg (fun p:Nd L=>p.coeff 4) e
   simp[Curve.h] at ne
   exact a0 ne
  have b:=f.Kw
  rw[ite_eq_right a0,rootMultiplicity_eq_zero ha,Nat.cast_zero] at b
  have v:=f.HUg hn a.ph
  have e:1<=m.depth (f.θ i):=by
   have q:=Finset.add_sum_erase (Finset.univ:Finset (Fin 4))
    (fun j=>m.depth (f.θ j)) (Finset.mem_univ i)
   have u:=Finset.sum_le_sum (s:=(Finset.univ:Finset (Fin 4)).erase i)
    (fun j _=>m.GUV (f.θ j))
   rw[Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ,Fintype.card_fin] at u
   norm_num at u v
   linarith
  have l:=m.IAX (f.θ i) _ hz (lt_of_lt_of_le zero_lt_one e)
  rw[Polynomial.map_add,Polynomial.map_mul,eval_add,eval_mul,f.root,mul_zero,add_zero] at l
  have h:=l.bound (f.fn i)
  rw[F]
  norm_num at h
  linarith [min_le_left (0:ℝ) (m.val (f.θ i))]
end Factors
namespace Curve.AAw
open Aps
variable (s:g.AAw B)
theorem Se1 (z:ℝ) (n:ℕ) (np:1<=n):
  s.CC8 1 n z=6*s.MO n z-s.m 0*BNy 0 z:=by
  induction n,np using Nat.le_induction with
  | base=>simp[CC8,MO,Azh];ring
  | succ n le ih=>
   have v:s.CC8 1 (n+1) z=s.CC8 1 n z+(Azh 1 n:ℝ)*((s.m n:ℝ)*BNy n z):=
    Finset.sum_range_succ _ _
   rw[v,s.Dmz,ih,Azh,ite_eq_right (not_lt.mpr le)]
   push_cast
   ring
end Curve.AAw
namespace Factors
variable (f:Factors g m) (s:g.AAw B)
end Factors
namespace Curve.Aps
variable (p:Aps g B) (f:Factors g m)
end Curve.Aps
namespace Measure
theorem Pc0 {x y z:Ext L} (u:x+y=z) (xn:x≠0) (yn:y≠0) (zn:z≠0):
  m.val x=m.val y\/m.val x=m.val z\/m.val y=m.val z:=by
  have b {a b c:Ext L} (eq:a+b=c) (nz:c≠0):min (m.val a) (m.val b)<=m.val c:=by
   have h:m.low (a+b) (min (m.val a) (m.val b)):=m.add (.inr (min_le_left _ _)) (.inr (min_le_right _ _))
   rw[eq] at h;exact h.bound nz
  have h:=b u zn
  have k:=b (show y+z=x by rw[<-u,add_left_comm,CharTwo.add_self_eq_zero,add_zero]) xn
  have e:=b (show x+z=y by rw[<-u,<-add_assoc,CharTwo.add_self_eq_zero,zero_add]) yn
  rw[min_le_iff] at h k e
  rcases h with h|h<;>rcases k with k|k<;>rcases e with e|e<;>
  first|exact .inl (by linarith)|exact .inr (.inl (by linarith))|exact .inr (.inr (by linarith))
end Measure
namespace Factors
variable (f:Factors g m) (s:g.AAw B)
theorem SfU (ha:g.a.eval 0≠0) (i:Fin 4):
  m.dist s.P (f.θ i)<=5/4\/3/2<=m.dist s.P (f.θ i):=by
  by_contra! h
  let t:=emb L s.P+f.θ i
  have tn:t≠0:=f.away s i
  have v:=congrArg (fun p:Nd L=>(p.map (emb L)).eval t) s.HXc
  simp only[Polynomial.map_mul,Polynomial.map_add,Polynomial.map_C,Polynomial.map_X,Polynomial.map_pow,
   Polynomial.map_comp,eval_comp,eval_mul,eval_add,eval_C,eval_X,eval_pow] at v
  rw[show emb L s.P+t=f.θ i by unfold t;rw[<-add_assoc,CharTwo.add_self_eq_zero,zero_add],f.root,add_assoc] at v
  have e:emb L g.a*t^4+emb L g.b*t^2=emb L (g.h.eval s.P):=by
   exact (add_eq_zero_iff_eq_neg.mp (by rw[add_comm];exact v.symm)).trans (CharTwo.neg_eq _)
  have a0:g.a≠0:=by intro e;simp[e] at ha
  have an:=(_root_.map_ne_zero_iff _ (Measure.injective (L:=L))).mpr a0
  have cn:=(_root_.map_ne_zero_iff _ (Measure.injective (L:=L))).mpr s.good
  change 5/4<max 0 (m.val t)/\max 0 (m.val t)<3/2 at h
  have b1:=(lt_max_iff.mp h.1).resolve_left (by norm_num)
  have b2:=(max_lt_iff.mp h.2).2
  have c4:m.val (emb L g.a*t^4)=4*m.val t:=by
   rw[m.prod an (pow_ne_zero _ tn),m.OJ a0,rootMultiplicity_eq_zero ha,
    show t^4=t^2*t^2 by ring,m.prod (pow_ne_zero _ tn) (pow_ne_zero _ tn),sq,m.prod tn tn]
   push_cast;ring
  have KG {n:ℕ} (a:4*m.val t=(n:ℝ)):False:=by
   have i:(5:ℝ)<n:=by linarith
   have j:(n:ℝ)<6:=by linarith
   have c:(5:ℕ)<n:=by exact_mod_cast i
   have d:n<6:=by exact_mod_cast j
   omega
  by_cases bn:g.b=0
  .rw[bn,map_zero,zero_mul,add_zero] at e
   rw[e,m.OJ s.good] at c4
   exact KG c4.symm
  have b0:=(_root_.map_ne_zero_iff _ (Measure.injective (L:=L))).mpr bn
  have k:=(Measure.Pc0 (m:=m) e (mul_ne_zero an (pow_ne_zero _ tn)) (mul_ne_zero b0 (pow_ne_zero _ tn)) cn)
  rw[c4,m.prod b0 (pow_ne_zero _ tn),sq,m.prod tn tn,m.OJ bn,m.OJ s.good] at k
  have de (n:ℕ):(n:ℝ)<=2\/3<=(n:ℝ):=by
   exact_mod_cast (show n<=2\/3<=n by omega)
  rcases k with k|k|k
  .rcases de (g.b.rootMultiplicity 0) with u|u<;>linarith
  .exact KG k
  have de' (i j:ℕ):(i:ℝ)<=j+2\/(j:ℝ)+3<=i:=by
   exact_mod_cast (show i<=j+2\/j+3<=i by omega)
  rcases de' (rootMultiplicity 0 (g.h.eval s.P)) (g.b.rootMultiplicity 0) with u|u<;>linarith
end Factors
end ProximityPrize.SubmissionBinaryLower.ucD.Jet49
end
end
section
section
set_option maxHeartbeats 720000
set_option maxRecDepth 5200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucD.Jet49
open Polynomial ubi ucn
open scoped Classical BigOperators
local notation (priority := high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
set_option linter.unusedSectionVars false
variable {g:Curve L} {m:Measure L} {B:ℕ}
namespace Curve.AAw
open Aps
variable (s:g.AAw B)
theorem Rkt (z:ℝ) (zp:0<=z) {d:ℕ} (a:s.m 0=4) (b:s.m 1<=d) (lo:d<=4):
  s.MO B z<=4+(d:ℝ)*(z-1):=by
  have q (j:ℕ):s.m (j+1)<=d:=by
   induction j with
   | zero=>exact b
   | succ j ih=>simpa using (s.DrG (j+1+1) (Nat.succ_pos _)).trans (by simpa)
  have h (j:ℕ):s.M (j+1)<=4+d*j:=by
   induction j with
   | zero=>simp[<-s.step,a]
   | succ j ih=>
    rw[<-s.step,Nat.mul_succ]
    have:=q j
    omega
  rw[mul_sub,mul_one,<-add_sub_assoc,add_sub_right_comm]
  refine s.FHj zp (by positivity) ?_
  intro j
  cases j with
  | zero=>have l:(d:ℝ)<=4:=by exact_mod_cast lo
          simp only[s.zero,Nat.cast_zero,mul_zero,add_zero]
          linarith
  | succ j=>
    push_cast
    have:=h j
    have c:(s.M (j+1):ℝ)<=4+d*(j:ℝ):=by exact_mod_cast this
    linarith
end Curve.AAw
namespace Factors
variable (f:Factors g m) (s:g.AAw B)
theorem Ri7 [Infinite L] (a:g.Core 4) (ha:g.a.eval 0≠0)
  (t:∃l₀:L,AE8 (g.f+C (C l₀)*g.h) 5)
  {d:ℕ} (dd:d<=4) (sm:∀s:g.AAw B,s.P.eval 0=0->s.m 1<=d)
  (i:Fin 4):
  5*s.CC8 1 B (m.dist s.P (f.θ i))+(if d=0 then 11 else if d<=1 then 10 else if d=2 then 7 else if d=3 then 2 else 1)<=25*f.F i:=by
  let z:=m.dist s.P (f.θ i)
  have Qm:=f.M2f a ha t i
  by_cases zero:B=0
  .simp[Curve.AAw.CC8,zero];split_ifs<;>linarith
  change 5*s.CC8 _ _ z+_<=_
  have l:1<=B:=by omega
  rw[s.Se1 z B l]
  have Kw:s.m 0<=4:=by
   have b:=s.ca 1
   have c:g.a≠0:=by intro e;simp[e] at ha
   rw[Curve.AAw.a,BwZ,ite_eq_right c,rootMultiplicity_eq_zero ha] at b
   simpa [Curve.AAw.m] using b
  have nn:0<=z:=m.D1D _ _
  obtain lo|hi:=le_total z 1
  .have k:=s.AUU l (by simpa:z<=((1:ℕ):ℝ))
   rw[k,s.Dmz]
   have ff:BNy 0 z=z:=by simp[BNy,min_eq_right lo,min_eq_left nn]
   rw[ff]
   have le:=mul_le_mul_of_nonneg_right (by exact_mod_cast Kw:(s.m 0:ℝ)<=4) nn
   rw[show s.MO 0 z=0 by simp[Curve.AAw.MO]]
   split_ifs<;>linarith
  by_cases e:s.m 0=0
  .have k (j:ℕ):s.m j=0:=by
    induction j with
    | zero=>exact e
    | succ j ih=>have r:=s.DrG (j+1) (Nat.succ_pos j);simp[ih] at r;exact r
   have b:s.MO B z=0:=by simp[Curve.AAw.MO,k]
   rw[b,e,Nat.cast_zero,zero_mul,sub_zero]
   split_ifs<;>linarith
  have SP:s.P.eval 0=0:=by
   have av:=s.leR 1
   rw[Curve.AAw.m,s.zero,Nat.sub_zero,Nat.zero_add] at e
   have h:=s.CeN.down (show 1<=s.r by omega)
   obtain ⟨_,u,v⟩:=Curve.Ilh a.ph
   have cu:=u.down (show 1<=4-2 by decide)
   have cv:=v.down (show 1<=4 by decide)
   rw[MG,pow_one,X_dvd_iff,coeff_zero_eq_eval_zero] at cu cv h
   rw[g.Fow,eval_add,eval_add,eval_mul,eval_pow,eval_mul,cu,cv,zero_mul,add_zero,add_zero] at h
   exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h).resolve_left ha)
  have k:=a.first s SP
  have b:=s.Rkt z nn k (sm s SP) dd
  have h:s.MO B z+z-1<=f.F i:=f.APy s i (by change 0<z;linarith)
  have ff:BNy 0 z=1:=by simp[BNy,min_eq_left hi,min_eq_left nn]
  rw[ff,k]
  have ds:z<=5/4\/3/2<=z:=f.SfU s ha i
  interval_cases d<;>norm_num at b ⊢<;>first|linarith|rcases ds with u|u<;>linarith
end Factors
namespace Curve.Aps
variable (p:Aps g B) (f:Factors g m)
include f in
theorem GX9 [Infinite L] (a:g.Core 4) (ha:g.a.eval 0≠0)
  (t:∃l₀:L,AE8 (g.f+C (C l₀)*g.h) 5)
  {d:ℕ} (dd:d<=4) (sm:∀s:g.AAw B,s.P.eval 0=0->s.m 1<=d):
  5*(∑j∈Finset.range B,Azh 1 j*∑s∈p.S j,(s.m j)^2)+4*(if d=0 then 11 else if d<=1 then 10 else if d=2 then 7 else if d=3 then 2 else 1)<=
   25*(resultant g.f g.h 5 4).rootMultiplicity 0:=by
  have A6x:(∑s∈p.S 0,(s.m 0:ℝ))<=5:=by
   have h:(∑s∈p.S 0,s.m 0)<=5:=by
    have u:=AAw.EW3 p.hp (p.S 0) (p.row 0).inj
    unfold CWd at u;split_ifs at u<;>omega
   exact_mod_cast h
  let c:ℕ:=if d=0 then 11 else if d<=1 then 10 else if d=2 then 7 else if d=3 then 2 else 1
  have root (i:Fin 4):5*(∑j∈Finset.range B,Azh 1 j*p.root m (f.θ i) j)+c<=25*f.F i:=by
   by_cases active:p.D2l.Nonempty
   .obtain ⟨s,_,_,bound⟩:=p.GXs f 1 i active
    apply le_trans (add_le_add_left (mul_le_mul_of_nonneg_left bound (show (0:ℝ)<=5 by norm_num)) c)
    simpa only [c,Nat.cast_ite,Nat.cast_ofNat,Nat.cast_one] using f.Ri7 s a ha t dd sm i
   have empty (j:ℕ) (hj:j∈Finset.range B):p.S j=∅:=by
    apply Finset.not_nonempty_iff_eq_empty.mp
    rintro ⟨s,hs⟩
    exact active ⟨s,Finset.mem_biUnion.mpr ⟨j,hj,hs⟩⟩
   rw[Finset.sum_eq_zero (fun j hj=>by simp[root,empty j hj])]
   have cc:(c:ℝ)<=11:=by exact_mod_cast (show c<=11 by unfold c;split_ifs<;>omega)
   linarith [f.M2f a ha t i]
  have h:=(p.GX8 f 1 p.HB8)
  rw[p.GXr f 1 (by decide),<-Finset.sum_mul] at h
  have v:=mul_le_mul_of_nonneg_right A6x f.zero
  have q:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>root i)
  rw[<-Finset.mul_sum,Finset.sum_add_distrib,<-Finset.mul_sum,Finset.sum_const,Finset.card_univ,
   Fintype.card_fin,nsmul_eq_mul] at q
  have y:5*(∑j∈Finset.range B,Azh 1 j*p.E j)+4*c<=
    25*((resultant g.f g.h 5 4).rootMultiplicity 0:ℝ):=by
   rw[f.many]
   unfold Factors.F at q
   simp only[Nat.cast_ofNat] at q
   split_ifs at h<;>linarith [f.zero]
  unfold E at y
  exact_mod_cast y
end Curve.Aps
end ProximityPrize.SubmissionBinaryLower.ucD.Jet49
end
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucD.Jet49
open Polynomial ubi ucn
open scoped Classical BigOperators
local notation (priority := high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
set_option linter.unusedSectionVars false
namespace Curve
variable {g:Curve L} {B:ℕ} (a:Core g 4)
include a in
theorem Swl:
  ∃q:L[X],q≠0/\q.natDegree<=(if g.a.eval 0=0 then 4 else 5)/\
   ∀s:g.AAw B,s.P.eval 0=0->(X-C (s.P.coeff 1))^(s.m 1+1)∣q:=by
 have t:AE8 (AqW g.f g.h) 5:=by
  intro i j ij
  rw[AqW,coeff_add,coeff_C_mul,coeff_add]
  have w:(X*(g.f.coeff j)).coeff i=0:=by
   cases i with
   | zero=>simp
   | succ i=>rw[coeff_X_mul];exact a.pf i j (by omega)
  rw[w,zero_add]
  cases j with
  | zero=>simp
  | succ j=>rw[coeff_X_mul];exact a.ph i j (by omega)
 obtain ⟨w,h⟩:=upL _ _ t
 have n:=uxE _ _ _ t (M5c a.pf a.ph a.ex) h
 refine ⟨_,n,?_,fun s v=>F9v s v (a.first s v) h⟩
 have Kw:=uzK _ _ _ h
 split_ifs with ha
 .apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j lj
  by_cases v:5<j
  .exact coeff_eq_zero_of_natDegree_lt (Kw.trans_lt v)
  have u:j=5:=by omega
  subst j
  have d:(X:L[X])^5*(AqW g.f g.h).coeff 5=(X:L[X])^5*w.coeff 5:=by
   simpa only [CWU,<-C_pow,coeff_C_mul] using congrArg (fun T:Nd L=>T.coeff 5) h
  have e:=mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) d
  rw[coeff_map]
  change (w.coeff 5).eval 0=0
  rw[<-e,AqW,coeff_add,coeff_C_mul,coeff_X_mul,eval_add,eval_mul,eval_X,
   zero_mul,zero_add]
  simpa [Curve.h] using ha
 exact Kw
include a in
theorem M8t (S:Finset (g.AAw B)) (z:∀s∈S,s.P.eval 0=0)
  (inj:Set.InjOn (fun s:g.AAw B=>s.key 1) ↑S):
  (∑s∈S,(s.m 1+1))<=(if g.a.eval 0=0 then 4 else 5):=by
  obtain ⟨q,qn,hq,dvd⟩:=Swl (B:=B) a
  have one (s t:g.AAw B) (hs:s∈S) (ht:t∈S) (ne:s≠t):
    s.P.coeff 1≠t.P.coeff 1:=by
   intro eq
   apply ne
   apply inj hs ht
   simp[AAw.key,List.ofFn_succ,coeff_zero_eq_eval_zero,z s hs,z t ht,eq]
  have pd:(∏s∈S,(X-C (s.P.coeff 1))^(s.m 1+1))∣q:=by
   apply Finset.prod_dvd_of_coprime _ (fun s hs=>dvd s (z s hs))
   intro i hi j hj ne
   exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
    (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (one i j hi hj ne)))).pow
  have Kw:=(natDegree_le_of_dvd pd qn).trans hq
  rw[natDegree_prod _ _ (fun z _=>pow_ne_zero _ (X_sub_C_ne_zero _))] at Kw
  simpa only [natDegree_pow,natDegree_X_sub_C,mul_one] using Kw
end Curve
end ProximityPrize.SubmissionBinaryLower.ucD.Jet49
end
end
section
set_option maxHeartbeats 470000
set_option maxRecDepth 5200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucD.Jet49
open Polynomial ubi ucn
open scoped Classical BigOperators
local notation (priority := high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
set_option linter.unusedSectionVars false
variable {g:Curve L} {m:Measure L} {B:ℕ}
namespace Curve.Aps
open ProximityPrize.SubmissionBinaryLower.ucH.uco.Grove
def Er1 (small AHA:Bool) (j:ℕ):ℕ:=
 let t:=BvG true 2 (4+j)
 let r:=ByR 2 (4+j)
 MO (Erp small AHA) 6 3
  (if AHA then 21+6*(4+j)+t else 20+8*(4+j)) t r
def EYJ (j:ℕ):ℕ:=if 4<=j then 22645 else if 3<=j then 19445 else if 2<=j then 9845 else if 1<=j then 245 else 0
theorem SOF (small:Bool) (j:ℕ) (h:j<=4):
  149*Er1 small false j+101*Er1 small true j+EYJ j<=
   (if small then 27417 else 23245)*(j+1)+19200*j^2:=by
  cases small<;>interval_cases j<;>decide+kernel
theorem SDK (small:Bool):
  149*MO 0 0 0 (Erp small false) 6 3+101*MO 0 0 0 (Erp small true) 6 3=(if small then 585000 else 604370):=by cases small<;>decide+kernel
variable (p:Aps g B) (f:Factors g m)
theorem SOG (a:g.Core 4) (S:Finset (g.AAw B))
  (z:∀s∈S,s.P.eval 0=0)
  (inj:Set.InjOn (fun s:g.AAw B=>s.key 1) ↑S):
  149*(∑s∈S,Er1 (Brh g) false (s.m 1))+101*(∑s∈S,Er1 (Brh g) true (s.m 1))+
   (∑s∈S,EYJ (s.m 1))<=(if Brh g then 27417*4 else 23245*5)+
    19200*∑s∈S,(s.m 1)^2:=by
  have slope:=M8t a S z inj
  have loc (s:g.AAw B) (h:s∈S):=
   SOF (Brh g) (s.m 1) ((s.DrG 1 (by decide)).trans (by simpa using (a.first s (z s h)).le))
  have v:=Finset.sum_le_sum loc
  rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
   <-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum,<-Finset.mul_sum] at v
  unfold Brh at v ⊢
  split_ifs at slope v ⊢<;>simp_all only [decide_true,decide_false,Bool.false_eq_true,ite_true,ite_false]<;>omega
private theorem Jm5 {hd₀ hd₁ BCK Ctu s E v r u:ℕ} {P:Bool}
  (h:149*hd₀+101*hd₁=(if P then 585000 else 604370))
  (b:149*BCK+101*Ctu+s<=(if P then 27417*4 else 23245*5)+19200*v)
  (k:E<=5*r)
  (extra:P=true \/(P=false/\(u=104\/E+9<=5*r\/(E+8<=5*r/\245<=s)\/(E+5<=5*r/\9845<=s)\/(E+2<=5*r/\19445<=s)\/(E+1<=5*r/\22645<=s)))):
  149*(hd₀+BCK)+101*(hd₁+Ctu)+3200*E<=250*(1755+64*16+u)+19200*v+16000*r:=by cases P<;>norm_num at*<;>omega
include p f in
theorem SFw [Infinite L] (a:g.Core 4) (off:Bool)
  (on:off=false->g.a.eval 0≠0->∃z:L,AE8 (g.f+C (C z)*g.h) 5)
  (S:Finset (g.AAw B)) (z:∀s∈S,s.P.eval 0=0)
  (inj:Set.InjOn (fun s:g.AAw B=>s.key 1) ↑S)
  (cover:∀s:g.AAw B,s.P.eval 0=0->1<=s.m 1->∃r∈S,r.key 1=s.key 1):
  149*(MO 0 0 0 (Erp (Brh g) false) 6 3+∑s∈S,Er1 (Brh g) false (s.m 1))+
  101*(MO 0 0 0 (Erp (Brh g) true) 6 3+∑s∈S,Er1 (Brh g) true (s.m 1))+
  3200*(∑j∈Finset.range B,Azh 1 j*∑s∈p.S j,(s.m j)^2)<=
   250*(1755+64*16+(if off then 104 else 0))+
   19200*(∑s∈S,(s.m 1)^2)+16000*(resultant g.f g.h 5 4).rootMultiplicity 0:=by
  have h:=SOG a S z inj
  have head:=SDK (Brh g)
  have base:=p.IDm f
  apply Jm5 head h base
  by_cases ha:g.a.eval 0=0
  .exact Or.inl (by simp[Brh,ha])
  rw[show Brh g=false by simp[Brh,ha]]
  refine Or.inr ⟨rfl,?_⟩
  by_cases active:off=false
  case neg=>exact Or.inl (by cases off<;>first | contradiction | rfl)
  have save (s:g.AAw B) (v:s.P.eval 0=0) (k:1<=s.m 1):
    EYJ (s.m 1)<=∑r∈S,EYJ (r.m 1):=by
   obtain ⟨r,hr,q⟩:=cover s v k
   rw[<-r.DP7 s q]
   exact Finset.single_le_sum (f:=fun r:g.AAw B=>EYJ (r.m 1)) (fun _ _=>Nat.zero_le _) hr
  by_cases AF5:∀s:g.AAw B,s.P.eval 0=0->s.m 1<=0
  .have k:=p.GX9 f a ha (on active ha) (by decide:0<=4) AF5
   exact Or.inr (Or.inl (by norm_num at k;omega))
  push_neg at AF5
  obtain ⟨s₀,AUl,l₀⟩:=AF5
  have BGU:=save s₀ AUl l₀
  rw[EYJ] at BGU
  refine Or.inr ?_
  by_cases c₁:∀s:g.AAw B,s.P.eval 0=0->s.m 1<=1
  .have k:=p.GX9 f a ha (on active ha) (by decide:1<=4) c₁
   exact Or.inr (Or.inl ⟨by norm_num at k;omega,by split_ifs at BGU<;>omega⟩)
  push_neg at c₁
  obtain ⟨s,v,l⟩:=c₁
  have APy:=save s v (by omega)
  rw[EYJ] at APy
  by_cases c₂:∀s:g.AAw B,s.P.eval 0=0->s.m 1<=2
  .have k:=p.GX9 f a ha (on active ha) (by decide:2<=4) c₂
   exact Or.inr (Or.inr (Or.inl ⟨by norm_num at k;omega,by split_ifs at APy<;>omega⟩))
  push_neg at c₂
  obtain ⟨r,rv,rk⟩:=c₂
  have extra:=save r rv (by omega)
  rw[EYJ] at extra
  by_cases AtV:∀s:g.AAw B,s.P.eval 0=0->s.m 1<=3
  .have k:=p.GX9 f a ha (on active ha) (by decide:3<=4) AtV
   exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by norm_num at k;omega,by split_ifs at extra<;>omega⟩)))
  push_neg at AtV
  obtain ⟨b,bv,bk⟩:=AtV
  have last:=save b bv (by omega)
  rw[EYJ,ite_eq_left (show 4<=b.m 1 from bk)] at last
  have max₄ (s:g.AAw B) (v:s.P.eval 0=0):s.m 1<=4:=by
   simpa using ((s.DrG 1 (by decide)).trans (by simpa using (a.first s v).le:s.m (1-1)<=4))
  have k:=p.GX9 f a ha (on active ha) (le_refl 4) max₄
  exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by norm_num at k;omega,last⟩)))
end Curve.Aps
end ProximityPrize.SubmissionBinaryLower.ucD.Jet49
end
end
namespace ProximityPrize.SubmissionBinaryLower.ucH
open Polynomial
open scoped Classical
section
set_option maxHeartbeats 750000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open ubi
open FifthJet
namespace uco
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:AEP (FractionRing K[X])}
variable (N:Native (F:=K) d)
open A6Z
variable {h f A B g Γ R:Nd K}
local notation "V("p")" => eval₂RingHom φ p
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
namespace Grove
open ucD.Jet49
local notation (priority := high) "X" => Polynomial.X
variable {v:Curve K} {Kw:ℕ}
open ucn ucD
variable {oD off:Bool} {n:ℕ}
namespace BXG
variable (w:BXG v Kw oD n off) (a:BJz v Kw h f)
open ucD.Jet49.Curve.Aps
variable {m:Measure K} (F:Factors v m)
theorem Idb:
  w.EGa 1=19200*(∑s∈w.BBs 1,(s.m 1)^2):=by
 simp only[EGa,budget,Finset.mul_sum,show Azh 1 1=6 by decide]
 apply Finset.sum_congr rfl
 intros;ring
theorem HZn (s:v.AAw Kw) (hs:s∈w.BBs 0) (hn:n=3):
  w.BBs 1=w.p.uwh s:=by
 obtain ⟨ft,SP,_,_⟩:=w.GSR s hs
 have z:w.added 1=∅:=by
  apply Finset.not_nonempty_iff_eq_empty.mp
  rintro ⟨t,ht⟩
  have:=(w.zero 1 t ht).2.2;omega
 ext t
 simp[BBs,all,z,uwh,Curve.BmZ.children,Curve.AAw.C2V,Av8,ft,SP]
end BXG
end Grove
end uco
end
end
section
set_option maxHeartbeats 160000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open ubi
open FifthJet
namespace uco
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:AEP (FractionRing K[X])}
variable (N:Native (F:=K) d)
open A6Z
variable {h f A B g Γ R:Nd K}
local notation "V("p")" => eval₂RingHom φ p
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
namespace Grove
open ucD.Jet49
local notation (priority := high) "X" => Polynomial.X
variable {v:Curve K} {Kw:ℕ}
open ucn ucD
variable {oD off:Bool} {n:ℕ}
namespace BXG
variable (w:BXG v Kw oD n off) (a:BJz v Kw h f)
open ucD.Jet49.Curve.Aps
variable {m:Measure K} (F:Factors v m)
include F in
theorem triple [Infinite K] (s:v.AAw Kw) (hs:s∈w.BBs 0) (hn:n=3):
  w.balanced:=by
 subst n
 obtain ⟨ft,SP,eq,_⟩:=w.GSR s hs
 subst oD
 have mem:s∈w.p.S 0:=by
  rcases Finset.mem_union.mp (Finset.mem_filter.mp hs).1 with u|u
  .exact u
  have:=(w.zero 0 s u).2.2;omega
 have q:=GS0 w.u s (Finset.mem_filter.mp hs).2 eq
 have core:=(w.u.2.2.2 rfl).1
 have b:=w.p.MwF F s q mem SP core.pf core.ph
 rw[<-w.HZn s hs rfl] at b
 have sc:w.Ccc 1<=16000*(∑s∈w.BBs 1,(s.m 1)^2):=by
  rw[Ccc,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t ht
  obtain ⟨ta,tk⟩:=Finset.mem_filter.mp ht
  exact w.second t ta tk (DPB w.u t tk)
 obtain ⟨fst0,fst1⟩:=w.lit s hs
 have k:w.Ccc 0=250*2459:=by rw[fst0];generalize Brh v=b;cases b<;>decide+kernel
 clear fst0
 rw[balanced,D2s,w.Idb,show DPu true 3 off=1755 by rfl]
 omega
end BXG
end Grove
end uco
end
end
section
set_option maxHeartbeats 750000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open ubi
open FifthJet
namespace uco
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:AEP (FractionRing K[X])}
variable (N:Native (F:=K) d)
open A6Z
variable {h f A B g Γ R:Nd K}
local notation "V("p")" => eval₂RingHom φ p
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
namespace Grove
open ucD.Jet49
local notation (priority := high) "X" => Polynomial.X
variable {v:Curve K} {Kw:ℕ}
open ucn ucD
variable {oD off:Bool} {n:ℕ}
namespace BXG
variable (w:BXG v Kw oD n off) (a:BJz v Kw h f)
open ucD.Jet49.Curve.Aps
variable {m:Measure K} (F:Factors v m)
theorem Imu (small:Bool) (j:ℕ) (h:j<=2):
  149*D6E small false true 2 1 2 (2+j)+101*D6E small true true 2 1 2 (2+j)<=
    45510*(j+1)+19200*j^2:=by
 cases small<;>interval_cases j<;>decide+kernel
theorem Rd0 (s:v.AAw Kw) (hs:s∈w.BBs 0) (hn:n=2)
  (b:w.D2s<=16000*(resultant v.f v.h 5 4).rootMultiplicity 0):
  w.balanced:=by
 subst n
 obtain ⟨ft,SP,eq,_⟩:=w.GSR s hs
 subst oD
 have z:∀t∈w.BBs 1,t.P.eval 0=0:=by
  intro t ht
  simpa [Av8] using (Finset.mem_filter.mp ht).2
 have inj:Set.InjOn (fun t:v.AAw Kw=>t.key 1) ↑(w.BBs 1):=by
  intro t ht r hr
  exact w.unique _ (Finset.mem_filter.mp ht).1 (Finset.mem_filter.mp hr).1
 have slope:=Curve.M5X (w.u.2.2.2 rfl).1 (w.BBs 1) z inj
 have pc:w.Ccc 1<=45510*(∑t∈w.BBs 1,(t.m 1+1))+
    19200*(∑t∈w.BBs 1,(t.m 1)^2):=by
  simp only[Ccc,Finset.mul_sum,<-Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro t ht
  have tk:=(Finset.mem_filter.mp ht).2
  have e:=DPB w.u t tk
  unfold mix cost
  rw[tk,e,<-t.step 1,e]
  apply Imu
  exact (t.DrG 1 (by decide)).trans (by simpa using ((w.u.2.2.2 rfl).1.first t (z t ht)).le)
 obtain ⟨fst0,fst1⟩:=w.lit s hs
 have k:w.Ccc 0=209250:=by rw[fst0];generalize Brh v=b;cases b<;>decide+kernel
 clear fst0
 rw[balanced,w.Idb,show DPu true 2 off=1316 by rfl]
 omega
include F in
theorem Ojt [Infinite K] (s:v.AAw Kw) (hs:s∈w.BBs 0) (hn:n=4):
  w.balanced:=by
 subst n
 obtain ⟨ft,SP,eq,_⟩:=w.GSR s hs
 subst oD
 have z:∀t∈w.BBs 1,t.P.eval 0=0:=by
  intro t ht
  simpa [Av8] using (Finset.mem_filter.mp ht).2
 have inj:Set.InjOn (fun t:v.AAw Kw=>t.key 1) ↑(w.BBs 1):=by
  intro t ht r hr
  exact w.unique _ (Finset.mem_filter.mp ht).1 (Finset.mem_filter.mp hr).1
 have cv:∀t:v.AAw Kw,t.P.eval 0=0->1<=t.m 1->∃r∈w.BBs 1,r.key 1=t.key 1:=by
  intro t ht u
  obtain ⟨r,hr,k⟩:=(w.p.row 1).cover t (by omega)
  exact ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hr,by simp[Av8,FFa k,ht]⟩,k⟩
 have c:=w.u.2.2.2 rfl
 have b:=w.p.SFw F c.1 off (c.2.2 rfl) (w.BBs 1) z inj cv
 have pc:w.Ccc 1=149*(∑s∈w.BBs 1,Er1 (Brh v) false (s.m 1))+
    101*(∑s∈w.BBs 1,Er1 (Brh v) true (s.m 1)):=by
  simp only[Ccc,Finset.mul_sum,<-Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t ht
  have tk:=(Finset.mem_filter.mp ht).2
  have e:=DPB w.u t tk
  unfold mix cost
  rw[tk,e,<-t.step 1,e]
  rfl
 obtain ⟨fst0,fst1⟩:=w.lit s hs
 have k:w.Ccc 0=149*MO 0 0 0 (Erp (Brh v) false) 6 3+101*MO 0 0 0 (Erp (Brh v) true) 6 3:=by rw[fst0];rfl
 rw[balanced,D2s,w.Idb,pc,k,fst1,show DPu true 4 off=1755+(if off then 104 else 0)
   by cases off<;>rfl]
 omega
end BXG
end Grove
end uco
end
end
section
set_option maxHeartbeats 181000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open ubi
open FifthJet
namespace uco
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:AEP (FractionRing K[X])}
variable (N:Native (F:=K) d)
open A6Z
variable {h f A B g Γ R:Nd K}
local notation "V("p")" => eval₂RingHom φ p
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
namespace Grove
open ucD.Jet49
local notation (priority := high) "X" => Polynomial.X
variable {v:Curve K} {Kw:ℕ}
open ucn ucD
variable {oD off:Bool} {n:ℕ}
namespace BXG
variable (w:BXG v Kw oD n off) (a:BJz v Kw h f)
open ucD.Jet49.Curve.Aps
variable {m:Measure K} (F:Factors v m)
include F in
theorem OlE [Infinite K]:w.balanced:=by
 have b:w.D2s<=16000*(resultant v.f v.h 5 4).rootMultiplicity 0:=by
  have:=w.p.IDm F
  unfold D2s
  omega
 by_cases z:(w.BBs 0).Nonempty
 .obtain ⟨s,hs⟩:=z
  by_cases three:n=3
  .exact w.triple F s hs three
  by_cases four:n=4
  .exact w.Ojt F s hs four
  by_cases two:n=2
  .exact w.Rd0 s hs two b
  exact w.plain b s hs three four two
 obtain ⟨x,y⟩:=w.Pc5 (Finset.not_nonempty_iff_eq_empty.mp z)
 unfold balanced
 omega
end BXG
include N in
theorem BJz.load [Infinite K] (a:BJz v Kw h f) (oD:Bool) (n:ℕ) (off:Bool)
  (S:Finset (v.AAw Kw)) (u:BJz.inputs v oD n off):BXW.contract a oD n off d S:=by
 obtain ⟨m,mz⟩:=uqR K
 obtain ⟨F⟩:=G1m v m mz u.1 u.2.2.1
 obtain ⟨w,_,cover⟩:=BXG.Ii9 (v.FtT Kw u.2.1) u S
 refine ⟨w.EOU a,?_,w.Gbi N a S cover⟩
 have x:=w.OlE F
 have y:=w.compare a
 unfold BXG.balanced at x
 omega
end Grove
end uco
end
end
end ProximityPrize.SubmissionBinaryLower.ucH
end
end UnitBlockDarbouxSceneLoad51
