import ProximityPrize.SubmissionLower.HarvestFive18
import ProximityPrize.SubmissionLower.CrossJetRewrite19
set_option autoImplicit false
section
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Harvest.CrossJet19.Corner
open Finset Polynomial
open scoped Classical
variable{k:Type} [Field k]
abbrev U(k:Type) [Field k]:=Polynomial k
abbrev A(k:Type) [Field k]:=Polynomial (U k)
def L:U k:=1-2*Polynomial.X
def W:A k:=Polynomial.X+Polynomial.C L
def baseX:A k:=Polynomial.C Polynomial.X
def rev:U k →+* U k:=eval₂RingHom Polynomial.C (1-Polynomial.X)
def swap:A k →+* A k:=eval₂RingHom (Polynomial.C.comp rev) W
theorem rev_C(x:k):rev (Polynomial.C x)=Polynomial.C x:=by simp[rev]
theorem rev_X:rev (Polynomial.X:U k)=1-Polynomial.X:=by simp[rev]
theorem swap_C(x:U k):swap (Polynomial.C x)=Polynomial.C (rev x):=by simp[swap]
theorem swap_X:swap (Polynomial.X:A k)=W:=by simp[swap]
theorem swap_Y:swap (baseX:A k)=1-baseX:=by rw[baseX,swap_C,rev_X,map_sub,map_one]
theorem swap_W:swap (W:A k)=Polynomial.X:=by
 rw[W,map_add,swap_X,swap_C,L,map_sub,map_one,map_mul,map_ofNat,rev_X]
 unfold W L
 simp only[map_sub,map_one,map_mul,map_ofNat]
 ring
theorem rev_rev(p:U k):rev (rev p)=p:=by
 induction p using Polynomial.induction_on' with
 | add a b ha hb=>rw[map_add,map_add,ha,hb]
 | monomial i a=>
  rw[←C_mul_X_pow_eq_monomial,map_mul,map_pow,rev_C,rev_X,map_mul,map_pow,rev_C,
   map_sub,rev_X,map_one,sub_sub_cancel]
theorem swap_swap(p:A k):swap (swap p)=p:=by
 induction p using Polynomial.induction_on' with
 | add a b ha hb=>rw[map_add,map_add,ha,hb]
 | monomial i a=>
  rw[←C_mul_X_pow_eq_monomial,map_mul,map_pow,swap_C,swap_X,map_mul,map_pow,swap_C,
   swap_W,rev_rev]
theorem cop:IsCoprime (Polynomial.X:U k) L:=by
 refine⟨2,1,?_⟩
 unfold L
 ring
theorem degL(ht:(2:k)≠0):(L:U k).natDegree=1:=by
 rw[show(L:U k)= -(Polynomial.C 2*Polynomial.X-Polynomial.C 1) by
  unfold L;simp only[map_ofNat,map_one];ring]
 rw[natDegree_neg,natDegree_sub_C,natDegree_C_mul_X _ ht]
def Small(d:ℕ)(P:A k):Prop:= ∀i j:ℕ,d<2*i+j→(P.coeff i).coeff j=0
def Order(x:U k)(s d:ℕ)(P:A k):Prop:=
 ∀i:ℕ,x^(d-s*i)∣P.coeff i
variable{s d e:ℕ}{P Q:A k}{x:U k}
theorem Small.add(h:Small d P)(g:Small d Q):Small d (P+Q):=by
 intro i j h₀
 rw[coeff_add,coeff_add,h _ _ h₀,g _ _ h₀,add_zero]
theorem Small.mul(h:Small d P)(g:Small e Q):Small (d+e) (P*Q):=by
 intro i j h₀
 rw[coeff_mul,finsetSum_coeff]
 refine sum_eq_zero fun ⟨a,b⟩ ha=> ?_
 rw[mem_antidiagonal] at ha
 rw[coeff_mul]
 refine sum_eq_zero fun ⟨l,m⟩ hl=> ?_
 rw[mem_antidiagonal] at hl
 dsimp only at *
 by_cases hx:d<2*a+l
 · rw[h _ _ hx,zero_mul]
 · rw[g _ _ (by omega),mul_zero]
theorem Small.mono(h:Small d P)(he:d≤e):Small e P:=
 fun i j hx=>h i j (by omega)
theorem small_C(x:U k)(hx:x.natDegree≤d):Small d (Polynomial.C x):=by
 intro i j h
 rw[coeff_C]
 split
 next=>exact coeff_eq_zero_of_natDegree_lt (by omega)
 next=>simp
theorem small_X:Small 2 (Polynomial.X:A k):=by
 intro i j h
 rw[coeff_X]
 split
 next=>exact coeff_eq_zero_of_natDegree_lt (by rw[natDegree_one];omega)
 next=>simp
theorem Small.pow(h:Small d P)(n:ℕ):Small (d*n) (P^n):=by
 induction n with
 | zero=>
  rw[pow_zero,Nat.mul_zero,←map_one Polynomial.C]
  exact small_C _ (by simp)
 | succ n ih=>rw[pow_succ,Nat.mul_succ];exact ih.mul h
theorem Order.add(h:Order x s d P)(g:Order x s d Q):Order x s d (P+Q):=by
 intro i
 rw[coeff_add]
 exact dvd_add (h i) (g i)
theorem Order.mul(h:Order x s d P)(g:Order x s e Q):Order x s (d+e) (P*Q):=by
 intro i
 rw[coeff_mul]
 refine Finset.dvd_sum fun ⟨a,b⟩ ha=> ?_
 rw[mem_antidiagonal] at ha
 dsimp only at *
 have hh:=mul_dvd_mul (h a) (g b)
 rw[←pow_add] at hh
 apply dvd_trans _ hh
 apply pow_dvd_pow
 rw[←ha,Nat.mul_add]
 omega
theorem order_zero(x:U k)(s:ℕ)(P:A k):Order x s 0 P:=by
 intro i
 simp
theorem Order.mono(h:Order x s d P)(he:e≤d):Order x s e P:=
 fun i=>dvd_trans (pow_dvd_pow _ (by omega:e-s*i≤d-s*i)) (h i)
theorem Order.pow(h:Order x s d P)(n:ℕ):Order x s (d*n) (P^n):=by
 induction n with
 | zero=>rw[Nat.mul_zero];exact order_zero _ _ _
 | succ n ih=>rw[pow_succ,Nat.mul_succ];exact ih.mul h
theorem order_C(x:U k)(s:ℕ):Order x s 1 (Polynomial.C x):=by
 intro i
 rw[coeff_C]
 split
 next h=>subst i;simp
 next=>simp
theorem order_X(x:U k)(s:ℕ):Order x s s Polynomial.X:=by
 intro i
 rw[coeff_X]
 split
 next h=>subst i;simp
 next=>simp
end Aster71.Contact.Harvest.CrossJet19.Corner
end
end
section
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Harvest.CrossJet19
open Finset Polynomial
open scoped Classical
def Tag.tail(z:Tag):S:=
 Y₁^z.a*(1-Polynomial.X*Polynomial.C B)^z.b *
  (Polynomial.C B-Polynomial.X*Polynomial.C V)^z.c *
   Polynomial.C ((-1)^z.i*(1-B)^z.j*Polynomial.X^z.l)
theorem Tag.factor(z:Tag):z.val=Polynomial.X^z.p*z.tail:=by
 have h₂:Y₂=Polynomial.X*(1-Polynomial.X*Polynomial.C B):=by unfold Y₂;ring
 have h₃:Y₃=Polynomial.X^2*(Polynomial.C B-Polynomial.X*Polynomial.C V):=by
  unfold Y₃;ring
 have hd:D₁=Polynomial.X*Polynomial.C (-1):=by simp[D₁];ring
 have mp:∀(P Q:S) (d:ℕ),(P*Q)^d=P^d*Q^d:=fun P Q d=>mul_pow P Q d
 simp only[Tag.val,Tag.p,Tag.tail,h₂,h₃,hd,D₂,D₃,pow_add,pow_mul,map_mul,map_pow,mul_pow,mp]
 ring
def Tag.low(z:Tag):Polynomial ℤ:=Polynomial.C ((-1)^z.i) *
 (Polynomial.X^z.c*(1-Polynomial.X)^z.j)
theorem Tag.first(z:Tag):z.val.coeff z.p=Polynomial.C z.low*Polynomial.X^z.l:=by
 rw[z.factor,coeff_X_pow_mul',if_pos le_rfl,Nat.sub_self,coeff_zero_eq_eval_zero]
 simp only[Tag.tail,Y₁,eval_mul,eval_neg,eval_pow,eval_sub,eval_one,eval_X,eval_C,
  zero_mul,sub_zero,one_pow,one_mul,Tag.low,map_mul,map_pow,map_sub,map_one,map_neg,B]
 ring
def pick(p l q:ℕ):Func:=(takeCoeff q).comp ((takeCoeff l).comp (takeCoeff p))
theorem pick_band{p l q w:ℕ}(hp:p≤w):band w (pick p l q):=by
 intro y hy
 change ((((sample y).coeff p).coeff l).coeff q)=0
 rw[sample,coeff_C_mul_X_pow,if_neg (by omega)]
 simp
theorem Tag.pick_lower(z:Tag){p l q:ℕ}(hp:p<z.p):pick p l q z.val=0:=by
 change (((z.val.coeff p).coeff l).coeff q)=0
 rw[z.factor,coeff_X_pow_mul',if_neg (by omega)]
 simp
theorem Tag.pick_first(z:Tag)(l q:ℕ):
  pick z.p l q z.val=if l=z.l then z.low.coeff q else 0:=by
 change (((z.val.coeff z.p).coeff l).coeff q)=_
 rw[z.first,coeff_C_mul_X_pow]
 split<;>simp
theorem Tag.low_coeff(z:Tag)(q:ℕ):z.low.coeff q =
  (-1)^z.i*(if z.c≤q then ((1-Polynomial.X:Polynomial ℤ)^z.j).coeff (q-z.c) else 0):=by
 rw[Tag.low,coeff_C_mul,coeff_X_pow_mul']
private theorem bin(d q:ℕ):((1-Polynomial.X:Polynomial ℤ)^d).coeff q =
  (-1)^d*((-1)^(d-q)*d.choose q):=by
 have h:(1-Polynomial.X:Polynomial ℤ) =
   Polynomial.C (-1)*(Polynomial.X+Polynomial.C (-1)):=by simp;ring
 rw[h,mul_pow,←map_pow,coeff_C_mul,coeff_X_add_C_pow]
theorem Tag.lo(z:Tag):z.low.coeff z.c=(-1)^z.i:=by
 rw[z.low_coeff,if_pos le_rfl,Nat.sub_self,coeff_zero_eq_eval_zero]
 simp
theorem Tag.hi(z:Tag):z.low.coeff (z.c+z.j)=(-1)^(z.i+z.j):=by
 rw[z.low_coeff,if_pos (by omega),Nat.add_sub_cancel_left,bin,pow_add]
 simp
theorem Tag.low_limits(z:Tag){q:ℕ}(h:z.low.coeff q≠0):
  z.c≤q∧q≤z.c+z.j:=by
 rw[z.low_coeff] at h
 split at h
 next h₁=>
  refine⟨h₁,?_⟩
  by_contra! h₂
  rw[bin,Nat.choose_eq_zero_of_lt (by omega)] at h
  simp at h
 next=>simp at h
end Aster71.Contact.Harvest.CrossJet19
end
end
section
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Harvest.CrossJet19
open Finset Polynomial
open scoped Classical
def Tag.q(z:Tag):=if z.c=z.n then z.c+z.j else z.c
def Tag.e(z:Tag):=if z.c=z.n then z.i+z.j else z.i
def Tag.dual(z:Tag):Func:=((-1:ℤ)^z.e)•pick z.p z.l z.q
theorem Tag.diagonal(z:Tag):z.dual z.val=1:=by
 rw[Tag.dual,AddMonoidHom.smul_apply,zsmul_eq_mul,Int.cast_id,
   z.pick_first,if_pos rfl,Tag.q,Tag.e]
 split
 · rw[z.hi,neginv]
 · rw[z.lo,neginv]
private theorem normal_unique{z y:Tag}(hz:z.normal)(hy:y.normal)(hw:y.w=z.w)
  (hn:y.n=z.n)(hl:y.l=z.l)(hc:y.c=z.c)(hj:z.c=z.n→y.j=z.j):
  y=z:=by
 cases z;cases y
 simp only[Tag.normal,Tag.w,Tag.n,Tag.mk.injEq] at *
 refine⟨?_,?_,hc,?_,?_,hl⟩<;>omega
private theorem distinguish{u k:ℕ}{z y:Tag}(hz:z.good u k)(hy:y.good u k)
  (hn:y.n≤z.n)(hc:y.n=z.n→z.c≤y.c)
  (hj:y.n=z.n→y.c=z.c→y.j≤z.j)(h:z.dual y.val≠0):
  y=z:=by
 rw[Tag.dual,AddMonoidHom.smul_apply] at h
 have hw:y.w=z.w:=hy.1.trans hz.1.symm
 have hnn:y.n=z.n:=by
  by_contra hne
  have hlt:z.p<y.p:=by simp only[Tag.n,Tag.p,Tag.w] at *;omega
  rw[y.pick_lower hlt,smul_zero] at h
  contradiction
 have hpp:z.p=y.p:=by simp only[Tag.n,Tag.p,Tag.w] at *;omega
 rw[hpp,y.pick_first] at h
 split at h
 next hl=>
  have h₀:y.low.coeff z.q≠0:=by
   intro he
   rw[he,smul_zero] at h
   contradiction
  obtain⟨h₁,h₂⟩:=y.low_limits h₀
  have h₃:=hc hnn
  rw[Tag.q] at h₁ h₂
  by_cases he:z.c=z.n
  · have hcc:y.c=z.c:=by unfold Tag.n at *;omega
    rw[if_pos he] at h₂
    exact normal_unique hz.2.2 hy.2.2 hw hnn hl.symm hcc
     (fun _=>le_antisymm (hj hnn hcc) (by omega))
  · rw[if_neg he] at h₁
    exact normal_unique hz.2.2 hy.2.2 hw hnn hl.symm (le_antisymm h₁ h₃)
     (fun hh=>(he hh).elim)
 next=>simp at h
private theorem top(s:Finset Tag)(hs:s.Nonempty):
  ∃z∈s, ∀y∈s,y.n≤z.n∧(y.n=z.n→z.c≤y.c)∧(y.n=z.n→y.c=z.c→y.j≤z.j):=by
 obtain⟨a,ha,hA⟩:=s.exists_max_image Tag.n hs
 let t:=s.filter (fun z=>z.n=a.n)
 obtain⟨b,hb,hB⟩:=t.exists_min_image Tag.c ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩
 let w:=t.filter (fun z=>z.c=b.c)
 obtain⟨z,hz,hZ⟩:=w.exists_max_image Tag.j ⟨b,mem_filter.mpr ⟨hb,rfl⟩⟩
 obtain⟨hz',hzc⟩:=mem_filter.mp hz
 obtain⟨hz'',hzn⟩:=mem_filter.mp hz'
 refine⟨z,hz'',fun y hy=> ?_⟩
 refine⟨hzn.symm ▸ hA y hy,fun hn=> ?_,fun hn hc=> ?_⟩
 · rw[hzc]
   exact hB y (mem_filter.mpr ⟨hy,hn.trans hzn⟩)
 · exact hZ y (mem_filter.mpr ⟨mem_filter.mpr ⟨hy,hn.trans hzn⟩,hc.trans hzc⟩)
theorem trim{u k w:ℕ}(G:Tag→ℤ)(s:Finset Tag)(hs:∀z∈s,z.good u k)
  (hp:∀z∈s,z.p≤w):
  ∃F:Func,band w F∧(∀z:Tag,w<z.p→F z.val=0)∧ ∀z∈s,F z.val=G z:=by
 induction s using Finset.strongInductionOn with
 | _ s ih=>
  by_cases hh:s.Nonempty
  · obtain⟨z,hz,hZ⟩:=top s hh
    obtain⟨F,hF,hFl,hFG⟩:=ih (s.erase z) (erase_ssubset hz)
     (fun y hy=>hs y (mem_of_mem_erase hy)) (fun y hy=>hp y (mem_of_mem_erase hy))
    refine⟨F+(G z-F z.val)•z.dual,?_,?_,?_⟩
    · intro x hx
      rw[AddMonoidHom.add_apply,AddMonoidHom.smul_apply,hF x hx,
       Tag.dual,AddMonoidHom.smul_apply,pick_band (hp z hz) x hx,smul_zero,smul_zero,add_zero]
    · intro y hy
      rw[AddMonoidHom.add_apply,AddMonoidHom.smul_apply,hFl y hy,
       Tag.dual,AddMonoidHom.smul_apply,y.pick_lower (lt_of_le_of_lt (hp z hz) hy),
       smul_zero,smul_zero,add_zero]
    intro y hy
    rw[AddMonoidHom.add_apply,AddMonoidHom.smul_apply,zsmul_eq_mul,Int.cast_id]
    by_cases he:y=z
    · subst y
      rw[z.diagonal]
      ring
    obtain⟨hn,hc,hj⟩:=hZ y hy
    have hd:z.dual y.val=0:=by
     by_contra hne
     exact he (distinguish (hs z hz) (hs y hy) hn hc hj hne)
    rw[hd,mul_zero,add_zero,hFG y (mem_erase.mpr ⟨he,hy⟩)]
  · exact⟨0,fun _ _=>rfl,fun _ _=>rfl,fun y hy=>(hh ⟨y,hy⟩).elim⟩
end Aster71.Contact.Harvest.CrossJet19
end
end
section
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Harvest.CrossJet19.Corner
open Finset Polynomial
open scoped Classical
variable{k:Type} [Field k]
variable{s d e:ℕ}{P Q:A k}{x:U k}
theorem Small.degree(h:Small d P){i:ℕ}(hn:P.coeff i≠0):
  (P.coeff i).natDegree+2*i≤d:=by
 by_contra! htt
 have hq:=h i (P.coeff i).natDegree (by omega)
 rw[Polynomial.coeff_natDegree] at hq
 exact(Polynomial.leadingCoeff_ne_zero.mpr hn) hq
theorem degree_rev(p:U k):(rev p).natDegree≤p.natDegree:=by
 have he:rev p=p.comp (1-Polynomial.X):=rfl
 rw[he,natDegree_comp]
 have hx:=natDegree_sub_le (1:U k) Polynomial.X
 simp only[natDegree_one,natDegree_X] at hx
 simpa using Nat.mul_le_mul_left p.natDegree (show(1-Polynomial.X:U k).natDegree≤1 from hx)
theorem small_W(ht:(2:k)≠0):Small 2 (W:A k):=
 Small.add small_X (small_C _ (by rw[degL ht];decide))
theorem Small.swap_small(h:Small d P)(ht:(2:k)≠0):Small d (swap P):=by
 rw[P.as_sum_range_C_mul_X_pow,map_sum]
 intro i j hl
 rw[finsetSum_coeff,finsetSum_coeff]
 refine sum_eq_zero fun l _=> ?_
 by_cases hn:P.coeff l=0
 · simp[hn]
 have hc:=h.degree hn
 rw[map_mul,map_pow,swap_X,swap_C]
 exact((small_C _ (degree_rev _)).mul ((small_W ht).pow l)).mono hc _ _ hl
theorem Small.peel(h:Small d (Polynomial.X*P)):Small (d-2) P:=by
 intro i j hl
 have hh:=h (i+1) j (by omega)
 rwa[coeff_X_mul] at hh
theorem Order.peel(h:Order x s d (Polynomial.X*P)):Order x s (d-s) P:=by
 intro i
 have hh:=h (i+1)
 rw[coeff_X_mul,Nat.mul_add,Nat.mul_one] at hh
 rw[show d-s-s*i=d-(s*i+s) by omega]
 exact hh
theorem peel_one(h:Order Polynomial.X 2 d (W*P)):
  Order Polynomial.X 2 d P:=by
 intro i
 induction i with
 | zero=>
  have hh:=h 0
  rw[W,add_mul,coeff_add,coeff_X_mul_zero,zero_add,coeff_C_mul] at hh
  exact cop.pow_left.dvd_of_dvd_mul_left hh
 | succ i ih=>
  have hh:=h (i+1)
  rw[W,add_mul,coeff_add,coeff_X_mul,coeff_C_mul] at hh
  have hx:=dvd_trans (pow_dvd_pow _ (by omega:d-2*(i+1)≤d-2*i)) ih
  have hq:=dvd_sub hh hx
  rw[add_sub_cancel_left] at hq
  exact cop.pow_left.dvd_of_dvd_mul_left hq
end Aster71.Contact.Harvest.CrossJet19.Corner
end
end
section
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Harvest.CrossJet19.Corner
open Finset Polynomial
open scoped Classical
variable{k:Type} [Field k]
variable{s d e:ℕ}{P Q:A k}{x:U k}
variable{a b m:ℕ}
structure Block(a b m:ℕ) (P:A k):Prop where
 left:Order Polynomial.X 2 a P
 right:Order Polynomial.X 2 b (swap P)
 center:Order L 1 m P
theorem swap_center(h:Order L 1 m P):Order L 1 m (swap P):=by
 rw[P.as_sum_range_C_mul_X_pow,map_sum]
 intro i
 rw[finsetSum_coeff]
 apply Finset.dvd_sum
 intro j hj
 rw[map_mul,map_pow,swap_C,swap_X]
 obtain⟨r,hr⟩:=h j
 have he:rev (L:U k)= - L:=by
  rw[L,map_sub,map_one,map_mul,map_ofNat,rev_X]
  ring
 have ho:Order L 1 (m-1*j) (Polynomial.C (rev (P.coeff j))):=by
  intro r'
  rw[coeff_C]
  split
  next heq=>
   subst r'
   rw[Nat.mul_zero,Nat.sub_zero,hr,map_mul,map_pow,he,neg_eq_neg_one_mul,mul_pow]
   exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  next=>simp
 have hw:Order L 1 1 (W:A k):=(order_X L 1).add (order_C L 1)
 exact(ho.mul (hw.pow j)).mono (by omega:m≤ m-1*j+1*j) i
theorem Block.swap_block(h:Block a b m P):Block b a m (swap P):=
 ⟨h.right,by rw[swap_swap];exact h.left,swap_center h.center⟩
theorem Block.drop(ht:(2:k)≠0)(h:Block a b m (Polynomial.X*P)):
  Block (a-2) b (m-1) P:=by
 have hr:=h.right
 rw[map_mul,swap_X] at hr
 exact⟨h.left.peel,peel_one hr,h.center.peel⟩
theorem Small.empty(h:Small d P)(g:Order Polynomial.X 2 a P)(hd:d<a):
  P=0:=by
 ext i j
 rw[coeff_zero,coeff_zero]
 by_cases hi:d<2*i+j
 · exact h i j hi
 obtain⟨q,hq⟩:=g i
 rw[hq,coeff_X_pow_mul',if_neg (by omega)]
private theorem step(ht:(2:k)≠0)(hd:d<2*m)(hg:2*m≤a+b)
  (ha:m≤a)(hs:Small d P)(hb:Block a b m P)
  (ih:∀{e f g:ℕ}{Q:A k},e<2*(m-1)→2*(m-1)≤f+g →
   Small e Q→Block f g (m-1) Q→Q=0):P=0:=by
 have hz:P.coeff 0=0:=by
  by_contra hn
  have h₀:=hs.degree hn
  have h₁:=hb.left 0
  have h₂:=hb.center 0
  simp only[Nat.mul_zero,Nat.sub_zero] at h₁ h₂
  have h₃:=natDegree_le_of_dvd (cop.pow.mul_dvd h₁ h₂) hn
  have hl:(L:U k) ≠0:=by
   intro he
   have hg:=degL ht
   rw[he,natDegree_zero] at hg
   contradiction
  rw[natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ hl),
   natDegree_pow,natDegree_pow,natDegree_X,degL ht] at h₃
  omega
 obtain⟨Q,rfl⟩:=X_dvd_iff.mpr hz
 by_cases h:d<2
 · ext i j
   rw[coeff_zero,coeff_zero]
   cases i with
   | zero=>simp[coeff_X_mul_zero]
   | succ i=>exact hs _ _ (by omega)
 have hh:=ih (e:=d-2) (f:=a-2) (g:=b) (by omega) (by omega) hs.peel (hb.drop ht)
 rw[hh,mul_zero]
theorem blocked(ht:(2:k)≠0)(hd:d<2*m)(hg:2*m≤a+b)
  (hs:Small d P)(hb:Block a b m P):P=0:=by
 induction m generalizing a b d P with
 | zero=>omega
 | succ m ih=>
  by_cases ha:m+1≤a
  · exact step ht hd hg ha hs hb (fun h₁ h₂ h₃ h₄=>ih h₁ h₂ h₃ h₄)
  have hv:=step ht hd (by omega:2*(m+1)≤b+a) (by omega:m+1≤b)
   (hs.swap_small ht) hb.swap_block (fun h₁ h₂ h₃ h₄=>ih h₁ h₂ h₃ h₄)
  rw[←swap_swap P,hv,map_zero]
end Aster71.Contact.Harvest.CrossJet19.Corner
end
end
section
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Harvest.CrossJet19.Corner
open Finset Polynomial
open scoped Classical
variable{k:Type} [Field k]
def reduce:R →+* A k:=
 Polynomial.eval₂RingHom (Polynomial.C.comp (Polynomial.mapRingHom (Int.castRingHom k))) (-W)
theorem reduce_B:reduce B=(baseX:A k):=by simp[reduce,B,baseX]
theorem reduce_X:reduce Polynomial.X= -(W:A k):=by simp[reduce]
theorem reduce_V:reduce V=(Polynomial.X:A k):=by
 rw[V,map_sub,map_sub,map_mul,map_one,map_ofNat,reduce_B,reduce_X]
 unfold W L baseX
 simp only[map_sub,map_one,map_mul,map_ofNat]
 ring
def Peak(P:S)(u:ℕ)(p:A k):Prop:=
 P.natDegree≤u∧reduce (P.coeff u)=p
variable{P Q:S}{s u v:ℕ}{p q:A k}
theorem Peak.mul(h:Peak P u p)(g:Peak Q v q):Peak (P*Q) (u+v) (p*q):=by
 refine⟨(natDegree_mul_le).trans (Nat.add_le_add h.1 g.1),?_⟩
 rw[coeff_mul_add_eq_of_natDegree_le h.1 g.1,map_mul,h.2,g.2]
theorem Peak.pow(h:Peak P u p)(n:ℕ):Peak (P^n) (u*n) (p^n):=by
 induction n with
 | zero=>
  rw[pow_zero,pow_zero,Nat.mul_zero]
  exact⟨by simp,by simp⟩
 | succ n ih=>
  rw[pow_succ,pow_succ,Nat.mul_succ]
  exact ih.mul h
theorem Peak.sub(h:Peak P u p)(g:Peak Q u q):Peak (P-Q) u (p-q):=by
 refine⟨(natDegree_sub_le ..).trans (max_le h.1 g.1),?_⟩
 rw[coeff_sub,map_sub,h.2,g.2]
theorem Peak.raise(h:Peak P u p)(hv:u<v):Peak P v (0:A k):=
 ⟨by have:=h.1;omega,by rw[coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h.1 hv),map_zero]⟩
theorem peak_T:Peak Polynomial.X 1 (1:A k):=⟨by simp,by simp⟩
theorem peak_C(a:R):Peak (Polynomial.C a) 0 (reduce a:A k):=
 ⟨by simp,by simp⟩
theorem peak_m(a:R)(n:ℕ):Peak (Polynomial.X^n*Polynomial.C a) n (reduce a:A k):=by
 simpa only[Nat.one_mul,Nat.add_zero,one_pow,one_mul] using
  ((peak_T (k:=k)).pow n).mul (peak_C a)
theorem peak_Y₁:Peak Y₁ 1 (-1:A k):=by
 have h:Peak 1 0 (1:A k):=⟨by simp,by simp⟩
 simpa[Y₁] using (h.raise (by decide:0<1)).sub peak_T
theorem peak_Y₂:Peak Y₂ 2 (-baseX:A k):=by
 simpa only[Y₂,reduce_B,zero_sub] using
  ((peak_T (k:=k)).raise (by decide:1<2)).sub (peak_m B 2)
theorem peak_Y₃:Peak Y₃ 3 (-Polynomial.X:A k):=by
 simpa only[Y₃,reduce_V,zero_sub] using
  ((peak_m (k:=k) B 2).raise (by decide:2<3)).sub (peak_m V 3)
theorem peak_D₁:Peak D₁ 1 (-1:A k):=by
 have h:Peak 0 1 (0:A k):=⟨by simp,by simp⟩
 rw[show D₁=0-Polynomial.X by unfold D₁;ring]
 simpa only[zero_sub] using h.sub peak_T
theorem peak_D₂:Peak D₂ 2 (1-baseX:A k):=by
 simpa only[D₂,map_sub,map_one,reduce_B] using (peak_m (k:=k) (1-B) 2)
theorem peak_D₃:Peak D₃ 3 (-W:A k):=by
 simpa only[D₃,reduce_X] using (peak_m (k:=k) Polynomial.X 3)
def image(z:Tag):A k:=
 (-1)^z.a*(-baseX)^z.b*(-Polynomial.X)^z.c*(-1)^z.i *
  (1-baseX)^z.j*(-W)^z.l
theorem peak_tag(z:Tag):Peak z.val z.w (image z:A k):=by
 simpa only[Tag.val,Tag.w,image,Nat.one_mul] using
  ((((((peak_Y₁ (k:=k)).pow z.a).mul (peak_Y₂.pow z.b)).mul (peak_Y₃.pow z.c)).mul
   (peak_D₁.pow z.i)).mul (peak_D₂.pow z.j)).mul (peak_D₃.pow z.l)
theorem peak_raw(x:Tri):Peak (raw x) (wt x)
  (Polynomial.C (Polynomial.C ((-1:k)^size x)) *
   (baseX^x.2.1*Polynomial.X^x.2.2)):=by
 have h:=(((peak_Y₁ (k:=k)).pow x.1).mul (peak_Y₂.pow x.2.1)).mul (peak_Y₃.pow x.2.2)
 rw[Nat.one_mul] at h
 have h₀:(-1:A k)^x.1*(-baseX)^x.2.1*(-Polynomial.X)^x.2.2 =
   Polynomial.C (Polynomial.C ((-1:k)^size x)) *
    (baseX^x.2.1*Polynomial.X^x.2.2):=by
  simp only[map_pow,map_mul,map_neg,map_one,size,pow_add,
   neg_eq_neg_one_mul (baseX:A k),neg_eq_neg_one_mul (Polynomial.X:A k),mul_pow]
  ring
 rw[h₀] at h
 exact h
end Aster71.Contact.Harvest.CrossJet19.Corner
end
end
section
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Harvest.CrossJet19.Corner
open Finset Polynomial
open scoped Classical
variable{k:Type} [Field k]
variable{s d e a b m:ℕ}{P Q:A k}{x:U k}
theorem Block.add(h:Block a b m P)(g:Block a b m Q):Block a b m (P+Q):=
 ⟨h.left.add g.left,by rw[map_add];exact h.right.add g.right,h.center.add g.center⟩
theorem Block.mul(h:Block a b m P)(Q:A k):Block a b m (Q*P):=
 ⟨by simpa using (order_zero _ _ Q).mul h.left,
   by rw[map_mul];simpa using (order_zero _ _ (swap Q)).mul h.right,
   by simpa using (order_zero _ _ Q).mul h.center⟩
theorem smul_C(r:k)(P:A k):r•P=Polynomial.C (Polynomial.C r)*P:=by
 ext i j
 rw[Polynomial.coeff_smul,Polynomial.coeff_smul,coeff_C_mul,coeff_C_mul,smul_eq_mul]
def lowSpace(k:Type)[Field k](d:ℕ):Submodule k (A k) where
 carrier:={P|Small d P}
 add_mem':=fun h g=>Small.add h g
 zero_mem':=by intro i j hl;simp
 smul_mem':=by
  intro r P h
  change Small d P at h
  intro i j hh
  rw[Polynomial.coeff_smul,Polynomial.coeff_smul,h _ _ hh,smul_zero]
def highSpace(k:Type)[Field k](a b m:ℕ):Submodule k (A k) where
 carrier:={P|Block a b m P}
 add_mem':=fun h g=>Block.add h g
 zero_mem':=by constructor<;>intro i<;>simp
 smul_mem':=by
  intro r P h
  rw[smul_C]
  exact Block.mul h _
theorem project(ht:(2:k)≠0)(hg:2*m≤a+b)
  (hd:d<a∨d<b∨d<2*m):∃f:A k →ₗ[k] A k,
   (∀P,Small d P→f P=P)∧(∀P,Block a b m P→f P=0):=by
 let V:=lowSpace k d
 let M:=highSpace k a b m
 let g:V →ₗ[k] A k ⧸ M:=M.mkQ.comp V.subtype
 have hg₀:LinearMap.ker g= ⊥ := by
  refine eq_bot_iff.mpr ?_
  intro y hy
  have hz:M.mkQ y=0:=hy
  have hb:Block a b m (y:A k):=(Submodule.Quotient.mk_eq_zero M).mp hz
  have hs:Small d (y:A k):=y.2
  apply(Submodule.mem_bot k).mpr
  apply Subtype.ext
  change (y:A k)=0
  rcases hd with ha|hd|hd
  · exact hs.empty hb.left ha
  · rw[←swap_swap (y:A k),(hs.swap_small ht).empty hb.right hd,map_zero]
  · exact blocked ht hd hg hs hb
 obtain⟨r,hr⟩:=LinearMap.exists_leftInverse_of_injective (K:=k) (V:=↥V) (V':=A k ⧸ M) g hg₀
 refine⟨V.subtype.comp (r.comp M.mkQ),?_,?_⟩
 · intro P hP
   have hx:=LinearMap.ext_iff.mp hr (⟨P,hP⟩:V)
   exact congrArg (fun x:V=>(x:A k)) hx
 intro P hP
 have hx:M.mkQ P=0:=(Submodule.Quotient.mk_eq_zero M).mpr hP
 rw[LinearMap.comp_apply,LinearMap.comp_apply,hx,map_zero,map_zero]
end Aster71.Contact.Harvest.CrossJet19.Corner
end
end
section
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Harvest.CrossJet19.Corner
open Finset Polynomial
open scoped Classical
variable {k:Type} [Field k]
variable {x:U k} {s d a b m u n r l:ℕ} {P Q:A k}
theorem Order.left_mul (h:Order x s d P) (Q:A k):Order x s d (Q*P):=by
 have t:=(order_zero x s Q).mul h
 rwa[Nat.zero_add] at t
theorem Order.right_mul (h:Order x s d P) (Q:A k):Order x s d (P*Q):=by
 have t:=h.mul (order_zero x s Q)
 rwa[Nat.add_zero] at t
theorem Order.neg (h:Order x s d P):Order x s d (-P):=by
 rw[show -P=(-1:A k)*P by ring]
 exact h.left_mul _
theorem tag_l (z:Tag):Order Polynomial.X 2 (z.b+2*z.c) (image z:A k):=by
 have hy:Order Polynomial.X 2 1 (-baseX:A k):=(order_C _ 2).neg
 have hyb:=hy.pow z.b
 rw[Nat.one_mul] at hyb
 unfold image
 have h₀:=(hyb.left_mul ((-1:A k)^z.a)).mul ((order_X Polynomial.X 2).neg.pow z.c)
 exact((h₀.right_mul _).right_mul _).right_mul _
theorem tag_r (z:Tag):Order Polynomial.X 2 (z.j+2*z.l) (swap (image z:A k)):=by
 unfold image
 rw[map_mul,map_mul,map_pow,map_pow,map_sub,map_one,swap_Y,sub_sub_cancel,map_neg,swap_W]
 have hy:Order Polynomial.X 2 1 (baseX:A k):=order_C _ 2
 have hj:=hy.pow z.j
 rw[Nat.one_mul] at hj
 exact(hj.left_mul _).mul ((order_X Polynomial.X 2).neg.pow z.l)
theorem tag_center (z:Tag):Order L 1 (z.c+z.l) (image z:A k):=by
 have hw:Order L 1 1 (W:A k):=(order_X L 1).add (order_C L 1)
 have hc:=(order_X (L:U k) 1).neg.pow z.c
 have hl:=hw.neg.pow z.l
 rw[Nat.one_mul] at hc hl
 exact(((hc.left_mul _).right_mul _).right_mul _).mul hl
def gain (u n l:ℕ):=max (n-3*l) (max ((n-l+2)/3) ((u+n+3)/4-l))
theorem advice {u n l:ℕ} (ht:(2:k)≠0) (hn:n≤u):
  ∃f:A k →ₗ[k] A k,(∀P,Small (u-n) P→f P=P) ∧
   ∀z:Tag,z.good u l→z.n<gain u n l→f (image z)=0:=by
 by_cases h₀:gain u n l=0
 · exact⟨LinearMap.id,fun _ _=>rfl,fun _ _ h=>by omega⟩
 let s:=gain u n l-1
 let a:=u-s-3*l
 let b:=u-3*s-l
 let m:=u-2*s-2*l
 have hg:2*m≤a+b:=by unfold m a b;omega
 have hd:u-n<a∨u-n<b∨u-n<2*m:=by
  unfold m a b s gain at *
  omega
 obtain⟨f,hf,hg'⟩:=project ht hg hd
 refine⟨f,hf,?_⟩
 intro z hz ht
 have hzn:z.n≤s:=by unfold s;omega
 obtain⟨hw,hr,_⟩:=hz
 simp only[Tag.w,Tag.r,Tag.n] at hw hr hzn
 apply hg'
 exact⟨(tag_l z).mono (by unfold a;omega),(tag_r z).mono (by unfold b;omega),
  (tag_center z).mono (by unfold m;omega)⟩
end Aster71.Contact.Harvest.CrossJet19.Corner
end
end
section
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Harvest.CrossJet19.Corner
open Finset Polynomial
open scoped Classical
variable{k:Type} [Field k]
variable{u n l:ℕ}{v:Tri}{f:A k →ₗ[k] A k}
def guide(v:Tri)(f:A k →ₗ[k] A k):S →+ k:=
 ((-1:k)^size v)•((takeCoeff v.2.1).comp ((takeCoeff v.2.2).comp
  (f.toAddMonoidHom.comp (reduce.toAddMonoidHom.comp (takeCoeff (wt v))))))
theorem guide_apply(v:Tri)(f:A k →ₗ[k] A k)(P:S):
  guide v f P=(-1:k)^size v *
   ((f (reduce (P.coeff (wt v)))).coeff v.2.2).coeff v.2.1:=rfl
theorem target_small{x:Tri}(hx:wt x=u)(hn:n≤size x):
  Small (u-n) (Polynomial.C (Polynomial.C ((-1:k)^size x)) *
   (baseX^x.2.1*Polynomial.X^x.2.2)):=by
 have h₀:=small_C (Polynomial.C ((-1:k)^size x)) (by simp:_≤0)
 have h₁:Small 1 (baseX:A k):=small_C _ (by simp)
 exact(h₀.mul ((h₁.pow x.2.1).mul (small_X.pow x.2.2))).mono
  (by unfold wt at hx;unfold size at hn;omega)
theorem guide_low(hf:∀P,Small (u-n) P→f P=P)(hv:wt v=u)
  (x:Tri)(hx:wt x≤u)(hn:wt x=u→n≤size x):
  guide v f (raw x)=if x=v then 1 else 0:=by
 rw[guide_apply,hv]
 by_cases he:wt x=u
 · have hp:=(peak_raw (k:=k) x).2
   rw[he] at hp
   rw[hp,hf _ (target_small he (hn he)),baseX,←map_pow,coeff_C_mul,coeff_C_mul_X_pow]
   split
   next hc=>
    rw[coeff_C_mul,coeff_X_pow]
    split
    next hb=>
     have heq:x=v:=Prod.ext (by unfold wt at he hv;omega) (Prod.ext hb.symm hc.symm)
     subst x
     simp only[if_pos rfl,mul_one,←mul_pow]
     simp
    next hb=>
     have hne:x≠v:=by rintro rfl;contradiction
     simp[hne]
   next hc=>
    have hne:x≠v:=by rintro rfl;contradiction
    simp[hne]
 have hne:x≠v:=by rintro rfl;contradiction
 rw[((peak_raw (k:=k) x).raise (lt_of_le_of_ne hx he)).2]
 simp[hne]
theorem guide_high(hf:∀z:Tag,z.good u l→z.n<gain u n l→f (image z)=0)
  (hv:wt v=u)(z:Tag)(hz:z.good u l)(hg:u-gain u n l<z.p):
  guide v f z.val=0:=by
 have hg':z.n<gain u n l:=by
  have hw:=hz.1
  unfold Tag.n
  unfold Tag.w at hw
  unfold Tag.p at hg
  omega
 rw[guide_apply,hv,←hz.1,(peak_tag z).2,hf z hz hg']
 simp
private def tags(u l w:ℕ):Finset Tag:=
 let I:=range (u+1)
 (((I ×ˢ I ×ˢ I) ×ˢ (I ×ˢ I ×ˢ I)).image fun z=>
  (⟨z.1.1,z.1.2.1,z.1.2.2,z.2.1,z.2.2.1,z.2.2.2⟩:Tag)).filter
   (fun z=>z.good u l∧z.p≤w)
private theorem in_tags{u l w:ℕ}{z:Tag}:z∈tags u l w↔z.good u l∧z.p≤w:=by
 rw[tags,mem_filter]
 refine⟨And.right,fun hz=>⟨?_,hz⟩⟩
 refine mem_image.mpr ⟨((z.a,z.b,z.c),(z.i,z.j,z.l)),?_,rfl⟩
 have hw:=hz.1.1
 unfold Tag.w at hw
 simp only[mem_product,mem_range]
 omega
theorem recover_mod{p:ℕ} [Fact (Nat.Prime p)](ht:(2:ZMod p)≠0)
  (l:ℕ)(hv:wt v=u)(hn:n≤u):
  ∃f:Tri→ℤ,(∀y,u-gain u n l<wt y→f y=0) ∧
   ∀x,wt x≤u→u≤wt x+l→(wt x=u→n≤size x) →
    (moment x f:ZMod p)=if x=v then 1 else 0:=by
 obtain⟨g,hg₀,hg₁⟩:=advice (l:=l) ht hn
 let D:=guide v g
 obtain⟨F,hF,h₀,h₁⟩:=trim (u:=u) (k:=l) (w:=u-gain u n l)
  (fun z=>((D z.val).val:ℤ)) (tags u l (u-gain u n l))
  (fun z hz=>(in_tags.mp hz).1) (fun z hz=>(in_tags.mp hz).2)
 let F':S →+ ZMod p:=(Int.castRingHom (ZMod p)).toAddMonoidHom.comp F
 have he:∀z:Tag,z.good u l→F' z.val=D z.val:=by
  intro z hz
  change (F z.val:ZMod p)=D z.val
  by_cases h:z.p≤u-gain u n l
  · rw[h₁ z (in_tags.mpr ⟨hz,h⟩),Int.cast_natCast,ZMod.natCast_zmod_val]
  have h':=lt_of_not_ge h
  rw[h₀ z h',Int.cast_zero]
  exact(guide_high hg₁ hv z hz h').symm
 refine⟨fun y=>F (sample y),hF,?_⟩
 intro x hx hl hs
 rw[←raw_moment]
 exact(raw_ext he x hx hl).trans (guide_low hg₀ hv x hx hs)
end Aster71.Contact.Harvest.CrossJet19.Corner
end
end
section
/-! Use the Harvest18 and HarvestStep18 probe of the scalar Taylor coefficients at every
positive weight. The integral normal form replaces the moment tables.
The six local orders are those of SevenDisc18 and SixEnergy18. -/
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Harvest
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{u m t j i b:ℕ}{x y ν:Shape}{α β:k}{G H:Form k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "Poly" => Scalar7109.Discs.Biv k
variable{n:ℕ}
open CrossJet19.Corner
def sweep(u n c d:ℕ):ℕ→ℕ
 | 0=>c*gain u n 0
 | j+1=>min (sweep u n c d j) (c*gain u n (j+1)+d*(j+1))
def charge(u n c d:ℕ):=sweep u n c d u
private theorem sweep_le{c d z i:ℕ}(hi:z≤ i):
  sweep u n c d i≤c*gain u n z+d*z:=by
 induction i with
 | zero=>
  obtain rfl:z=0:=by omega
  simp[sweep]
 | succ i ih=>
  rw[sweep]
  by_cases h:z≤ i
  · exact(min_le_left ..).trans (ih h)
  obtain rfl:z=i+1:=by omega
  exact min_le_right ..
theorem charge_le(hn:n≤u)(c d z:ℕ):
  charge u n c d≤c*gain u n z+d*z:=by
 by_cases h:z≤u
 · exact sweep_le h
 have hr:=sweep_le (u:=u) (n:=n) (c:=c) (d:=d) (le_refl u)
 have hg:gain u n u=0:=by unfold gain;omega
 rw[hg,mul_zero,zero_add] at hr
 exact hr.trans ((Nat.mul_le_mul_left d (le_of_not_ge h)).trans (Nat.le_add_left ..))
theorem jet_diff(hν:ν 0=0)(hw:wt (pos ν)=u)
  {h:Poly}(he:∀r,h.coeff r=G.coeff (ν+Finsupp.single 0 r))
  {a:ℕ}(hg:G∈box k a u u)(hG:dilation α 0 G=lineX α^u*H)
  {f:Tri→ℤ}
  (hf:∀x,wt x≤u→u≤wt x+b→(wt x=u→n≤size x)→(moment x f:Polynomial k)=if x=pos ν then 1 else 0)
  (hmin:∀x∈H.support,ord x=u→n≤size (pos x))
  (β:k)(j:ℕ):
  localX α^(b+1)∣probe (size (pos ν)+j) f (delta β G) -
   (Polynomial.taylor (Polynomial.C β) h).coeff j*scalar (pos ν):=by
 rw[taylor_sum hν he]
 rw[show delta β G= ∑x∈G.support,delta β (monomial x (G.coeff x)) from
   by rw[←map_sum,←MvPolynomial.as_sum],map_sum,Finset.sum_mul,←Finset.sum_sub_distrib]
 apply Finset.dvd_sum
 intro x hx
 have ho:wt (pos x)≤u:=(pos_ord x).le.trans (entry.mp (mem_box.mp hg x hx)).2.1
 rw[probe_delta]
 by_cases hk:u≤wt (pos x)+b
 · have he':wt (pos x)=u→n≤size (pos x):=by
    intro h₀
    apply hmin x _ ((pos_ord _).symm.trans h₀)
    have hx':=mem_support_iff.mp hx
    rw[cleared hg hG x ho,h₀,Nat.sub_self,pow_zero,one_mul] at hx'
    exact mem_support_iff.mpr hx'
   rw[hf _ ho hk he']
   split
   next hv=>rw[hv,mul_one,sub_self];exact dvd_zero _
   rw[mul_zero,zero_mul,sub_self]
   exact dvd_zero _
 have hn:pos x≠pos ν:=fun h₀=>hk (by rw[h₀,hw];omega)
 rw[if_neg hn,zero_mul,sub_zero]
 have hd:localX α^(b+1)∣G.coeff x:=by
  rw[cleared hg hG x ho]
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
 exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _) _
theorem jet_single[CharP k 2130706433]{h:Poly}
  (hν:ν 0=0)(hw:ord ν=u)(hH:Raw.index H=u)
  (he:∀r,h.coeff r=H.coeff (ν+Finsupp.single 0 r))
  (hn:n≤u)(hmin:∀x∈H.support,ord x=u→n≤size (pos x))
  (hm:Precision α β H m)
  (hj:(Polynomial.taylor (Polynomial.C β) h).coeff j≠0):
  let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
  m+gain u n z≤ν.degree+z+j:=by
 let z:=Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j)
 have h₀:wt (pos ν)=u:=(pos_ord ν).trans hw
 obtain⟨G,hg,hG⟩:=clear_index α (full_box.mpr ⟨le_rfl,hH.le⟩)
 have hh:lineX α^(m+u)∣tube α β (dilation α 0 G):=by
  rw[hG,map_mul,map_pow,lineX,tube_C,add_comm,pow_add]
  exact mul_dvd_mul dvd_rfl hm.divides
 have he' (r:ℕ):h.coeff r=G.coeff (ν+Finsupp.single 0 r):=by
  rw[cleared hg hG _ (by rw[head_pos,h₀]),head_pos,h₀,Nat.sub_self,pow_zero,one_mul,he]
 letI:Fact (Nat.Prime 2130706433):=CharP.char_is_prime_of_pos k 2130706433
 have ht:(2:ZMod 2130706433)≠0:=by decide
 obtain⟨f,hf,hf'⟩:=recover_mod ht z h₀ hn
 have hv:∀x,wt x≤u→u≤wt x+z→(wt x=u→n≤size x) →
   (moment x f:Polynomial k)=if x=pos ν then 1 else 0:=by
  intro x hx he hn
  have hq:=congrArg (ZMod.castHom (dvd_refl 2130706433) (Polynomial k)) (hf' x hx he hn)
  simpa only[map_intCast,apply_ite,map_one,map_zero] using hq
 have h₁:=jet_diff hν h₀ he' hg hG hv hmin β j
 have h₂:m+u<(size (pos ν)+j)+(u-gain u n z)+(z+1):=by
  by_contra! hneg
  have hh':=probe_bound hf (scaled_dvd hh) hneg
  have hp:=dvd_sub hh' h₁
  rw[sub_sub_cancel] at hp
  obtain⟨x,hx⟩:=isUnit_iff_exists_inv.mp (scalar_unit (k:=k) (pos ν))
  have hp':=dvd_mul_of_dvd_left hp x
  rw[mul_assoc,hx,mul_one] at hp'
  exact Polynomial.pow_rootMultiplicity_not_dvd hj α hp'
 have h₃:=pos_degree ν
 change m+gain u n z≤ν.degree+z+j
 have hx:gain u n z≤u:=by unfold gain;omega
 omega
open Scalar7109.Discs Disc18.Triad18 Disc18.Hexa18
theorem jet_local[CharP k 2130706433]{h:Poly}
  (hν:ν 0=0)(hw:ord ν=u)(hH:Raw.index H=u)
  (he:∀r,h.coeff r=H.coeff (ν+Finsupp.single 0 r))(hne:h≠0)
  (hn:n≤u)(hmin:∀x∈H.support,ord x=u→n≤size (pos x))
  (hm:Precision α β H m):
  m≤ν.degree+level α β 1 h∧m+charge u n 1 1≤ν.degree+level α β 2 h ∧
  2*m+charge u n 2 1≤2*ν.degree+mid α β h ∧
  m+charge u n 1 2≤ν.degree+level α β 3 h∧3*m+charge u n 3 1≤3*ν.degree+narrow α β h ∧
  m+charge u n 1 3≤ν.degree+level α β 4 h:=by
 refine⟨?_,?_,?_,?_,?_,?_⟩
 · obtain⟨j,hj,hh⟩:=attained hne α β 1
   rw[hh]
   have h₁:=jet_single hν hw hH he hn hmin hm hj
   omega
 · obtain⟨j,hj,hh⟩:=attained hne α β 2
   rw[hh]
   have h₁:=jet_single hν hw hH he hn hmin hm hj
   have h₂:=charge_le hn 1 1 (Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j))
   omega
 · obtain⟨j,hj,hh⟩:=mid_attain hne α β
   rw[hh]
   have h₁:=jet_single hν hw hH he hn hmin hm hj
   have h₂:=charge_le hn 2 1 (Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j))
   omega
 · obtain⟨j,hj,hh⟩:=attained hne α β 3
   rw[hh]
   have h₁:=jet_single hν hw hH he hn hmin hm hj
   have h₂:=charge_le hn 1 2 (Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j))
   omega
 · obtain⟨j,hj,hh⟩:=narrow_attain hne α β
   rw[hh]
   have h₁:=jet_single hν hw hH he hn hmin hm hj
   have h₂:=charge_le hn 3 1 (Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j))
   omega
 · obtain⟨j,hj,hh⟩:=attained hne α β 4
   rw[hh]
   have h₁:=jet_single hν hw hH he hn hmin hm hj
   have h₂:=charge_le hn 1 3 (Polynomial.rootMultiplicity α ((Polynomial.taylor (Polynomial.C β) h).coeff j))
   omega
end Aster71.Contact.Harvest
end
end
