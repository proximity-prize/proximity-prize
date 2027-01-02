import ProximityPrize.SubmissionLower.RadialJet19
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1200000
section
noncomputable section
namespace aaa.rIx
open Finset
variable{K Γ:Type} [Field K][LinearOrderedCommGroupWithZero Γ]
variable{N n k l d i q r h:ℕ}{x y a W:K}{A B:Γ}
namespace Jet
variable{J:Jet K Γ N}
/-- Pick the last coefficient whose value is maximal in a finite jet. -/
theorem rIF(hx:0<J.v x)(hd:∀i≤N,d< i→J.size x i<J.v x):
  ∃(A:Γ) (k:ℕ),J.v x≤A∧k≤d∧J.Top x A k:=by
 obtain⟨u,hu,hm⟩:=exists_max_image (range (N+1)) (J.size x) ⟨0,by simp⟩
 let s:=(range (N+1)).filter fun j=>J.size x j=J.size x u
 have mem (j:ℕ):j∈s↔j≤N∧J.size x j=J.size x u:=by
  simp[s,Nat.lt_succ_iff]
 have hs:s.Nonempty:=⟨u,(mem u).mpr ⟨Nat.lt_succ_iff.mp (mem_range.mp hu),rfl⟩⟩
 let k:=s.max' hs
 have hk:=(mem k).mp (max'_mem s hs)
 have hv:J.v x≤J.size x u:=by simpa using hm 0 (by simp)
 have hb (i) (hi:i≤N):J.size x i≤J.size x u:=
  hm i (mem_range.mpr (Nat.lt_succ_of_le hi))
 refine⟨_,k,hv,?_,⟨⟨lt_of_lt_of_le hx hv,hb,?_⟩,hk.1,hk.2⟩⟩
 · by_contra! hh
   exact(hd k hk.1 hh).not_ge (hk.2.symm ▸ hv:J.v x≤J.size x k)
 intro i hi hi'
 exact lt_of_le_of_ne (hb i hi) fun e=>
  hi'.not_ge (le_max' s i ((mem i).mpr ⟨hi,e⟩))
theorem rIG(hc:J.Cap W B (h-1))
  (hp:∃i,i≤N∧0< i∧J.size W i=B):
  ∃k,0<k∧k≤h-1∧J.Top W B k:=by
 let s:=(range (N+1)).filter fun i=>J.size W i=B
 have mem (j:ℕ):j∈s↔j≤N∧J.size W j=B:=by simp[s,Nat.lt_succ_iff]
 obtain⟨i,hi,hi',e⟩:=hp
 have hs:s.Nonempty:=⟨i,(mem i).mpr ⟨hi,e⟩⟩
 let k:=s.max' hs
 have hk:=(mem k).mp (max'_mem s hs)
 refine⟨k,lt_of_lt_of_le hi' (le_max' s i ((mem i).mpr ⟨hi,e⟩)),?_,
  ⟨⟨hc.pos,hc.bound,?_⟩,hk.1,hk.2⟩⟩
 · by_contra! he
   exact(hc.above k hk.1 he).ne hk.2
 intro j hj hj'
 exact lt_of_le_of_ne (hc.bound j hj) fun e'=>
  hj'.not_ge (le_max' s j ((mem j).mpr ⟨hj,e'⟩))
/-- A marked nonconstant polynomial jet cannot satisfy a relation with a gap of r
in its top powers if the leading coefficient becomes small in high degrees. -/
theorem rIE{f:ℕ→K}(hr:0<r)(hq:r≤q)
  (e:a*W^q= ∑i∈range (q-r+1),f i*W^i)
  (hn:d+(h-1)*q≤N)
  (ha:0<J.v a)(hd:∀i≤N,d< i→J.size a i<J.v a)
  (hs:∀i≤q-r, ∃C,J.Cap (f i) C 0∧C*B^i≤J.v a*B^q)
  (hw:J.Cap W B (h-1))
  (hp:∃i,i≤N∧0< i∧J.size W i=B):False:=by
 obtain⟨A,u,hA,hu,t⟩:=rIF ha hd
 obtain⟨k,hk,hk',z⟩:=rIG hw hp
 have hdeg:u+k*q≤N:=(Nat.add_le_add hu (Nat.mul_le_mul_right _ hk')).trans hn
 have zq:=z.pow (show k*q≤N by omega)
 have ht:=t.mul zq hdeg
 have hlt:J.size (a*W^q) (u+k*q)<A*B^q:=by
  rw[e]
  apply sum_lt ht.pos
  intro i hi
  have hi':i≤q-r:=Nat.lt_succ_iff.mp (mem_range.mp hi)
  obtain⟨C,hC,hC'⟩:=hs i hi'
  have hki:k*i<k*q:=Nat.mul_lt_mul_of_pos_left (by omega) hk
  have x:=z.pow (show k*i≤N by omega)
  apply lt_of_lt_of_le ((hC.mul x.toCap).above _ hdeg (by omega))
  exact hC'.trans (mul_le_mul' hA le_rfl)
 exact hlt.ne ht.rID
end Jet
end aaa.rIx
end
end
section
noncomputable section
namespace aaa.rIx
open Finset
variable{K Γ:Type} [Field K][LinearOrderedCommGroupWithZero Γ]
variable{N n k l d i q r h:ℕ}{x y a W:K}{A B:Γ}
namespace Jet
variable{J:Jet K Γ N}
variable{D E:Γ}
/-- Radius adjustment leaves coefficients fixed. -/
def shrink(J:Jet K Γ N)(s:Γ)(hs:0<s):Jet K Γ N:=
 { J with ρ:=J.ρ*s,pos:=mul_pos J.pos hs }
theorem rIA{s:Γ}(hs:0<s):
  (J.shrink s hs).size x n=J.size x n*s^n:=by
 simp[size,shrink,mul_pow,mul_assoc]
def Small(J:Jet K Γ N)(x:K)(A:Γ)(k:ℕ):Prop:=
 ∀i≤k,J.size x i≤A
structure Variation(J:Jet K Γ N) (x:K) (A D:Γ) (k:ℕ):Prop where
 base:J.v x≤A
 inc:∀i≤k,0< i→J.size x i≤A*D
theorem Variation.expand(u:J.Variation x A D n)(h:A≤B):J.Variation x B D n:=
 ⟨u.base.trans h,fun i hi h'=>(u.inc _ hi h').trans (mul_le_mul' h le_rfl)⟩
theorem Variation.small(u:J.Variation x A D n)(h:D≤1):J.Small x A n:=by
 rintro (_|i) hi
 · simpa using u.base
 exact(u.inc _ hi (by omega)).trans (by simpa using mul_le_mul' (le_refl A) h)
theorem rIz(hx:J.size x i≤A)(hy:J.size y i≤A):J.size (x+y) i≤A:=by
 have hp:=pow_pos J.pos i
 rw[size,map_add,←le_div_iff₀ hp]
 exact J.v.map_add_le ((le_div_iff₀ hp).mpr hx) ((le_div_iff₀ hp).mpr hy)
theorem sum_le{ι:Type}{s:Finset ι}{f:ι→K}
  (h:∀j∈s,J.size (f j) i≤A):
  J.size (∑j∈s,f j) i≤A:=by
 have hp:=pow_pos J.pos i
 rw[size,map_sum,←le_div_iff₀ hp]
 apply J.v.map_sum_le
 intro j hj
 rw[le_div_iff₀ hp]
 exact h j hj
theorem Variation.mul(u:J.Variation x A D k)(w:J.Variation y B D k)
  (h:D≤1)(hk:k≤N):J.Variation (x*y) (A*B) D k:=by
 refine⟨by rw[map_mul];exact mul_le_mul' u.base w.base,?_⟩
 intro n hn hn'
 apply J.mul_le (hn.trans hk)
 intro i hi
 by_cases hi':i=0
 · rw[hi',Nat.sub_zero,size_zero,mul_assoc]
   exact mul_le_mul' u.base (w.inc n hn hn')
 rw[mul_right_comm A B]
 exact mul_le_mul' (u.inc i (hi.trans hn) (by omega)) (w.small h _ (by omega))
theorem Variation.one(J:Jet K Γ N)(D:Γ)(k:ℕ):J.Variation 1 1 D k:=
 ⟨by simp,fun i _ hi=>by simp[size,J.unit i hi]⟩
theorem Variation.pow(u:J.Variation x A D k)(h:D≤1)(hk:k≤N)(i:ℕ):
  J.Variation (x^i) (A^i) D k:=by
 induction i with
 | zero=>simpa using Variation.one J D k
 | succ i ih=>
  rw[pow_succ,pow_succ]
  exact ih.mul u h hk
theorem Small.mul(u:J.Small x A k)(w:J.Small y B k)(hk:k≤N):J.Small (x*y) (A*B) k:=
 fun i hi=>J.mul_le (hi.trans hk) fun j hj=>
  mul_le_mul' (u _ (hj.trans hi)) (w _ (by omega))
theorem Small.shrink{s:Γ}(u:J.Small x A N)(ha:0<A)
  (hs:0<s)(hs':s<1):(J.shrink s hs).Cap x A 0:=by
 have H (i) (hi:i≤N):(J.shrink s hs).size x i≤A*s^i:=by
  rw[rIA];exact mul_le_mul' (u i hi) le_rfl
 refine⟨ha,fun i hi=>(H i hi).trans ?_,fun i hi hi'=>(H i hi).trans_lt ?_⟩
 · simpa using mul_le_mul' (le_refl A) (pow_le_one₀ hs.le hs'.le (n:=i))
 simpa using mul_lt_mul_of_pos_left (pow_lt_one₀ hs.le hs' hi'.ne') ha
end Jet
end aaa.rIx
end
end
section
noncomputable section
namespace aaa.rIx
open Finset
variable{K Γ:Type} [Field K][LinearOrderedCommGroupWithZero Γ]
variable{N n k l d i q r h:ℕ}{x y a W:K}{A B:Γ}
namespace Jet
variable{J:Jet K Γ N}
theorem khH(hn:n≤N)(u:J.size (x*y) n≤A)
  (h:∀i≤n,0< i→J.size x i*J.size y (n-i)≤A):
  J.v x*J.size y n≤A:=by
 have hp:=pow_pos J.pos n
 let f:=fun j=>J.c j x*J.c (n-j) y
 have lt:J.v (∑j∈range n,f (j+1))≤A/J.ρ^n:=by
  apply J.v.map_sum_le
  intro i hi
  have hi':i+1≤n:=mem_range.mp hi
  rw[le_div_iff₀ hp]
  change J.v (J.c (i+1) x*J.c (n-(i+1)) y)*_≤_
  rw[hOM hi']
  exact h _ hi' (by omega)
 have e:J.c 0 x*J.c n y=J.c n (x*y) - ∑j∈range n,f (j+1):=by
  rw[J.product n hn,sum_range_succ']
  change _=_+f 0-_
  rw[add_sub_cancel_left]
  simp[f]
 have hb:=(J.v.map_sub (J.c n (x*y)) (∑j∈range n,f (j+1))).trans
  (max_le ((le_div_iff₀ hp).mpr (show J.v (J.c n (x*y))*J.ρ^n≤A from u)) lt)
 rw[←e,map_mul,J.at_zero,le_div_iff₀ hp,mul_assoc] at hb
 exact hb
/-- Differential shifts measured in a finite Taylor jet. -/
def rIR(J:Jet K Γ N)(T:ℕ→K):Prop:=
 ∀j i,i+j≤N→J.size (T j) i*J.ρ^j=J.size (T 0) (i+j)
structure Linear(J:Jet K Γ N) (T:ℕ→K) (G C:K) (F:ℕ→K) (h:ℕ):Prop where
 nonzero:0<J.v G
 alx:J.rIR T
 law:G*T h=C + ∑j∈range h,F j*T j
/-- Bounds needed at step n+h include only previous coefficients of T 0. -/
structure rIV(J:Jet K Γ N) (G C:K) (F:ℕ→K) (h n:ℕ) (B:Γ):Prop where
 high:∀i≤n,0< i→J.size G i≤J.v G
 source:J.size C n*J.ρ^h≤J.v G*B
 below:∀j<h, ∀i≤n,J.size (F j) i*J.ρ^h≤J.v G*J.ρ^j
variable{T F:ℕ→K}{G C:K}
theorem Linear.step(a:J.Linear T G C F h)(hn:n+h≤N)
  (pr:∀i<n+h,J.size (T 0) i≤B)
  (b:J.rIV G C F h n B):J.size (T 0) (n+h)≤B:=by
 have hρ:=pow_pos J.pos h
 have hN:n≤N:=by omega
 have hp:J.size (G*T h) n≤J.v G*B/J.ρ^h:=by
  rw[a.law]
  apply rIz ((le_div_iff₀ hρ).mpr b.source)
  apply sum_le
  intro j hj
  have hj':=mem_range.mp hj
  apply mul_le hN
  intro i hi
  rw[le_div_iff₀ hρ,mul_right_comm]
  calc
   _≤J.v G*J.ρ^j*J.size (T j) (n-i):=mul_le_mul' (b.below _ hj' i hi) le_rfl
   _=J.v G*J.size (T 0) (n-i+j):=by rw[mul_assoc,mul_comm (J.ρ^j),a.alx _ _ (by omega)]
   _≤_:=mul_le_mul' le_rfl (pr _ (by omega))
 have hc:J.v G*J.size (T h) n≤J.v G*B/J.ρ^h:=by
  apply khH hN hp
  intro i hi hi'
  rw[le_div_iff₀ hρ,mul_assoc,a.alx _ _ (by omega)]
  exact mul_le_mul' (b.high i hi hi') (pr _ (by omega))
 rw[le_div_iff₀ hρ,mul_assoc,a.alx _ _ hn] at hc
 exact le_of_mul_le_mul_left hc a.nonzero
theorem Linear.propagate(a:J.Linear T G C F h)
  (start:∀i<h,J.size (T 0) i≤B)
  (next:∀n,n+h≤N→(∀i<n+h,J.size (T 0) i≤B)→J.rIV G C F h n B):
  J.Small (T 0) B N:=by
 intro k hk
 induction k using Nat.strong_induction_on with
 | ind k ih=>
  by_cases h0:k<h
  · exact start k h0
  obtain⟨m,hm⟩:=Nat.exists_eq_add_of_le (le_of_not_gt h0)
  rw[Nat.add_comm] at hm
  subst k
  have pr (i) (hi:i< m+h):=ih i hi (by omega)
  exact a.step hk pr (next m hk pr)
end Jet
end aaa.rIx
end
end
section
noncomputable section
namespace aaa.rIx
open Finset
variable{K Γ:Type} [Field K][LinearOrderedCommGroupWithZero Γ]
variable{N n k l d i q r h:ℕ}{x y a W:K}{A B:Γ}
namespace Jet
variable{J:Jet K Γ N}
theorem rI3(u:ℕ→Γ)(b:0<B)(z:u 0≤B)
  (root:∀i,0< i→i<h→B<u i→ ∃t:Γ,0<t∧u i*(t^h)^i=B):
  ∃t:Γ,0<t∧t≤1∧(∀i<h,u i*(t^h)^i≤B) ∧
   (t<1→ ∃i<h,0< i∧u i*(t^h)^i=B):=by
 suffices ∀k≤h, ∃t:Γ,0<t∧t≤1∧(∀i<k,u i*(t^h)^i≤B) ∧
   (t<1→ ∃i<k,0< i∧u i*(t^h)^i=B) from this h le_rfl
 intro k hk
 induction k with
 | zero=>exact⟨1,zero_lt_one,le_rfl,fun _ hi=>False.elim (by omega),fun e=>False.elim (lt_irrefl _ e)⟩
 | succ k ih=>
  obtain⟨t,ht,h1,all,eq⟩:=ih (by omega)
  by_cases y:u k*(t^h)^k≤B
  · refine⟨t,ht,h1,?_,?_⟩
    · intro j hj
      rcases Nat.lt_or_eq_of_le (show j≤k by omega) with lo|rfl
      · exact all _ lo
      exact y
    intro lt
    obtain⟨j,hj,hj',e⟩:=eq lt
    exact⟨j,by omega,hj',e⟩
  have H:B<u k:=by
   apply lt_of_lt_of_le (lt_of_not_ge y)
   simpa using mul_le_mul' (le_refl (u k))
    (pow_le_one₀ (pow_pos ht h).le (pow_le_one₀ ht.le h1) (n:=k))
  have hk':0<k:=Nat.pos_of_ne_zero fun e=>by subst k;exact H.not_ge z
  obtain⟨s,hs,e⟩:=root k hk' (by omega) H
  have hst:s≤t:=by
   by_contra! gg
   exact y ((mul_le_mul' (le_refl (u k)) (pow_le_pow_left₀ (pow_pos ht h).le
    (pow_le_pow_left₀ ht.le gg.le h) k)).trans e.le)
  refine⟨s,hs,hst.trans h1,?_,fun _=>⟨k,by omega,hk',e⟩⟩
  intro j hj
  rcases Nat.lt_or_eq_of_le (show j≤k by omega) with lo|rfl
  · exact(mul_le_mul' (le_refl (u j)) (pow_le_pow_left₀ (pow_pos hs h).le
     (pow_le_pow_left₀ hs.le hst h) j)).trans (all _ lo)
  exact e.le
theorem rI1{t:Γ}(ht:0<t)(h1:t≤1)
  (u:∀i<h,J.size x i*(t^h)^i≤B):
  ∀i<h,(J.shrink (t^(h-1)) (pow_pos ht _)).size x i≤B/t^(h-1):=by
 intro i hi
 rw[rIA,le_div_iff₀ (pow_pos ht _),mul_assoc]
 apply le_trans _ (u _ hi)
 apply mul_le_mul' le_rfl
 rw[←pow_mul,←pow_mul,←pow_add]
 exact pow_le_pow_of_le_one ht.le h1 (by rw[Nat.sub_mul,one_mul];omega)
theorem rI2{t:Γ}(hh0:0<h)(ht:0<t)(h1:t<1)(hb:0<B)
  (u:∀i<h,J.size x i*(t^h)^i≤B)
  (bound:(J.shrink (t^(h-1)) (pow_pos ht _)).Small x (B/t^(h-1)) N):
  ((J.shrink (t^(h-1)) (pow_pos ht _)).shrink t ht).Cap x B (h-1):=by
 have sub (i:ℕ) (hi:i≤N) (h':h-1< i):
   ((J.shrink (t^(h-1)) (pow_pos ht _)).shrink t ht).size x i<B:=by
  rw[rIA]
  exact lt_of_le_of_lt (mul_le_mul' (bound i hi) le_rfl) (by
   rw[div_mul_eq_mul_div,div_lt_iff₀ (pow_pos ht _)]
   apply mul_lt_mul_of_pos_left _ hb
   exact lt_of_le_of_lt (pow_le_pow_of_le_one ht.le h1.le h') (by
    rw[pow_succ];simpa using mul_lt_mul_of_pos_left h1 (pow_pos ht (h-1))))
 refine⟨hb,?_,sub⟩
 intro i hi
 by_cases hh:i<h
 · rw[rIA,rIA,mul_assoc,←mul_pow,←pow_succ,Nat.sub_add_cancel (show 1≤h by omega)]
   exact u _ hh
 exact(sub i hi (by omega)).le
end Jet
end aaa.rIx
end
end
section
noncomputable section
namespace aaa.rIx
open Finset
variable{K Γ:Type} [Field K][LinearOrderedCommGroupWithZero Γ]
variable{N n k l d i q r h:ℕ}{x y a W:K}{A B:Γ}
namespace Jet
variable{J:Jet K Γ N}
variable{f:ℕ→K}{Z:ℕ→Γ}{L:ℕ}{P:Γ}
/-- The univariate relation with a gap in degrees, and the Taylor information
at a slightly enlarged radius. -/
structure Gap(J:Jet K Γ N) (W a:K) (f:ℕ→K) (B A P:Γ) (Z:ℕ→Γ)
  (q r:ℕ):Prop where
 rIZ:0<B
 aaS:1≤P
 acv:a*W^q= ∑i∈range (q-r+1),f i*W^i
 rIY:0<J.v a
 scale:A≤J.v a*P^r
 cost:∀i≤q-r,0<Z i∧Z i*B^i≤J.v a*B^q
structure Extended(J:Jet K Γ N) (W a:K) (f:ℕ→K) (B A:Γ) (Z:ℕ→Γ)
  (q r:ℕ):Prop where
 w:J.Small W B N
 aGe:J.Small a A N
 tail:∀i≤q-r,J.Small (f i) (Z i) N
theorem rI5{s:Γ}(hs:0<s)(hs':s<1)
  (u:J.Small x A N)(hx:0<J.v x)(h:A*s^d≤J.v x):
  ∀i≤N,d< i→(J.shrink s hs).size x i<J.v x:=by
 intro i hi hi'
 rw[rIA]
 apply lt_of_lt_of_le _ h
 have hp:0<A:=lt_of_lt_of_le hx (by simpa using u 0 (Nat.zero_le _))
 apply mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (u _ hi) _ zero_le hp
 exact lt_of_le_of_lt (pow_le_pow_of_le_one hs.le hs'.le hi') (by
  rw[pow_succ];simpa using mul_lt_mul_of_pos_left hs' (pow_pos hs d))
theorem rI4(hh:0<h){t:Γ}(ht:0<t):
  ((J.shrink (t^(h-1)) (pow_pos ht _)).shrink t ht).size W i =
   J.size W i*(t^h)^i:=by
 rw[rIA,rIA,mul_assoc,←mul_pow,←pow_succ,Nat.sub_add_cancel hh]
theorem Gap.radius(a₀:J.Gap W a f B A P Z q r)(hh:0<h)(hr:0<r)
  (hq:r≤q)(hN:h≤N)(hn:h*L*r+(h-1)*q≤N)
  {t:Γ}(ht:0<t)(h1:t≤1)
  (start:∀i<h,J.size W i*(t^h)^i≤B)
  (afM:t<1→ ∃i<h,0< i∧J.size W i*(t^h)^i=B)
  (aay:(J.shrink (t^(h-1)) (pow_pos ht _)).Extended W a f (B/t^(h-1)) A Z q r):
  1≤(t^h)^L*P∧ ∀i≤N,J.size W i*(t^h)^i≤B:=by
 rcases h1.eq_or_lt with e|hlt
 · subst t
   refine⟨by simpa using a₀.aaS,fun i hi=> ?_⟩
   have hb:=aay.w i hi
   rw[rIA] at hb
   simpa using hb
 have hw:=rI2 hh ht hlt a₀.rIZ start aay.w
 refine⟨?_,fun i hi=>by rw[←rI4 hh ht];exact hw.bound i hi⟩
 by_contra! he
 have ha:A*t^(h*L*r)≤J.v a:=by
  have le:=pow_le_one₀ (mul_pos (pow_pos (pow_pos ht h) L) (lt_of_lt_of_le zero_lt_one a₀.aaS)).le
   he.le (n:=r)
  rw[mul_pow,←pow_mul,←pow_mul] at le
  apply(mul_le_mul' a₀.scale le_rfl).trans
  rw[mul_assoc,mul_comm (P^r)]
  simpa[Nat.mul_assoc] using mul_le_mul' (le_refl (J.v a)) le
 have hd:=rI5 ht hlt aay.aGe a₀.rIY ha
 refine rIE (J:=((J.shrink (t^(h-1)) (pow_pos ht _)).shrink t ht)) hr hq a₀.acv hn a₀.rIY hd ?_ hw ?_
 · intro i hi
   exact⟨Z i,(aay.tail i hi).shrink (a₀.cost i hi).1 ht hlt,(a₀.cost i hi).2⟩
 obtain⟨i,hi,hp,e⟩:=afM hlt
 exact⟨i,by omega,hp,by rw[rI4 hh ht];exact e⟩
theorem Gap.bfK(a₀:J.Gap W a f B A P Z q r)(hh:0<h)(hr:0<r)
  (hq:r≤q)(hN:h≤N)(hn:h*L*r+(h-1)*q≤N)
  (hzero:J.v W≤B)
  (roots:∀i,0< i→i<h→B<J.size W i →
   ∃t:Γ,0<t∧J.size W i*(t^h)^i=B)
  (extend:∀t:Γ, ∀ht:0<t,t≤1 →
   (∀i<h,(J.shrink (t^(h-1)) (pow_pos ht _)).size W i≤B/t^(h-1)) →
   (J.shrink (t^(h-1)) (pow_pos ht _)).Extended W a f (B/t^(h-1)) A Z q r):
  ∀i≤N,J.size W i^L≤B^L*P^i:=by
 obtain⟨t,ht,h1,start,afM⟩:=rI3 (J.size W) a₀.rIZ
  (by simpa using hzero) roots
 obtain⟨hw,hu⟩:=a₀.radius hh hr hq hN hn ht h1 start afM
  (extend t ht h1 (rI1 ht h1 start))
 intro i hi
 have hn':=pow_le_pow_left₀ zero_le hw i
 rw[one_pow,mul_pow,pow_right_comm (t^h) L i] at hn'
 calc
  _≤J.size W i^L*(((t^h)^i)^L*P^i):=by simpa using mul_le_mul' (le_refl (J.size W i^L)) hn'
  _=(J.size W i*(t^h)^i)^L*P^i:=by rw[mul_pow,mul_assoc]
  _≤_:=mul_le_mul' (pow_le_pow_left₀ zero_le (hu i hi) _) le_rfl
end Jet
end aaa.rIx
end
end
section
noncomputable section
namespace aaa.rIx
open Finset
variable{K Γ:Type} [Field K][LinearOrderedCommGroupWithZero Γ]
variable{N n k l d i q r h:ℕ}{x y a W:K}{A B:Γ}
namespace Jet
variable{J:Jet K Γ N}
variable{Y T F:ℕ→K}{D U V H P:Γ}{C G:K}
/-- The jet of the base variables is a chain ending at W. -/
structure Chain(J:Jet K Γ N) (Y:ℕ→K) (W:K):Prop where
 at_four:Y 4=W
 next:∀j<4, ∀i<N,J.size (Y j) (i+1)=J.size (Y (j+1)) i*J.ρ
structure Frame(J:Jet K Γ N) (U V D B:Γ):Prop where
 u:1≤U
 v:1≤V
 d:D≤1
 base:J.ρ*V≤D
 last:J.ρ*B≤U*V^3*D
 aaS:U*V^4≤B
def Chart(J:Jet K Γ N)(Y:ℕ→K)(U V D:Γ)(k:ℕ):=
 ∀i<4,J.Variation (Y i) (U*V^i) D k
theorem Chain.aeX(c:J.Chain Y W)(e:J.Frame U V D B)
  (base:∀j<4,J.v (Y j)≤U*V^j)(hn:n≤N)
  (hw:∀i<n,J.size W i≤B):J.Chart Y U V D n:=by
 induction n with
 | zero=>
  exact fun j hj=>⟨base _ hj,fun _ hi hi'=>False.elim (by omega)⟩
 | succ n ih=>
  have sm:=ih (by omega) (fun i hi=>hw i (by omega))
  intro j hj
  refine⟨base j hj,?_⟩
  rintro (_ | i) hi hi'
  · omega
  rw[c.next j hj i (by omega)]
  by_cases h:j=3
  · subst j
    rw[show 3+1=4 by decide,c.at_four,mul_comm]
    exact(mul_le_mul' le_rfl (hw _ (by omega))).trans e.last
  have hb:=(sm (j+1) (by omega)).small e.d i (by omega)
  calc
   _≤U*V^(j+1)*J.ρ:=mul_le_mul' hb le_rfl
   _=U*V^j*(J.ρ*V):=by rw[pow_succ];ac_rfl
   _≤_:=mul_le_mul' le_rfl e.base
theorem Chain.shrink(c:J.Chain Y W){s:Γ}(hs:0<s):
  (J.shrink s hs).Chain Y W:=by
 refine⟨c.at_four,?_⟩
 intro j hj i hi
 rw[rIA,rIA,c.next j hj i hi,pow_succ]
 change _=_*(J.ρ*s)
 ac_rfl
theorem Frame.shrink(e:J.Frame U V D B){s:Γ}(hs:0<s)(h:s≤1):
  (J.shrink s hs).Frame U V D (B/s):=by
 refine⟨e.u,e.v,e.d,?_,?_,?_⟩
 · change J.ρ*s*V≤D
   exact(mul_le_mul' (show J.ρ*s≤J.ρ by simpa using mul_le_mul' (le_refl J.ρ) h) le_rfl).trans e.base
 · change J.ρ*s*(B/s)≤_
   rw[mul_assoc,mul_div_cancel₀ _ hs.ne']
   exact e.last
 rw[le_div_iff₀ hs]
 exact(show U*V^4*s≤U*V^4 by simpa using mul_le_mul' (le_refl (U*V^4)) h).trans e.aaS
theorem Linear.shrink(a:J.Linear T G C F h){s:Γ}(hs:0<s):
  (J.shrink s hs).Linear T G C F h:=by
 refine⟨a.nonzero,?_,a.law⟩
 intro j i hi
 rw[rIA,rIA,←a.alx j i hi,pow_add]
 change _*(J.ρ*s)^j=_
 rw[mul_pow,mul_mul_mul_comm]
theorem Frame.advance(e:J.Frame U V D B)(hh:0<h):
  V^h*J.ρ^h≤D:=by
 rw[←mul_pow,mul_comm]
 have hle:=e.base.trans e.d
 exact(pow_le_pow_of_le_one zero_le hle (show 1≤h by omega)).trans (by simpa using e.base)
theorem Frame.source(e:J.Frame U V D B)(hh:0<h)
  (hG:H*D=J.v G)(hc:J.size C n≤H*(U*V^4)*V^h):
  J.size C n*J.ρ^h≤J.v G*B:=by
 apply(mul_le_mul' hc le_rfl).trans
 rw[mul_assoc,←hG,mul_right_comm H D]
 exact mul_le_mul' (mul_le_mul' le_rfl e.aaS) (e.advance hh)
theorem Frame.term(e:J.Frame U V D B)(hi:i<h)
  (hG:H*D=J.v G)(hf:J.size x n≤H*V^(h-i)):
  J.size x n*J.ρ^h≤J.v G*J.ρ^i:=by
 apply(mul_le_mul' hf le_rfl).trans
 rw[←hG,show J.ρ^h=J.ρ^(h-i)*J.ρ^i by rw[←pow_add,Nat.sub_add_cancel hi.le]]
 rw[←mul_assoc,mul_assoc H]
 exact mul_le_mul' (mul_le_mul' le_rfl (e.advance (by omega))) le_rfl
end Jet
end aaa.rIx
end
end
section
noncomputable section
namespace aaa.rIx
open Finset
variable{K Γ:Type} [Field K][LinearOrderedCommGroupWithZero Γ]
variable{N n k l d i q r h:ℕ}{x y a W:K}{A B:Γ}
namespace Jet
variable{J:Jet K Γ N}
variable{T Y F f:ℕ→K}{Z:ℕ→Γ}
variable{U V D H P:Γ}{C G:K}{L:ℕ}
/-- Coefficient control at every inward adjustment of the initial radius. -/
def Cost(J:Jet K Γ N)(Y:ℕ→K)(U V D:Γ)(x:K)(A:Γ):=
 ∀s:Γ, ∀hs:0<s,s≤1→ ∀k≤N,
  (J.shrink s hs).Chart Y U V D k→(J.shrink s hs).Variation x A D k
theorem Cost.expand(u:J.Cost Y U V D x A)(h:A≤B):J.Cost Y U V D x B:=
 fun s hs he k hk hv=>(u s hs he k hk hv).expand h
theorem Cost.mul(u:J.Cost Y U V D x A)(v:J.Cost Y U V D y B)
  (hd:D≤1):J.Cost Y U V D (x*y) (A*B):=
 fun s hs he k hk hv=>(u s hs he k hk hv).mul (v s hs he k hk hv) hd hk
theorem Cost.letter(hj:i<4):J.Cost Y U V D (Y i) (U*V^i):=
 fun _ _ _ _ _ hv=>hv _ hj
theorem Cost.pow(u:J.Cost Y U V D x A)(hd:D≤1)(i:ℕ):
  J.Cost Y U V D (x^i) (A^i):=
 fun s hs he k hk hv=>(u s hs he k hk hv).pow hd hk i
structure Control(J:Jet K Γ N) (Y T:ℕ→K) (G C:K) (F:ℕ→K)
  (U V D B H:Γ)(h:ℕ):Prop where
 chain:J.Chain Y (T 0)
 frame:J.Frame U V D B
 initial:∀i<4,J.v (Y i)≤U*V^i
 pos:0<h
 aGe:H*D=J.v G
 linear:J.Linear T G C F h
 g:J.Cost Y U V D G H
 c:J.Cost Y U V D C (H*(U*V^4)*V^h)
 f:∀j<h,J.Cost Y U V D (F j) (H*V^(h-j))
theorem Control.rIX(a₀:J.Control Y T G C F U V D B H h)
  {s:Γ}(hs:0<s)(hs':s≤1)(hn:n+h≤N)
  (older:∀i<n+h,(J.shrink s hs).size (T 0) i≤B/s):
  (J.shrink s hs).rIV G C F h n (B/s):=by
 have e:=a₀.frame.shrink hs hs'
 have h':n≤N:=by omega
 have H':=(a₀.chain.shrink hs).aeX e a₀.initial h'
  (fun i hi=>older i (by omega))
 have hg:H*D=(J.shrink s hs).v G:=a₀.aGe
 refine⟨fun i hi hi'=> ?_,?_,?_⟩
 · rw[←hg];exact(a₀.g _ hs hs' n h' H').inc i hi hi'
 · exact e.source a₀.pos hg ((a₀.c _ hs hs' n h' H').small e.d _ le_rfl)
 intro j hj i hi
 exact e.term hj hg ((a₀.f j hj _ hs hs' n h' H').small e.d _ hi)
theorem Control.rIW(a₀:J.Control Y T G C F U V D B H h)
  (ha:J.Cost Y U V D a A)(hf:∀i≤q-r,J.Cost Y U V D (f i) (Z i))
  (s:Γ)(hs:0<s)(hs':s≤1)
  (u:∀i<h,(J.shrink s hs).size (T 0) i≤B/s):
  (J.shrink s hs).Extended (T 0) a f (B/s) A Z q r:=by
 have hw:=(a₀.linear.shrink hs).propagate u
  (fun _ hn h'=>a₀.rIX hs hs' hn h')
 have hv:=(a₀.chain.shrink hs).aeX (a₀.frame.shrink hs hs') a₀.initial le_rfl
  (fun _ hi=>hw _ hi.le)
 exact⟨hw,(ha _ hs hs' _ le_rfl hv).small a₀.frame.d,fun i hi=>
  (hf i hi _ hs hs' _ le_rfl hv).small a₀.frame.d⟩
theorem Control.bfK(a₀:J.Control Y T G C F U V D B H h)
  (a₁:J.Gap (T 0) a f B A P Z q r)(hr:0<r)(hq:r≤q)
  (hN:h≤N)(hn:h*L*r+(h-1)*q≤N)
  (ha:J.Cost Y U V D a A)(hf:∀i≤q-r,J.Cost Y U V D (f i) (Z i))
  (hzero:J.v (T 0)≤B)
  (roots:∀i,0< i→i<h→B<J.size (T 0) i →
   ∃t:Γ,0<t∧J.size (T 0) i*(t^h)^i=B):
  ∀i≤N,J.size (T 0) i^L≤B^L*P^i:=
 a₁.bfK a₀.pos hr hq hN hn hzero roots fun _ ht ht'=>
  a₀.rIW ha hf _ (pow_pos ht _) (pow_le_one₀ ht.le ht')
end Jet
end aaa.rIx
end
end
